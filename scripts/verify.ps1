[CmdletBinding()]
param(
    [ValidateRange(1, 12)] [int] $CertificateJobs = 6,
    [Parameter(Mandatory)] [string] $LogDirectory,
    [string] $PythonExecutable = (Join-Path $env:LOCALAPPDATA 'LightScience/venv/Scripts/python.exe'),
    [switch] $CleanSource,
    [switch] $FreshReplay
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
. "$PSScriptRoot/BuildLock.ps1"
$root = Split-Path -Parent $PSScriptRoot
$lake = (Get-Command lake -CommandType Application).Source
$pwsh = (Get-Process -Id $PID).Path
$logs = (New-Item -ItemType Directory -Path $LogDirectory -Force).FullName
$ledger = Join-Path $logs 'commands.jsonl'
if (Test-Path -LiteralPath $ledger) { throw "Choose a new verification directory: $logs" }
$manifest = Get-Content -LiteralPath "$root/theorem-manifest.json" -Raw | ConvertFrom-Json
$oldThreads = $env:LEAN_NUM_THREADS
$oldLeanPath = $env:LEAN_PATH

function Invoke-Recorded([string] $Name, [string] $Executable, [string[]] $Arguments) {
    $file = Join-Path $logs "$Name.log"
    $started = Get-Date
    "START $($started.ToString('o')) $Executable $($Arguments -join ' ')" | Tee-Object -FilePath $file
    "CWD $root" | Tee-Object -FilePath $file -Append
    & $Executable @Arguments 2>&1 | ForEach-Object { "$_" } | Tee-Object -FilePath $file -Append
    $code = $LASTEXITCODE
    $finished = Get-Date
    [ordered]@{
        name = $Name; executable = $Executable; arguments = $Arguments; cwd = $root
        started = $started.ToString('o'); finished = $finished.ToString('o')
        seconds = [Math]::Round(($finished - $started).TotalSeconds, 3); exitCode = $code
    } | ConvertTo-Json -Compress | Add-Content -LiteralPath $ledger -Encoding utf8NoBOM
    "EXIT $code after $([Math]::Round(($finished - $started).TotalSeconds, 3))s" |
        Tee-Object -FilePath $file -Append
    if ($code -ne 0) { throw "$Name exited $code. See $file" }
}

function Build-Lake([string] $Name, [string[]] $Targets) {
    Invoke-Recorded $Name $lake (@('--no-ansi', '--fail-fast', 'build') + $Targets)
}

function Verify-FreshCertificates {
    $expected = @(1..633 | ForEach-Object { 'FourColor.Reducibility.Cf{0:000}' -f $_ })
    $actual = @(foreach ($line in Get-Content -LiteralPath (Join-Path $logs 'certificates.log')) {
        if ($line -cmatch '\bBuilt (FourColor\.Reducibility\.Cf\d{3})(?=\s|$)') { $Matches[1] }
    })
    if ($actual.Count -ne $expected.Count -or (Compare-Object ($actual | Sort-Object) $expected -CaseSensitive)) {
        throw "Expected one fresh build for every one of Cf001 through Cf633, saw $($actual.Count) entries"
    }
    $actual | Sort-Object | Set-Content -LiteralPath (Join-Path $logs 'certificates-rebuilt.txt') -Encoding utf8NoBOM
}

Push-Location -LiteralPath $root
try {
    # Prevent the caller's project object paths from leaking into the clean run.
    $env:LEAN_PATH = $null
    $env:LEAN_NUM_THREADS = [string][Math]::Min($CertificateJobs, [Environment]::ProcessorCount)
    Invoke-FourColorBuildLock {
        if ($CleanSource) {
            if ((Test-Path -LiteralPath "$root/.lake") -or (Test-Path -LiteralPath "$root/upstream/fourcolor/.lake")) {
                throw "-CleanSource requires a newly extracted source tree with no Lake build directories: $root"
            }
            if (Get-ChildItem -LiteralPath $root -Recurse -File -Force | Where-Object Name -Match '\.(olean(?:\.[a-z]+)?|ilean)$' | Select-Object -First 1) {
                throw 'Archive contains prebuilt proof objects'
            }
        }
        Invoke-Recorded 'environment' $pwsh @('-NoProfile', '-File', "$PSScriptRoot/record-environment.ps1",
            '-OutputPath', (Join-Path $logs 'environment.txt'))
        Invoke-Recorded 'source-provenance' $pwsh @('-NoProfile', '-File', "$PSScriptRoot/CheckSource.ps1",
            '-LogDirectory', $logs)
        Invoke-Recorded 'lean-version' $lake @('env', 'lean', '--version')
        Invoke-Recorded 'mathlib-cache' $lake @('--no-ansi', 'exe', 'cache', 'get')
        Build-Lake 'geometric-specification' @('+FourColorAudit.StatementMatch', '+FourColorStudy.AuditCommands')
        $controls = @('-NoProfile', '-File', "$PSScriptRoot/AuditControls.ps1", '-LogDirectory', $logs)
        Invoke-Recorded 'audit-controls' $pwsh $controls
        $networks = @(2..14 | ForEach-Object { "+FourColor.Reducibility.Nets$_" })
        Build-Lake 'certificate-prerequisites' (@('+FourColor.CfReducible') + $networks)
        Build-Lake 'certificates' @('+FourColor.Reducibility')
        if ($CleanSource) { Verify-FreshCertificates }
        Build-Lake 'proof-endpoints' @('+FourColorAudit.EndpointAudit', '+FourColorAudit')
        Invoke-Recorded 'endpoint-axiom-audit' $pwsh @('-NoProfile', '-File', "$PSScriptRoot/EndpointAudit.ps1",
            '-LogDirectory', $logs)
        $graph = Join-Path $logs 'proof-dependencies.ndjson'
        $roots = @($manifest.theorems | ForEach-Object name) + @($manifest.specification | ForEach-Object name)
        Invoke-Recorded 'declaration-dependencies' $lake (
            @('env', 'lean', '--run', 'scripts/DependencyGraph.lean', $graph) + $roots)
        Invoke-Recorded 'dependency-gate' $PythonExecutable @('-X', 'utf8', 'scripts/check_dependencies.py',
            $logs, (Join-Path $root 'theorem-manifest.json'))
        Invoke-Recorded 'kernel-replay-endpoints' $lake @('env', 'leanchecker', '--verbose',
            'Solution', 'FourColorStudy.Final', 'FourColorStudy.GraphFinal',
            'FourColorAudit.Spec', 'FourColorAudit.StatementMatch', 'FourColorAudit.EndpointAudit')
        if ($FreshReplay) {
            Invoke-Recorded 'kernel-replay-transitive' $lake @('env', 'leanchecker', '--fresh', '--verbose',
                'FourColorAudit.EndpointAudit')
        }
        'PASS' | Set-Content -LiteralPath (Join-Path $logs 'verification-status.txt') -Encoding utf8NoBOM
        "VERIFICATION_PASSED $logs"
    } | Tee-Object -FilePath (Join-Path $logs 'verification.log')
}
catch {
    @('FAIL', $_.Exception.Message) | Set-Content -LiteralPath (Join-Path $logs 'verification-status.txt') -Encoding utf8NoBOM
    throw
}
finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:LEAN_NUM_THREADS = $oldThreads
    Pop-Location
}

