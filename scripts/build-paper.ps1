[CmdletBinding()]
param(
    [Parameter(Mandatory)] [string] $OutputDirectory,
    [string] $VerificationDirectory
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$root = Split-Path -Parent $PSScriptRoot
$dir = (New-Item -ItemType Directory -Path $OutputDirectory -Force).FullName
$paper = Join-Path $root 'paper'
$build = (New-Item -ItemType Directory -Path "$paper/.build" -Force).FullName
$log = Join-Path $dir 'paper-build.log'
$lightScience = Join-Path $env:LOCALAPPDATA 'LightScience/Use-LightScience.ps1'
if (Test-Path -LiteralPath $lightScience) { . $lightScience }
$latexmk = (Get-Command latexmk -CommandType Application).Source

if ($VerificationDirectory) {
    $run = (Resolve-Path -LiteralPath $VerificationDirectory).Path
    if ((Get-Content -LiteralPath "$run/verification-status.txt" -Raw).Trim() -cne 'PASS') {
        throw 'A verification-backed PDF requires a passing verification run'
    }
    $certificates = @(Get-Content -LiteralPath "$run/certificates-rebuilt.txt").Count
    $graph = Get-Content -LiteralPath "$run/dependency-summary.json" -Raw | ConvertFrom-Json
    $theorems = Get-Content -LiteralPath "$run/endpoint-axioms.json" -Raw | ConvertFrom-Json
    $commands = @(Get-Content -LiteralPath "$run/commands.jsonl" | ForEach-Object { ConvertFrom-Json $_ })
    $replay = if ($commands.name -ccontains 'kernel-replay-transitive') {
        'An additional fresh-environment replay of the independent endpoint completed.'
    } else {
        'The release records which imports the named endpoint replay trusted.'
    }
    $obs = "\paragraph{Verification record.} The source-archive build rebuilt $certificates certificate modules, audited $($theorems.theorems.Count) theorem declarations, and found $($graph.nodes) declarations and $($graph.edges) reference edges in the audited closure. All isolated controls showed their expected behavior and named-module replay completed. $replay"
    $obs | Set-Content -LiteralPath "$build/audit-observations.tex" -Encoding utf8NoBOM
}
elseif (Test-Path -LiteralPath "$build/audit-observations.tex") {
    Remove-Item -LiteralPath "$build/audit-observations.tex"
}

Push-Location -LiteralPath $paper
try {
    $arguments = @('-norc', '-xelatex', '-g', '-halt-on-error', '-interaction=nonstopmode',
        '-file-line-error', '-no-shell-escape', '-outdir=.build', 'main.tex')
    "START $(Get-Date -Format o) cwd=$paper $latexmk $($arguments -join ' ')" |
        Tee-Object -FilePath $log
    & $latexmk @arguments 2>&1 | ForEach-Object { "$_" } | Tee-Object -FilePath $log -Append
    $code = $LASTEXITCODE
    "END $(Get-Date -Format o) exit=$code" | Tee-Object -FilePath $log -Append
    if ($code -ne 0) { throw "latexmk exited $code" }
    $texLog = Join-Path $build 'main.log'
    $bad = Select-String -LiteralPath $texLog -Pattern @(
        'undefined (citations?|references?)', 'Citation .* undefined', 'Reference .* undefined',
        'Label .* multiply defined', 'Missing character:', 'Overfull \\[hv]box', 'Empty bibliography')
    if ($bad) {
        $bad | Tee-Object -FilePath $log -Append
        throw 'Unresolved references or layout diagnostics'
    }
    Copy-Item -LiteralPath $texLog -Destination "$dir/paper-tex.log" -Force
    Copy-Item -LiteralPath "$build/main.pdf" -Destination "$dir/FourColor-03-IndependentAudit-paper.pdf" -Force
    Get-FileHash -LiteralPath "$dir/FourColor-03-IndependentAudit-paper.pdf" -Algorithm SHA256
}
finally { Pop-Location }

