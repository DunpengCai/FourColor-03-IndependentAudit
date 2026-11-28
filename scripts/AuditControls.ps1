[CmdletBinding()]
param([Parameter(Mandatory)] [string] $LogDirectory)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
. "$PSScriptRoot/AuditTranscript.ps1"
$root = Split-Path -Parent $PSScriptRoot
$sandbox = (New-Item -ItemType Directory -Force (Join-Path $root ('.lake/control-' + [guid]::NewGuid()))).FullName
New-Item -ItemType Directory "$sandbox/FourColorStudy" | Out-Null
Copy-Item -LiteralPath "$root/lean-toolchain" -Destination $sandbox
Copy-Item -LiteralPath "$root/FourColorStudy/AuditCommands.lean" -Destination "$sandbox/FourColorStudy"
@'
name = "AuditControl"
[[lean_lib]]
name = "FourColorStudy"
'@ | Set-Content -LiteralPath "$sandbox/lakefile.toml" -Encoding utf8NoBOM
$lake = (Get-Command lake -CommandType Application).Source
$manifest = Get-Content -LiteralPath "$root/theorem-manifest.json" -Raw | ConvertFrom-Json
$names = @( [pscustomobject]@{ name = 'AuditControl.valid'; module = 'Control' } )
$results = [ordered]@{}
Push-Location -LiteralPath $sandbox
try {
    "START $(Get-Date -Format o) cwd=$sandbox command=lake build +FourColorStudy.AuditCommands"
    & $lake --no-ansi build '+FourColorStudy.AuditCommands'
    $code = $LASTEXITCODE
    "END $(Get-Date -Format o) exit=$code"
    if ($code -ne 0) { throw "Control library build failed with $code" }
    foreach ($case in @(
        @{ key = 'positive'; body = @('theorem valid : True := True.intro'); decl = 'valid'; built = $true },
        @{ key = 'missing'; body = @(); decl = 'doesNotExist'; diagnostic = '[Uu]nknown constant .*AuditControl\.doesNotExist' },
        @{ key = 'forbidden'; body = @('axiom unauthorized : False', 'theorem bad : False := unauthorized'); decl = 'bad'; diagnostic = 'forbidden axioms.*AuditControl\.unauthorized' },
        @{ key = 'sorry'; body = @('theorem bad : False := by sorry'); decl = 'bad'; diagnostic = 'forbidden axioms.*sorryAx' }
    )) {
        $decl = "AuditControl.$($case.decl)"
        $control = @('import FourColorStudy.AuditCommands', 'namespace AuditControl') + $case.body + @(
            'end AuditControl', 'set_option pp.fullNames true', "#check @$decl", "#print axioms $decl",
            "#require_standard_axioms $decl", '#check True.intro')
        $control | Set-Content -LiteralPath "$sandbox/Control.lean" -Encoding utf8NoBOM
        $stdout = Join-Path $LogDirectory "control-$($case.key).ndjson"
        $stderr = Join-Path $LogDirectory "control-$($case.key).stderr.txt"
        $control | Set-Content -LiteralPath (Join-Path $LogDirectory "Control-$($case.key).lean.txt") -Encoding utf8NoBOM
        "START $(Get-Date -Format o) cwd=$sandbox command=lake env lean --json Control.lean case=$($case.key)"
        & $lake env lean --json Control.lean > $stdout 2> $stderr
        $code = $LASTEXITCODE
        "END $(Get-Date -Format o) exit=$code case=$($case.key)"
        if ($case.built) {
            if ($code -ne 0) { throw "Positive control exited $code" }
            $null = Read-AuditTranscript $stdout $names @() $manifest.permittedAxioms
        }
        else {
            $errors = Get-Content -LiteralPath $stdout | ForEach-Object { ConvertFrom-Json $_ } |
                Where-Object severity -ceq error | Select-Object -ExpandProperty data
            if ($code -eq 0 -or !(($errors -join ' ') -cmatch $case.diagnostic)) {
                throw "Negative control $($case.key) gave exit $code and unexpected messages: $errors"
            }
        }
        $results[$case.key] = [ordered]@{ status = 'pass'; leanExit = $code; expectedRejection = !$case.built }
    }
    $positive = @(Get-Content -LiteralPath (Join-Path $LogDirectory 'control-positive.ndjson'))
    $truncated = Join-Path $LogDirectory 'control-truncated.ndjson'
    $positive[0..($positive.Count - 2)] | Set-Content -LiteralPath $truncated -Encoding utf8NoBOM
    $message = $null
    try { $null = Read-AuditTranscript $truncated $names @() $manifest.permittedAxioms }
    catch { $message = $_.Exception.Message }
    if ($message -cne 'Missing, duplicate, or misplaced audit end marker') {
        throw "Truncation control gave unexpected result: $message"
    }
    $results['truncated'] = [ordered]@{ status = 'pass'; expectedRejection = $true; diagnostic = $message }
    $results | ConvertTo-Json -Depth 5 | Set-Content -LiteralPath (Join-Path $LogDirectory 'control-results.json') -Encoding utf8NoBOM
    'AUDIT_CONTROLS_PASS'
}
finally { Pop-Location }
