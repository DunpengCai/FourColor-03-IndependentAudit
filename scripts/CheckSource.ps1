[CmdletBinding()]
param([Parameter(Mandatory)] [string] $LogDirectory)

$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
$baseline = Get-Content -LiteralPath "$root/reports/baseline-lock.json" -Raw | ConvertFrom-Json
$manifest = Get-Content -LiteralPath "$root/lake-manifest.json" -Raw | ConvertFrom-Json
$vendored = @(Get-Content -LiteralPath "$root/reports/upstream-files.sha256")
$verified = New-Object 'Collections.Generic.List[object]'
foreach ($file in $baseline.baseline_files) {
    # The two project configuration files deliberately add the audit library and rename the package.
    if ($file.path -cin @('lake-manifest.json', 'lakefile.toml', 'reports/probes/AuditProofComponents.lean')) { continue }
    $actual = (Get-FileHash -LiteralPath (Join-Path $root $file.path) -Algorithm SHA256).Hash
    if ($actual -ine $file.sha256) { throw "Baseline hash mismatch on $($file.path)" }
    $verified.Add([ordered]@{ path = $file.path; sha256 = $actual })
}
if ($baseline.baseline_files.Count -ne 837 -or $verified.Count -ne 834) {
    throw 'Baseline proof-input manifest did not contain the frozen set'
}
foreach ($line in $vendored) {
    if ($line -cnotmatch '^(?<sha>[0-9a-f]{64})  (?<path>upstream/fourcolor/.+)$') {
        throw "Invalid vendor hash row: $line"
    }
    $hash = $Matches.sha
    $name = $Matches.path
    $actual = (Get-FileHash -LiteralPath (Join-Path $root $name) -Algorithm SHA256).Hash
    if ($actual -ine $hash) { throw "Upstream hash mismatch on $name" }
}
$vendorFiles = @(Get-ChildItem -LiteralPath "$root/upstream/fourcolor" -File -Force -Recurse |
    Where-Object { [IO.Path]::GetRelativePath("$root/upstream/fourcolor", $_.FullName) -notmatch '^\.(git|lake)[\\/]' })
if ($vendored.Count -ne 836 -or $vendorFiles.Count -ne $vendored.Count) {
    throw "Unexpected vendor file count: recorded=$($vendored.Count), present=$($vendorFiles.Count)"
}
$generatorPaths = @(($vendored | Where-Object { $_ -match '/scripts/' }) |
    ForEach-Object { $_ -replace '^[0-9a-f]{64}  ', '' })
$certificateFiles = @(Get-ChildItem -LiteralPath "$root/upstream/fourcolor/FourColor/Reducibility" -Filter 'Cf*.lean')
$expected = @(1..633 | ForEach-Object { 'Cf{0:000}.lean' -f $_ })
if ($certificateFiles.Count -ne 633 -or (Compare-Object ($certificateFiles.Name | Sort-Object) $expected -CaseSensitive)) {
    throw "Unexpected certificate source filenames"
}
$actualMathlib = @($manifest.packages | Where-Object name -ceq mathlib)
$toolchain = (Get-Content -LiteralPath "$root/lean-toolchain" -Raw).Trim()
if ($actualMathlib.Count -ne 1 -or $actualMathlib[0].rev -cne $baseline.mathlib -or
    $toolchain -cne "leanprover/lean4:$($baseline.lean)") { throw 'Dependency pin mismatch' }
[ordered]@{
    status = 'pass'; baseline = $baseline.baseline_commit; upstream = $baseline.upstream_commit
    upstreamFiles = $vendored.Count; baselineProofInputs = $verified; certificates = $expected
    generatorSources = $generatorPaths; toolchain = $toolchain; mathlib = $baseline.mathlib
} | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath (Join-Path $LogDirectory 'source-provenance.json') -Encoding utf8NoBOM
'SOURCE_PROVENANCE_PASS'
