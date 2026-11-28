[CmdletBinding()]
param([Parameter(Mandatory)] [string] $LogDirectory)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
. "$PSScriptRoot/AuditTranscript.ps1"
$root = Split-Path -Parent $PSScriptRoot
$manifest = Get-Content -LiteralPath "$root/theorem-manifest.json" -Raw | ConvertFrom-Json
$stdout = Join-Path $LogDirectory 'endpoint-audit.ndjson'
$stderr = Join-Path $LogDirectory 'endpoint-audit.stderr.txt'
$audit = Join-Path $root '.lake/RunEndpointAudit.lean'
$lake = (Get-Command lake -CommandType Application).Source

$lines = @('import FourColorAudit.EndpointAudit', 'set_option pp.fullNames true', 'set_option pp.universes true')
foreach ($entry in $manifest.specification) {
    $lines += "#check @$($entry.name)"
}
foreach ($entry in $manifest.theorems) {
    $lines += @("#check @$($entry.name)", "set_option pp.universes false in #print axioms $($entry.name)",
        "#require_standard_axioms $($entry.name)")
}
$lines += 'set_option pp.universes false in #check True.intro'
$lines | Set-Content -LiteralPath $audit -Encoding utf8NoBOM
Copy-Item -LiteralPath $audit -Destination (Join-Path $LogDirectory 'RunEndpointAudit.lean')
Push-Location -LiteralPath $root
try {
    "START $(Get-Date -Format o) cwd=$root command=lake env lean --json .lake/RunEndpointAudit.lean"
    & $lake env lean --json .lake/RunEndpointAudit.lean > $stdout 2> $stderr
    $code = $LASTEXITCODE
    "END $(Get-Date -Format o) exit=$code"
    if ($code -ne 0) {
        Get-Content -LiteralPath $stdout, $stderr -Tail 15
        throw "Endpoint audit Lean command failed with exit $code"
    }
    $result = Read-AuditTranscript $stdout $manifest.theorems $manifest.specification $manifest.permittedAxioms
    $result | ConvertTo-Json -Depth 10 | Set-Content -LiteralPath (Join-Path $LogDirectory 'endpoint-axioms.json') -Encoding utf8NoBOM
    'ENDPOINT_AUDIT_PASS'
}
finally { Pop-Location }
