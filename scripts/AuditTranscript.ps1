# These functions are shared by the real gate and its isolated failure controls.
function Read-AuditTranscript {
    param([string] $Path, [object[]] $Declarations, [object[]] $Specifications, [string[]] $Permitted)
    $information = @(Get-Content -LiteralPath $Path -Encoding utf8 | ForEach-Object {
        if ([string]::IsNullOrWhiteSpace($_)) { throw 'Empty Lean diagnostic line' }
        $message = ConvertFrom-Json -InputObject $_ -ErrorAction Stop
        if ($message.data -isnot [string] -or $message.severity -cnotin @('information', 'warning', 'error')) {
            throw 'Invalid Lean diagnostic JSON'
        }
        if ($message.severity -ceq 'error') { throw "Lean error: $($message.data)" }
        if ($message.severity -ceq 'information') { $message.data.Trim() }
    })
    if ($information.Count -eq 0 -or $information[-1] -cne 'True.intro : True' -or
        @($information | Where-Object { $_ -ceq 'True.intro : True' }).Count -ne 1) {
        throw 'Missing, duplicate, or misplaced audit end marker'
    }
    $expectedCount = 1 + $Specifications.Count + 3 * $Declarations.Count
    if ($information.Count -ne $expectedCount) {
        throw "Expected $expectedCount audit diagnostics, received $($information.Count)"
    }
    $index = 0
    $definitions = @(foreach ($entry in $Specifications) {
        $name = [regex]::Escape($entry.name)
        $type = $information[$index++]
        if ($type -cnotmatch "^@?$name(?=[. (:{])") { throw "Missing specification type for $($entry.name)" }
        [ordered]@{ name = $entry.name; module = $entry.module; fullType = $type }
    })
    $audited = @(foreach ($entry in $Declarations) {
        $name = [regex]::Escape($entry.name)
        $type = $information[$index++]
        if ($type -cnotmatch "^@?$name(?=[. (:{])") { throw "Missing theorem type for $($entry.name)" }
        $printed = [regex]::Match($information[$index++],
            "^'$name' (?:does not depend on any axioms|depends on axioms:\s*\[(?<axioms>[^\]]*)\])$")
        $enforced = [regex]::Match($information[$index++],
            "^FOURCOLOR_AXIOM_AUDIT_OK $name \[(?<axioms>[^\]]*)\]$")
        if (!$printed.Success -or !$enforced.Success) { throw "Missing axiom diagnostics for $($entry.name)" }
        $sets = @(foreach ($match in @($printed, $enforced)) {
            $list = $match.Groups['axioms'].Value
            $names = @($list -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ })
            if (($list -and !$names.Count) -or @($names | Sort-Object -CaseSensitive -Unique).Count -ne $names.Count) {
                throw "Malformed axiom set for $($entry.name)"
            }
            if ($list -and ($list -split ',').Count -ne $names.Count) { throw "Empty axiom name for $($entry.name)" }
            foreach ($axiom in $names) {
                if ($axiom -cnotin $Permitted) { throw "Forbidden axiom $axiom for $($entry.name)" }
            }
            ($names | Sort-Object -CaseSensitive) -join ','
        })
        if ($sets[0] -cne $sets[1]) { throw "Printed and enforced axiom sets differ for $($entry.name)" }
        $axioms = @($sets[0] -split ',' | Where-Object { $_ })
        [ordered]@{ name = $entry.name; module = $entry.module; fullType = $type; axioms = $axioms }
    })
    [ordered]@{ schema = 1; status = 'pass'; specifications = $definitions; theorems = $audited }
}
