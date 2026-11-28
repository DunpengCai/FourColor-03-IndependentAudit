[CmdletBinding()]
param(
    [Parameter(Mandatory)] [string] $OutputDirectory,
    [string] $SourceCommit = 'HEAD',
    [string] $VerifiedLogDirectory
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$root = Split-Path -Parent $PSScriptRoot
$dist = (New-Item -ItemType Directory -Path $OutputDirectory -Force).FullName
if ($dist.StartsWith("$root$([IO.Path]::DirectorySeparatorChar)", [StringComparison]::OrdinalIgnoreCase) -or $dist -ieq $root) {
    throw 'Use a release directory outside the project working tree'
}
$prefix = 'FourColor-03-IndependentAudit'
$source = Join-Path $dist "$prefix-source.zip"
$packageLog = Join-Path $dist 'source-package.log'

Push-Location -LiteralPath $root
try {
    "START $(Get-Date -Format o) cwd=$root git rev-parse --verify $SourceCommit" |
        Add-Content -LiteralPath $packageLog -Encoding utf8NoBOM
    $commit = (& git rev-parse --verify "$SourceCommit^{commit}")
    $code = $LASTEXITCODE
    "END $(Get-Date -Format o) exit=$code" | Add-Content -LiteralPath $packageLog -Encoding utf8NoBOM
    if ($code -ne 0 -or $commit -cnotmatch '^[0-9a-f]{40}$') { throw 'Invalid source commit' }
    "START $(Get-Date -Format o) cwd=$root git ls-tree -r --name-only $commit" |
        Add-Content -LiteralPath $packageLog -Encoding utf8NoBOM
    $tracked = @(& git -c core.quotepath=false ls-tree -r --name-only $commit)
    $code = $LASTEXITCODE
    "END $(Get-Date -Format o) exit=$code" | Add-Content -LiteralPath $packageLog -Encoding utf8NoBOM
    if ($code -ne 0) { throw "git ls-tree exited $code" }
    if (!(Test-Path -LiteralPath $source)) {
        "START $(Get-Date -Format o) cwd=$root git archive --format=zip --output=$source $commit" |
            Add-Content -LiteralPath $packageLog -Encoding utf8NoBOM
        & git archive --format=zip "--output=$source" $commit
        $code = $LASTEXITCODE
        "END $(Get-Date -Format o) exit=$code" | Add-Content -LiteralPath $packageLog -Encoding utf8NoBOM
        if ($code -ne 0) { throw "git archive exited $code" }
        $commit | Set-Content -LiteralPath (Join-Path $dist 'verified-source-commit.txt') -Encoding utf8NoBOM
    }
    elseif ((Get-Content -LiteralPath (Join-Path $dist 'verified-source-commit.txt') -Raw).Trim() -cne $commit) {
        throw 'Existing source archive is bound to a different source commit'
    }

    $archive = [IO.Compression.ZipFile]::OpenRead($source)
    try {
        $entries = @($archive.Entries | Where-Object Name | ForEach-Object FullName)
        $archivePaths = $entries | Sort-Object -CaseSensitive
        $commitPaths = $tracked | Sort-Object -CaseSensitive
        if ($entries.Count -ne $tracked.Count -or (Compare-Object $archivePaths $commitPaths -CaseSensitive)) {
            throw 'Archive paths differ from the recorded source commit'
        }
        if ($entries | Where-Object { $_ -match '(^|/)\.(lake|git|dev|build)(/|$)|\.(olean(?:\.[a-z]+)?|ilean|pdf)$' }) {
            throw 'Source archive contains build artifacts'
        }
        $hashes = foreach ($entry in $archive.Entries) {
            if (!$entry.Name) { continue }
            $stream = $entry.Open()
            try {
                "$((Get-FileHash -InputStream $stream -Algorithm SHA256).Hash.ToLowerInvariant())  $($entry.FullName)"
            }
            finally { $stream.Dispose() }
        }
        $hashes | Set-Content -LiteralPath "$dist/source-files.sha256" -Encoding utf8NoBOM
        "Archive $source commit=$commit tracks $($entries.Count) files hash=$((Get-FileHash $source).Hash)" |
            Add-Content -LiteralPath $packageLog -Encoding utf8NoBOM
    }
    finally { $archive.Dispose() }

    if ($VerifiedLogDirectory) {
        $logs = (Resolve-Path -LiteralPath $VerifiedLogDirectory).Path
        if ((Get-Content -LiteralPath "$logs/verification-status.txt" -Raw).Trim() -cne 'PASS' -or
            (Get-Content -LiteralPath "$logs/verified-source-commit.txt" -Raw).Trim() -cne $commit) {
            throw 'Verification logs do not bind a pass to the frozen source commit'
        }
        foreach ($asset in @("$prefix-paper.pdf", "$prefix-verification.md")) {
            if (!(Test-Path -LiteralPath (Join-Path $dist $asset) -PathType Leaf)) { throw "Missing $asset" }
        }
        Copy-Item -LiteralPath "$dist/source-files.sha256", $packageLog -Destination $logs -Force
        $logAsset = Join-Path $dist "$prefix-logs.zip"
        if (Test-Path -LiteralPath $logAsset) { throw "Log archive already exists: $logAsset" }
        [IO.Compression.ZipFile]::CreateFromDirectory($logs, $logAsset, [IO.Compression.CompressionLevel]::Optimal, $false)
        $attachments = @("$prefix-source.zip", "$prefix-paper.pdf", "$prefix-verification.md", "$prefix-logs.zip")
        $attachments | ForEach-Object {
            "$((Get-FileHash -LiteralPath (Join-Path $dist $_) -Algorithm SHA256).Hash.ToLowerInvariant())  $_"
        } | Set-Content -LiteralPath "$dist/SHA256SUMS.txt" -Encoding utf8NoBOM
    }
    Get-FileHash -LiteralPath $source -Algorithm SHA256
}
finally { Pop-Location }

