[CmdletBinding()]
param(
    [Parameter(Mandatory)] [string] $SourceArchive,
    [Parameter(Mandatory)] [string] $SourceSha256,
    [Parameter(Mandatory)] [string] $SourceCommit,
    [Parameter(Mandatory)] [string] $Directory,
    [Parameter(Mandatory)] [string] $LogDirectory,
    [string] $PythonExecutable = (Join-Path $env:LOCALAPPDATA 'LightScience/venv/Scripts/python.exe'),
    [ValidateRange(1,12)] [int] $CertificateJobs = 6,
    [switch] $FreshReplay
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
if (Test-Path -LiteralPath $Directory) { throw "New extraction path required: $Directory" }
if ($SourceCommit -cnotmatch '^[0-9a-f]{40}$') { throw 'Expected a complete source commit SHA' }
$hash = (Get-FileHash -LiteralPath $SourceArchive -Algorithm SHA256).Hash.ToLowerInvariant()
if ($hash -ine $SourceSha256) { throw 'Source archive SHA-256 mismatch' }
$logs = (New-Item -ItemType Directory -Force -Path $LogDirectory).FullName
$audit = Join-Path $logs 'archive-assembly.log'
"START $(Get-Date -Format o) cwd=$PWD extract=$SourceArchive sha256=$hash commit=$SourceCommit" |
    Tee-Object -FilePath $audit
[IO.Compression.ZipFile]::ExtractToDirectory((Resolve-Path -LiteralPath $SourceArchive).Path,
    [IO.Path]::GetFullPath($Directory))
"END $(Get-Date -Format o) extracted $Directory" | Tee-Object -FilePath $audit -Append
$SourceCommit | Set-Content -LiteralPath "$logs/verified-source-commit.txt" -Encoding utf8NoBOM
$pwsh = (Get-Process -Id $PID).Path
$arguments = @('-NoProfile', '-File', (Join-Path $Directory 'scripts/verify.ps1'),
    '-LogDirectory', $logs, '-CleanSource', '-CertificateJobs', $CertificateJobs, '-PythonExecutable', $PythonExecutable)
if ($FreshReplay) { $arguments += '-FreshReplay' }
& $pwsh @arguments
$code = $LASTEXITCODE
"END $(Get-Date -Format o) verify exit=$code" | Tee-Object -FilePath $audit -Append
if ($code -ne 0) { exit $code }

