[CmdletBinding()]
param([Parameter(Mandatory)] [string] $OutputPath)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false

$root = Split-Path -Parent $PSScriptRoot
$log = $OutputPath

function Write-EnvironmentLine([string] $Line) {
    $Line | Tee-Object -FilePath $log -Append
}

function Write-NativeVersion([string] $Program, [string[]] $Arguments) {
    $cmd = Get-Command $Program -CommandType Application -ErrorAction SilentlyContinue |
        Select-Object -First 1
    if (-not $cmd) {
        Write-EnvironmentLine "$Program unavailable in the current PATH"
        return
    }
    Write-EnvironmentLine "$($cmd.Source) $($Arguments -join ' ')"
    & $cmd.Source @Arguments 2>&1 | ForEach-Object { "$_" } | Tee-Object -FilePath $log -Append
    $code = $LASTEXITCODE
    Write-EnvironmentLine "exit=$code"
    if ($code -ne 0) { throw "$Program version query exited $code" }
}

Push-Location -LiteralPath $root
try {
    "$(Get-Date -Format o) CWD=$PWD" | Set-Content -LiteralPath $log -Encoding utf8
    $os = Get-CimInstance Win32_OperatingSystem
    $cpu = Get-CimInstance Win32_Processor
    $freeDisk = (Get-PSDrive ($root.Substring(0,1))).Free
    [ordered]@{
        os = $os.Caption
        version = $os.Version
        arch = $os.OSArchitecture
        cpu = ($cpu.Name -join ', ')
        logicalProcessors = ($cpu.NumberOfLogicalProcessors | Measure-Object -Sum).Sum
        ramGiB = [Math]::Round($os.TotalVisibleMemorySize / 1MB, 2)
        freeRamGiB = [Math]::Round($os.FreePhysicalMemory / 1MB, 2)
        freeDiskGiB = [Math]::Round($freeDisk / 1GB, 2)
        PowerShell = $PSVersionTable.PSVersion.ToString()
    } | ConvertTo-Json | Tee-Object -FilePath $log -Append
    Write-NativeVersion 'git.exe' @('--version')
    Write-NativeVersion 'elan.exe' @('--version')
    Write-NativeVersion 'lean.exe' @('--version')
    Write-NativeVersion 'lake.exe' @('--version')
    Write-NativeVersion 'latexmk.exe' @('--version')
    Write-NativeVersion 'xelatex.exe' @('--version')
    Write-NativeVersion 'biber.exe' @('--version')
    Write-NativeVersion 'dot.exe' @('-V')
    Write-NativeVersion 'code.cmd' @('--version')
    Write-NativeVersion 'leanblueprint.exe' @('--help')
    $lightPython = Join-Path $env:LOCALAPPDATA 'LightScience/venv/Scripts/python.exe'
    if (Test-Path -LiteralPath $lightPython) {
        Write-NativeVersion $lightPython @('-X', 'utf8', '--version')
    }
}
finally {
    Pop-Location
}

