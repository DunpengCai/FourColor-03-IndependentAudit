# All research projects use the same Windows mutex name, including clean builds.
function Invoke-FourColorBuildLock {
    [CmdletBinding()]
    param(
        [Parameter(Mandatory)]
        [scriptblock] $Action
    )

    $mutexName = 'Global\FourColorResearch.LeanHeavyBuild.v1'
    $mutex = [System.Threading.Mutex]::new($false, $mutexName)
    $held = $false
    try {
        Write-Output "$(Get-Date -Format o) build-lock waiting pid=$PID name=$mutexName"
        try {
            $held = $mutex.WaitOne()
        }
        catch [System.Threading.AbandonedMutexException] {
            # Windows grants ownership when no previous holder remains.
            $held = $true
            Write-Output "$(Get-Date -Format o) build-lock recovered abandoned owner"
        }
        if (!$held) { throw "Could not acquire $mutexName" }
        Write-Output "$(Get-Date -Format o) build-lock acquired pid=$PID name=$mutexName"
        & $Action
    }
    finally {
        if ($held) {
            $mutex.ReleaseMutex()
            Write-Output "$(Get-Date -Format o) build-lock released pid=$PID name=$mutexName"
        }
        $mutex.Dispose()
    }
}
