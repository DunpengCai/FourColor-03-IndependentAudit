# Independent audit of the Four-Color Theorem in Lean

This project compares an independently stated version of geometric graph planarity with the pinned FourColorStudy definition. Its finite graph conclusion includes disconnected graphs and isolated vertices. The proof of four-colorability reuses FourColorStudy and the vendored Barish map formalization.

| Item | Source |
| --- | --- |
| Geometric specification | [FourColorAudit/Spec.lean](FourColorAudit/Spec.lean) |
| Formal two-way comparison and conditional map reduction | [FourColorAudit/StatementMatch.lean](FourColorAudit/StatementMatch.lean) |
| Expanded endpoint type checks and independent conclusion | [FourColorAudit/EndpointAudit.lean](FourColorAudit/EndpointAudit.lean) |
| Declaration-to-article correspondence | [theorem-manifest.json](theorem-manifest.json) |
| Procedure and artifacts | [reports/PROCEDURE.md](reports/PROCEDURE.md) |
| Source provenance and licenses | [SOURCE_ORIGIN.md](SOURCE_ORIGIN.md) |

Use ordinary Windows PowerShell 7, elan, Git, Python 3 and pinned Lake dependencies. Extract the source archive into a new directory. Supply an external empty log directory. The verifier defaults to the LightScience Python environment. On other installations pass a Python 3 executable with `-PythonExecutable`.

```powershell
pwsh -NoProfile -File scripts/verify.ps1 -CleanSource -LogDirectory C:/work/audit-03/logs
pwsh -NoProfile -File scripts/build-paper.ps1 -OutputDirectory C:/work/audit-03/paper
```

The verification command holds the shared build mutex, checks source hashes, rebuilds the actual certificate closure and runs the theorem, dependency and control gates. Endpoint replay uses the installed Lean kernel. See the verification report attached to the release for the measured result of the verified commit and the replay modes that ran.

[中文说明](README.zh-CN.md)
