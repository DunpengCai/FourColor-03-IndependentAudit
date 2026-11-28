# Lean 四色定理独立审计

本项目独立定义有限简单图的几何平面性，并在 Lean 中证明它与 FourColorStudy 的平面性定义等价。图可以不连通，也可以有孤立顶点。着色只要求相邻顶点颜色不同，允许少于四种颜色。四色结论使用 FourColorStudy 的图到地图桥梁及 Barish 的地图定理。

从源码包解压到新目录后，在普通权限 Windows PowerShell 7 中运行：

```powershell
pwsh -NoProfile -File scripts/verify.ps1 -CleanSource -LogDirectory C:/work/audit-03/logs
pwsh -NoProfile -File scripts/build-paper.ps1 -OutputDirectory C:/work/audit-03/paper
```

验证脚本检查源码哈希、633 个证书的新鲜构建、最终类型和传递公理、声明依赖闭包及独立工程中的故障拦截。运行结果以对应源码提交的发布验证报告为准。论文编号和 Lean 声明见 [theorem-manifest.json](theorem-manifest.json)，复现过程见 [reports/PROCEDURE.md](reports/PROCEDURE.md)。
