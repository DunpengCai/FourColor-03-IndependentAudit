# Source origin

FourColorStudy publication commit: `aef0979891997ebd3be6a6b8de81eba5ae83a4e5`. The corresponding local `FourColorStudy` directory had an unborn `main`, no remote, and untracked project inputs. Each of 837 selected Lean and Lake inputs was compared byte for byte against the locally available publication commit. The hash and file-level inventory is [reports/baseline-lock.json](reports/baseline-lock.json). The independently seeded project checks 834 of those files, excluding its two adapted Lake configuration files and a historical report probe.

The project vendors the Barish Lean port at commit `20fa34599f5189dd569d96dd22f306c94ab1c446`. The 836 vendored source/provenance files are checked against [reports/upstream-files.sha256](reports/upstream-files.sha256), including each generated certificate and the included generator sources and configuration data. The upstream README and NOTICE preserve original attribution. See [NOTICE](NOTICE), [project license](LICENSE), and [upstream licenses](upstream/fourcolor/LICENSES).

Lean is `leanprover/lean4:v4.35.0-rc2`. Mathlib is locked to `065356127b1dc0016f66b7283ce0ce2c4055aa55`; transitive Git dependencies and exact revisions are in [lake-manifest.json](lake-manifest.json). The audit uses the standard pinned Mathlib binary cache for dependency packages if available. It rebuilds FourColorStudy, FourColorAudit and their required vendored proof modules from the archive.

- [FourColorStudy source](https://github.com/DunpengCai/FourColorStudy/tree/aef0979891997ebd3be6a6b8de81eba5ae83a4e5)
- [Barish Lean port](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446)
- [Gonthier Rocq development](https://github.com/rocq-community/fourcolor)
