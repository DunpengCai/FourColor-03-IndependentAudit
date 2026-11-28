# Related work

Robertson, Sanders, Seymour and Thomas give a discharging and reducibility proof of the Four-Color Theorem. Gonthier's Coq development formalizes a closely related hypermap proof. The vendored Barish Lean port supplies the real-plane map endpoint used by FourColorStudy's geometric bridge. This audit checks that chain at the fixed source pins listed in [SOURCE_ORIGIN.md](SOURCE_ORIGIN.md). [Robertson et al.](https://thomas.math.gatech.edu/PAP/fc.pdf), [Gonthier et al.](https://github.com/rocq-community/fourcolor), [Barish source](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4).

Inoue, Kawarabayashi, Miyashita, Mohar, Thomassen and Thorup study more recent algorithmic bounds, with a near-linear-time coloring method in October 2026 v3 and a separate preprint for a linear-time method. The theorem audited here is an existential coloring statement. [Near-linear coloring, arXiv:2603.24880v3](https://arxiv.org/abs/2603.24880v3), [linear-time coloring, arXiv:2610.39753v1](https://arxiv.org/abs/2610.39753v1).

Lean's proof-validation documentation distinguishes kernel replay from a sandboxed specification comparator. The operative tool behavior for this study is that of the pinned Lean and Lake source. [Validating Lean Proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
