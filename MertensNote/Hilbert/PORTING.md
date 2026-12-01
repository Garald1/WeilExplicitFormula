# The Montgomery–Vaughan weighted Hilbert inequality: port

`Shan.lean`, `HilbertIdentity.lean` and `HilbertReal.lean` come from `calr3/ternary-goldbach`
(https://github.com/calr3/ternary-goldbach), commit `393d56d` (28 November 2026),
`TernaryGoldbach/Prelim/`, under the Apache License 2.0. See `NOTICE` here.

**Authorship.** According to Harald Helfgott, these files were written for him by Claude, and he
contributed them to `calr3/ternary-goldbach`. The repository cannot confirm this: the original files
carry no header, and its history begins with a single commit (`715739d`, 1 November 2026) that adds
them among 204 others. Its `formalization.yaml` lists the project's authors as Charlie Reams and
Harald Helfgott, and its `NOTICE`, reproduced in `NOTICE` here because the files were taken from
that repository, gives the project's copyright line.

That repository is on Lean `v4.35.0` and Mathlib `v4.35.0`. These copies build at IEANTN's versions
(Lean `v4.34.0-rc2`, Mathlib `71a80585`).

**Changes from the original:**
- A header at the top of each file (author, and where the file comes from).
- In `HilbertReal.lean`, the two imports `TernaryGoldbach.Prelim.Shan` and
  `TernaryGoldbach.Prelim.HilbertIdentity` are now `MertensNote.Hilbert.Shan` and
  `MertensNote.Hilbert.HilbertIdentity`.
- (30 November) `import Mathlib` in `Shan.lean` and `HilbertIdentity.lean` is replaced by their
  minimal imports (from `#min_imports`), and `HilbertReal.lean` also imports
  `Mathlib.Analysis.Complex.ExponentialBounds` and `Mathlib.Analysis.Real.Pi.Bounds`, which it had
  through `import Mathlib`. All of Mathlib brought in `Mathlib.Analysis.BoundedVariation`, whose
  `eVariationOn_smul_le` has the same name as a lemma of the `WeilExplicitFormula` library, so no
  file of `MertensNote` could import that library (C1 needs its `PartialFractions.lean`).

Nothing else changed: namespaces, statements and proofs are as in the original.

The main result is `TernaryGoldbach.Prelim.Hilbert.hilbert_weighted`. For a finite set `S` of real
numbers, with `0 < δ_y ≤ |y − z|` for `z ≠ y`,
`|∑_{n≠m} conj(w_n) w_m/(n − m)| ≤ 4.66 ∑ |w_n|²/δ_n`. Montgomery and Vaughan's constant is
`3π/2 = 4.712…`. The proof follows W. Yangjit, arXiv:2203.14950, with a weaker form of Preissmann's
lemma.

`MV.lean`, which is new here, derives from it:
- `MertensNote.Inputs.hilbertInequalityMV : HilbertInequalityMV` (D1, constant `3π/2`), by
  transferring from a finite set of reals to an indexed family;
- `MertensNote.Inputs.meanValueMV : MeanValueMV` (D2), the mean value theorem used in the proof of
  Lemma 3.2 of the note.

Both depend only on `propext`, `Classical.choice` and `Quot.sound`.
