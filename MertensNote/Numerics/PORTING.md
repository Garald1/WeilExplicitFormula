# Numerics for Lemma 2.5: port

Four files here come from `Garald1/zeta-zero-locations`, branch `ieantn-pin`, commit `607b2f2`,
where they build at IEANTN's versions (Lean `v4.34.0-rc2`, Mathlib `71a80585`). See `NOTICE` for
their origin and licences.

- `Rigor.lean`, `IntervalExp.lean`, `IntervalCExp.lean`: exact rational interval arithmetic with
  proved containment lemmas (`ZetaLean/` there; originally `lean/ZetaLean/` in `teal-sea/zeta-lab`,
  MIT License).
- `EM2.lean`: Euler–Maclaurin for `riemannZeta` with an explicit remainder (`ZetaZeros/EM2.lean`
  there; originally from `antoine-olivier/rh-up-to-15-lean`, Apache License 2.0).

**Changes from the copies in `zeta-zero-locations`:**

- Each file starts with a comment that says where it comes from.
- `import Mathlib` is replaced by minimal imports, and the imports of `ZetaLean.Rigor` and
  `ZetaLean.IntervalExp` by `MertensNote.Numerics.Rigor` and `MertensNote.Numerics.IntervalExp`.
  All of Mathlib brings in `Mathlib.Analysis.BoundedVariation`, whose `eVariationOn_smul_le` has the
  same name as a lemma of the `WeilExplicitFormula` library.
- `EM2.lean` imported PNT+ (through `vendor/zeta23`) for the order-one formula `Zeta0EqZeta`. Here
  that import is replaced by `WeilExplicitFormula.NumberTheory.WeilExplicitFormula.ZetaBounds`, and
  `zeta_eq_order1` is proved from `WeilExplicitFormula.zetaOne_eq` by induction on `N`, with four
  new lemmas (`pB_one`, `emInt_one_one`, `zeta_eq_order1_one`, `emInt_sub_succ`). The changed
  declarations are marked "(MertensNote)".

Apart from these, nothing changed: namespaces (`ZetaLean`, `ZetaZeros.EM`), statements and proofs
are as in the original.

`ZetaBox.lean` is new: polar enclosures of `n^{-s}`, an enclosure of `1/(s-1)`, and the box
`PBox S` of the Euler–Maclaurin main term with `N = 4`, used by `MertensNote/Proofs/Lemma25.lean`.
