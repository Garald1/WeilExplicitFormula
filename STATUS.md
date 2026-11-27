# Status

Updated 27 November 2026.

- Everything written for Montgomery–Vaughan Theorem 12.13 (q = 1): digamma series and bounds,
  Theorem C.5, Lemma 12.14, the Fourier integral theorem for L¹ ∩ BV(ℝ), and
  `NumberTheory/WeilExplicitFormula/*`, ported from `mv-lemma-12-14` at `8c7a1596`, including
  `theorem_12_13_of` and Theorem 10.13. It requires `Garald1/RiemannStieltjes`.
- `lake build`: clean, with no `sorry`. `lake env lean scripts/CheckAxioms.lean`: all 634
  declarations use only `propext`, `Classical.choice` and `Quot.sound`.
- Changes: see `PORTING.md`.

Next: port whatever the other chat adds (Lemma 12.2, the (12.20)–(12.21) equivalence); the residue
theorem goes to IEANTN's `Solutions/ContourIntegration.v1/` instead.
