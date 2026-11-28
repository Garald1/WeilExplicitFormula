# Status

Updated 27 November 2026.

- Everything written for Montgomery–Vaughan Theorem 12.13 (q = 1): digamma series and bounds,
  Theorem C.5, Lemma 12.14, the Fourier integral theorem for L¹ ∩ BV(ℝ), and
  `NumberTheory/WeilExplicitFormula/*`, ported from `mv-lemma-12-14` at `4999d334`: `theorem_10_13`, `lemma_12_2`, `lemma_12_2_of`,
  `theorem_12_13_of`, `theorem_12_13_of_residueTheorem`, and `isTestFunctionNode_iff` ((12.20)–(12.21)). It requires `Garald1/RiemannStieltjes`.
- `lake build`: clean, with no `sorry`. `lake env lean scripts/CheckAxioms.lean`: all of its
  declarations use only `propext`, `Classical.choice` and `Quot.sound`.
- Changes: see `PORTING.md`.

The residue theorem on rectangles is not here: it is IEANTN's `Solutions/ContourIntegration.v1/`.
