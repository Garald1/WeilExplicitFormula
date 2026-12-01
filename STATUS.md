# Status

Updated 30 November 2026.

- Everything written for Montgomery–Vaughan Theorem 12.13 (q = 1): digamma series and bounds,
  Theorem C.5, Lemma 12.14, the Fourier integral theorem for L¹ ∩ BV(ℝ), and
  `NumberTheory/WeilExplicitFormula/*`, ported from `mv-lemma-12-14` at `4999d334`: `theorem_10_13`, `lemma_12_2`, `lemma_12_2_of`,
  `theorem_12_13_of`, `theorem_12_13_of_residueTheorem`, and `isTestFunctionNode_iff` ((12.20)–(12.21)). It requires `Garald1/RiemannStieltjes`.
- `logDeriv_partial_fractions : LogDerivPartialFractions` (`PartialFractions.lean`): the paired
  partial-fraction expansion of ζ'/ζ, IEANTN's `ZetaHadamard.v1.logDeriv_partial_fractions`,
  without the Hadamard product; and good heights with a margin (`exists_good_height_margin`,
  `exists_good_height_margin_of`, in `GoodHeights.lean`). Ported from `mv-lemma-12-14` at `881c09b0`.
- `lake build`: clean, with no `sorry`. `lake env lean scripts/CheckAxioms.lean`: all of its
  declarations use only `propext`, `Classical.choice` and `Quot.sound`.
- Changes: see `PORTING.md`.

The residue theorem on rectangles is not here: it is IEANTN's `Solutions/ContourIntegration.v1/`.

IEANTN `ZetaHadamard.v1`: `Solutions/ZetaHadamard.v1` on branch `zeta-hadamard-solution` of
`Garald1/IEANTN` (from `teorth/IEANTN` main `def116f`) pins this repository at `3ccf39d3`. Local
Comparator, 30 November 2026: accepted by NanoDa and the Lean kernel (3 min 18 s, 4.1 GB). No pull
request yet (Harald's to open); no receipt.
