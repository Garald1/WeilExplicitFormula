# Porting notes

Source: branch `mv-lemma-12-14` of `Garald1/mathlib-at-ICERM26` at `4999d334` (Lean v4.30.0-rc2); first port at `8c7a1596`.
Target: Lean v4.34.0-rc2, Mathlib `71a80585ee495fc24472fd0eaffc89d94e4fd8d6` (IEANTN's pins), and
`Garald1/RiemannStieltjes` at `8a936560`.

`Mathlib/X.lean` becomes `WeilExplicitFormula/X.lean`, module `WeilExplicitFormula.X`; imports of
the ICERM library's files become `RiemannStieltjes.X`. Namespaces and declaration names are
unchanged. The `DivergenceTheorem` fixes of `mv-lemma-12-14` are not ported.

- `Gamma/{DigammaSeries,DigammaFourier}`, `Stieltjes/{VariationBounds,DigammaPairing,FourierIntegral}`
  were ported inside `RiemannStieltjes` first (see its `PORTING.md`, items 1 and 4 to 7) and moved here.
- The `NumberTheory/WeilExplicitFormula/*` files (verbatim in the first commit, and for
  `Landau`, `GoodHeights`, `Hypotheses`, `Main` and the new `ZeroCount` in a later one):
  - `variationOnFromTo` now lives in `Mathlib.Topology.EMetricSpace.VariationOnFromTo` (import added).
  - `MonotoneOn.boundedVariationOn` → the library's `MonotoneOn.boundedVariationOn_Icc`;
    `MonotoneOn.eVariationOn_eq` and `eVariationOn_id_Icc` lost the hypothesis `u ≤ v`.
  - `Finset.prod_le_prod` (nonnegative factors) → `Finset.prod_le_prod₀`; `logDeriv_prod` for
    `fun w ↦ ∏ ...` → `logDeriv_fun_prod`.
  - Mathlib's `logDeriv_mul` is now stated for `f * g`; `ZetaLogDeriv`, `Xi` and `Rectangle` each get a
    private `logDeriv_fun_mul'` for `fun z ↦ f z * g z`, and use it.
  - `ContinuousOn.smul` and `AEStronglyMeasurable.smul` are now stated for `f • g`; the lambda forms
    are `.fun_smul`.
  - `leftLim_eq_of_tendsto` and `rightLim_eq_of_tendsto` take the `NeBot` hypothesis as an instance.
  - One `convert` → `convert!` (see the library's item 1), and one `simpa` replaced by `tendsto_id`.
- `PartialFractions.lean` and the addition to `GoodHeights.lean` (`exists_good_height_margin_of`,
  `exists_good_height_margin`), from `mv-lemma-12-14` at `881c09b0` (verbatim in one commit, then
  ported):
  - imports of `Mathlib.NumberTheory.WeilExplicitFormula.X` become `WeilExplicitFormula.NumberTheory.WeilExplicitFormula.X`;
  - two `convert` → `convert!` (lines 756 and 1545 of the ported file);
  - `logDeriv_mul` for `fun u ↦ f u * g u` → a private `logDeriv_fun_mul'`, as in `Xi.lean` (four uses).
- `WeilExplicitFormula.riemannZeta_conj` (for s ≠ 1, in `Xi.lean`) is kept: no clash with Mathlib's
  root `riemannZeta_conj`.

No statement was changed.
