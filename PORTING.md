# Porting notes

Source: branch `mv-lemma-12-14` of `Garald1/mathlib-at-ICERM26` at `8c7a1596` (Lean v4.30.0-rc2).
Target: Lean v4.34.0-rc2, Mathlib `71a80585ee495fc24472fd0eaffc89d94e4fd8d6` (IEANTN's pins), and
`Garald1/RiemannStieltjes` at `8a936560`.

`Mathlib/X.lean` becomes `WeilExplicitFormula/X.lean`, module `WeilExplicitFormula.X`; imports of
the ICERM library's files become `RiemannStieltjes.X`. Namespaces and declaration names are
unchanged. The `DivergenceTheorem` fixes of `mv-lemma-12-14` are not ported.

- `Gamma/{DigammaSeries,DigammaFourier}`, `Stieltjes/{VariationBounds,DigammaPairing,FourierIntegral}`
  were ported inside `RiemannStieltjes` first (see its `PORTING.md`, items 1 and 4 to 7) and moved here.
- The eleven `NumberTheory/WeilExplicitFormula/*` files (verbatim in the first commit):
  - Mathlib's `logDeriv_mul` is now stated for `f * g`; `ZetaLogDeriv`, `Xi` and `Rectangle` each get a
    private `logDeriv_fun_mul'` for `fun z ↦ f z * g z`, and use it.
  - `ContinuousOn.smul` and `AEStronglyMeasurable.smul` are now stated for `f • g`; the lambda forms
    are `.fun_smul`.
  - `leftLim_eq_of_tendsto` and `rightLim_eq_of_tendsto` take the `NeBot` hypothesis as an instance.
  - One `convert` → `convert!` (see the library's item 1), and one `simpa` replaced by `tendsto_id`.
- `WeilExplicitFormula.riemannZeta_conj` (for s ≠ 1, in `Xi.lean`) is kept: no clash with Mathlib's
  root `riemannZeta_conj`.

No statement was changed.
