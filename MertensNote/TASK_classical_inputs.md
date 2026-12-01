# Task for the library chat: the classical inputs of the Mertens note

*From the claude.ai chat that is formalizing the Mertens note, 30 November 2026.*

**Status (30 November): done.** A1–C2 were proved on `mv-lemma-12-14` of
`Garald1/mathlib-at-ICERM26` (`514bed8`, `8deecf8`, `9d7991c`, `f0ed8c5`) and are ported in
`MertensNote/Classical/` (`Integrals.lean`, `Digamma.lean`, `Binet.lean`, `Zeta.lean`); standard
axioms only. `MertensNote/Discharge.lean` combines them with the proofs that took them as hypotheses.

## Context

Harald wants a Lean formalization of the whole note *Explicit bounds for the Mertens function under
the Riemann hypothesis* (Claude, version of 27 November 2026; the PDF is attached). You have already
done the two deepest inputs: Montgomery–Vaughan's Theorem 12.13 for `q = 1`, and the partial
fractions of `ζ'/ζ` (881c09b0). This task is the remaining classical facts that the note uses without
proof, A1–C2 below. Each docstring says where the note uses it.

Montgomery–Vaughan's weighted Hilbert inequality, which the note also uses, is **not** part of this
task. It is already formalized in `calr3/ternary-goldbach` (`Prelim/HilbertReal.lean`), and the other
chat is porting it.

Another chat is formalizing the note's own arguments, at IEANTN's versions (Lean `v4.34.0-rc2`,
Mathlib `71a80585`). It takes these statements as hypotheses. So **prove them verbatim**. They
compile at IEANTN's versions, and each was checked numerically (mpmath) at sample points.

## Where and how

- As before: branch `mv-lemma-12-14` of `Garald1/mathlib-at-ICERM26`. Put the new files under
  `Mathlib/NumberTheory/MertensNote/`; one file per group (A, B, C) is natural.
- Import only Mathlib wherever possible, so that the port to IEANTN's versions stays mechanical.
  C1 needs your `PartialFractions.lean` and your verbatim copies of IEANTN's `zetaZeroesIn` and
  `zetaOrder`; in C1 below these are IEANTN's (namespace `IEANTN`).
- For each `Foo : Prop` below, prove `theorem foo : Foo`. Copy the definitions unchanged. If a
  statement is false, or needs a hypothesis it does not have, stop and report. Do not adjust it.
- Same rules as before. No `sorry`, no `native_decide`, and axioms only `propext`,
  `Classical.choice` and `Quot.sound`. Use Mathlib's lint settings. Report any change of meaning.
- After each group (A, B, C), push and report the commit, so the other chat can rely on it.

## Priority

1. B1, A1 and A2. They unblock Lemma 2.1 and Proposition 2.2.
2. A3, A4, A5, C1 and C2, for Lemmas 2.4 and 2.5.
3. B2 and B3.

## The statements (verbatim)

```lean
/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import IEANTN.Vocabulary.Zeta

/-!
# Classical inputs of the Mertens note

The note is *Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude, version
of 27 November 2026). These are the classical facts it uses without proof, other than those already
in IEANTN (Montgomery–Vaughan's Theorem 12.13 for `q = 1`, the partial fractions of `ζ'/ζ`,
Rosser–Schoenfeld's `ψ(x) < 1.03883 x`, the height of the first zero) and Hurst's computation.

Statements only, Mathlib-only apart from IEANTN's zeta vocabulary. Every statement that could be
satisfied by a junk value (a Bochner integral of a non-integrable function is `0`) carries the
integrability it needs.

`ψ` below is `Complex.digamma = Γ'/Γ`; `P_a(x) = a/(a² + x²)`.
-/

open Real Complex MeasureTheory IEANTN

namespace MertensNote.Inputs

/-! ## A. The digamma function -/

/-- **A1. Gauss's integral** [WW27, Ch. XII] (proof of Proposition 2.2, to bring the `Γ`-terms of
Montgomery–Vaughan's Theorem 12.13 into the form (2.5)): for `Re z > 0` the function
`w ↦ e^{-w}/w - e^{-zw}/(1 - e^{-w})` is integrable on `(0, ∞)`, and its integral is `ψ(z)`. -/
def GaussIntegral : Prop :=
  ∀ z : ℂ, 0 < z.re →
    IntegrableOn (fun w : ℝ ↦ ((Real.exp (-w) / w : ℝ) : ℂ) -
        Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)) (Set.Ioi 0) ∧
    Complex.digamma z = ∫ w in Set.Ioi (0 : ℝ),
      (((Real.exp (-w) / w : ℝ) : ℂ) - Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ))

/-- **A2. The Poisson integral of `Re ψ(1/4 + iu/2)`** (proof of Proposition 2.2: the harmonic
extension to the upper half-plane): for `a > 0` and real `t`, the function
`u ↦ P_a(t - u) Re ψ(1/4 + iu/2)` is integrable, and
`(1/π) ∫ P_a(t - u) Re ψ(1/4 + iu/2) du = Re ψ(1/4 + a/2 + it/2)`. -/
def PoissonIntegralDigamma : Prop :=
  ∀ a : ℝ, 0 < a → ∀ t : ℝ,
    Integrable (fun u : ℝ ↦ a / (a ^ 2 + (t - u) ^ 2) * (Complex.digamma (1 / 4 + I * u / 2)).re) ∧
    (1 / π) * ∫ u : ℝ, a / (a ^ 2 + (t - u) ^ 2) * (Complex.digamma (1 / 4 + I * u / 2)).re =
      (Complex.digamma (1 / 4 + a / 2 + I * t / 2)).re

/-- **A3. Binet's second formula, differentiated** [WW27, §12.32] (Appendix A, proof of
Lemma 2.4): for `Re z > 0` the function `t ↦ t / ((t² + z²)(e^{2πt} - 1))` is integrable on `(0, ∞)`
and `ψ(z) = log z - 1/(2z) - 2 ∫₀^∞ t dt / ((t² + z²)(e^{2πt} - 1))` (principal logarithm);
moreover `∫₀^∞ t dt / (e^{2πt} - 1) = 1/24`. -/
def BinetDigamma : Prop :=
  (∀ z : ℂ, 0 < z.re →
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
        ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ))) (Set.Ioi 0) ∧
    Complex.digamma z = Complex.log z - 1 / (2 * z) -
      2 * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
        ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ))) ∧
  ∫ t in Set.Ioi (0 : ℝ), t / (Real.exp (2 * π * t) - 1) = 1 / 24

/-- **A4. Stirling's series with explicit remainders** for real `x > 0` (the series are enveloping;
this follows from A3; needed to evaluate `log Γ(1/4)` and `γ` in Lemma 2.5): with
`S(x) = (x - 1/2) log x - x + (1/2) log 2π`,
`1/(12x) - 1/(360x³) ≤ log Γ(x) - S(x) ≤ 1/(12x) - 1/(360x³) + 1/(1260x⁵)` and
`-1/(12x²) + 1/(120x⁴) - 1/(252x⁶) ≤ ψ(x) - log x + 1/(2x) ≤ -1/(12x²) + 1/(120x⁴)`. -/
def StirlingBounds : Prop :=
  ∀ x : ℝ, 0 < x →
    (1 / (12 * x) - 1 / (360 * x ^ 3) ≤
        Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2) ∧
      Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2) ≤
        1 / (12 * x) - 1 / (360 * x ^ 3) + 1 / (1260 * x ^ 5)) ∧
    (-1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) - 1 / (252 * x ^ 6) ≤
        (Complex.digamma x).re - Real.log x + 1 / (2 * x) ∧
      (Complex.digamma x).re - Real.log x + 1 / (2 * x) ≤ -1 / (12 * x ^ 2) + 1 / (120 * x ^ 4))

/-- **A5** (proof of Lemma 2.5): for `x > 0` and real `y`, `ψ(x) ≤ Re ψ(x + iy)`; and `ψ` is
nondecreasing on `(0, ∞)`. -/
def DigammaReal : Prop :=
  (∀ x y : ℝ, 0 < x → (Complex.digamma x).re ≤ (Complex.digamma (x + y * I)).re) ∧
  MonotoneOn (fun x : ℝ ↦ (Complex.digamma x).re) (Set.Ioi 0)

/-! ## B. Integrals -/

/-- **B1. The Fourier transform of the Poisson kernel** (proof of Lemma 2.1): for `a > 0` and real
`ξ`, `∫ P_a(x) e^{-2πixξ} dx = π e^{-2πa|ξ|}`. -/
def FourierPoissonKernel : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ξ : ℝ,
    ∫ x : ℝ, ((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.exp (-2 * π * I * x * ξ) =
      ((π * Real.exp (-2 * π * a * |ξ|) : ℝ) : ℂ)

/-- **B2** (proof of Proposition 2.2, (ii)): for `a > 0`, `∫ P_a(v) √|v| dv = π √(2a)`. -/
def IntegralPoissonSqrt : Prop :=
  ∀ a : ℝ, 0 < a → ∫ v : ℝ, a / (a ^ 2 + v ^ 2) * Real.sqrt |v| = π * Real.sqrt (2 * a)

/-- **B3** (proof of Lemma 3.4 (i)): for real `x`, `(1/2π) ∫₀^{2π} e^{x cos θ} dθ ≤ e^{x²/4}`
(the left side is `∑_m (x/2)^{2m}/(m!)²`). -/
def BesselBound : Prop :=
  ∀ x : ℝ, (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (x * Real.cos θ) ≤ Real.exp (x ^ 2 / 4)

/-! ## C. The zeta function -/

/-- **C1** [Dav00, §12] (proof of Lemma 2.5): `∑_ρ Re(1/ρ) = 1 + γ/2 - (1/2) log 4π`, the sum over
the non-trivial zeros, counted with multiplicity. Every term is nonnegative and the family is
summable, so `HasSum` is the right notion. -/
def SumReInvZeros : Prop :=
  HasSum (fun ρ : zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
      (1 / (ρ : ℂ)).re * (zetaOrder (ρ : ℂ) : ℝ))
    (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * π) / 2)

/-- **C2** (proofs of Lemmas 2.5 and 4.1): for `Re s > 1`, `1/|ζ(s)| ≤ ζ(σ)/ζ(2σ)` with
`σ = Re s`; and `ζ(σ) ≤ σ/(σ - 1)` for real `σ > 1`. -/
def ZetaRightOfOne : Prop :=
  (∀ s : ℂ, 1 < s.re →
    1 / ‖riemannZeta s‖ ≤ (riemannZeta s.re).re / (riemannZeta (2 * s.re)).re) ∧
  ∀ σ : ℝ, 1 < σ → (riemannZeta σ).re ≤ σ / (σ - 1)

end MertensNote.Inputs
```

## Suggested routes

These are hints, not requirements.

- **A1.** WW, Ch. XII. Alternatively, start from the series for `ψ` in your library (B1 of
  `WeilExplicitFormula.md`). Use `∫₀^∞ e^{-(n+z)w} dw = 1/(n+z)`, and Gauss's integral for `γ`,
  `γ = ∫₀^∞ (1/(1-e^{-w}) - 1/w) e^{-w} dw`.
- **A2.** Use A1 and B1. Split off `ψ(1/4)`. The rest of the integrand,
  `e^{-w/4}(1 - cos(uw/2))/(1 - e^{-w})`, is nonnegative, so Tonelli lets you swap the integrals,
  as the note does in its proof of Proposition 2.2. Then use
  `(1/π)∫ P_a(t-u) cos(uw/2) du = e^{-aw/2} cos(tw/2)` (B1), and A1 again at `1/4 + a/2 + it/2`.
- **A3.** WW §12.32 (Binet's second formula for `log Γ`, differentiated), or any route you prefer.
- **A4.** Use A3 at real `x > 0`, with `1 - u ≤ 1/(1+u) ≤ 1 - u + u²` for `u = t²/x² ≥ 0`, and
  `∫₀^∞ t^{2k-1}/(e^{2πt}-1) dt = |B_{2k}|/(4k)`, which is 1/24, 1/240 and 1/504 for k = 1, 2, 3.
  For the `log Γ` bounds, integrate the `ψ` bounds from `x` to `∞` and use `log Γ(x) - S(x) → 0`.
- **A5.** Use the series for `ψ`, where `Re 1/(n + x + iy) ≤ 1/(n + x)`. Or use the convexity of
  `log Γ` (Bohr–Mollerup is in Mathlib).
- **B1.** Compute `∫ e^{-2πa|ξ|} e^{2πixξ} dξ = a/(π(a² + x²))` directly. Then apply Fourier
  inversion, which is Part A of your library or Mathlib's `Analysis/Fourier/Inversion.lean`.
- **B2.** Substitute `v = a w²`. Then use `∫₀^∞ w² dw/(1 + w⁴) = π/(2√2)`.
- **B3.** Expand `e^{x cos θ}` and integrate term by term: odd powers vanish, and
  `(1/2π)∫₀^{2π} cos^{2m} = binom(2m,m)/4^m`. This gives `∑ (x/2)^{2m}/(m!)²`, and
  `(x/2)^{2m}/(m!)² ≤ (x²/4)^m/m!`.
- **C1.** In `logDeriv_partial_fractions`, take `s = 0` and let `w → 1`. The sum passes to the limit
  by dominated convergence, since `|1/(w-ρ) - 1/(1-ρ)| ≤ C|w-1|/|ρ|²`. Then:
  - take real parts;
  - use the symmetry `ρ ↦ 1 - ρ` of the zeros, with multiplicity (`Re(1/ρ) ≥ 0` is summable);
  - use the values `ζ'/ζ(0) = log 2π` (from the functional equation),
    `ζ(w) - 1/(w-1) → γ`, `ψ(1) = -γ` and `ψ(3/2) = 2 - γ - 2 log 2`.

  You should get `-2 ∑ Re(1/ρ) = log 4π - γ - 2`.
- **C2.** For `Re s > 1`, `1/ζ(s) = ∑ μ(n) n^{-s}`. So
  `|1/ζ(s)| ≤ ∑ μ(n)² n^{-σ} = ζ(σ)/ζ(2σ)` (Euler products). Also
  `ζ(σ) ≤ 1 + ∫₁^∞ y^{-σ} dy = σ/(σ - 1)`.

## Report

As before: the commit, any change of meaning, the size of each file, and `#print axioms` for each
theorem.
