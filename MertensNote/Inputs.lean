/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import MertensNote.IEANTNZeta

/-!
# Classical inputs of the Mertens note

The note is *Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude, version
of 27 November 2026). §§A–D are the classical facts it uses without proof, other than those already
in IEANTN (Montgomery–Vaughan's Theorem 12.13 for `q = 1`, the partial fractions of `ζ'/ζ`,
Rosser–Schoenfeld's `ψ(x) < 1.03883 x`, the height of the first zero) and Hurst's computation. §E
copies the IEANTN conclusions as the proofs come to need them.

Statements only, Mathlib-only apart from IEANTN's zeta vocabulary. Every statement that could be
satisfied by a junk value (a Bochner integral of a non-integrable function is `0`) carries the
integrability it needs.

`ψ` below is `Complex.digamma = Γ'/Γ`; `P_a(x) = a/(a² + x²)`.
-/

open Real Complex MeasureTheory MertensNote.ZetaVocab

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

/-! ## D. Montgomery–Vaughan -/

/-- **D1. The weighted Hilbert inequality** of Montgomery and Vaughan [MV74] (proof of Lemma 3.2): if `δ_r > 0`
is at most the distance from `λ_r` to every other `λ_q` (`r, q ∈ s`), then for all complex `u_r`,
`|∑_{r ≠ q} u_r conj(u_q)/(λ_r - λ_q)| ≤ (3π/2) ∑_r |u_r|²/δ_r`. -/
def HilbertInequalityMV : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (lam δ : ι → ℝ) (u : ι → ℂ),
    (∀ r ∈ s, 0 < δ r) → (∀ r ∈ s, ∀ q ∈ s, r ≠ q → δ r ≤ |lam r - lam q|) →
      ‖∑ r ∈ s, ∑ q ∈ s.erase r, u r * starRingEnd ℂ (u q) / ((lam r - lam q : ℝ) : ℂ)‖ ≤
        3 * π / 2 * ∑ r ∈ s, ‖u r‖ ^ 2 / δ r

/-- **D2. The mean value theorem** that D1 implies (proof of Lemma 3.2, where the note derives it
from D1): under the hypotheses of D1, for real `t₁` and `ℓ ≥ 0`,
`∫_{t₁}^{t₁+ℓ} |∑ u_r e^{iλ_r t}|² dt ≤ ℓ ∑ |u_r|² + 3π ∑ |u_r|²/δ_r`. -/
def MeanValueMV : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (lam δ : ι → ℝ) (u : ι → ℂ),
    (∀ r ∈ s, 0 < δ r) → (∀ r ∈ s, ∀ q ∈ s, r ≠ q → δ r ≤ |lam r - lam q|) →
      ∀ t₁ ℓ : ℝ, 0 ≤ ℓ →
        ∫ t in t₁..t₁ + ℓ, ‖∑ r ∈ s, u r * Complex.exp (I * lam r * t)‖ ^ 2 ≤
          ℓ * ∑ r ∈ s, ‖u r‖ ^ 2 + 3 * π * ∑ r ∈ s, ‖u r‖ ^ 2 / δ r

/-! ## E. Inputs that are IEANTN nodes

Copies of IEANTN conclusions, so that this library need not depend on IEANTN. Each must stay
identical to the conclusion it copies. -/

/-- **E1** [RS62, Theorem 12] (proofs of Lemmas 3.4 (iii) and 4.2): `ψ(x) < 1.03883 x` for every
real `x > 0`. A copy of IEANTN's `RosserSchoenfeld1962.v1.equation_3_35`. -/
def PsiBoundRS62 : Prop :=
  ∀ x : ℝ, 0 < x → Chebyshev.psi x < 1.03883 * x

/-- **E2** (identity (2.4)): the partial fractions of `ζ'/ζ` in paired form,
`∑_ρ (1/(s - ρ) - 1/(w - ρ)) = ζ'/ζ(s) - ζ'/ζ(w) + (ψ(s/2 + 1) - ψ(w/2 + 1))/2 + 1/(s - 1) - 1/(w - 1)`
for `s, w ≠ 1` with `ζ(s), ζ(w) ≠ 0`. A copy of IEANTN's
`ZetaHadamard.v1.logDeriv_partial_fractions`. -/
def ZetaPartialFractions : Prop :=
  ∀ s w : ℂ, s ≠ 1 → w ≠ 1 → riemannZeta s ≠ 0 → riemannZeta w ≠ 0 →
    HasSum (fun ρ : zetaZeroesIn (Set.Ioo (0:ℝ) 1) Set.univ ↦
        (1 / (s - (ρ : ℂ)) - 1 / (w - (ρ : ℂ))) * (zetaOrder (ρ : ℂ) : ℂ))
      (deriv riemannZeta s / riemannZeta s - deriv riemannZeta w / riemannZeta w
        + (Complex.digamma (s / 2 + 1) - Complex.digamma (w / 2 + 1)) / 2
        + 1 / (s - 1) - 1 / (w - 1))

/-- `Φ(s) = ∫ F(x) e^{-(s - 1/2) 2π x} dx`, in the statement of E3. A copy of the definition in the
IEANTN draft node `WeilExplicitFormula.v1` (`WeilExplicitFormula.Phi`). -/
noncomputable def Phi (F : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, F x * Complex.exp (-(s - 1 / 2) * (2 * π * x))

/-- The node's `IsTestFunction`: the same conditions as `IsTestFunction`, as a conjunction. A copy
of the definition in the IEANTN draft node `WeilExplicitFormula.v1`. -/
def IsTestFunctionNode (F : ℝ → ℂ) (δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧
  MeasureTheory.Integrable (fun x : ℝ ↦ (Real.exp ((1 + 2 * δ₀) * Real.pi * |x|) : ℂ) * F x) ∧
  BoundedVariationOn (fun x : ℝ ↦ (Real.exp ((1 + 2 * δ₀) * Real.pi * |x|) : ℂ) * F x) Set.univ ∧
  (∀ x : ℝ, F x = (Function.leftLim F x + Function.rightLim F x) / 2) ∧
  (fun x : ℝ ↦ F x + F (-x) - 2 * F 0) =O[nhds 0] (fun x : ℝ ↦ x)

/-- The node's right-hand side of (12.22) for `q = 1`. A copy of the definition in the IEANTN draft
node `WeilExplicitFormula.v1`. -/
noncomputable def rhsNode (F : ℝ → ℂ) : ℂ :=
  Phi F 0 + Phi F 1
    + (Complex.digamma (1 / 4) - (Real.log Real.pi : ℂ)) * F 0 / (2 * Real.pi)
    - (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (F (-(Real.log n / (2 * Real.pi))) + F (Real.log n / (2 * Real.pi)))) / (2 * Real.pi)
    + ∫ x in Set.Ioi (0 : ℝ),
        ((Real.exp (-(Real.pi * x)) / (1 - Real.exp (-(4 * Real.pi * x))) : ℝ) : ℂ) *
          (2 * F 0 - F x - F (-x))

/-- **E3. Weil's explicit formula**, Montgomery–Vaughan Theorem 12.13 with `q = 1` (proof of (2.6)).
A copy of the conclusion `WeilExplicitFormula.v1.theorem_12_13` of the IEANTN draft node
(`WeilExplicitFormula.Theorem_12_13` in this repository, proved there from the residue theorem). -/
def WeilExplicitFormula : Prop :=
  ∀ (F : ℝ → ℂ) (δ₀ : ℝ), IsTestFunctionNode F δ₀ →
    Filter.Tendsto (fun T : ℝ ↦ zetaZeroesSum (Set.Ioo 0 1) (Set.Icc (-T) T) (Phi F))
      Filter.atTop (nhds (rhsNode F))

end MertensNote.Inputs
