/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MertensNote.IEANTNZeta
import MertensNote.Statement

/-!
# The numbered results of the Mertens note (statements)

Lean statements of the results of §§2–4 that do not involve the random model of §3. Lemma 3.2,
Proposition 3.3 and Lemma 3.4 (i) need a definition of that model, which is still to be decided; see
`MertensNote/BLUEPRINT.md`, §2. Lemma 4.4 is stated together with the certificate.

Each `def … : Prop` is a statement; the proofs come later. Where a statement departs from the note,
its docstring says so.
-/

open Real Complex MeasureTheory MertensNote.ZetaVocab

namespace MertensNote

/-! ## Section 2 -/

/-- The Poisson kernel `P_a(x) = a/(a² + x²)`. -/
noncomputable def poisson (a x : ℝ) : ℝ := a / (a ^ 2 + x ^ 2)

/-- The majorant of Lemma 2.1, `M_{a,N}(z) = a/(a² + z²) · (1 + sin²(z log N/2)/sinh²(a log N/2))`.
At `z = ±ia` the formula reads `0/0`; there Lean's value is junk, and Lemma 2.1 says that the formula
extends to an entire function. -/
noncomputable def majorant (a N : ℝ) (z : ℂ) : ℂ :=
  a / (a ^ 2 + z ^ 2) *
    (1 + Complex.sin (z * Real.log N / 2) ^ 2 / ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))

/-- **Lemma 2.1** ([CCM19, Lemma 9]). Let `a > 0` and `N > 1`. Then `M_a` is entire (it agrees with an
entire function wherever `a² + z² ≠ 0`), `M_a ≥ P_a` on `ℝ`, `M_a` is integrable on `ℝ`, for real
`n ≥ 1` `(1/π) M̂_a(log n/2π) = (n^{-a} - n^a N^{-2a})/(1 - N^{-a})²` if `n ≤ N` and
`M̂_a(log n/2π) = 0` if `n ≥ N`, and `∫ (M_a - P_a) = 2πN^{-a}/(1 - N^{-a})`. -/
def lemma_2_1 : Prop :=
  ∀ a N : ℝ, 0 < a → 1 < N →
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℂ, (a : ℂ) ^ 2 + z ^ 2 ≠ 0 → f z = majorant a N z) ∧
    (∀ x : ℝ, poisson a x ≤ (majorant a N x).re) ∧
    Integrable (fun x : ℝ ↦ majorant a N x) ∧
    (∀ n : ℝ, 1 ≤ n → n ≤ N →
      (1 / π : ℂ) * ∫ x : ℝ, majorant a N x * Complex.exp (-2 * π * I * x * (Real.log n / (2 * π))) =
        (((n ^ (-a) - n ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2 : ℝ) : ℂ)) ∧
    (∀ n : ℝ, N ≤ n →
      ∫ x : ℝ, majorant a N x * Complex.exp (-2 * π * I * x * (Real.log n / (2 * π))) = 0) ∧
    ∫ x : ℝ, ((majorant a N x).re - poisson a x) = 2 * π * N ^ (-a) / (1 - N ^ (-a))

/-- `I(y) = I_y(N, δ) = ∫_δ^∞ (y^{-a} - y^a N^{-2a})/(1 - N^{-a})² da`, (2.1); the note uses it for
integers `2 ≤ n < N` and, in §4.2, for real `y ∈ (1, N]`. -/
noncomputable def weightI (N δ y : ℝ) : ℝ :=
  ∫ a in Set.Ioi δ, (y ^ (-a) - y ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2

/-- `a_n = Λ(n) I_n / √n`, (2.1). -/
noncomputable def coeffA (N δ : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.sqrt n * weightI N δ n

/-- `κ(N, δ) = log(1/(1 - N^{-δ})) / log N`. -/
noncomputable def kappa (N δ : ℝ) : ℝ := Real.log (1 / (1 - N ^ (-δ))) / Real.log N

/-- `J_β = ∫_δ^∞ a^β da / sinh²(a log N/2)`. -/
noncomputable def weightJ (N δ β : ℝ) : ℝ :=
  ∫ a in Set.Ioi δ, a ^ β / Real.sinh (a * Real.log N / 2) ^ 2

/-- `X(t) = -∑_{n<N} a_n cos(t log n)` (the terms `n = 0, 1` vanish). -/
noncomputable def dirichletX (N δ t : ℝ) : ℝ :=
  -∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n * Real.cos (t * Real.log n)

/-- `R(t) = J_{1/2}/√(2t + 1) + 2 cosh²(log N/4) J_1/t²`. -/
noncomputable def remainderR (N δ t : ℝ) : ℝ :=
  weightJ N δ (1 / 2) / Real.sqrt (2 * t + 1) +
    2 * Real.cosh (Real.log N / 4) ^ 2 * weightJ N δ 1 / t ^ 2

/-- `g(x) = ∫_δ^{δ'} P_a(x) da = (1/2) log((δ'² + x²)/(δ² + x²))`. -/
noncomputable def gfun (δ δ' x : ℝ) : ℝ := Real.log ((δ' ^ 2 + x ^ 2) / (δ ^ 2 + x ^ 2)) / 2

/-- **Identity (2.4).** Under RH, for `0 < δ < δ'` and real `t`, with `s = 1/2 + δ + it` and
`s' = 1/2 + δ' + it` both different from `1`, the sum `∑_γ g(t - γ)` over the non-trivial zeros
(with multiplicity) equals
`log(1/|ζ(s)|) - log(1/|ζ(s')|) - log|s(s-1)/(s'(s'-1))| - ((δ'-δ)/2) log π - log|Γ(s/2)/Γ(s'/2)|`.
At `s = 1` or `s' = 1` the right side of (2.4) is not defined (the pole of `ζ` and the zero of
`s(s - 1)`); there Lean's junk values would make the statement false, so those points are
excluded. -/
def identity_2_4 : Prop :=
  RiemannHypothesis → ∀ δ δ' t : ℝ, 0 < δ → δ < δ' →
    (1 / 2 + δ + t * I : ℂ) ≠ 1 → (1 / 2 + δ' + t * I : ℂ) ≠ 1 →
    HasSum (fun ρ : zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
        (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im))
      (Real.log (1 / ‖riemannZeta (1 / 2 + δ + t * I)‖) -
        Real.log (1 / ‖riemannZeta (1 / 2 + δ' + t * I)‖) -
        Real.log (‖(1 / 2 + δ + t * I) * (1 / 2 + δ + t * I - 1)‖ /
          ‖(1 / 2 + δ' + t * I) * (1 / 2 + δ' + t * I - 1)‖) -
        (δ' - δ) / 2 * Real.log π -
        Real.log (‖Complex.Gamma ((1 / 2 + δ + t * I) / 2)‖ /
          ‖Complex.Gamma ((1 / 2 + δ' + t * I) / 2)‖))

/-- `w(z) = sin²(z log N/2) W(z)` with `W(z) = ∫_δ^{δ'} a da/((a² + z²) sinh²(a log N/2))`: the
part of `m = ∫_δ^{δ'} M_a da` that is not `g`, in the proof of Proposition 2.2. -/
noncomputable def wfun (N δ δ' : ℝ) (z : ℂ) : ℂ :=
  Complex.sin (z * Real.log N / 2) ^ 2 *
    ∫ a in δ..δ', (a : ℂ) / ((a ^ 2 + z ^ 2) * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))

/-- `I_y^{(δ')} = ∫_δ^{δ'} (y^{-a} - y^a N^{-2a})/(1 - N^{-a})² da`, the weight of (2.6). -/
noncomputable def weightIfin (N δ δ' y : ℝ) : ℝ :=
  ∫ a in δ..δ', (y ^ (-a) - y ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2

/-- **(2.6)**, with the sum `∑_γ w(t - γ) ≥ 0` dropped (so an inequality). Under RH, for `N > 1`,
`0 < δ < δ'` and `t > 0`, with `s = 1/2 + δ + it` and `s' = 1/2 + δ' + it`,
`log(1/|ζ(s)|) ≤ log(1/|ζ(s')|) + 2 Re w(t + i/2) + (1/2π) ∫ w(t - u) (Re ψ(1/4 + iu/2) - log π) du
  - ∑_{n<N} Λ(n) n^{-1/2} I_n^{(δ')} cos(t log n)`.
This is the step of the proof of Proposition 2.2 that uses the explicit formula; the rest of the
proof (the bounds (i)–(iii) and `δ' → ∞`) starts from it. -/
def ineq_2_6 : Prop :=
  RiemannHypothesis → ∀ N δ δ' t : ℝ, 1 < N → 0 < δ → δ < δ' → 0 < t →
    Real.log (1 / ‖riemannZeta (1 / 2 + δ + t * I)‖) ≤
      Real.log (1 / ‖riemannZeta (1 / 2 + δ' + t * I)‖) + 2 * (wfun N δ δ' (t + I / 2)).re +
      1 / (2 * π) * (∫ u : ℝ, (wfun N δ δ' ((t - u : ℝ) : ℂ)).re *
        ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π)) -
      ∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        weightIfin N δ δ' n * Real.cos (t * Real.log n)

/-- **Proposition 2.2.** Under RH, for `δ > 0`, `N > 1` and `t > 0`,
`log(1/|ζ(1/2 + δ + it)|) ≤ κ log((t + 1/2)/2π) + R(t) + X(t)`. -/
def proposition_2_2 : Prop :=
  RiemannHypothesis → ∀ N δ : ℝ, 1 < N → 0 < δ → ∀ t : ℝ, 0 < t →
    Real.log (1 / ‖riemannZeta (1 / 2 + δ + t * I)‖) ≤
      kappa N δ * Real.log ((t + 1 / 2) / (2 * π)) + remainderR N δ t + dirichletX N δ t

/-- **The closed forms of `J₀` and `J₁`** (after Proposition 2.2). For `N > 1` and `δ > 0`, with
`v = (1/2) δ log N`, `J₀ = (2/log N)(coth v - 1)`, `J₁ = (4/log² N)(v coth v - log(2 sinh v))`, and
`J_{1/2} ≤ √(J₀J₁)`. Mathlib has no `coth`; it is written `cosh v / sinh v`. -/
def weightJ_closed : Prop :=
  ∀ N δ : ℝ, 1 < N → 0 < δ →
    let v := δ * Real.log N / 2
    weightJ N δ 0 = 2 / Real.log N * (Real.cosh v / Real.sinh v - 1) ∧
    weightJ N δ 1 = 4 / Real.log N ^ 2 *
      (v * (Real.cosh v / Real.sinh v) - Real.log (2 * Real.sinh v)) ∧
    weightJ N δ (1 / 2) ≤ Real.sqrt (weightJ N δ 0 * weightJ N δ 1)

/-- **Lemma 2.4.** For all real `y`, `Re ψ(1/4 + iy) ≤ log(1/4 + |y|)`. -/
def lemma_2_4 : Prop :=
  ∀ y : ℝ, (Complex.digamma (1 / 4 + y * I)).re ≤ Real.log (1 / 4 + |y|)

/-- **Lemma 2.5.** Under RH, `|ζ(σ + it)|^{-1} ≤ Z₀ = 16.34` for `1/2 < σ ≤ 1` and `|t| ≤ t₀ = e²`.
The point `s = 1`, where `1/ζ` vanishes but Lean's `riemannZeta 1` is a junk value, is excluded. -/
def lemma_2_5 : Prop :=
  RiemannHypothesis → ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 1 → |t| ≤ Real.exp 2 → (σ < 1 ∨ t ≠ 0) →
    1 / ‖riemannZeta (σ + t * I)‖ ≤ 16.34

/-! ## Section 3 (the results that do not involve the random model) -/

/-- `P_k(y) = ∑_{i=0}^k y^{2i}/(2i)!`. -/
noncomputable def evenTaylor (k : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), y ^ (2 * i) / (2 * i).factorial

/-- **Lemma 3.1.** Let `k ≥ 0` be an integer, `S, c ≥ 0`, `λ > 0`, `V = S + c` and
`ϱ = (cosh V - P_k(V))/P_k(λV)`. Then `e^x ≤ 2e^{-c}(P_k(x + c) + ϱ P_k(λ(x + c)))` for real
`x ≤ S`. -/
def lemma_3_1 : Prop :=
  ∀ (k : ℕ) (S c lam : ℝ), 0 ≤ S → 0 ≤ c → 0 < lam → ∀ x : ℝ, x ≤ S →
    Real.exp x ≤ 2 * Real.exp (-c) * (evenTaylor k (x + c) +
      (Real.cosh (S + c) - evenTaylor k (S + c)) / evenTaylor k (lam * (S + c)) *
        evenTaylor k (lam * (x + c)))

/-- **Lemma 3.4 (ii).** For `2 ≤ n < N`, `I_n ≤ n^{-δ}/((1 - N^{-δ})² log n)`, and `I_n` is
non-increasing in `n`. Stated for real `n`, as §4.2 uses it. -/
def lemma_3_4_ii : Prop :=
  ∀ N δ : ℝ, 1 < N → 0 < δ →
    (∀ n : ℝ, 2 ≤ n → n < N → weightI N δ n ≤ n ^ (-δ) / ((1 - N ^ (-δ)) ^ 2 * Real.log n)) ∧
    AntitoneOn (weightI N δ) (Set.Ico 2 N)

/-- **Lemma 3.4 (iii).** Let `1 ≤ Y < N` and `f : [Y, N] → [0, ∞)` non-increasing with `f(N) = 0`.
Then, with `c₀ = 1.03883`, `∑_{Y<n<N} Λ(n) f(n) ≤ c₀ ∫_Y^N f + (c₀Y - ψ(Y)) f(Y)`, and the same for
`∑_{Y<p<N} (log p) f(p)` with `ϑ(Y)` in place of `ψ(Y)`. The note also asks `f` to be continuous and
piecewise `C¹`; this statement does not, since a summation by parts over the integers needs only
monotonicity. -/
def lemma_3_4_iii : Prop :=
  ∀ (Y N : ℝ) (f : ℝ → ℝ), 1 ≤ Y → Y < N →
    AntitoneOn f (Set.Icc Y N) → (∀ y ∈ Set.Icc Y N, 0 ≤ f y) → f N = 0 →
    (∑ n ∈ Finset.Ioo ⌊Y⌋₊ ⌈N⌉₊, ArithmeticFunction.vonMangoldt n * f n ≤
        1.03883 * (∫ y in Y..N, f y) + (1.03883 * Y - Chebyshev.psi Y) * f Y) ∧
    ∑ p ∈ (Finset.Ioo ⌊Y⌋₊ ⌈N⌉₊).filter Nat.Prime, Real.log p * f p ≤
        1.03883 * (∫ y in Y..N, f y) + (1.03883 * Y - Chebyshev.theta Y) * f Y

/-! ## Section 4 -/

/-- In the proof of Lemma 4.1: among any `m` consecutive integers at most `(2/3)m + 2` are divisible
neither by `4` nor by `9`. -/
def chi_count : Prop :=
  ∀ a m : ℕ, ((((Finset.Ico a (a + m)).filter (fun n ↦ ¬ 4 ∣ n ∧ ¬ 9 ∣ n)).card : ℕ) : ℝ) ≤
    2 / 3 * m + 2

/-- **Lemma 4.1.** Assume RH. Let `x ≥ e`, `L = log x`, `1/2 < σ ≤ 3/4`, `T ≥ e^{10}`, `N > 1`, and let
`S ≥ X(t)` for all real `t` (with `δ = σ - 1/2`; the note's `S*`). With `t₀ = e²`, `Z₀ = 16.34`,
`c₁ = 1 + 1/L`, `κ = κ(N, δ)`, `η`, `K'`, `M_σ` and `Δ` as in the note,
`|M(x)| ≤ (4x/3T)(1 + η) + Δ + (x^σ/π)(Z₀ arsinh(t₀/σ) + Z₀ t₀ √(σ² + t₀²)/T²
  + ∫_{t₀}^{T+σ} ((T + σ)² - t²)/(T² t) dt/|ζ(σ + it)|)`. -/
def lemma_4_1 : Prop :=
  RiemannHypothesis → ∀ x σ T N S : ℝ, Real.exp 1 ≤ x → 1 / 2 < σ → σ ≤ 3 / 4 →
    Real.exp 10 ≤ T → 1 < N → (∀ t : ℝ, dirichletX N (σ - 1 / 2) t ≤ S) →
    let L := Real.log x
    let δ := σ - 1 / 2
    let t₀ := Real.exp 2
    let Z₀ : ℝ := 16.34
    let c₁ := 1 + 1 / L
    let κ := kappa N δ
    let η := c₁ * L * Real.log (2 * T / c₁) / (π * T)
    let K' := 2 * c₁ * (c₁ - σ) / (π * Real.sqrt (1 - c₁ ^ 2 / T ^ 2))
    let Mσ := max Z₀ ((1 + 1 / (2 * t₀)) ^ κ * Real.exp (remainderR N δ t₀ + S))
    let Δ := 32 / (3 * π) + Real.exp 1 * (σ ^ 2 + K') * ((1 + L) * x / T ^ 2) +
      K' / T ^ 2 * ((T + 2 * π) / (2 * π)) ^ κ * max (Mσ * x ^ σ) (Real.exp 1 * c₁ * L * x)
    |mertens x| ≤ 4 * x / (3 * T) * (1 + η) + Δ +
      x ^ σ / π * (Z₀ * Real.arsinh (t₀ / σ) + Z₀ * t₀ * Real.sqrt (σ ^ 2 + t₀ ^ 2) / T ^ 2 +
        ∫ t in t₀..T + σ, ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta (σ + t * I)‖)

/-- **Lemma 4.2.** Let `N ≥ 4`, `0 < δ ≤ 1/4`, `u = N^{-δ}` and
`α(u) = (u/(1 - u)) log(1/u) + log(1/(1 - u))`. Then, with `c₀ = 1.03883`,
`max_t X(t) ≤ ∑_{n<N} a_n ≤ c₀(√2/((1 - u)² log 2) + (32/3) α(u) √N/log² N
  + (4/log 2) N^{1/4}/(1 - N^{-1/4})²)`. -/
def lemma_4_2 : Prop :=
  ∀ N δ : ℝ, 4 ≤ N → 0 < δ → δ ≤ 1 / 4 →
    (∀ t : ℝ, dirichletX N δ t ≤ ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n) ∧
    ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n ≤
      1.03883 * (Real.sqrt 2 / ((1 - N ^ (-δ)) ^ 2 * Real.log 2) +
        32 / 3 * (N ^ (-δ) / (1 - N ^ (-δ)) * Real.log (1 / N ^ (-δ)) +
          Real.log (1 / (1 - N ^ (-δ)))) * Real.sqrt N / Real.log N ^ 2 +
        4 / Real.log 2 * (N ^ (1 / 4 : ℝ) / (1 - N ^ (-(1 / 4) : ℝ)) ^ 2))

/-- **Proposition 4.3** is `theorem_1_1_tail` (in `MertensNote.Statement`). -/
def proposition_4_3 : Prop := theorem_1_1_tail

end MertensNote
