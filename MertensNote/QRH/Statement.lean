/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results

/-!
# Theorem 1.2 of the Mertens note (the case QRH(7/8)): statements

`QuasiRH θ` is the hypothesis QRH(θ) of the note: `ζ(s) ≠ 0` for `Re s > θ`. At `s = 1` Lean's
`riemannZeta 1` is a junk value, `(γ - log 4π)/2`, which is not `0`, so the hypothesis says nothing
false there; `RiemannHypothesis → QuasiRH (7/8)` is proved in `MertensNote/QRH/Zeros.lean`.

Theorem 1.2 is stated as two propositions, as Theorem 1.1 is:
* `theorem_1_2`: `|M(x)| ≤ x^{7/8} exp(c log x/log log x)` with `c = 0.2` for `x ≥ 10^85`, `c = 0.1`
  for `x ≥ 10^270` and `c = 0.05` for `x ≥ 10^{10^4}`;
* `theorem_1_2_tail`: for `log x ≥ 10^10`,
  `|M(x)| ≤ (x^{7/8}/5) exp((V/8) log x/(log log x - log 3000))`, `V = log(17/16) + (1/16) log 17`.

For `x ≥ 10^85` we have `log log x > 0`, and for `log x ≥ 10^10` we have `log log x > log 3000`, so no
denominator is zero.

Proposition 2.6 (`proposition_2_6`) replaces Proposition 2.2 under QRH(7/8): on the line
`Re s = 7/8 + δ`, with `δ̄ = δ + 3/4`,
`log(1/|ζ|) ≤ κ* log((t + 1/2)/2π) + R*(t) - ∑_{n<N} a*_n cos(t log n)` for `t ≥ t₀ = e²`.
-/

open Real Complex

namespace MertensNote

/-- **QRH(θ)**: `ζ(s) ≠ 0` for `Re s > θ`. -/
def QuasiRH (θ : ℝ) : Prop := ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

/-- The right side of Theorem 1.2: `x^{7/8} exp(c log x / log log x)`. -/
noncomputable def boundQ (c x : ℝ) : ℝ :=
  x ^ (7 / 8 : ℝ) * Real.exp (c * (Real.log x / Real.log (Real.log x)))

/-- `V = log(17/16) + (1/16) log 17`. -/
noncomputable def constV : ℝ := Real.log (17 / 16) + Real.log 17 / 16

/-- **Theorem 1.2**, first part. Under QRH(7/8), `|M(x)| ≤ x^{7/8} exp(c log x / log log x)` with
`c = 0.2` for `x ≥ 10^85`, `c = 0.1` for `x ≥ 10^270` and `c = 0.05` for `x ≥ 10^{10^4}`. -/
def theorem_1_2 : Prop :=
  QuasiRH (7 / 8) →
    (∀ x : ℝ, 10 ^ 85 ≤ x → |mertens x| ≤ boundQ 0.2 x) ∧
    (∀ x : ℝ, 10 ^ 270 ≤ x → |mertens x| ≤ boundQ 0.1 x) ∧
    (∀ x : ℝ, (10 : ℝ) ^ (10 ^ 4 : ℕ) ≤ x → |mertens x| ≤ boundQ 0.05 x)

/-- **Theorem 1.2**, second part. Under QRH(7/8), for `log x ≥ 10^10`,
`|M(x)| ≤ (x^{7/8}/5) exp((V/8) · log x / (log log x - log 3000))`.

The hypothesis `0 < x` is needed: Lean's `Real.log` is `log |x|`, and for `x < 0` the value of
`x ^ (7/8 : ℝ)` is `|x|^{7/8} cos(7π/8) < 0` (while `M(x) = 0`). -/
def theorem_1_2_tail : Prop :=
  QuasiRH (7 / 8) → ∀ x : ℝ, 0 < x → 10 ^ 10 ≤ Real.log x →
    |mertens x| ≤ x ^ (7 / 8 : ℝ) / 5 *
      Real.exp (constV / 8 * (Real.log x / (Real.log (Real.log x) - Real.log 3000)))

/-! ## Proposition 2.6 -/

/-- `a*_n = Λ(n) (I_n(N, δ) + I_n(N, δ + 3/4)) / (n^{7/8} + n^{1/8})` (Proposition 2.6). -/
noncomputable def coeffAQ (N δ : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (weightI N δ n + weightI N (δ + 3 / 4) n) /
    ((n : ℝ) ^ (7 / 8 : ℝ) + (n : ℝ) ^ (1 / 8 : ℝ))

/-- `κ* = (κ(N, δ) + κ(N, δ + 3/4))/2`. -/
noncomputable def kappaQ (N δ : ℝ) : ℝ := (kappa N δ + kappa N (δ + 3 / 4)) / 2

/-- `X*(t) = -∑_{n<N} a*_n cos(t log n)`. -/
noncomputable def dirichletXQ (N δ t : ℝ) : ℝ :=
  -∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N δ n * Real.cos (t * Real.log n)

/-- `R*(t) = (J_{1/2}(δ)/2 + J_{1/2}(δ̄)/2 + 0.675 κ*)/√(2t + 1)
  + 4 cosh²(log N/16) (J_1(δ) + J_1(δ̄))/t²`, `δ̄ = δ + 3/4`. -/
noncomputable def remainderRQ (N δ t : ℝ) : ℝ :=
  (weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 + 0.675 * kappaQ N δ) /
      Real.sqrt (2 * t + 1) +
    4 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) / t ^ 2

/-- **Proposition 2.6.** Under QRH(7/8), for `δ > 0`, `N > 1` and `t ≥ t₀ = e²`,
`log(1/|ζ(7/8 + δ + it)|) ≤ κ* log((t + 1/2)/2π) + R*(t) + X*(t)`. -/
def proposition_2_6 : Prop :=
  QuasiRH (7 / 8) → ∀ N δ : ℝ, 1 < N → 0 < δ → ∀ t : ℝ, Real.exp 2 ≤ t →
    Real.log (1 / ‖riemannZeta (7 / 8 + δ + t * I)‖) ≤
      kappaQ N δ * Real.log ((t + 1 / 2) / (2 * π)) + remainderRQ N δ t + dirichletXQ N δ t

/-- **Lemma 2.5 under QRH(7/8)**: `|ζ(σ + it)|^{-1} ≤ Z₀ = 16.34` for `7/8 < σ ≤ 1` and
`|t| ≤ t₀ = e²` (the note: "Lemma 2.5 also holds under QRH(θ), for θ < σ ≤ 1"). The point `s = 1`
is excluded, as in `lemma_2_5`. -/
def lemma_2_5_qrh : Prop :=
  QuasiRH (7 / 8) → ∀ σ t : ℝ, 7 / 8 < σ → σ ≤ 1 → |t| ≤ Real.exp 2 → (σ < 1 ∨ t ≠ 0) →
    1 / ‖riemannZeta (σ + t * I)‖ ≤ 16.34

/-- **Lemma 4.1 under QRH(7/8)** (the note: Lemma 4.1 "(for 7/8 < σ ≤ 1)" holds under QRH(7/8),
"with σ = 7/8 + δ and with a*_n, κ*, R* in place of a_n, κ, R"). Here `7/8 < σ < 1`, `δ = σ - 7/8`,
and `S ≥ X*(t)` for all real `t`; the other quantities are those of `lemma_4_1`. -/
def lemma_4_1_qrh : Prop :=
  QuasiRH (7 / 8) → ∀ x σ T N S : ℝ, Real.exp 1 ≤ x → 7 / 8 < σ → σ < 1 →
    Real.exp 10 ≤ T → 1 < N → (∀ t : ℝ, dirichletXQ N (σ - 7 / 8) t ≤ S) →
    let L := Real.log x
    let δ := σ - 7 / 8
    let t₀ := Real.exp 2
    let Z₀ : ℝ := 16.34
    let c₁ := 1 + 1 / L
    let κ := kappaQ N δ
    let η := c₁ * L * Real.log (2 * T / c₁) / (π * T)
    let K' := 2 * c₁ * (c₁ - σ) / (π * Real.sqrt (1 - c₁ ^ 2 / T ^ 2))
    let Mσ := max Z₀ ((1 + 1 / (2 * t₀)) ^ κ * Real.exp (remainderRQ N δ t₀ + S))
    let Δ := 32 / (3 * π) + Real.exp 1 * (σ ^ 2 + K') * ((1 + L) * x / T ^ 2) +
      K' / T ^ 2 * ((T + 2 * π) / (2 * π)) ^ κ * max (Mσ * x ^ σ) (Real.exp 1 * c₁ * L * x)
    |mertens x| ≤ 4 * x / (3 * T) * (1 + η) + Δ +
      x ^ σ / π * (Z₀ * Real.arsinh (t₀ / σ) + Z₀ * t₀ * Real.sqrt (σ ^ 2 + t₀ ^ 2) / T ^ 2 +
        ∫ t in t₀..T + σ, ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta (σ + t * I)‖)

end MertensNote
