/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The random model of §3, and the statements of Lemma 3.2, Proposition 3.3 and Lemma 3.4 (i)

The note: "Let `(θ_p)_{p<N}` be independent random variables, each uniformly distributed on
`ℝ/2πℤ`". Here `θ` is a point of `P_N → ℝ`, where `P_N` is the set of primes `p < N`, and its law is
the product over `p < N` of the uniform distribution on `(0, 2π]` (Lebesgue measure on `(0, 2π]`,
normalized). `E F` is the integral of `F` against that law. Every function of `θ` used below is
`2π`-periodic in each coordinate, so this is the same as the uniform distribution on the torus.

`X(t)` (`dirichletX`) is the value of `X` at `θ_p = t log p`; that identity is a lemma, to be
proved with Lemma 3.2.

Where the note takes a function on `[t₁, t₂)` with `t₂ ≤ ∞` (Lemma 3.2, Proposition 3.3), the
statements here take a function on `[t₁, ∞)`; the case `t₂ < ∞` is that of a function that vanishes
beyond `t₂`, which is still non-increasing and nonnegative.
-/

open Real Complex MeasureTheory ProbabilityTheory

namespace MertensNote

/-- The primes `p < N`. -/
noncomputable def primesBelow (N : ℝ) : Finset ℕ := (Finset.range ⌈N⌉₊).filter Nat.Prime

/-- The law of `θ = (θ_p)_{p<N}`: the product of the uniform distributions on `(0, 2π]`. -/
noncomputable def modelMeasure (N : ℝ) : Measure (primesBelow N → ℝ) :=
  Measure.pi fun _ ↦ volume[|Set.Ioc (0 : ℝ) (2 * π)]

/-- The expectation `E F`. -/
noncomputable def expect (N : ℝ) (F : (primesBelow N → ℝ) → ℝ) : ℝ :=
  ∫ θ, F θ ∂modelMeasure N

/-- The exponents `j ≥ 1` with `p^j < N`. -/
noncomputable def powersBelow (N : ℝ) (p : ℕ) : Finset ℕ :=
  (Finset.range ⌈N⌉₊).filter fun j ↦ 1 ≤ j ∧ (p : ℝ) ^ j < N

/-- `Y_p(θ) = -∑_{j ≥ 1, p^j < N} a_{p^j} cos(jθ)` (§3.1). -/
noncomputable def modelY (N δ : ℝ) (p : ℕ) (θ : ℝ) : ℝ :=
  -∑ j ∈ powersBelow N p, coeffA N δ (p ^ j) * Real.cos (j * θ)

/-- `X = -∑_{p^j<N} a_{p^j} cos(jθ_p) = ∑_{p<N} Y_p(θ_p)`. -/
noncomputable def modelX (N δ : ℝ) (θ : primesBelow N → ℝ) : ℝ :=
  ∑ p : primesBelow N, modelY N δ p (θ p)

/-- `X̃ = -∑_{p^j<N} p^{j/4} a_{p^j} cos(jθ_p)`. -/
noncomputable def modelXt (N δ : ℝ) (θ : primesBelow N → ℝ) : ℝ :=
  -∑ p : primesBelow N, ∑ j ∈ powersBelow N p,
    ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffA N δ (p ^ j) * Real.cos (j * θ p)

/-- `G(λ) = E e^{λX}`. -/
noncomputable def modelG (N δ lam : ℝ) : ℝ :=
  expect N fun θ ↦ Real.exp (lam * modelX N δ θ)

/-- `v_j = (1/2) ∑_{p ∈ Q, p^j < N} a_{p^j}²` (Lemma 3.4 (i)). -/
noncomputable def modelV (N δ : ℝ) (Q : Finset (primesBelow N)) (j : ℕ) : ℝ :=
  1 / 2 * ∑ p ∈ Q.filter (fun p : primesBelow N ↦ j ∈ powersBelow N p), coeffA N δ (p ^ j) ^ 2

/-- `σ̃ = ∑_{j ≥ 1} ((1/2) ∑_{p^j < N} a_{p^j}² p^{j/2})^{1/2}` (Lemma 3.4 (i)). -/
noncomputable def modelSigma (N δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (1 / 2 *
    ∑ p ∈ Finset.univ.filter (fun p : primesBelow N ↦ j ∈ powersBelow N p),
      coeffA N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ))

/-- **Lemma 3.4 (i).** For a set `Q` of primes `p < N` and real `λ`,
`E exp(λ ∑_{p ∈ Q} Y_p(θ_p)) ≤ exp((λ²/2)(∑_{j ≥ 1} √v_j)²)`; and `E e^{μX̃} ≤ e^{μ²σ̃²/2}` for
real `μ`. (The sums over `j` run over `j < ⌈N⌉`; the other terms vanish.) -/
def lemma_3_4_i : Prop :=
  ∀ N δ : ℝ, 1 < N → 0 < δ →
    (∀ (Q : Finset (primesBelow N)) (lam : ℝ),
      expect N (fun θ ↦ Real.exp (lam * ∑ p ∈ Q, modelY N δ p (θ p))) ≤
        Real.exp (lam ^ 2 / 2 *
          (∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j)) ^ 2)) ∧
    ∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXt N δ θ)) ≤
      Real.exp (μ ^ 2 * modelSigma N δ ^ 2 / 2)

/-- **Lemma 3.2.** Let `i ≥ 0` be an integer, `c ≥ 0`, and `ω : [t₁, ∞) → [0, ∞)` non-increasing
and integrable, `Ω = ∫ ω`. Then `t ↦ ω(t)(X(t) + c)^{2i}` is integrable on `[t₁, ∞)` and
`∫ ω(t)(X(t) + c)^{2i} dt ≤ Ω E(X + c)^{2i} + 6π ω(t₁) N^{i/2} E(X̃ - c)^{2i}`. -/
def lemma_3_2 : Prop :=
  ∀ N δ : ℝ, 1 < N → 0 < δ → ∀ (i : ℕ) (c t₁ : ℝ) (ω : ℝ → ℝ), 0 ≤ c →
    AntitoneOn ω (Set.Ici t₁) → (∀ t ∈ Set.Ici t₁, 0 ≤ ω t) → IntegrableOn ω (Set.Ici t₁) →
    IntegrableOn (fun t ↦ ω t * (dirichletX N δ t + c) ^ (2 * i)) (Set.Ici t₁) ∧
    ∫ t in Set.Ici t₁, ω t * (dirichletX N δ t + c) ^ (2 * i) ≤
      (∫ t in Set.Ici t₁, ω t) * expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) +
        6 * π * ω t₁ * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i))

/-- **Proposition 3.3.** Assume RH. Let `δ > 0`, `N > 1`, let `S ≥ X` everywhere (the note's `S*`)
and `σ̃ ≥ 0` with `E e^{μX̃} ≤ e^{μ²σ̃²/2}` for all real `μ`. Put
`A(t) = ((t + 1/2)/2π)^κ e^{R(t)}`. Let `0 < t₁`, and `w : [t₁, ∞) → [0, ∞)` with
`t ↦ w(t)(t + 1/2)^κ` non-increasing, `wA` integrable, `Ω ≥ ∫ wA` and `ω₁ = w(t₁)A(t₁)`. Then for
every integer `k ≥ 1` and real `c ≥ 0`, `λ > 0`, `0 < μ₁ ≤ N^{1/4}`, `0 < μ₂ ≤ λN^{1/4}`, the
function `w(t)/|ζ(1/2 + δ + it)|` is integrable on `[t₁, ∞)` and
`∫ w(t)/|ζ(1/2 + δ + it)| dt ≤ Ω 𝔐 + ω₁ 𝔈` (3.2), with `ϱ`, `𝔐`, `𝔈` as in the note.
Moreover, for measurable `w ≥ 0` with `wA` integrable and `∫ wA ≤ Ω` (no monotonicity), the
function is integrable on `[t₁, ∞)` and the left side is at most `Ω e^{S}`. -/
def proposition_3_3 : Prop :=
  RiemannHypothesis → ∀ N δ : ℝ, 1 < N → 0 < δ → ∀ S σt : ℝ,
    (∀ θ, modelX N δ θ ≤ S) → 0 ≤ σt →
    (∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXt N δ θ)) ≤ Real.exp (μ ^ 2 * σt ^ 2 / 2)) →
    let A : ℝ → ℝ := fun t ↦ ((t + 1 / 2) / (2 * π)) ^ kappa N δ * Real.exp (remainderR N δ t)
    ∀ (t₁ Ω : ℝ) (w : ℝ → ℝ), 0 < t₁ → (∀ t ∈ Set.Ici t₁, 0 ≤ w t) →
      IntegrableOn (fun t ↦ w t * A t) (Set.Ici t₁) → ∫ t in Set.Ici t₁, w t * A t ≤ Ω →
      (Measurable w →
        IntegrableOn (fun t ↦ w t / ‖riemannZeta (1 / 2 + δ + t * I)‖) (Set.Ici t₁) ∧
        ∫ t in Set.Ici t₁, w t / ‖riemannZeta (1 / 2 + δ + t * I)‖ ≤ Ω * Real.exp S) ∧
      (AntitoneOn (fun t ↦ w t * (t + 1 / 2) ^ kappa N δ) (Set.Ici t₁) →
        ∀ (k : ℕ) (c lam μ₁ μ₂ : ℝ), 1 ≤ k → 0 ≤ c → 0 < lam → 0 < μ₁ →
          μ₁ ≤ N ^ (1 / 4 : ℝ) → 0 < μ₂ → μ₂ ≤ lam * N ^ (1 / 4 : ℝ) →
          let ω₁ := w t₁ * A t₁
          let ϱ := (Real.cosh (S + c) - evenTaylor k (S + c)) / evenTaylor k (lam * (S + c))
          let bigM := modelG N δ 1 + Real.exp (-2 * c) * modelG N δ (-1) +
            Real.exp (-c) * ϱ *
              (Real.exp (lam * c) * modelG N δ lam + Real.exp (-lam * c) * modelG N δ (-lam))
          let bigE := 12 * π * Real.exp (-c) *
            ((N ^ (1 / 2 : ℝ) / μ₁ ^ 2) ^ k * Real.cosh (μ₁ * c) *
                Real.exp (μ₁ ^ 2 * σt ^ 2 / 2) +
              ϱ * (lam ^ 2 * N ^ (1 / 2 : ℝ) / μ₂ ^ 2) ^ k * Real.cosh (μ₂ * c) *
                Real.exp (μ₂ ^ 2 * σt ^ 2 / 2))
          IntegrableOn (fun t ↦ w t / ‖riemannZeta (1 / 2 + δ + t * I)‖) (Set.Ici t₁) ∧
          ∫ t in Set.Ici t₁, w t / ‖riemannZeta (1 / 2 + δ + t * I)‖ ≤ Ω * bigM + ω₁ * bigE)

/-! ## Section 4.2: the bound (4.2) and Lemma 4.4 -/

/-- `η` of Lemma 4.1 at `L = log x`: `c₁ L log(2T/c₁)/(πT)`, with `c₁ = 1 + 1/L`. -/
noncomputable def eta41 (L T : ℝ) : ℝ :=
  (1 + 1 / L) * L * Real.log (2 * T / (1 + 1 / L)) / (π * T)

/-- `K' = 2c₁(c₁ - σ)/(π √(1 - c₁²/T²))` of Lemma 4.1, at `L = log x`. -/
noncomputable def kPrime41 (L σ T : ℝ) : ℝ :=
  2 * (1 + 1 / L) * (1 + 1 / L - σ) / (π * Real.sqrt (1 - (1 + 1 / L) ^ 2 / T ^ 2))

/-- `M_σ = max(Z₀, (1 + 1/(2t₀))^κ e^{R(t₀) + S})` of Lemma 4.1 (`t₀ = e²`, `Z₀ = 16.34`). -/
noncomputable def mSigma41 (N δ S : ℝ) : ℝ :=
  max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappa N δ * Real.exp (remainderR N δ (Real.exp 2) + S))

/-- `Δ` of Lemma 4.1, for `N` and `S`, except that the factor `((T + 2π)/2π)^κ` is taken at `T'`;
`Δ` itself is the case `T' = T` (Lemma 4.4 takes `T' = T₂`). -/
noncomputable def delta41 (x σ T T' N S : ℝ) : ℝ :=
  32 / (3 * π) + Real.exp 1 * (σ ^ 2 + kPrime41 (Real.log x) σ T) *
      ((1 + Real.log x) * x / T ^ 2) +
    kPrime41 (Real.log x) σ T / T ^ 2 * ((T' + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
      max (mSigma41 N (σ - 1 / 2) S * x ^ σ)
        (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x)

/-- `A(t) = ((t + 1/2)/2π)^κ e^{R(t)}` (Proposition 2.2). -/
noncomputable def ampA (N δ t : ℝ) : ℝ :=
  ((t + 1 / 2) / (2 * π)) ^ kappa N δ * Real.exp (remainderR N δ t)

/-- `C = R(e^b) + κ log((1 + e^{-b}/2)/2π)` (§4.2), for a piece of the partition that starts at
`e^b`; then `A(t) ≤ e^C t^κ` for `t ≥ e^b`. -/
noncomputable def constC (N δ b : ℝ) : ℝ :=
  remainderR N δ (Real.exp b) + kappa N δ * Real.log ((1 + Real.exp (-b) / 2) / (2 * π))

/-- `ϱ = (cosh(S + c) - P_k(S + c))/P_k(λ(S + c))` (Proposition 3.3). -/
noncomputable def rho33 (k : ℕ) (S c lam : ℝ) : ℝ :=
  (Real.cosh (S + c) - evenTaylor k (S + c)) / evenTaylor k (lam * (S + c))

/-- `𝔐` of Proposition 3.3; `e^S` if `k = 0` (§4.2). -/
noncomputable def frakM (N δ : ℝ) (k : ℕ) (S c lam : ℝ) : ℝ :=
  if k = 0 then Real.exp S else
    modelG N δ 1 + Real.exp (-2 * c) * modelG N δ (-1) +
      Real.exp (-c) * rho33 k S c lam *
        (Real.exp (lam * c) * modelG N δ lam + Real.exp (-lam * c) * modelG N δ (-lam))

/-- `𝔈` of Proposition 3.3 with `μ₁² = min(2k/σ̃², N^{1/2})` and `μ₂² = min(2k/σ̃², λ²N^{1/2})`;
`0` if `k = 0` (§4.2). -/
noncomputable def frakE (N : ℝ) (k : ℕ) (S σt c lam : ℝ) : ℝ :=
  if k = 0 then 0 else
    let μ₁ := Real.sqrt (min (2 * k / σt ^ 2) (N ^ (1 / 2 : ℝ)))
    let μ₂ := Real.sqrt (min (2 * k / σt ^ 2) (lam ^ 2 * N ^ (1 / 2 : ℝ)))
    12 * π * Real.exp (-c) *
      ((N ^ (1 / 2 : ℝ) / μ₁ ^ 2) ^ k * Real.cosh (μ₁ * c) * Real.exp (μ₁ ^ 2 * σt ^ 2 / 2) +
        rho33 k S c lam * (lam ^ 2 * N ^ (1 / 2 : ℝ) / μ₂ ^ 2) ^ k * Real.cosh (μ₂ * c) *
          Real.exp (μ₂ ^ 2 * σt ^ 2 / 2))

/-- The admissible parameters of §4.2, for `δ` and a partition `b`: `0 < δ ≤ 1/4`, `J ≥ 1`
pieces `[e^{b_j}, e^{b_{j+1}})`, `0 ≤ j < J`, with `b_0 = 2` (so `e^{b_0} = t₀`), `b_j < b_{j+1}`,
and the last piece `[e^{b_{J-1}}, ∞)` (the note numbers the pieces from `1`). On each piece,
`N_j > 1`; `S_j ≥ X` (the model's `X` for `N_j`, as in Proposition 3.3; the note's `S_j^*`);
`σ̃_j > 0` with `E e^{μX̃} ≤ e^{μ²σ̃_j²/2}` (the note's `σ̃`, which is positive in practice; for
`σ̃ = 0` the note's `2k/σ̃² = ∞`, and Lean's value would be `0`); `c_j ≥ 0`, `λ_j > 0`; and
`κ(N_j, δ) < 1` if `k_j ≥ 1`. -/
def Admissible42 (δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ) : Prop :=
  0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < J ∧ b 0 = 2 ∧ (∀ j, j + 1 < J → b j < b (j + 1)) ∧
    ∀ j < J, 1 < N j ∧ (∀ θ, modelX (N j) δ θ ≤ S j) ∧ 0 < σt j ∧
      (∀ μ : ℝ, expect (N j) (fun θ ↦ Real.exp (μ * modelXt (N j) δ θ)) ≤
        Real.exp (μ ^ 2 * σt j ^ 2 / 2)) ∧
      0 ≤ c j ∧ 0 < lam j ∧ (1 ≤ k j → kappa (N j) δ < 1)

/-- The sum `∑_j (e^{C_j} F_j 𝔐_j + ω_j 𝔈_j)` of (4.2), for `w(t) = (Ā² - t²/T̄²)/t`:
`F_j = ∫_{e^{b_j}}^{min(e^{b_{j+1}}, ĀT̄)} w(t) t^{κ_j} dt` (with `e^{b_J} = ∞`) and
`ω_j = w(e^{b_j}) A_j(e^{b_j})` if `e^{b_j} < ĀT̄`, and `F_j = ω_j = 0` otherwise. -/
noncomputable def pieceSum42 (δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ)
    (Abar Tbar : ℝ) : ℝ :=
  let w : ℝ → ℝ := fun t ↦ (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t
  let top := Abar * Tbar
  let hi : ℕ → ℝ := fun j ↦ if j + 1 < J then min (Real.exp (b (j + 1))) top else top
  ∑ j ∈ Finset.range J,
    if Real.exp (b j) < top then
      Real.exp (constC (N j) δ (b j)) * (∫ t in Real.exp (b j)..hi j, w t * t ^ kappa (N j) δ) *
          frakM (N j) δ (k j) (S j) (c j) (lam j) +
        w (Real.exp (b j)) * ampA (N j) δ (Real.exp (b j)) *
          frakE (N j) (k j) (S j) (σt j) (c j) (lam j)
    else 0

/-- **(4.2).** Assume RH. Let `x ≥ e`, `L = log x`, let the parameters be admissible
(`Admissible42`), `σ = 1/2 + δ`, `t₀ = e²`, `Z₀ = 16.34`, and let `T ≥ e^{10}`, `Ā ≥ 1 + σ/T`,
`T̄ ≥ T`. Then for every piece `j₀` (whose `N` and `S` are used in `Δ`),
`|M(x)| ≤ (4x/3T)(1 + η) + Δ + (x^σ/π)(Z₀ arsinh(t₀/σ) + Z₀t₀√(σ² + t₀²)/T² + Σ)`, where
`Σ = ∑_j (e^{C_j} F_j 𝔐_j + ω_j 𝔈_j)` (`pieceSum42`). -/
def bound_4_2 : Prop :=
  RiemannHypothesis → ∀ (x δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ) (j₀ : ℕ)
    (T Abar Tbar : ℝ),
    Real.exp 1 ≤ x → Admissible42 δ J b N S σt c lam k → j₀ < J → Real.exp 10 ≤ T →
    1 + (1 / 2 + δ) / T ≤ Abar → T ≤ Tbar →
    |mertens x| ≤ 4 * x / (3 * T) * (1 + eta41 (Real.log x) T) +
      delta41 x (1 / 2 + δ) T T (N j₀) (S j₀) +
      x ^ (1 / 2 + δ) / π * (16.34 * Real.arsinh (Real.exp 2 / (1 / 2 + δ)) +
        16.34 * Real.exp 2 * Real.sqrt ((1 / 2 + δ) ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        pieceSum42 δ J b N S σt c lam k Abar Tbar)

/-- **Lemma 4.4.** Assume RH. Let `e < L₁ < L₂`, the parameters admissible (`Admissible42`),
`σ = 1/2 + δ`, `l` real, `T_i = 8e^{L_i/2 - l}` (`i = 1, 2`) with `T₁ ≥ e^{10}`, and `j₀` a piece.
Let `η₁ = η(L₁, T₁)`, `Δ₁ = e^{-L₁/2} Δ` with `Δ` at `L = L₁`, `T = T₁` and its factor
`((T + 2π)/2π)^κ` at `T₂`, and
`G = log((e^l/6)(1 + η₁) + Δ₁ + (e^{δL₂}/π)(Z₀ arsinh(t₀/σ) + Z₀t₀√(σ² + t₀²)/T₁² + Σ))`, where
`Σ = ∑_j (e^{C_j} F_j 𝔐_j + ω_j 𝔈_j)` with `F_j`, `ω_j` as in (4.2) for `Ā = 1 + σ/T₁` and
`T̄ = T₂`. Then `|M(x)| ≤ √x e^G` for
`L₁ ≤ log x ≤ L₂` (the note's `log(|M(x)|/√x) ≤ G`, without `log 0`); and, if `G ≥ 0`, (1.4)
holds there with `c = G log L₁/L₁`. (For `G < 0` the last claim can fail; in the applications
`G > 0`.) -/
def lemma_4_4 : Prop :=
  RiemannHypothesis → ∀ (L₁ L₂ δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ) (j₀ : ℕ)
    (l : ℝ),
    Real.exp 1 < L₁ → L₁ < L₂ → Admissible42 δ J b N S σt c lam k → j₀ < J →
    Real.exp 10 ≤ 8 * Real.exp (L₁ / 2 - l) →
    let σ := 1 / 2 + δ
    let T₁ := 8 * Real.exp (L₁ / 2 - l)
    let T₂ := 8 * Real.exp (L₂ / 2 - l)
    let G := Real.log (Real.exp l / 6 * (1 + eta41 L₁ T₁) +
      Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) σ T₁ T₂ (N j₀) (S j₀) +
      Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂))
    ∀ x : ℝ, L₁ ≤ Real.log x → Real.log x ≤ L₂ →
      |mertens x| ≤ Real.sqrt x * Real.exp G ∧
      (0 ≤ G → |mertens x| ≤ bound (G * Real.log L₁ / L₁) x)

end MertensNote
