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

end MertensNote
