/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Statement
import MertensNote.Model

/-!
# The random model of §3 under QRH(7/8), and the statements of §§3–4 for Theorem 1.2

The note: "Lemma 4.4 holds under QRH(7/8), by the same proof, with `x^{7/8}` in place of `√x`,
`σ = 7/8 + δ` (`δ < 1/16`), `T = 8e^{L/8 - l}` and the quantities of Proposition 2.6", and the rest
of the argument (Proposition 3.3, Lemma 4.1) is unchanged. Here are the statements, with the
coefficients `a*_n` (`coeffAQ`) of Proposition 2.6 in place of `a_n`:

* the model `X*`, `X̃*`, `G*(λ)`, `v*_j`, `σ̃*` (as `modelX`, …, in `MertensNote/Model.lean`);
* Lemma 3.4 (i), Lemma 3.2 and Proposition 3.3 for them (`lemma_3_4_i_qrh`, `lemma_3_2_qrh`,
  `proposition_3_3_qrh`), the last under QRH(7/8) on the line `Re s = 7/8 + δ`, with
  `A*(t) = ((t + 1/2)/2π)^{κ*} e^{R*(t)}`;
* (4.2) and Lemma 4.4 (`bound_4_2_qrh`, `lemma_4_4_qrh`).

Departures from the note, besides those of the RH versions: `Admissible42Q` asks `δ ≤ 1/16`; and
`lemma_4_4_qrh` asks `L₁ ≥ 16` and `x > 0` (for `x < 0`, `x ^ (7/8 : ℝ)` is negative in Lean, while
`Real.log x = log |x|`). The note says that the proof of Lemma 4.4 carries over; it does
for `L₁ ≥ 16`, but the step "`η` decreases in `L`" needs `L₁` larger than about `8` when
`T = 8e^{L/8 - l}` (the logarithmic derivative of `η` is
`1/(L + 1) + (1/8 + 1/(L(L + 1)))/log(2T/c₁) - 1/8`). In the note's application `L₁ ≥ 85 log 10`.
-/

open Real Complex MeasureTheory ProbabilityTheory

namespace MertensNote

/-- `Y*_p(θ) = -∑_{j ≥ 1, p^j < N} a*_{p^j} cos(jθ)`. -/
noncomputable def modelYQ (N δ : ℝ) (p : ℕ) (θ : ℝ) : ℝ :=
  -∑ j ∈ powersBelow N p, coeffAQ N δ (p ^ j) * Real.cos (j * θ)

/-- `X* = -∑_{p^j<N} a*_{p^j} cos(jθ_p) = ∑_{p<N} Y*_p(θ_p)`. -/
noncomputable def modelXQ (N δ : ℝ) (θ : primesBelow N → ℝ) : ℝ :=
  ∑ p : primesBelow N, modelYQ N δ p (θ p)

/-- `X̃* = -∑_{p^j<N} p^{j/4} a*_{p^j} cos(jθ_p)`. -/
noncomputable def modelXtQ (N δ : ℝ) (θ : primesBelow N → ℝ) : ℝ :=
  -∑ p : primesBelow N, ∑ j ∈ powersBelow N p,
    ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffAQ N δ (p ^ j) * Real.cos (j * θ p)

/-- `G*(λ) = E e^{λX*}`. -/
noncomputable def modelGQ (N δ lam : ℝ) : ℝ :=
  expect N fun θ ↦ Real.exp (lam * modelXQ N δ θ)

/-- `v*_j = (1/2) ∑_{p ∈ Q, p^j < N} (a*_{p^j})²`. -/
noncomputable def modelVQ (N δ : ℝ) (Q : Finset (primesBelow N)) (j : ℕ) : ℝ :=
  1 / 2 * ∑ p ∈ Q.filter (fun p : primesBelow N ↦ j ∈ powersBelow N p), coeffAQ N δ (p ^ j) ^ 2

/-- `σ̃* = ∑_{j ≥ 1} ((1/2) ∑_{p^j < N} (a*_{p^j})² p^{j/2})^{1/2}`. -/
noncomputable def modelSigmaQ (N δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (1 / 2 *
    ∑ p ∈ Finset.univ.filter (fun p : primesBelow N ↦ j ∈ powersBelow N p),
      coeffAQ N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ))

/-- **Lemma 3.4 (i)** for the coefficients `a*_n`. -/
def lemma_3_4_i_qrh : Prop :=
  ∀ N δ : ℝ, 1 < N → 0 < δ →
    (∀ (Q : Finset (primesBelow N)) (lam : ℝ),
      expect N (fun θ ↦ Real.exp (lam * ∑ p ∈ Q, modelYQ N δ p (θ p))) ≤
        Real.exp (lam ^ 2 / 2 *
          (∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelVQ N δ Q j)) ^ 2)) ∧
    ∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXtQ N δ θ)) ≤
      Real.exp (μ ^ 2 * modelSigmaQ N δ ^ 2 / 2)

/-- **Lemma 3.2** for the coefficients `a*_n`: as `lemma_3_2`, with `X*(t)` (`dirichletXQ`). -/
def lemma_3_2_qrh : Prop :=
  ∀ N δ : ℝ, 1 < N → 0 < δ → ∀ (i : ℕ) (c t₁ : ℝ) (ω : ℝ → ℝ), 0 ≤ c →
    AntitoneOn ω (Set.Ici t₁) → (∀ t ∈ Set.Ici t₁, 0 ≤ ω t) → IntegrableOn ω (Set.Ici t₁) →
    IntegrableOn (fun t ↦ ω t * (dirichletXQ N δ t + c) ^ (2 * i)) (Set.Ici t₁) ∧
    ∫ t in Set.Ici t₁, ω t * (dirichletXQ N δ t + c) ^ (2 * i) ≤
      (∫ t in Set.Ici t₁, ω t) * expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) +
        6 * π * ω t₁ * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i))

/-- **Proposition 3.3** under QRH(7/8), on the line `Re s = 7/8 + δ`: as `proposition_3_3`, with
`A*(t) = ((t + 1/2)/2π)^{κ*} e^{R*(t)}` and the model `X*`, `X̃*`, `G*`. -/
def proposition_3_3_qrh : Prop :=
  QuasiRH (7 / 8) → ∀ N δ : ℝ, 1 < N → 0 < δ → ∀ S σt : ℝ,
    (∀ θ, modelXQ N δ θ ≤ S) → 0 ≤ σt →
    (∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXtQ N δ θ)) ≤ Real.exp (μ ^ 2 * σt ^ 2 / 2)) →
    let A : ℝ → ℝ := fun t ↦ ((t + 1 / 2) / (2 * π)) ^ kappaQ N δ * Real.exp (remainderRQ N δ t)
    ∀ (t₁ Ω : ℝ) (w : ℝ → ℝ), 0 < t₁ → (∀ t ∈ Set.Ici t₁, 0 ≤ w t) →
      IntegrableOn (fun t ↦ w t * A t) (Set.Ici t₁) → ∫ t in Set.Ici t₁, w t * A t ≤ Ω →
      (Measurable w →
        IntegrableOn (fun t ↦ w t / ‖riemannZeta (7 / 8 + δ + t * I)‖) (Set.Ici t₁) ∧
        ∫ t in Set.Ici t₁, w t / ‖riemannZeta (7 / 8 + δ + t * I)‖ ≤ Ω * Real.exp S) ∧
      (AntitoneOn (fun t ↦ w t * (t + 1 / 2) ^ kappaQ N δ) (Set.Ici t₁) →
        ∀ (k : ℕ) (c lam μ₁ μ₂ : ℝ), 1 ≤ k → 0 ≤ c → 0 < lam → 0 < μ₁ →
          μ₁ ≤ N ^ (1 / 4 : ℝ) → 0 < μ₂ → μ₂ ≤ lam * N ^ (1 / 4 : ℝ) →
          let ω₁ := w t₁ * A t₁
          let ϱ := (Real.cosh (S + c) - evenTaylor k (S + c)) / evenTaylor k (lam * (S + c))
          let bigM := modelGQ N δ 1 + Real.exp (-2 * c) * modelGQ N δ (-1) +
            Real.exp (-c) * ϱ *
              (Real.exp (lam * c) * modelGQ N δ lam + Real.exp (-lam * c) * modelGQ N δ (-lam))
          let bigE := 12 * π * Real.exp (-c) *
            ((N ^ (1 / 2 : ℝ) / μ₁ ^ 2) ^ k * Real.cosh (μ₁ * c) *
                Real.exp (μ₁ ^ 2 * σt ^ 2 / 2) +
              ϱ * (lam ^ 2 * N ^ (1 / 2 : ℝ) / μ₂ ^ 2) ^ k * Real.cosh (μ₂ * c) *
                Real.exp (μ₂ ^ 2 * σt ^ 2 / 2))
          IntegrableOn (fun t ↦ w t / ‖riemannZeta (7 / 8 + δ + t * I)‖) (Set.Ici t₁) ∧
          ∫ t in Set.Ici t₁, w t / ‖riemannZeta (7 / 8 + δ + t * I)‖ ≤ Ω * bigM + ω₁ * bigE)

/-! ## (4.2) and Lemma 4.4 under QRH(7/8) -/

/-- `M_σ = max(Z₀, (1 + 1/(2t₀))^{κ*} e^{R*(t₀) + S})` of Lemma 4.1 under QRH (`t₀ = e²`,
`Z₀ = 16.34`). -/
noncomputable def mSigma41Q (N δ S : ℝ) : ℝ :=
  max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappaQ N δ *
    Real.exp (remainderRQ N δ (Real.exp 2) + S))

/-- `Δ` of Lemma 4.1 under QRH, for `N` and `S`, with the factor `((T + 2π)/2π)^{κ*}` at `T'`. -/
noncomputable def delta41Q (x σ T T' N S : ℝ) : ℝ :=
  32 / (3 * π) + Real.exp 1 * (σ ^ 2 + kPrime41 (Real.log x) σ T) *
      ((1 + Real.log x) * x / T ^ 2) +
    kPrime41 (Real.log x) σ T / T ^ 2 * ((T' + 2 * π) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
      max (mSigma41Q N (σ - 7 / 8) S * x ^ σ)
        (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x)

/-- `A*(t) = ((t + 1/2)/2π)^{κ*} e^{R*(t)}`. -/
noncomputable def ampAQ (N δ t : ℝ) : ℝ :=
  ((t + 1 / 2) / (2 * π)) ^ kappaQ N δ * Real.exp (remainderRQ N δ t)

/-- `C = R*(e^b) + κ* log((1 + e^{-b}/2)/2π)`; then `A*(t) ≤ e^C t^{κ*}` for `t ≥ e^b`. -/
noncomputable def constCQ (N δ b : ℝ) : ℝ :=
  remainderRQ N δ (Real.exp b) + kappaQ N δ * Real.log ((1 + Real.exp (-b) / 2) / (2 * π))

/-- `𝔐` of Proposition 3.3 under QRH; `e^S` if `k = 0`. -/
noncomputable def frakMQ (N δ : ℝ) (k : ℕ) (S c lam : ℝ) : ℝ :=
  if k = 0 then Real.exp S else
    modelGQ N δ 1 + Real.exp (-2 * c) * modelGQ N δ (-1) +
      Real.exp (-c) * rho33 k S c lam *
        (Real.exp (lam * c) * modelGQ N δ lam + Real.exp (-lam * c) * modelGQ N δ (-lam))

/-- The admissible parameters, as `Admissible42`, for the model `X*`, with `δ ≤ 1/16`. -/
def Admissible42Q (δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ) : Prop :=
  0 < δ ∧ δ ≤ 1 / 16 ∧ 0 < J ∧ b 0 = 2 ∧ (∀ j, j + 1 < J → b j < b (j + 1)) ∧
    ∀ j < J, 1 < N j ∧ (∀ θ, modelXQ (N j) δ θ ≤ S j) ∧ 0 < σt j ∧
      (∀ μ : ℝ, expect (N j) (fun θ ↦ Real.exp (μ * modelXtQ (N j) δ θ)) ≤
        Real.exp (μ ^ 2 * σt j ^ 2 / 2)) ∧
      0 ≤ c j ∧ 0 < lam j ∧ (1 ≤ k j → kappaQ (N j) δ < 1)

/-- The sum `∑_j (e^{C_j} F_j 𝔐_j + ω_j 𝔈_j)` of (4.2) under QRH, as `pieceSum42`. -/
noncomputable def pieceSum42Q (δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ)
    (Abar Tbar : ℝ) : ℝ :=
  let w : ℝ → ℝ := fun t ↦ (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t
  let top := Abar * Tbar
  let hi : ℕ → ℝ := fun j ↦ if j + 1 < J then min (Real.exp (b (j + 1))) top else top
  ∑ j ∈ Finset.range J,
    if Real.exp (b j) < top then
      Real.exp (constCQ (N j) δ (b j)) *
          (∫ t in Real.exp (b j)..hi j, w t * t ^ kappaQ (N j) δ) *
          frakMQ (N j) δ (k j) (S j) (c j) (lam j) +
        w (Real.exp (b j)) * ampAQ (N j) δ (Real.exp (b j)) *
          frakE (N j) (k j) (S j) (σt j) (c j) (lam j)
    else 0

/-- **(4.2)** under QRH(7/8), with `σ = 7/8 + δ`: as `bound_4_2`. -/
def bound_4_2_qrh : Prop :=
  QuasiRH (7 / 8) → ∀ (x δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ) (j₀ : ℕ)
    (T Abar Tbar : ℝ),
    Real.exp 1 ≤ x → Admissible42Q δ J b N S σt c lam k → j₀ < J → Real.exp 10 ≤ T →
    1 + (7 / 8 + δ) / T ≤ Abar → T ≤ Tbar →
    |mertens x| ≤ 4 * x / (3 * T) * (1 + eta41 (Real.log x) T) +
      delta41Q x (7 / 8 + δ) T T (N j₀) (S j₀) +
      x ^ (7 / 8 + δ) / π * (16.34 * Real.arsinh (Real.exp 2 / (7 / 8 + δ)) +
        16.34 * Real.exp 2 * Real.sqrt ((7 / 8 + δ) ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        pieceSum42Q δ J b N S σt c lam k Abar Tbar)

/-- **Lemma 4.4** under QRH(7/8): as `lemma_4_4`, with `x^{7/8}` in place of `√x`, `σ = 7/8 + δ`,
`T_i = 8e^{L_i/8 - l}` (so that `4x/3T = (e^l/6) x^{7/8}`), `Δ₁ = e^{-7L₁/8} Δ`, and `L₁ ≥ 16`.
Then `|M(x)| ≤ x^{7/8} e^G` for `L₁ ≤ log x ≤ L₂`, and, if `G ≥ 0`, the bound of Theorem 1.2 holds
there with `c = G log L₁/L₁`. -/
def lemma_4_4_qrh : Prop :=
  QuasiRH (7 / 8) → ∀ (L₁ L₂ δ : ℝ) (J : ℕ) (b N S σt c lam : ℕ → ℝ) (k : ℕ → ℕ) (j₀ : ℕ)
    (l : ℝ),
    16 ≤ L₁ → L₁ < L₂ → Admissible42Q δ J b N S σt c lam k → j₀ < J →
    Real.exp 10 ≤ 8 * Real.exp (L₁ / 8 - l) →
    let σ := 7 / 8 + δ
    let T₁ := 8 * Real.exp (L₁ / 8 - l)
    let T₂ := 8 * Real.exp (L₂ / 8 - l)
    let G := Real.log (Real.exp l / 6 * (1 + eta41 L₁ T₁) +
      Real.exp (-(7 * L₁ / 8)) * delta41Q (Real.exp L₁) σ T₁ T₂ (N j₀) (S j₀) +
      Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q δ J b N S σt c lam k (1 + σ / T₁) T₂))
    ∀ x : ℝ, 0 < x → L₁ ≤ Real.log x → Real.log x ≤ L₂ →
      |mertens x| ≤ x ^ (7 / 8 : ℝ) * Real.exp G ∧
      (0 ≤ G → |mertens x| ≤ boundQ (G * Real.log L₁ / L₁) x)

end MertensNote
