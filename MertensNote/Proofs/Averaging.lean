/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.MeanValue
import MertensNote.Proofs.Elementary

/-!
# Proposition 3.3

From Proposition 2.2 (a hypothesis here), Lemma 3.1 and Lemma 3.2, as in the note: by
Proposition 2.2, `|ζ(1/2 + δ + it)|^{-1} ≤ A(t) e^{X(t)}`; by Lemma 3.1,
`e^{X(t)} ≤ 2e^{-c} ∑_{i ≤ k} (1 + ϱλ^{2i})(X(t) + c)^{2i}/(2i)!`; then Lemma 3.2 for each `i`,
with the weight `ω = wA`, which is non-increasing because `R` is decreasing.

The note's `S*` is any `S` with `X ≤ S` everywhere; Lemma 3.1 needs `S ≥ 0`, which holds because
`E X = 0` (`expect_modelX_eq_zero`).
-/

open Real MeasureTheory ProbabilityTheory
open Complex (I)

namespace MertensNote

section Model

variable {N : ℝ}

lemma integrable_comp_of_abs_le {Y : (primesBelow N → ℝ) → ℝ} (hY : Continuous Y) {B : ℝ}
    (hB : ∀ θ, |Y θ| ≤ B) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun θ ↦ f (Y θ)) (modelMeasure N) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.mono' (integrable_const C) (hf.comp hY).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ hC _ (abs_le.1 (hB θ)))

lemma continuous_modelX (N δ : ℝ) : Continuous (modelX N δ) := by
  unfold modelX modelY
  fun_prop

lemma continuous_modelXt (N δ : ℝ) : Continuous (modelXt N δ) := by
  unfold modelXt
  fun_prop

lemma exists_abs_modelX_le (N δ : ℝ) : ∃ B, ∀ θ, |modelX N δ θ| ≤ B := by
  refine ⟨∑ p : primesBelow N, ∑ j ∈ powersBelow N p, |coeffA N δ ((p : ℕ) ^ j)|, fun θ ↦ ?_⟩
  unfold modelX modelY
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma exists_abs_modelXt_le (N δ : ℝ) : ∃ B, ∀ θ, |modelXt N δ θ| ≤ B := by
  refine ⟨∑ p : primesBelow N, ∑ j ∈ powersBelow N p,
    |((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffA N δ ((p : ℕ) ^ j)|, fun θ ↦ ?_⟩
  unfold modelXt
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma integrable_comp_modelX (N δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun θ ↦ f (modelX N δ θ)) (modelMeasure N) :=
  integrable_comp_of_abs_le (continuous_modelX N δ) (exists_abs_modelX_le N δ).choose_spec hf

lemma integrable_comp_modelXt (N δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun θ ↦ f (modelXt N δ θ)) (modelMeasure N) :=
  integrable_comp_of_abs_le (continuous_modelXt N δ) (exists_abs_modelXt_le N δ).choose_spec hf

lemma integral_cos_nat_mul {j : ℕ} (hj : j ≠ 0) :
    ∫ x in (0 : ℝ)..2 * π, Real.cos (j * x) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) (by exact_mod_cast hj),
    integral_cos, show (j : ℝ) * (2 * π) = ((2 * j : ℕ) : ℝ) * π by push_cast; ring,
    Real.sin_nat_mul_pi]
  simp

/-- `E X = 0`. -/
lemma expect_modelX_eq_zero (N δ : ℝ) : expect N (modelX N δ) = 0 := by
  have hY : ∀ p : primesBelow N,
      Integrable (fun θ : primesBelow N → ℝ ↦ modelY N δ p (θ p)) (modelMeasure N) := by
    intro p
    refine Integrable.mono' (integrable_const (∑ j ∈ powersBelow N p, |coeffA N δ ((p : ℕ) ^ j)|))
      ((by unfold modelY; fun_prop : Continuous fun θ : primesBelow N → ℝ ↦
        modelY N δ p (θ p)).aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
    unfold modelY
    rw [Real.norm_eq_abs, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold expect modelX
  rw [integral_finsetSum _ fun p _ ↦ hY p]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h := expect_prod N {p} (fun q x ↦ modelY N δ q x)
  simp only [Finset.prod_singleton] at h
  unfold expect at h
  rw [h, integral_uniform]
  unfold modelY
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun (j : ℕ) _ ↦
    (by fun_prop : Continuous fun x : ℝ ↦
      coeffA N δ ((p : ℕ) ^ j) * Real.cos (j * x)).intervalIntegrable _ _]
  rw [Finset.sum_eq_zero fun j hj ↦ ?_]
  · simp
  · rw [intervalIntegral.integral_const_mul,
      integral_cos_nat_mul (by have := (Finset.mem_filter.1 hj).2.1; omega), mul_zero]

/-- `S ≥ 0` when `X ≤ S` everywhere, since `E X = 0`. -/
lemma nonneg_of_modelX_le {δ S : ℝ} (hS : ∀ θ, modelX N δ θ ≤ S) : 0 ≤ S := by
  have h := integral_mono (integrable_comp_modelX N δ continuous_id) (integrable_const S) hS
  simp only [id, integral_const, probReal_univ, one_smul] at h
  have h0 := expect_modelX_eq_zero N δ
  unfold expect at h0
  linarith

/-- `E cosh(ν(X + c)) = (e^{νc} G(ν) + e^{-νc} G(-ν))/2`. -/
lemma expect_cosh_modelX (N δ ν c : ℝ) :
    expect N (fun θ ↦ Real.cosh (ν * (modelX N δ θ + c))) =
      (Real.exp (ν * c) * modelG N δ ν + Real.exp (-ν * c) * modelG N δ (-ν)) / 2 := by
  have h : (fun θ ↦ Real.cosh (ν * (modelX N δ θ + c))) = fun θ ↦
      (Real.exp (ν * c) * Real.exp (ν * modelX N δ θ) +
        Real.exp (-ν * c) * Real.exp (-ν * modelX N δ θ)) / 2 := by
    funext θ
    rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  unfold modelG expect
  rw [h, integral_div, integral_add, integral_const_mul, integral_const_mul]
  · exact (integrable_comp_modelX N δ (by fun_prop : Continuous fun x ↦ Real.exp (ν * x))).const_mul _
  · exact (integrable_comp_modelX N δ (by fun_prop : Continuous fun x ↦ Real.exp (-ν * x))).const_mul _

/-- `E cosh(μ(X̃ - c)) ≤ cosh(μc) e^{μ²σ̃²/2}`. -/
lemma expect_cosh_modelXt_le {δ σt : ℝ}
    (hσ : ∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXt N δ θ)) ≤ Real.exp (μ ^ 2 * σt ^ 2 / 2))
    (μ c : ℝ) :
    expect N (fun θ ↦ Real.cosh (μ * (modelXt N δ θ - c))) ≤
      Real.cosh (μ * c) * Real.exp (μ ^ 2 * σt ^ 2 / 2) := by
  have h : (fun θ ↦ Real.cosh (μ * (modelXt N δ θ - c))) = fun θ ↦
      (Real.exp (-μ * c) * Real.exp (μ * modelXt N δ θ) +
        Real.exp (μ * c) * Real.exp (-μ * modelXt N δ θ)) / 2 := by
    funext θ
    rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  unfold expect
  rw [h, integral_div, integral_add, integral_const_mul, integral_const_mul]
  · have h1 := hσ μ
    have h2 := hσ (-μ)
    unfold expect at h1 h2
    rw [neg_sq] at h2
    rw [Real.cosh_eq]
    have e1 := Real.exp_pos (-μ * c)
    have e2 := Real.exp_pos (μ * c)
    have : Real.exp (-μ * c) * ∫ θ, Real.exp (μ * modelXt N δ θ) ∂modelMeasure N +
        Real.exp (μ * c) * ∫ θ, Real.exp (-μ * modelXt N δ θ) ∂modelMeasure N ≤
        (Real.exp (-μ * c) + Real.exp (μ * c)) * Real.exp (μ ^ 2 * σt ^ 2 / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 e1.le, mul_le_mul_of_nonneg_left h2 e2.le]
    rw [show -(μ * c) = -μ * c by ring]
    linarith
  · exact (integrable_comp_modelXt N δ (by fun_prop : Continuous fun x ↦ Real.exp (μ * x))).const_mul _
  · exact (integrable_comp_modelXt N δ (by fun_prop : Continuous fun x ↦ Real.exp (-μ * x))).const_mul _

end Model

/-! ## Polynomial bounds -/

section Polynomials

lemma evenTaylor_le_cosh (k : ℕ) (y : ℝ) : evenTaylor k y ≤ Real.cosh y := by
  have h : 0 ≤ Real.cosh y - evenTaylor k y :=
    (hasSum_cosh_sub_evenTaylor k y).nonneg fun i ↦
      div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  linarith

/-- `P_k(y) + ϱ P_k(λy) = ∑_{i ≤ k} (1 + ϱλ^{2i})/(2i)! y^{2i}`. -/
lemma evenTaylor_add_mul (k : ℕ) (ϱ lam y : ℝ) :
    evenTaylor k y + ϱ * evenTaylor k (lam * y) =
      ∑ i ∈ Finset.range (k + 1), (1 + ϱ * lam ^ (2 * i)) / (2 * i).factorial * y ^ (2 * i) := by
  unfold evenTaylor
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow]
  ring

/-- For `0 < μ ≤ νN^{1/4}`: `∑_{i ≤ k} ν^{2i} N^{i/2} y^{2i}/(2i)! ≤ (ν²N^{1/2}/μ²)^k cosh(μy)`. -/
lemma sum_le_cosh {N ν μ : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hμν : μ ≤ ν * N ^ (1 / 4 : ℝ)) (k : ℕ)
    (y : ℝ) :
    ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) * y ^ (2 * i) / (2 * i).factorial ≤
      (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * Real.cosh (μ * y) := by
  have hN4 : (N ^ (1 / 4 : ℝ)) ^ 2 = N ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hq : 1 ≤ ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul, ← hN4, ← mul_pow]
    exact pow_le_pow_left₀ hμ.le hμν 2
  have hq0 : 0 ≤ ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2 := zero_le_one.trans hq
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ν ^ (2 * i) * N ^ ((i : ℝ) / 2) * y ^ (2 * i) / (2 * i).factorial ≤
        (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * ((μ * y) ^ (2 * i) / (2 * i).factorial) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ν ^ (2 * i) * N ^ ((i : ℝ) / 2) =
        (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ i * μ ^ (2 * i) := by
      have : N ^ ((i : ℝ) / 2) = (N ^ (1 / 2 : ℝ)) ^ i := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        ring_nf
      rw [this, div_pow, mul_pow, ← pow_mul, ← pow_mul, div_mul_cancel₀ _ (by positivity)]
    have h2 := pow_le_pow_right₀ hq hik
    have h3 : 0 ≤ μ ^ (2 * i) * y ^ (2 * i) / (2 * i).factorial := by
      refine div_nonneg ?_ (by positivity)
      rw [← mul_pow, pow_mul]
      positivity
    rw [h1, mul_pow]
    calc (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ i * μ ^ (2 * i) * y ^ (2 * i) / (2 * i).factorial
        = (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ i * (μ ^ (2 * i) * y ^ (2 * i) / (2 * i).factorial) := by
          ring
      _ ≤ (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * (μ ^ (2 * i) * y ^ (2 * i) / (2 * i).factorial) :=
          mul_le_mul_of_nonneg_right h2 h3
  calc _ ≤ ∑ i ∈ Finset.range (k + 1),
        (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * ((μ * y) ^ (2 * i) / (2 * i).factorial) :=
        Finset.sum_le_sum hterm
    _ = (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * evenTaylor k (μ * y) := by
        rw [← Finset.mul_sum]
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (evenTaylor_le_cosh k _) (pow_nonneg hq0 k)

/-- For `0 < μ ≤ νN^{1/4}`: `∑_{i ≤ k} ν^{2i} N^{i/2} E(X̃ - c)^{2i}/(2i)!
≤ (ν²N^{1/2}/μ²)^k cosh(μc) e^{μ²σ̃²/2}`. -/
lemma sum_expect_le {N δ σt ν μ : ℝ} (hN : 0 < N)
    (hσ : ∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXt N δ θ)) ≤ Real.exp (μ ^ 2 * σt ^ 2 / 2))
    (hμ : 0 < μ) (hμν : μ ≤ ν * N ^ (1 / 4 : ℝ)) (k : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) / (2 * i).factorial ≤
      (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * Real.cosh (μ * c) * Real.exp (μ ^ 2 * σt ^ 2 / 2) := by
  have hq0 : 0 ≤ (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k := by positivity
  have hsum : ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) / (2 * i).factorial =
      expect N (fun θ ↦ ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        (modelXt N δ θ - c) ^ (2 * i) / (2 * i).factorial) := by
    unfold expect
    rw [integral_finsetSum _ fun i _ ↦ ((integrable_comp_modelXt N δ
      (by fun_prop : Continuous fun x ↦ (x - c) ^ (2 * i))).const_mul _).div_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_div, integral_const_mul]
  rw [hsum]
  calc expect N (fun θ ↦ ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        (modelXt N δ θ - c) ^ (2 * i) / (2 * i).factorial)
      ≤ expect N (fun θ ↦ (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k *
          Real.cosh (μ * (modelXt N δ θ - c))) := by
        unfold expect
        refine integral_mono (integrable_finsetSum _ fun i _ ↦ ((integrable_comp_modelXt N δ
          (by fun_prop : Continuous fun x ↦ (x - c) ^ (2 * i))).const_mul _).div_const _)
          ((integrable_comp_modelXt N δ
            (by fun_prop : Continuous fun x ↦ Real.cosh (μ * (x - c)))).const_mul _) fun θ ↦ ?_
        exact sum_le_cosh hN hμ hμν k _
    _ = (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k *
          expect N (fun θ ↦ Real.cosh (μ * (modelXt N δ θ - c))) := by
        unfold expect
        rw [integral_const_mul]
    _ ≤ (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * (Real.cosh (μ * c) * Real.exp (μ ^ 2 * σt ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (expect_cosh_modelXt_le hσ μ c) hq0
    _ = _ := by ring

end Polynomials

/-! ## Proposition 3.3 -/

lemma inv_norm_zeta_le (h22 : proposition_2_2) (hRH : RiemannHypothesis) {N δ : ℝ} (hN : 1 < N)
    (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) :
    1 / ‖riemannZeta (1 / 2 + δ + t * I)‖ ≤
      ((t + 1 / 2) / (2 * π)) ^ kappa N δ * Real.exp (remainderR N δ t) *
        Real.exp (dirichletX N δ t) := by
  have h := h22 hRH N δ hN hδ t ht
  have hpos : 0 < (t + 1 / 2) / (2 * π) := by positivity
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add, mul_comm (Real.log _)]
  rcases (one_div_nonneg.2 (norm_nonneg (riemannZeta (1 / 2 + δ + t * I)))).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (Real.exp_pos _).le
  · calc 1 / ‖riemannZeta (1 / 2 + δ + t * I)‖
        = Real.exp (Real.log (1 / ‖riemannZeta (1 / 2 + δ + t * I)‖)) := (Real.exp_log h0).symm
      _ ≤ _ := Real.exp_le_exp.2 h

lemma weightJ_nonneg (N : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : ℝ) : 0 ≤ weightJ N δ β := by
  unfold weightJ
  exact setIntegral_nonneg measurableSet_Ioi fun a ha ↦
    div_nonneg (Real.rpow_nonneg (hδ.trans (le_of_lt ha)) _) (sq_nonneg _)

/-- `R` is decreasing on `(0, ∞)`. -/
lemma remainderR_antitoneOn (N : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    AntitoneOn (remainderR N δ) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha' : 0 < a := ha
  unfold remainderR
  have h1 : weightJ N δ (1 / 2) / Real.sqrt (2 * b + 1) ≤
      weightJ N δ (1 / 2) / Real.sqrt (2 * a + 1) :=
    div_le_div_of_nonneg_left (weightJ_nonneg N hδ _) (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have h2 : 2 * Real.cosh (Real.log N / 4) ^ 2 * weightJ N δ 1 / b ^ 2 ≤
      2 * Real.cosh (Real.log N / 4) ^ 2 * weightJ N δ 1 / a ^ 2 :=
    div_le_div_of_nonneg_left (by have := weightJ_nonneg N hδ 1; positivity) (by positivity)
      (pow_le_pow_left₀ ha'.le hab 2)
  linarith

/-- **Proposition 3.3**, from Proposition 2.2. -/
theorem proof_proposition_3_3 (h22 : proposition_2_2) : proposition_3_3 := by
  intro hRH N δ hN hδ S σt hS hσ0 hσ A t₁ Ω w ht₁ hw0 hωi hΩ
  have hS0 : 0 ≤ S := nonneg_of_modelX_le hS
  have hXS : ∀ t, dirichletX N δ t ≤ S := fun t ↦ by
    rw [dirichletX_eq_modelX]
    exact hS _
  have hXc : Continuous (dirichletX N δ) := by
    unfold dirichletX
    fun_prop
  have hApos : ∀ t, 0 < t → 0 < A t := fun t ht ↦ by
    show 0 < ((t + 1 / 2) / (2 * π)) ^ kappa N δ * Real.exp (remainderR N δ t)
    have : 0 < (t + 1 / 2) / (2 * π) := by positivity
    positivity
  have hω0 : ∀ t ∈ Set.Ici t₁, 0 ≤ w t * A t := fun t ht ↦
    mul_nonneg (hw0 t ht) (hApos t (lt_of_lt_of_le ht₁ ht)).le
  have hzeta : ∀ t ∈ Set.Ici t₁, w t / ‖riemannZeta (1 / 2 + δ + t * I)‖ ≤
      w t * A t * Real.exp (dirichletX N δ t) := by
    intro t ht
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_norm_zeta_le h22 hRH hN hδ (lt_of_lt_of_le ht₁ ht))
      (hw0 t ht)
  have hzetaS : ∀ t ∈ Set.Ici t₁, w t / ‖riemannZeta (1 / 2 + δ + t * I)‖ ≤
      w t * A t * Real.exp S := fun t ht ↦
    (hzeta t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hXS t)) (hω0 t ht))
  have hzc : ContinuousOn (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + δ + t * I)‖) (Set.Ici t₁) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht₁ ht
    have hne : (1 / 2 + δ + t * I : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hg : ContinuousAt (fun t : ℝ ↦ (1 / 2 + δ + t * I : ℂ)) t := by fun_prop
    have hf : ContinuousAt riemannZeta (1 / 2 + δ + t * I) :=
      (differentiableAt_riemannZeta hne).continuousAt
    exact (hf.comp_of_eq hg rfl).norm.continuousWithinAt
  have hint_of : AEMeasurable w (volume.restrict (Set.Ici t₁)) →
      IntegrableOn (fun t ↦ w t / ‖riemannZeta (1 / 2 + δ + t * I)‖) (Set.Ici t₁) := by
    intro hwm
    refine Integrable.mono' (hωi.mul_const (Real.exp S))
      (hwm.div (hzc.aestronglyMeasurable measurableSet_Ici).aemeasurable).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw0 t ht) (norm_nonneg _))]
    exact hzetaS t ht
  refine ⟨fun hwm ↦ ⟨hint_of hwm.aemeasurable, ?_⟩,
    fun hanti k c lam μ₁ μ₂ _ hc hlam hμ₁ hμ₁N hμ₂ hμ₂N ↦ ?_⟩
  · calc ∫ t in Set.Ici t₁, w t / ‖riemannZeta (1 / 2 + δ + t * I)‖
        ≤ ∫ t in Set.Ici t₁, w t * A t * Real.exp S :=
          setIntegral_mono_on (hint_of hwm.aemeasurable) (hωi.mul_const _) measurableSet_Ici hzetaS
      _ = (∫ t in Set.Ici t₁, w t * A t) * Real.exp S := integral_mul_const _ _
      _ ≤ Ω * Real.exp S := mul_le_mul_of_nonneg_right hΩ (Real.exp_pos _).le
  intro ω₁ ϱ bigM bigE
  -- `w` is measurable, since `w(t)(t + 1/2)^κ` is monotone
  have hwm : AEMeasurable w (volume.restrict (Set.Ici t₁)) := by
    have h1 : AEMeasurable (fun t ↦ w t * (t + 1 / 2) ^ kappa N δ)
        (volume.restrict (Set.Ici t₁)) :=
      aemeasurable_restrict_of_antitoneOn measurableSet_Ici hanti
    have h2 : AEMeasurable (fun t : ℝ ↦ ((t + 1 / 2) ^ kappa N δ)⁻¹)
        (volume.restrict (Set.Ici t₁)) :=
      ((measurable_id.add_const _).pow_const _).inv.aemeasurable
    refine (h1.mul h2).congr ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_)
    have : 0 < (t + 1 / 2) ^ kappa N δ :=
      Real.rpow_pos_of_pos (by linarith [lt_of_lt_of_le ht₁ ht]) _
    simp only [Pi.mul_apply]
    exact mul_inv_cancel_right₀ this.ne' _
  refine ⟨hint_of hwm, ?_⟩
  -- `ω = wA` is non-increasing, since `R` is decreasing
  have hAeq : ∀ t, 0 < t → w t * A t =
      w t * (t + 1 / 2) ^ kappa N δ * ((2 * π) ^ kappa N δ)⁻¹ * Real.exp (remainderR N δ t) := by
    intro t ht
    show w t * (((t + 1 / 2) / (2 * π)) ^ kappa N δ * Real.exp (remainderR N δ t)) = _
    rw [Real.div_rpow (by linarith) (by positivity)]
    ring
  have hanti' : AntitoneOn (fun t ↦ w t * A t) (Set.Ici t₁) := by
    intro a ha b hb hab
    have hapos : 0 < a := lt_of_lt_of_le ht₁ ha
    have hbpos : 0 < b := lt_of_lt_of_le ht₁ hb
    show w b * A b ≤ w a * A a
    rw [hAeq a hapos, hAeq b hbpos]
    have h1 : w b * (b + 1 / 2) ^ kappa N δ ≤ w a * (a + 1 / 2) ^ kappa N δ := hanti ha hb hab
    have h3 : Real.exp (remainderR N δ b) ≤ Real.exp (remainderR N δ a) :=
      Real.exp_le_exp.2 (remainderR_antitoneOn N hδ.le hapos hbpos hab)
    have h4 : 0 ≤ w a * (a + 1 / 2) ^ kappa N δ := mul_nonneg (hw0 a ha) (by positivity)
    have h5 : 0 < ((2 * π) ^ kappa N δ)⁻¹ := by positivity
    calc w b * (b + 1 / 2) ^ kappa N δ * ((2 * π) ^ kappa N δ)⁻¹ * Real.exp (remainderR N δ b)
        ≤ w a * (a + 1 / 2) ^ kappa N δ * ((2 * π) ^ kappa N δ)⁻¹ *
            Real.exp (remainderR N δ b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h5.le) (Real.exp_pos _).le
      _ ≤ w a * (a + 1 / 2) ^ kappa N δ * ((2 * π) ^ kappa N δ)⁻¹ *
            Real.exp (remainderR N δ a) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 h5.le)
  -- Lemma 3.2, for each `i`
  have h32 : ∀ i : ℕ,
      IntegrableOn (fun t ↦ w t * A t * (dirichletX N δ t + c) ^ (2 * i)) (Set.Ici t₁) ∧
      ∫ t in Set.Ici t₁, w t * A t * (dirichletX N δ t + c) ^ (2 * i) ≤
        (∫ t in Set.Ici t₁, w t * A t) * expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) +
          6 * π * ω₁ * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) :=
    fun i ↦ proof_lemma_3_2 N δ hN hδ i c t₁ (fun t ↦ w t * A t) hc hanti' hω0 hωi
  -- Lemma 3.1
  have hP0 : ∀ z, 0 < evenTaylor k z := fun z ↦ lt_of_lt_of_le one_pos (one_le_evenTaylor k z)
  have hϱ0 : 0 ≤ ϱ := div_nonneg (sub_nonneg.2 (evenTaylor_le_cosh k _)) (hP0 _).le
  have hcoef0 : ∀ i : ℕ, 0 ≤ (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) := fun i ↦
    div_nonneg (by have := pow_pos hlam (2 * i); nlinarith) (by positivity)
  have hexp : ∀ t, Real.exp (dirichletX N δ t) ≤ 2 * Real.exp (-c) *
      ∑ i ∈ Finset.range (k + 1),
        (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) * (dirichletX N δ t + c) ^ (2 * i) := by
    intro t
    rw [← evenTaylor_add_mul]
    exact proof_lemma_3_1 k S c lam hS0 hc hlam _ (hXS t)
  have hΩ0 : 0 ≤ Ω := le_trans (setIntegral_nonneg measurableSet_Ici hω0) hΩ
  have hω₁0 : 0 ≤ ω₁ := hω0 t₁ (Set.mem_Ici.2 le_rfl)
  have hωexp : IntegrableOn (fun t ↦ w t * A t * Real.exp (dirichletX N δ t)) (Set.Ici t₁) :=
    hωi.mul_bdd (c := Real.exp S) hXc.rexp.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (hXS t))
  have hsumint : ∀ i ∈ Finset.range (k + 1), Integrable (fun t ↦ 2 * Real.exp (-c) *
      ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
        (w t * A t * (dirichletX N δ t + c) ^ (2 * i))) (volume.restrict (Set.Ici t₁)) :=
    fun i _ ↦ (h32 i).1.const_mul _
  -- the first part of `𝔐`
  have hboundA : 2 * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
      (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
        expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) ≤ bigM := by
    have hlin : ∑ i ∈ Finset.range (k + 1), (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
          expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) =
        expect N (fun θ ↦ evenTaylor k (modelX N δ θ + c) +
          ϱ * evenTaylor k (lam * (modelX N δ θ + c))) := by
      unfold expect
      simp_rw [evenTaylor_add_mul]
      rw [integral_finsetSum _ fun i _ ↦ (integrable_comp_modelX N δ
        (by fun_prop : Continuous fun x ↦ (x + c) ^ (2 * i))).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
    have hmono : expect N (fun θ ↦ evenTaylor k (modelX N δ θ + c) +
          ϱ * evenTaylor k (lam * (modelX N δ θ + c))) ≤
        expect N (fun θ ↦ Real.cosh (1 * (modelX N δ θ + c)) +
          ϱ * Real.cosh (lam * (modelX N δ θ + c))) := by
      unfold expect
      refine integral_mono ?_ ?_ fun θ ↦ ?_
      · exact integrable_comp_modelX N δ (by unfold evenTaylor; fun_prop :
          Continuous fun x ↦ evenTaylor k (x + c) + ϱ * evenTaylor k (lam * (x + c)))
      · exact integrable_comp_modelX N δ (by fun_prop :
          Continuous fun x ↦ Real.cosh (1 * (x + c)) + ϱ * Real.cosh (lam * (x + c)))
      · simp only
        rw [one_mul]
        exact add_le_add (evenTaylor_le_cosh k _)
          (mul_le_mul_of_nonneg_left (evenTaylor_le_cosh k _) hϱ0)
    have hcosh : expect N (fun θ ↦ Real.cosh (1 * (modelX N δ θ + c)) +
          ϱ * Real.cosh (lam * (modelX N δ θ + c))) =
        (Real.exp (1 * c) * modelG N δ 1 + Real.exp (-1 * c) * modelG N δ (-1)) / 2 +
          ϱ * ((Real.exp (lam * c) * modelG N δ lam + Real.exp (-lam * c) * modelG N δ (-lam)) /
            2) := by
      rw [← expect_cosh_modelX, ← expect_cosh_modelX]
      unfold expect
      rw [integral_add, integral_const_mul]
      · exact integrable_comp_modelX N δ (by fun_prop : Continuous fun x ↦ Real.cosh (1 * (x + c)))
      · exact (integrable_comp_modelX N δ
          (by fun_prop : Continuous fun x ↦ Real.cosh (lam * (x + c)))).const_mul _
    rw [hlin]
    refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (le_of_eq ?_)
    rw [hcosh]
    have e1 : Real.exp (-c) * Real.exp (1 * c) = 1 := by
      rw [← Real.exp_add]
      simp
    have e2 : Real.exp (-c) * Real.exp (-1 * c) = Real.exp (-2 * c) := by
      rw [← Real.exp_add]
      ring_nf
    show _ = modelG N δ 1 + Real.exp (-2 * c) * modelG N δ (-1) +
      Real.exp (-c) * ϱ * (Real.exp (lam * c) * modelG N δ lam + Real.exp (-lam * c) * modelG N δ (-lam))
    linear_combination (modelG N δ 1) * e1 + (modelG N δ (-1)) * e2
  -- the part of `𝔈`
  have hboundB : 12 * π * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
      (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
        (N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i))) ≤ bigE := by
    have hsplit : ∑ i ∈ Finset.range (k + 1), (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
          (N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i))) =
        ∑ i ∈ Finset.range (k + 1), (1 : ℝ) ^ (2 * i) * N ^ ((i : ℝ) / 2) *
            expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) / (2 * i).factorial +
          ϱ * ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * N ^ ((i : ℝ) / 2) *
            expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) / (2 * i).factorial := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow]
      ring
    have h1 := sum_expect_le (ν := 1) (μ := μ₁) (by linarith : (0 : ℝ) < N) hσ hμ₁
      (by rw [one_mul]; exact hμ₁N) k c
    have h2 := sum_expect_le (ν := lam) (μ := μ₂) (by linarith : (0 : ℝ) < N) hσ hμ₂ hμ₂N k c
    rw [hsplit]
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hϱ0))
      (by positivity)).trans (le_of_eq ?_)
    show _ = 12 * π * Real.exp (-c) *
      ((N ^ (1 / 2 : ℝ) / μ₁ ^ 2) ^ k * Real.cosh (μ₁ * c) * Real.exp (μ₁ ^ 2 * σt ^ 2 / 2) +
        ϱ * (lam ^ 2 * N ^ (1 / 2 : ℝ) / μ₂ ^ 2) ^ k * Real.cosh (μ₂ * c) *
          Real.exp (μ₂ ^ 2 * σt ^ 2 / 2))
    rw [one_pow, one_mul]
    ring
  -- the chain of inequalities
  calc ∫ t in Set.Ici t₁, w t / ‖riemannZeta (1 / 2 + δ + t * I)‖
      ≤ ∫ t in Set.Ici t₁, w t * A t * Real.exp (dirichletX N δ t) :=
        setIntegral_mono_on (hint_of hwm) hωexp measurableSet_Ici hzeta
    _ ≤ ∫ t in Set.Ici t₁, ∑ i ∈ Finset.range (k + 1), 2 * Real.exp (-c) *
          ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
            (w t * A t * (dirichletX N δ t + c) ^ (2 * i)) := by
        refine setIntegral_mono_on hωexp (integrable_finsetSum _ hsumint) measurableSet_Ici
          fun t ht ↦ ?_
        refine (mul_le_mul_of_nonneg_left (hexp t) (hω0 t ht)).trans (le_of_eq ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ∑ i ∈ Finset.range (k + 1), 2 * Real.exp (-c) *
          ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
            ∫ t in Set.Ici t₁, w t * A t * (dirichletX N δ t + c) ^ (2 * i) := by
        rw [integral_finsetSum _ hsumint]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), 2 * Real.exp (-c) *
          ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
            (Ω * expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) +
              6 * π * ω₁ * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i))) := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hcoef0 i))
        have hEi : 0 ≤ expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) :=
          integral_nonneg fun θ ↦ by
            rw [pow_mul]
            exact pow_nonneg (sq_nonneg _) _
        have := (h32 i).2
        nlinarith [mul_le_mul_of_nonneg_right hΩ hEi]
    _ = Ω * (2 * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
          (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
            expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i))) +
        ω₁ * (12 * π * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
          (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
            (N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)))) := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ Ω * bigM + ω₁ * bigE :=
        add_le_add (mul_le_mul_of_nonneg_left hboundA hΩ0) (mul_le_mul_of_nonneg_left hboundB hω₁0)

end MertensNote
