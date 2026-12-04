/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.MeanValueQ
import MertensNote.Proofs.Averaging

/-!
# Proposition 3.3 under QRH(7/8)

The proof of `MertensNote/Proofs/Averaging.lean`, on the line `Re s = 7/8 + δ`: by Proposition 2.6,
`|ζ(7/8 + δ + it)|^{-1} ≤ A*(t) e^{X*(t)}`; by Lemma 3.1,
`e^{X*(t)} ≤ 2e^{-c} ∑_{i ≤ k} (1 + ϱλ^{2i})(X*(t) + c)^{2i}/(2i)!`; then Lemma 3.2 for each `i`,
with the weight `ω = wA*`, which is non-increasing because `R*` is decreasing.
-/

open Real MeasureTheory ProbabilityTheory
open Complex (I)

namespace MertensNote

open QRH (inv_norm_zeta_le_Q remainderRQ_antitoneOn)


section Model

variable {N : ℝ}

lemma continuous_modelXQ (N δ : ℝ) : Continuous (modelXQ N δ) := by
  unfold modelXQ modelYQ
  fun_prop

lemma continuous_modelXtQ (N δ : ℝ) : Continuous (modelXtQ N δ) := by
  unfold modelXtQ
  fun_prop

lemma exists_abs_modelXQ_le (N δ : ℝ) : ∃ B, ∀ θ, |modelXQ N δ θ| ≤ B := by
  refine ⟨∑ p : primesBelow N, ∑ j ∈ powersBelow N p, |coeffAQ N δ ((p : ℕ) ^ j)|, fun θ ↦ ?_⟩
  unfold modelXQ modelYQ
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma exists_abs_modelXtQ_le (N δ : ℝ) : ∃ B, ∀ θ, |modelXtQ N δ θ| ≤ B := by
  refine ⟨∑ p : primesBelow N, ∑ j ∈ powersBelow N p,
    |((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffAQ N δ ((p : ℕ) ^ j)|, fun θ ↦ ?_⟩
  unfold modelXtQ
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma integrable_comp_modelXQ (N δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun θ ↦ f (modelXQ N δ θ)) (modelMeasure N) :=
  integrable_comp_of_abs_le (continuous_modelXQ N δ) (exists_abs_modelXQ_le N δ).choose_spec hf

lemma integrable_comp_modelXtQ (N δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun θ ↦ f (modelXtQ N δ θ)) (modelMeasure N) :=
  integrable_comp_of_abs_le (continuous_modelXtQ N δ) (exists_abs_modelXtQ_le N δ).choose_spec hf

/-- `E X = 0`. -/
lemma expect_modelXQ_eq_zero (N δ : ℝ) : expect N (modelXQ N δ) = 0 := by
  have hY : ∀ p : primesBelow N,
      Integrable (fun θ : primesBelow N → ℝ ↦ modelYQ N δ p (θ p)) (modelMeasure N) := by
    intro p
    refine Integrable.mono' (integrable_const (∑ j ∈ powersBelow N p, |coeffAQ N δ ((p : ℕ) ^ j)|))
      ((by unfold modelYQ; fun_prop : Continuous fun θ : primesBelow N → ℝ ↦
        modelYQ N δ p (θ p)).aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
    unfold modelYQ
    rw [Real.norm_eq_abs, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold expect modelXQ
  rw [integral_finsetSum _ fun p _ ↦ hY p]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h := expect_prod N {p} (fun q x ↦ modelYQ N δ q x)
  simp only [Finset.prod_singleton] at h
  unfold expect at h
  rw [h, integral_uniform]
  unfold modelYQ
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun (j : ℕ) _ ↦
    (by fun_prop : Continuous fun x : ℝ ↦
      coeffAQ N δ ((p : ℕ) ^ j) * Real.cos (j * x)).intervalIntegrable _ _]
  rw [Finset.sum_eq_zero fun j hj ↦ ?_]
  · simp
  · rw [intervalIntegral.integral_const_mul,
      integral_cos_nat_mul (by have := (Finset.mem_filter.1 hj).2.1; omega), mul_zero]

/-- `S ≥ 0` when `X ≤ S` everywhere, since `E X = 0`. -/
lemma nonneg_of_modelXQ_le {δ S : ℝ} (hS : ∀ θ, modelXQ N δ θ ≤ S) : 0 ≤ S := by
  have h := integral_mono (integrable_comp_modelXQ N δ continuous_id) (integrable_const S) hS
  simp only [id, integral_const, probReal_univ, one_smul] at h
  have h0 := expect_modelXQ_eq_zero N δ
  unfold expect at h0
  linarith

/-- `E cosh(ν(X + c)) = (e^{νc} G(ν) + e^{-νc} G(-ν))/2`. -/
lemma expect_cosh_modelXQ (N δ ν c : ℝ) :
    expect N (fun θ ↦ Real.cosh (ν * (modelXQ N δ θ + c))) =
      (Real.exp (ν * c) * modelGQ N δ ν + Real.exp (-ν * c) * modelGQ N δ (-ν)) / 2 := by
  have h : (fun θ ↦ Real.cosh (ν * (modelXQ N δ θ + c))) = fun θ ↦
      (Real.exp (ν * c) * Real.exp (ν * modelXQ N δ θ) +
        Real.exp (-ν * c) * Real.exp (-ν * modelXQ N δ θ)) / 2 := by
    funext θ
    rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  unfold modelGQ expect
  rw [h, integral_div, integral_add, integral_const_mul, integral_const_mul]
  · exact (integrable_comp_modelXQ N δ (by fun_prop : Continuous fun x ↦ Real.exp (ν * x))).const_mul _
  · exact (integrable_comp_modelXQ N δ (by fun_prop : Continuous fun x ↦ Real.exp (-ν * x))).const_mul _

/-- `E cosh(μ(X̃ - c)) ≤ cosh(μc) e^{μ²σ̃²/2}`. -/
lemma expect_cosh_modelXtQ_le {δ σt : ℝ}
    (hσ : ∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXtQ N δ θ)) ≤ Real.exp (μ ^ 2 * σt ^ 2 / 2))
    (μ c : ℝ) :
    expect N (fun θ ↦ Real.cosh (μ * (modelXtQ N δ θ - c))) ≤
      Real.cosh (μ * c) * Real.exp (μ ^ 2 * σt ^ 2 / 2) := by
  have h : (fun θ ↦ Real.cosh (μ * (modelXtQ N δ θ - c))) = fun θ ↦
      (Real.exp (-μ * c) * Real.exp (μ * modelXtQ N δ θ) +
        Real.exp (μ * c) * Real.exp (-μ * modelXtQ N δ θ)) / 2 := by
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
    have : Real.exp (-μ * c) * ∫ θ, Real.exp (μ * modelXtQ N δ θ) ∂modelMeasure N +
        Real.exp (μ * c) * ∫ θ, Real.exp (-μ * modelXtQ N δ θ) ∂modelMeasure N ≤
        (Real.exp (-μ * c) + Real.exp (μ * c)) * Real.exp (μ ^ 2 * σt ^ 2 / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 e1.le, mul_le_mul_of_nonneg_left h2 e2.le]
    rw [show -(μ * c) = -μ * c by ring]
    linarith
  · exact (integrable_comp_modelXtQ N δ (by fun_prop : Continuous fun x ↦ Real.exp (μ * x))).const_mul _
  · exact (integrable_comp_modelXtQ N δ (by fun_prop : Continuous fun x ↦ Real.exp (-μ * x))).const_mul _

end Model

/-! ## Polynomial bounds -/

section Polynomials

/-- For `0 < μ ≤ νN^{1/4}`: `∑_{i ≤ k} ν^{2i} N^{i/2} E(X̃ - c)^{2i}/(2i)!
≤ (ν²N^{1/2}/μ²)^k cosh(μc) e^{μ²σ̃²/2}`. -/
lemma sum_expect_le_Q {N δ σt ν μ : ℝ} (hN : 0 < N)
    (hσ : ∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXtQ N δ θ)) ≤ Real.exp (μ ^ 2 * σt ^ 2 / 2))
    (hμ : 0 < μ) (hμν : μ ≤ ν * N ^ (1 / 4 : ℝ)) (k : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) / (2 * i).factorial ≤
      (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * Real.cosh (μ * c) * Real.exp (μ ^ 2 * σt ^ 2 / 2) := by
  have hq0 : 0 ≤ (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k := by positivity
  have hsum : ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) / (2 * i).factorial =
      expect N (fun θ ↦ ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        (modelXtQ N δ θ - c) ^ (2 * i) / (2 * i).factorial) := by
    unfold expect
    rw [integral_finsetSum _ fun i _ ↦ ((integrable_comp_modelXtQ N δ
      (by fun_prop : Continuous fun x ↦ (x - c) ^ (2 * i))).const_mul _).div_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_div, integral_const_mul]
  rw [hsum]
  calc expect N (fun θ ↦ ∑ i ∈ Finset.range (k + 1), ν ^ (2 * i) * N ^ ((i : ℝ) / 2) *
        (modelXtQ N δ θ - c) ^ (2 * i) / (2 * i).factorial)
      ≤ expect N (fun θ ↦ (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k *
          Real.cosh (μ * (modelXtQ N δ θ - c))) := by
        unfold expect
        refine integral_mono (integrable_finsetSum _ fun i _ ↦ ((integrable_comp_modelXtQ N δ
          (by fun_prop : Continuous fun x ↦ (x - c) ^ (2 * i))).const_mul _).div_const _)
          ((integrable_comp_modelXtQ N δ
            (by fun_prop : Continuous fun x ↦ Real.cosh (μ * (x - c)))).const_mul _) fun θ ↦ ?_
        exact sum_le_cosh hN hμ hμν k _
    _ = (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k *
          expect N (fun θ ↦ Real.cosh (μ * (modelXtQ N δ θ - c))) := by
        unfold expect
        rw [integral_const_mul]
    _ ≤ (ν ^ 2 * N ^ (1 / 2 : ℝ) / μ ^ 2) ^ k * (Real.cosh (μ * c) * Real.exp (μ ^ 2 * σt ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (expect_cosh_modelXtQ_le hσ μ c) hq0
    _ = _ := by ring

end Polynomials

/-! ## Proposition 3.3 -/

/-- **Proposition 3.3**, from Proposition 2.2. -/
theorem proof_proposition_3_3_qrh (h26 : QRH.proposition_2_6_pos) : proposition_3_3_qrh := by
  intro hQ N δ hN hδ S σt hS hσ0 hσ A t₁ Ω w ht₁ hw0 hωi hΩ
  have hS0 : 0 ≤ S := nonneg_of_modelXQ_le hS
  have hXS : ∀ t, dirichletXQ N δ t ≤ S := fun t ↦ by
    rw [dirichletXQ_eq_modelXQ]
    exact hS _
  have hXc : Continuous (dirichletXQ N δ) := by
    unfold dirichletXQ
    fun_prop
  have hApos : ∀ t, 0 < t → 0 < A t := fun t ht ↦ by
    show 0 < ((t + 1 / 2) / (2 * π)) ^ kappaQ N δ * Real.exp (remainderRQ N δ t)
    have : 0 < (t + 1 / 2) / (2 * π) := by positivity
    positivity
  have hω0 : ∀ t ∈ Set.Ici t₁, 0 ≤ w t * A t := fun t ht ↦
    mul_nonneg (hw0 t ht) (hApos t (lt_of_lt_of_le ht₁ ht)).le
  have hzeta : ∀ t ∈ Set.Ici t₁, w t / ‖riemannZeta (7 / 8 + δ + t * I)‖ ≤
      w t * A t * Real.exp (dirichletXQ N δ t) := by
    intro t ht
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_norm_zeta_le_Q h26 hQ hN hδ (lt_of_lt_of_le ht₁ ht))
      (hw0 t ht)
  have hzetaS : ∀ t ∈ Set.Ici t₁, w t / ‖riemannZeta (7 / 8 + δ + t * I)‖ ≤
      w t * A t * Real.exp S := fun t ht ↦
    (hzeta t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hXS t)) (hω0 t ht))
  have hzc : ContinuousOn (fun t : ℝ ↦ ‖riemannZeta (7 / 8 + δ + t * I)‖) (Set.Ici t₁) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht₁ ht
    have hne : (7 / 8 + δ + t * I : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hg : ContinuousAt (fun t : ℝ ↦ (7 / 8 + δ + t * I : ℂ)) t := by fun_prop
    have hf : ContinuousAt riemannZeta (7 / 8 + δ + t * I) :=
      (differentiableAt_riemannZeta hne).continuousAt
    exact (hf.comp_of_eq hg rfl).norm.continuousWithinAt
  have hint_of : AEMeasurable w (volume.restrict (Set.Ici t₁)) →
      IntegrableOn (fun t ↦ w t / ‖riemannZeta (7 / 8 + δ + t * I)‖) (Set.Ici t₁) := by
    intro hwm
    refine Integrable.mono' (hωi.mul_const (Real.exp S))
      (hwm.div (hzc.aestronglyMeasurable measurableSet_Ici).aemeasurable).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw0 t ht) (norm_nonneg _))]
    exact hzetaS t ht
  refine ⟨fun hwm ↦ ⟨hint_of hwm.aemeasurable, ?_⟩,
    fun hanti k c lam μ₁ μ₂ _ hc hlam hμ₁ hμ₁N hμ₂ hμ₂N ↦ ?_⟩
  · calc ∫ t in Set.Ici t₁, w t / ‖riemannZeta (7 / 8 + δ + t * I)‖
        ≤ ∫ t in Set.Ici t₁, w t * A t * Real.exp S :=
          setIntegral_mono_on (hint_of hwm.aemeasurable) (hωi.mul_const _) measurableSet_Ici hzetaS
      _ = (∫ t in Set.Ici t₁, w t * A t) * Real.exp S := integral_mul_const _ _
      _ ≤ Ω * Real.exp S := mul_le_mul_of_nonneg_right hΩ (Real.exp_pos _).le
  intro ω₁ ϱ bigM bigE
  -- `w` is measurable, since `w(t)(t + 1/2)^κ` is monotone
  have hwm : AEMeasurable w (volume.restrict (Set.Ici t₁)) := by
    have h1 : AEMeasurable (fun t ↦ w t * (t + 1 / 2) ^ kappaQ N δ)
        (volume.restrict (Set.Ici t₁)) :=
      aemeasurable_restrict_of_antitoneOn measurableSet_Ici hanti
    have h2 : AEMeasurable (fun t : ℝ ↦ ((t + 1 / 2) ^ kappaQ N δ)⁻¹)
        (volume.restrict (Set.Ici t₁)) :=
      ((measurable_id.add_const _).pow_const _).inv.aemeasurable
    refine (h1.mul h2).congr ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_)
    have : 0 < (t + 1 / 2) ^ kappaQ N δ :=
      Real.rpow_pos_of_pos (by linarith [lt_of_lt_of_le ht₁ ht]) _
    simp only [Pi.mul_apply]
    exact mul_inv_cancel_right₀ this.ne' _
  refine ⟨hint_of hwm, ?_⟩
  -- `ω = wA` is non-increasing, since `R` is decreasing
  have hAeq : ∀ t, 0 < t → w t * A t =
      w t * (t + 1 / 2) ^ kappaQ N δ * ((2 * π) ^ kappaQ N δ)⁻¹ * Real.exp (remainderRQ N δ t) := by
    intro t ht
    show w t * (((t + 1 / 2) / (2 * π)) ^ kappaQ N δ * Real.exp (remainderRQ N δ t)) = _
    rw [Real.div_rpow (by linarith) (by positivity)]
    ring
  have hanti' : AntitoneOn (fun t ↦ w t * A t) (Set.Ici t₁) := by
    intro a ha b hb hab
    have hapos : 0 < a := lt_of_lt_of_le ht₁ ha
    have hbpos : 0 < b := lt_of_lt_of_le ht₁ hb
    show w b * A b ≤ w a * A a
    rw [hAeq a hapos, hAeq b hbpos]
    have h1 : w b * (b + 1 / 2) ^ kappaQ N δ ≤ w a * (a + 1 / 2) ^ kappaQ N δ := hanti ha hb hab
    have h3 : Real.exp (remainderRQ N δ b) ≤ Real.exp (remainderRQ N δ a) :=
      Real.exp_le_exp.2 (remainderRQ_antitoneOn hN hδ hapos hbpos hab)
    have h4 : 0 ≤ w a * (a + 1 / 2) ^ kappaQ N δ := mul_nonneg (hw0 a ha) (by positivity)
    have h5 : 0 < ((2 * π) ^ kappaQ N δ)⁻¹ := by positivity
    calc w b * (b + 1 / 2) ^ kappaQ N δ * ((2 * π) ^ kappaQ N δ)⁻¹ * Real.exp (remainderRQ N δ b)
        ≤ w a * (a + 1 / 2) ^ kappaQ N δ * ((2 * π) ^ kappaQ N δ)⁻¹ *
            Real.exp (remainderRQ N δ b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h5.le) (Real.exp_pos _).le
      _ ≤ w a * (a + 1 / 2) ^ kappaQ N δ * ((2 * π) ^ kappaQ N δ)⁻¹ *
            Real.exp (remainderRQ N δ a) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 h5.le)
  -- Lemma 3.2, for each `i`
  have h32 : ∀ i : ℕ,
      IntegrableOn (fun t ↦ w t * A t * (dirichletXQ N δ t + c) ^ (2 * i)) (Set.Ici t₁) ∧
      ∫ t in Set.Ici t₁, w t * A t * (dirichletXQ N δ t + c) ^ (2 * i) ≤
        (∫ t in Set.Ici t₁, w t * A t) * expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) +
          6 * π * ω₁ * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) :=
    fun i ↦ proof_lemma_3_2_qrh N δ hN hδ i c t₁ (fun t ↦ w t * A t) hc hanti' hω0 hωi
  -- Lemma 3.1
  have hP0 : ∀ z, 0 < evenTaylor k z := fun z ↦ lt_of_lt_of_le one_pos (one_le_evenTaylor k z)
  have hϱ0 : 0 ≤ ϱ := div_nonneg (sub_nonneg.2 (evenTaylor_le_cosh k _)) (hP0 _).le
  have hcoef0 : ∀ i : ℕ, 0 ≤ (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) := fun i ↦
    div_nonneg (by have := pow_pos hlam (2 * i); nlinarith) (by positivity)
  have hexp : ∀ t, Real.exp (dirichletXQ N δ t) ≤ 2 * Real.exp (-c) *
      ∑ i ∈ Finset.range (k + 1),
        (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) * (dirichletXQ N δ t + c) ^ (2 * i) := by
    intro t
    rw [← evenTaylor_add_mul]
    exact proof_lemma_3_1 k S c lam hS0 hc hlam _ (hXS t)
  have hΩ0 : 0 ≤ Ω := le_trans (setIntegral_nonneg measurableSet_Ici hω0) hΩ
  have hω₁0 : 0 ≤ ω₁ := hω0 t₁ (Set.mem_Ici.2 le_rfl)
  have hωexp : IntegrableOn (fun t ↦ w t * A t * Real.exp (dirichletXQ N δ t)) (Set.Ici t₁) :=
    hωi.mul_bdd (c := Real.exp S) hXc.rexp.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (hXS t))
  have hsumint : ∀ i ∈ Finset.range (k + 1), Integrable (fun t ↦ 2 * Real.exp (-c) *
      ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
        (w t * A t * (dirichletXQ N δ t + c) ^ (2 * i))) (volume.restrict (Set.Ici t₁)) :=
    fun i _ ↦ (h32 i).1.const_mul _
  -- the first part of `𝔐`
  have hboundA : 2 * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
      (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
        expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) ≤ bigM := by
    have hlin : ∑ i ∈ Finset.range (k + 1), (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
          expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) =
        expect N (fun θ ↦ evenTaylor k (modelXQ N δ θ + c) +
          ϱ * evenTaylor k (lam * (modelXQ N δ θ + c))) := by
      unfold expect
      simp_rw [evenTaylor_add_mul]
      rw [integral_finsetSum _ fun i _ ↦ (integrable_comp_modelXQ N δ
        (by fun_prop : Continuous fun x ↦ (x + c) ^ (2 * i))).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
    have hmono : expect N (fun θ ↦ evenTaylor k (modelXQ N δ θ + c) +
          ϱ * evenTaylor k (lam * (modelXQ N δ θ + c))) ≤
        expect N (fun θ ↦ Real.cosh (1 * (modelXQ N δ θ + c)) +
          ϱ * Real.cosh (lam * (modelXQ N δ θ + c))) := by
      unfold expect
      refine integral_mono ?_ ?_ fun θ ↦ ?_
      · exact integrable_comp_modelXQ N δ (by unfold evenTaylor; fun_prop :
          Continuous fun x ↦ evenTaylor k (x + c) + ϱ * evenTaylor k (lam * (x + c)))
      · exact integrable_comp_modelXQ N δ (by fun_prop :
          Continuous fun x ↦ Real.cosh (1 * (x + c)) + ϱ * Real.cosh (lam * (x + c)))
      · simp only
        rw [one_mul]
        exact add_le_add (evenTaylor_le_cosh k _)
          (mul_le_mul_of_nonneg_left (evenTaylor_le_cosh k _) hϱ0)
    have hcosh : expect N (fun θ ↦ Real.cosh (1 * (modelXQ N δ θ + c)) +
          ϱ * Real.cosh (lam * (modelXQ N δ θ + c))) =
        (Real.exp (1 * c) * modelGQ N δ 1 + Real.exp (-1 * c) * modelGQ N δ (-1)) / 2 +
          ϱ * ((Real.exp (lam * c) * modelGQ N δ lam + Real.exp (-lam * c) * modelGQ N δ (-lam)) /
            2) := by
      rw [← expect_cosh_modelXQ, ← expect_cosh_modelXQ]
      unfold expect
      rw [integral_add, integral_const_mul]
      · exact integrable_comp_modelXQ N δ (by fun_prop : Continuous fun x ↦ Real.cosh (1 * (x + c)))
      · exact (integrable_comp_modelXQ N δ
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
    show _ = modelGQ N δ 1 + Real.exp (-2 * c) * modelGQ N δ (-1) +
      Real.exp (-c) * ϱ * (Real.exp (lam * c) * modelGQ N δ lam + Real.exp (-lam * c) * modelGQ N δ (-lam))
    linear_combination (modelGQ N δ 1) * e1 + (modelGQ N δ (-1)) * e2
  -- the part of `𝔈`
  have hboundB : 12 * π * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
      (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
        (N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i))) ≤ bigE := by
    have hsplit : ∑ i ∈ Finset.range (k + 1), (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
          (N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i))) =
        ∑ i ∈ Finset.range (k + 1), (1 : ℝ) ^ (2 * i) * N ^ ((i : ℝ) / 2) *
            expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) / (2 * i).factorial +
          ϱ * ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * N ^ ((i : ℝ) / 2) *
            expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) / (2 * i).factorial := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow]
      ring
    have h1 := sum_expect_le_Q (ν := 1) (μ := μ₁) (by linarith : (0 : ℝ) < N) hσ hμ₁
      (by rw [one_mul]; exact hμ₁N) k c
    have h2 := sum_expect_le_Q (ν := lam) (μ := μ₂) (by linarith : (0 : ℝ) < N) hσ hμ₂ hμ₂N k c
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
  calc ∫ t in Set.Ici t₁, w t / ‖riemannZeta (7 / 8 + δ + t * I)‖
      ≤ ∫ t in Set.Ici t₁, w t * A t * Real.exp (dirichletXQ N δ t) :=
        setIntegral_mono_on (hint_of hwm) hωexp measurableSet_Ici hzeta
    _ ≤ ∫ t in Set.Ici t₁, ∑ i ∈ Finset.range (k + 1), 2 * Real.exp (-c) *
          ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
            (w t * A t * (dirichletXQ N δ t + c) ^ (2 * i)) := by
        refine setIntegral_mono_on hωexp (integrable_finsetSum _ hsumint) measurableSet_Ici
          fun t ht ↦ ?_
        refine (mul_le_mul_of_nonneg_left (hexp t) (hω0 t ht)).trans (le_of_eq ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = ∑ i ∈ Finset.range (k + 1), 2 * Real.exp (-c) *
          ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
            ∫ t in Set.Ici t₁, w t * A t * (dirichletXQ N δ t + c) ^ (2 * i) := by
        rw [integral_finsetSum _ hsumint]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), 2 * Real.exp (-c) *
          ((1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ)) *
            (Ω * expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) +
              6 * π * ω₁ * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i))) := by
        refine Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hcoef0 i))
        have hEi : 0 ≤ expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) :=
          integral_nonneg fun θ ↦ by
            rw [pow_mul]
            exact pow_nonneg (sq_nonneg _) _
        have := (h32 i).2
        nlinarith [mul_le_mul_of_nonneg_right hΩ hEi]
    _ = Ω * (2 * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
          (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
            expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i))) +
        ω₁ * (12 * π * Real.exp (-c) * ∑ i ∈ Finset.range (k + 1),
          (1 + ϱ * lam ^ (2 * i)) / ((2 * i).factorial : ℝ) *
            (N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)))) := by
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ Ω * bigM + ω₁ * bigE :=
        add_le_add (mul_le_mul_of_nonneg_left hboundA hΩ0) (mul_le_mul_of_nonneg_left hboundB hω₁0)


end MertensNote
