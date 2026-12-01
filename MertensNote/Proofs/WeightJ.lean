/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.ThreeLines

/-!
# The closed forms of `J₀` and `J₁` (after Proposition 2.2)

With `ℓ = log N` and `v = δℓ/2`, the substitution `y = aℓ/2` gives
`J₀ = (2/ℓ) ∫_v^∞ dy/sinh² y = (2/ℓ)(coth v - 1)` and
`J₁ = (4/ℓ²) ∫_v^∞ y dy/sinh² y = (4/ℓ²)(v coth v - log(2 sinh v))`: the primitives are `-coth y`
and `-y coth y + log sinh y`, which tend to `-1` and `-log 2`. Here the primitives are written in
the variable `a`, and the integrals are computed with `integral_Ioi_of_hasDerivAt_of_nonneg'`.

`J_{1/2} ≤ √(J₀J₁)` is the Cauchy–Schwarz inequality. Here it comes from `√a ≤ (c + a/c)/2`,
integrated against `da/sinh²(aℓ/2)` with `c = √J₁/√J₀`.
-/

open Real MeasureTheory Filter Topology Set

namespace MertensNote

/-! ## `coth` and `-y coth y + log sinh y` -/

/-- For `y > 0`, `coth y = (1 + e^{-2y})/(1 - e^{-2y})`. -/
lemma coth_eq_of_pos {y : ℝ} (hy : 0 < y) :
    cosh y / sinh y = (1 + exp (-(2 * y))) / (1 - exp (-(2 * y))) := by
  have hw : exp (-(2 * y)) = exp (-y) * exp (-y) := by rw [← exp_add]; ring_nf
  have h1 : exp (-y) < exp y := exp_lt_exp.2 (by linarith)
  have hw1 : exp (-(2 * y)) < 1 := exp_lt_one_iff.2 (by linarith)
  have hey : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
  rw [cosh_eq, sinh_eq, div_eq_div_iff (by linarith) (by linarith), hw]
  linear_combination (-exp (-y)) * hey

/-- For `y > 0`, `sinh y = e^y (1 - e^{-2y})/2`. -/
lemma sinh_eq_of_pos (y : ℝ) : sinh y = exp y * ((1 - exp (-(2 * y))) / 2) := by
  rw [sinh_eq]
  have : exp (-y) = exp y * exp (-(2 * y)) := by rw [← exp_add]; ring_nf
  rw [this]
  ring

/-- For `y > 0`, `-y coth y + log sinh y = -2y e^{-2y}/(1 - e^{-2y}) + log((1 - e^{-2y})/2)`. -/
lemma neg_mul_coth_add_log_sinh {y : ℝ} (hy : 0 < y) :
    -y * (cosh y / sinh y) + log (sinh y) =
      -(2 * y * exp (-(2 * y))) / (1 - exp (-(2 * y))) + log ((1 - exp (-(2 * y))) / 2) := by
  have hw1 : exp (-(2 * y)) < 1 := exp_lt_one_iff.2 (by linarith)
  have hw : 0 < 1 - exp (-(2 * y)) := by linarith
  rw [coth_eq_of_pos hy, sinh_eq_of_pos y, log_mul (exp_pos y).ne' (by positivity), log_exp]
  set w := exp (-(2 * y)) with hwdef
  have e : -y * ((1 + w) / (1 - w)) + y = -(2 * y * w) / (1 - w) := by
    field_simp
    ring
  linarith

lemma tendsto_exp_neg_two_mul :
    Tendsto (fun y : ℝ ↦ exp (-(2 * y))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)

/-- `coth y → 1` as `y → ∞`. -/
lemma tendsto_coth_atTop : Tendsto (fun y ↦ cosh y / sinh y) atTop (𝓝 1) := by
  have h : Tendsto (fun y : ℝ ↦ (1 + exp (-(2 * y))) / (1 - exp (-(2 * y)))) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have := (hc.add tendsto_exp_neg_two_mul).div (hc.sub tendsto_exp_neg_two_mul)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [show ((1 : ℝ) + 0) / (1 - 0) = 1 by norm_num] at this
    exact this
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact (coth_eq_of_pos hy).symm

/-- `-y coth y + log sinh y → -log 2` as `y → ∞`. -/
lemma tendsto_neg_mul_coth_add_log_sinh :
    Tendsto (fun y ↦ -y * (cosh y / sinh y) + log (sinh y)) atTop (𝓝 (-log 2)) := by
  have hyw : Tendsto (fun y : ℝ ↦ 2 * y * exp (-(2 * y))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))
    simp only [pow_one] at this
    exact this
  have h : Tendsto (fun y : ℝ ↦ -(2 * y * exp (-(2 * y))) / (1 - exp (-(2 * y))) +
      log ((1 - exp (-(2 * y))) / 2)) atTop (𝓝 (-log 2)) := by
    have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h1 := hyw.neg.div (hc.sub tendsto_exp_neg_two_mul) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have h2 := ((hc.sub tendsto_exp_neg_two_mul).div_const 2).log
      (by norm_num : ((1 : ℝ) - 0) / 2 ≠ 0)
    have h3 := h1.add h2
    have hv : -(0 : ℝ) / (1 - 0) + log ((1 - 0) / 2) = -log 2 := by
      rw [show ((1 : ℝ) - 0) / 2 = 2⁻¹ by norm_num, log_inv]
      ring
    rwa [hv] at h3
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact (neg_mul_coth_add_log_sinh hy).symm

/-! ## Derivatives -/

lemma hasDerivAt_coth {y : ℝ} (hy : sinh y ≠ 0) :
    HasDerivAt (fun y ↦ cosh y / sinh y) (-1 / sinh y ^ 2) y := by
  refine ((hasDerivAt_cosh y).div (hasDerivAt_sinh y) hy).congr_deriv ?_
  congr 1
  linear_combination (-1 : ℝ) * cosh_sq y

lemma hasDerivAt_neg_mul_coth_add_log_sinh {y : ℝ} (hy : sinh y ≠ 0) :
    HasDerivAt (fun y ↦ -y * (cosh y / sinh y) + log (sinh y)) (y / sinh y ^ 2) y := by
  have h1 := ((hasDerivAt_id y).neg.mul (hasDerivAt_coth hy)).add
    ((hasDerivAt_sinh y).log hy)
  refine h1.congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]
  field_simp
  ring

lemma hasDerivAt_mul_div_two (ℓ a : ℝ) : HasDerivAt (fun a : ℝ ↦ a * ℓ / 2) (ℓ / 2) a := by
  simpa using ((hasDerivAt_id a).mul_const ℓ).div_const 2

lemma sinh_mul_ne_zero {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) : sinh (a * ℓ / 2) ≠ 0 :=
  (sinh_pos_iff.2 (by positivity)).ne'

/-! ## The closed forms -/

/-- `J₀ = (2/log N)(coth v - 1)` with `v = δ log N/2`. -/
lemma weightJ_zero_eq {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    weightJ N δ 0 = 2 / log N * (cosh (δ * log N / 2) / sinh (δ * log N / 2) - 1) := by
  have hℓ : 0 < log N := log_pos hN
  set ℓ := log N with hℓdef
  unfold weightJ
  simp only [rpow_zero]
  have hderiv : ∀ a ∈ Ici δ, HasDerivAt
      (fun a ↦ -(2 / ℓ) * (cosh (a * ℓ / 2) / sinh (a * ℓ / 2))) (1 / sinh (a * ℓ / 2) ^ 2) a := by
    intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le hδ ha
    have hs := sinh_mul_ne_zero hℓ ha0
    have h := ((hasDerivAt_coth hs).comp a (hasDerivAt_mul_div_two ℓ a)).const_mul (-(2 / ℓ))
    refine h.congr_deriv ?_
    field_simp
  have hpos : ∀ a ∈ Ioi δ, 0 ≤ 1 / sinh (a * ℓ / 2) ^ 2 := fun a _ ↦ by positivity
  have hlim : Tendsto (fun a ↦ -(2 / ℓ) * (cosh (a * ℓ / 2) / sinh (a * ℓ / 2))) atTop
      (𝓝 (-(2 / ℓ) * 1)) :=
    (tendsto_coth_atTop.comp ((tendsto_id.atTop_mul_const hℓ).atTop_div_const two_pos)).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  ring

/-- `J₁ = (4/log² N)(v coth v - log(2 sinh v))` with `v = δ log N/2`. -/
lemma weightJ_one_eq {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    weightJ N δ 1 = 4 / log N ^ 2 * (δ * log N / 2 * (cosh (δ * log N / 2) / sinh (δ * log N / 2)) -
      log (2 * sinh (δ * log N / 2))) := by
  have hℓ : 0 < log N := log_pos hN
  set ℓ := log N with hℓdef
  unfold weightJ
  simp only [rpow_one]
  set h : ℝ → ℝ := fun y ↦ -y * (cosh y / sinh y) + log (sinh y) with hh
  have hderiv : ∀ a ∈ Ici δ, HasDerivAt (fun a ↦ 4 / ℓ ^ 2 * h (a * ℓ / 2))
      (a / sinh (a * ℓ / 2) ^ 2) a := by
    intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le hδ ha
    have hs := sinh_mul_ne_zero hℓ ha0
    have h1 := ((hasDerivAt_neg_mul_coth_add_log_sinh hs).comp a
      (hasDerivAt_mul_div_two ℓ a)).const_mul (4 / ℓ ^ 2)
    refine h1.congr_deriv ?_
    field_simp
    ring
  have hpos : ∀ a ∈ Ioi δ, 0 ≤ a / sinh (a * ℓ / 2) ^ 2 := fun a ha ↦ by
    have : 0 < a := lt_trans hδ ha
    positivity
  have hlim : Tendsto (fun a ↦ 4 / ℓ ^ 2 * h (a * ℓ / 2)) atTop (𝓝 (4 / ℓ ^ 2 * -log 2)) :=
    (tendsto_neg_mul_coth_add_log_sinh.comp
      ((tendsto_id.atTop_mul_const hℓ).atTop_div_const two_pos)).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  have hs := sinh_mul_ne_zero hℓ hδ
  rw [hh, log_mul two_ne_zero hs]
  simp only
  ring

/-- `J_{1/2} ≤ √(J₀J₁)`, given `J₀, J₁ > 0`. -/
lemma weightJ_half_le {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (h0 : 0 < weightJ N δ 0)
    (h1 : 0 < weightJ N δ 1) :
    weightJ N δ (1 / 2) ≤ √(weightJ N δ 0 * weightJ N δ 1) := by
  have hℓ : 0 < log N := log_pos hN
  set J₀ := weightJ N δ 0 with hJ₀
  set J₁ := weightJ N δ 1 with hJ₁
  set c := √J₁ / √J₀ with hc
  have hc0 : 0 < c := div_pos (sqrt_pos.2 h1) (sqrt_pos.2 h0)
  have hint0 := integrableOn_weightJ (β := 0) hN hδ (by norm_num)
  have hint1 := integrableOn_weightJ (β := 1) hN hδ (by norm_num)
  have hinth := integrableOn_weightJ (β := 1 / 2) hN hδ (by norm_num)
  have hle : weightJ N δ (1 / 2) ≤ c / 2 * J₀ + 1 / (2 * c) * J₁ := by
    have e : c / 2 * J₀ + 1 / (2 * c) * J₁ = ∫ a in Ioi δ,
        (c / 2 * (a ^ (0 : ℝ) / sinh (a * log N / 2) ^ 2) +
          1 / (2 * c) * (a ^ (1 : ℝ) / sinh (a * log N / 2) ^ 2)) := by
      rw [integral_add (hint0.const_mul _) (hint1.const_mul _), integral_const_mul,
        integral_const_mul]
      rfl
    rw [e]
    refine setIntegral_mono_on hinth ((hint0.const_mul _).add (hint1.const_mul _))
      measurableSet_Ioi fun a ha ↦ ?_
    have ha0 : 0 < a := lt_trans hδ ha
    have hs : 0 < sinh (a * log N / 2) ^ 2 := by
      have := sinh_pos_iff.2 (show 0 < a * log N / 2 by positivity)
      positivity
    have hsa := sq_sqrt ha0.le
    have e2 : c / 2 * (a ^ (0 : ℝ) / sinh (a * log N / 2) ^ 2) +
        1 / (2 * c) * (a ^ (1 : ℝ) / sinh (a * log N / 2) ^ 2) =
        (c / 2 + a / (2 * c)) / sinh (a * log N / 2) ^ 2 := by
      rw [rpow_zero, rpow_one]
      field_simp
    rw [e2, ← sqrt_eq_rpow]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√a - c)]
  refine hle.trans (le_of_eq ?_)
  rw [sqrt_mul h0.le, hc]
  have hs0 := sq_sqrt h0.le
  have hs1 := sq_sqrt h1.le
  have hp0 : 0 < √J₀ := sqrt_pos.2 h0
  have hp1 : 0 < √J₁ := sqrt_pos.2 h1
  field_simp
  nlinarith [hs0, hs1]

/-- **The closed forms of `J₀` and `J₁`**, and `J_{1/2} ≤ √(J₀J₁)`. -/
theorem proof_weightJ_closed : weightJ_closed := by
  intro N δ hN hδ
  have hℓ : 0 < log N := log_pos hN
  have hv : 0 < δ * log N / 2 := by positivity
  have hs : 0 < sinh (δ * log N / 2) := sinh_pos_iff.2 hv
  have hcs : sinh (δ * log N / 2) < cosh (δ * log N / 2) := sinh_lt_cosh _
  have hcoth : 1 < cosh (δ * log N / 2) / sinh (δ * log N / 2) := by
    rw [lt_div_iff₀ hs]; linarith
  have h0 := weightJ_zero_eq hN hδ
  have h1 := weightJ_one_eq hN hδ
  have h0pos : 0 < weightJ N δ 0 := by
    rw [h0]
    have : 0 < cosh (δ * log N / 2) / sinh (δ * log N / 2) - 1 := by linarith
    exact mul_pos (by positivity) this
  have h1pos : 0 < weightJ N δ 1 := by
    rw [h1]
    -- `log(2 sinh v) < v ≤ v coth v`
    have h2s : 2 * sinh (δ * log N / 2) < exp (δ * log N / 2) := by
      rw [sinh_eq]
      have := exp_pos (-(δ * log N / 2))
      linarith
    have hlog : log (2 * sinh (δ * log N / 2)) < δ * log N / 2 := by
      have := log_lt_log (by positivity) h2s
      rwa [log_exp] at this
    have hvc : δ * log N / 2 ≤ δ * log N / 2 * (cosh (δ * log N / 2) / sinh (δ * log N / 2)) :=
      le_mul_of_one_le_right hv.le hcoth.le
    have : 0 < δ * log N / 2 * (cosh (δ * log N / 2) / sinh (δ * log N / 2)) -
        log (2 * sinh (δ * log N / 2)) := by linarith
    exact mul_pos (by positivity) this
  exact ⟨h0, h1, weightJ_half_le hN hδ h0pos h1pos⟩

end MertensNote
