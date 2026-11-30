/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import MertensNote.Inputs

/-!
# Lemma 2.4: `Re ψ(1/4 + iy) ≤ log(1/4 + |y|)`

Appendix A of the note, from Binet's second formula (`Inputs.BinetDigamma`, A3). Two small changes
of route: we work with `|y|` throughout instead of first reducing to `y ≥ 0`, and for `|y| > 1/4`
we use `(1/2) log(1 + q) ≥ q/(2(1 + q))` and check the resulting inequality
`1/(6|y|) ≤ 2/(1 + 16y²) + 4|y|/(1 + 4|y|)²` by clearing denominators, instead of the note's
`q/(2 + q)` and case analysis.
-/

open Real Complex MeasureTheory Set

namespace MertensNote

/-- The integrand of Binet's formula at `z`. -/
noncomputable def binetIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ))

lemma exp_two_pi_sub_one_pos {t : ℝ} (ht : 0 < t) : 0 < Real.exp (2 * π * t) - 1 := by
  have : 1 < Real.exp (2 * π * t) := Real.one_lt_exp_iff.2 (by positivity)
  linarith

/-- For `|y| ≤ 1/4` the real part of the integrand is nonnegative, since
`Re(t² + z²) = t² + 1/16 - y² ≥ 0`. -/
lemma binetIntegrand_re_nonneg {y t : ℝ} (hy : y ^ 2 ≤ 1 / 16) (ht : 0 < t) :
    0 ≤ (binetIntegrand (1 / 4 + y * I) t).re := by
  have hE := exp_two_pi_sub_one_pos ht
  have hwre : ((t : ℂ) ^ 2 + (1 / 4 + y * I) ^ 2).re = t ^ 2 + 1 / 16 - y ^ 2 := by
    simp [sq]
    ring
  unfold binetIntegrand
  rw [Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hwre]
  exact mul_nonneg ht.le (mul_nonneg (by nlinarith) hE.le)

/-- For `y ≠ 0`, `|t² + z²| ≥ |Im z²| = |y|/2`, so `-Re g(t) ≤ (2/|y|) t/(e^{2πt} - 1)`. -/
lemma neg_binetIntegrand_re_le {y t : ℝ} (hy : 0 < |y|) (ht : 0 < t) :
    -(binetIntegrand (1 / 4 + y * I) t).re ≤ 2 / |y| * (t / (Real.exp (2 * π * t) - 1)) := by
  have hE := exp_two_pi_sub_one_pos ht
  have hwim : ((t : ℂ) ^ 2 + (1 / 4 + y * I) ^ 2).im = y / 2 := by
    simp [sq]
    ring
  have hwnorm : |y| / 2 ≤ ‖(t : ℂ) ^ 2 + (1 / 4 + y * I) ^ 2‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) ^ 2 + (1 / 4 + y * I) ^ 2)
    rw [hwim, abs_div, abs_two] at this
    exact this
  calc -(binetIntegrand (1 / 4 + y * I) t).re ≤ ‖binetIntegrand (1 / 4 + y * I) t‖ := by
        have h1 := Complex.abs_re_le_norm (binetIntegrand (1 / 4 + y * I) t)
        have h2 := neg_abs_le (binetIntegrand (1 / 4 + y * I) t).re
        linarith
    _ = t / (‖(t : ℂ) ^ 2 + (1 / 4 + y * I) ^ 2‖ * (Real.exp (2 * π * t) - 1)) := by
        unfold binetIntegrand
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
          Real.norm_of_nonneg hE.le]
    _ ≤ t / (|y| / 2 * (Real.exp (2 * π * t) - 1)) := by
        apply div_le_div_of_nonneg_left ht.le (by positivity)
        exact mul_le_mul_of_nonneg_right hwnorm hE.le
    _ = 2 / |y| * (t / (Real.exp (2 * π * t) - 1)) := by
        field_simp

/-- **Lemma 2.4**, from Binet's second formula (A3). -/
theorem proof_lemma_2_4 (hB : Inputs.BinetDigamma) : lemma_2_4 := by
  intro y
  have hzre : (1 / 4 + y * I : ℂ).re = 1 / 4 := by simp
  have hzim : (1 / 4 + y * I : ℂ).im = y := by simp
  obtain ⟨hint, hψ⟩ := hB.1 (1 / 4 + y * I) (by rw [hzre]; norm_num)
  have hnormz : ‖(1 / 4 + y * I : ℂ)‖ ≤ 1 / 4 + |y| := by
    have := Complex.norm_le_abs_re_add_abs_im (1 / 4 + y * I : ℂ)
    rwa [hzre, hzim, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
  have hnz2 : ‖(1 / 4 + y * I : ℂ)‖ ^ 2 = 1 / 16 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    ring
  have hz0 : 0 < ‖(1 / 4 + y * I : ℂ)‖ := by
    have : 0 < ‖(1 / 4 + y * I : ℂ)‖ ^ 2 := by rw [hnz2]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by rw [← h] at this; norm_num at this
  have hre1 : (1 / (2 * (1 / 4 + y * I)) : ℂ).re = 2 / (1 + 16 * y ^ 2) := by
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have hre : (Complex.digamma (1 / 4 + y * I)).re = Real.log ‖(1 / 4 + y * I : ℂ)‖ -
      2 / (1 + 16 * y ^ 2) - 2 * ∫ t in Ioi (0 : ℝ), (binetIntegrand (1 / 4 + y * I) t).re := by
    rw [hψ, Complex.sub_re, Complex.sub_re, Complex.log_re, hre1, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    congr 2
    exact (integral_re hint).symm
  rw [hre]
  have hlog : Real.log ‖(1 / 4 + y * I : ℂ)‖ ≤ Real.log (1 / 4 + |y|) :=
    Real.log_le_log hz0 hnormz
  rcases le_or_gt |y| (1 / 4) with hy | hy
  · -- `|y| ≤ 1/4`: the integral has nonnegative real part
    have hy2 : y ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), (binetIntegrand (1 / 4 + y * I) t).re :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦ binetIntegrand_re_nonneg hy2 ht
    have h2 : 0 ≤ 2 / (1 + 16 * y ^ 2) := by positivity
    linarith
  · -- `|y| > 1/4`
    have hy0 : 0 < |y| := by linarith
    have hint24 : IntegrableOn (fun t : ℝ ↦ t / (Real.exp (2 * π * t) - 1)) (Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [hB.2]; norm_num)
    have hbound : -∫ t in Ioi (0 : ℝ), (binetIntegrand (1 / 4 + y * I) t).re ≤
        2 / |y| * (1 / 24) := by
      rw [← integral_neg, ← hB.2, ← integral_const_mul]
      exact setIntegral_mono_on hint.re.neg (hint24.const_mul _) measurableSet_Ioi
        fun t ht ↦ neg_binetIntegrand_re_le hy0 ht
    have hlogdiff : 4 * |y| / (1 + 4 * |y|) ^ 2 ≤
        Real.log (1 / 4 + |y|) - Real.log ‖(1 / 4 + y * I : ℂ)‖ := by
      have hA : 0 < 1 / 4 + |y| := by positivity
      have key := Real.one_sub_inv_le_log_of_pos
        (x := (1 / 4 + |y|) ^ 2 / ‖(1 / 4 + y * I : ℂ)‖ ^ 2) (by positivity)
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, inv_div,
        hnz2] at key
      push_cast at key
      have e : 1 - (1 / 16 + y ^ 2) / (1 / 4 + |y|) ^ 2 = 2 * (4 * |y| / (1 + 4 * |y|) ^ 2) := by
        rw [← sq_abs y]
        field_simp
        ring
      linarith
    have hpoly : 1 / (6 * |y|) ≤ 2 / (1 + 16 * y ^ 2) + 4 * |y| / (1 + 4 * |y|) ^ 2 := by
      rw [← sq_abs y, div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hy0 2, pow_pos hy0 3, pow_pos hy0 4]
    have e2 : 2 * (2 / |y| * (1 / 24)) = 1 / (6 * |y|) := by
      field_simp
      ring
    linarith

end MertensNote
