/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Convexity

/-!
# Convexity of `g(y) = (log y)² y^{-1/2} I(y)²`

The primes `p ≥ 1000` enter `σ̃` (`modelSigma`, the term `j = 1`) through `(1/2) ∑ g(p)`, with
`a_p² p^{1/2} = g(p)`. As `(log y) y^{-1/4}` is convex on `[A, B]` for `log A ≥ 24/5` and decreasing
for `log A ≥ 4`, and `I` is convex, nonnegative and decreasing (Lemma 3.4 (ii)), their product is
convex and nonnegative, and so is its square `g` (`convexOn_gI`). Chord bounds on bins then need only
the number and the sum of the primes of each bin.
-/

namespace MertensNote.Convexity

open Real Set

/-- `(log y) y^{-1/4}`, as a function with `rpow`. -/
noncomputable def logPow4 (y : ℝ) : ℝ := Real.log y * y ^ (-(1 / 4 : ℝ))

private lemma hasDerivAt_logPow4 {y : ℝ} (hy : 0 < y) :
    HasDerivAt logPow4 (y ^ (-(1 / 4 : ℝ)) * (1 - Real.log y / 4) / y) y := by
  have h : HasDerivAt (fun y ↦ Real.log y * y ^ (-(1 / 4 : ℝ)))
      (y⁻¹ * y ^ (-(1 / 4 : ℝ)) + Real.log y * (-(1 / 4) * y ^ (-(1 / 4 : ℝ) - 1))) y :=
    (Real.hasDerivAt_log hy.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
  have e : y ^ (-(1 / 4 : ℝ) - 1) = y ^ (-(1 / 4 : ℝ)) / y := Real.rpow_sub_one hy.ne' _
  rw [e] at h
  have hf : logPow4 = fun y ↦ Real.log y * y ^ (-(1 / 4 : ℝ)) := rfl
  rw [hf]
  convert h using 1
  field_simp
  ring

private lemma hasDerivAt_logPow4' {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ y ^ (-(1 / 4 : ℝ)) * (1 - Real.log y / 4) / y)
      (y ^ (-(1 / 4 : ℝ)) * (5 / 16 * Real.log y - 3 / 2) / y ^ 2) y := by
  have hr := Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hy.ne')
  have hl := ((Real.hasDerivAt_log hy.ne').div_const 4).const_sub 1
  have h := (hr.mul hl).div (hasDerivAt_id' y) hy.ne'
  have e : y ^ (-(1 / 4 : ℝ) - 1) = y ^ (-(1 / 4 : ℝ)) / y := Real.rpow_sub_one hy.ne' _
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- `(log y) y^{-1/4}` is convex on `[A, B]` when `log A ≥ 24/5`. -/
lemma convexOn_logPow4 {A B : ℝ} (hA : 0 < A) (hlA : 24 / 5 ≤ Real.log A) :
    ConvexOn ℝ (Icc A B) logPow4 := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc A B)
    (f' := fun y ↦ y ^ (-(1 / 4 : ℝ)) * (1 - Real.log y / 4) / y)
    (f'' := fun y ↦ y ^ (-(1 / 4 : ℝ)) * (5 / 16 * Real.log y - 3 / 2) / y ^ 2)
  · intro y hy
    exact (hasDerivAt_logPow4 (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPow4 (by linarith [hy.1])).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPow4' (by linarith [hy.1])).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have : 24 / 5 ≤ Real.log y := hlA.trans (Real.log_le_log hA hy.1.le)
    have : 0 ≤ 5 / 16 * Real.log y - 3 / 2 := by linarith
    positivity

/-- `(log y) y^{-1/4}` is decreasing on `[A, B]` when `log A ≥ 4`. -/
lemma antitoneOn_logPow4 {A B : ℝ} (hA : 0 < A) (hlA : 4 ≤ Real.log A) :
    AntitoneOn logPow4 (Icc A B) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc A B)
  · intro y hy
    exact (hasDerivAt_logPow4 (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPow4 (by linarith [hy.1])).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [(hasDerivAt_logPow4 hy0).deriv]
    have : 4 ≤ Real.log y := hlA.trans (Real.log_le_log hA hy.1.le)
    have h1 : 1 - Real.log y / 4 ≤ 0 := by linarith
    have h2 : 0 ≤ y ^ (-(1 / 4 : ℝ)) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2 h1) hy0.le

/-- **`g(y) = (log y)² y^{-1/2} I(y)²` is convex** on `[A, B]` for `log A ≥ 24/5` and `B < N`. -/
theorem convexOn_gI {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 2 ≤ A)
    (hlA : 24 / 5 ≤ Real.log A) (hB : B < N) :
    ConvexOn ℝ (Icc A B) (fun y ↦ Real.log y ^ 2 / Real.sqrt y * weightI N δ y ^ 2) := by
  have hA0 : 0 < A := by linarith
  have hw := convexOn_weightI hN hδ (by linarith : 1 < A) hB
  have hg := convexOn_logPow4 (B := B) hA0 hlA
  have hg0 : ∀ ⦃y⦄, y ∈ Icc A B → 0 ≤ logPow4 y := fun y hy ↦ by
    rw [logPow4]
    exact mul_nonneg (Real.log_nonneg (by linarith [hy.1]))
      (Real.rpow_nonneg (by linarith [hy.1]) _)
  have hw0 : ∀ ⦃y⦄, y ∈ Icc A B → 0 ≤ weightI N δ y := fun y hy ↦
    weightI_nonneg hN hδ (by linarith [hy.1]) (by linarith [hy.2])
  have hgm := antitoneOn_logPow4 (B := B) hA0 (by linarith)
  have hwm : AntitoneOn (weightI N δ) (Icc A B) :=
    (proof_lemma_3_4_ii N δ hN hδ).2.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hprod := hg.mul hw hg0 hw0 (hgm.monovaryOn hwm)
  have hprod0 : ∀ ⦃y⦄, y ∈ Icc A B → 0 ≤ (logPow4 * weightI N δ) y := fun y hy ↦
    mul_nonneg (hg0 hy) (hw0 hy)
  refine (hprod.pow hprod0 2).congr fun y hy ↦ ?_
  have hy0 : 0 < y := by linarith [hy.1]
  have e : (y ^ (-(1 / 4 : ℝ))) ^ 2 = 1 / Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow,
      show (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ)) = -(1 / 2) by norm_num, Real.rpow_neg hy0.le,
      inv_eq_one_div]
  simp only [Pi.mul_apply, Pi.pow_apply, logPow4]
  rw [mul_pow, mul_pow, e]
  ring

end MertensNote.Convexity
