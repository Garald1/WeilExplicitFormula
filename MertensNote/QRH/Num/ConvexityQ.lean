/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.ConvexityLog
import MertensNote.QRH.Num.CoefQ

/-!
# Convexity for the bins of the QRH model

With `Ĩ(y) = I(y; δ) + I(y; δ + 3/4)` (`Isum`), convex, non-increasing and nonnegative on `(1, N)`
(`Convexity.convexOn_weightI`, `ConvexityLog.antitoneOn_weightI`), and `(log y) y^{-a}`
(`logPowA`), convex for `log y ≥ (2a + 1)/(a(a + 1))` and non-increasing for `log y ≥ 1/a`:

* `F(y) = (log y) y^{-7/8} Ĩ(y)` (`FQ`), the majorant of `a*_p` up to the factor `1/(1 + p^{-3/4})`;
* `F(y)²`, for `v*_1`;
* `G(y) = ((log y) y^{-5/8} Ĩ(y))²` (`GQ`), for `(a*_p)² p^{1/2}` and `σ̃*`,

are convex on `[A, B]` for `log A ≥ 3` and `B < N` (products of convex, non-increasing,
nonnegative functions, and squares of convex nonnegative ones). `F` is non-increasing on `[A, N]`.
-/

namespace MertensNote.QRHNum

open Real Set

/-! ### `(log y) y^{-a}` -/

/-- `(log y) y^{-a}`. -/
noncomputable def logPowA (a y : ℝ) : ℝ := Real.log y * y ^ (-a)

lemma hasDerivAt_logPowA (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (logPowA a) (y ^ (-a) * (1 - a * Real.log y) / y) y := by
  have h : HasDerivAt (fun y ↦ Real.log y * y ^ (-a))
      (y⁻¹ * y ^ (-a) + Real.log y * (-a * y ^ (-a - 1))) y :=
    (Real.hasDerivAt_log hy.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
  have e : y ^ (-a - 1) = y ^ (-a) / y := Real.rpow_sub_one hy.ne' _
  rw [e] at h
  have hf : logPowA a = fun y ↦ Real.log y * y ^ (-a) := rfl
  rw [hf]
  convert h using 1
  field_simp
  ring

lemma hasDerivAt_logPowA' (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ y ^ (-a) * (1 - a * Real.log y) / y)
      (y ^ (-a) * (a * (a + 1) * Real.log y - (2 * a + 1)) / y ^ 2) y := by
  have hr := Real.hasDerivAt_rpow_const (p := -a) (Or.inl hy.ne')
  have hl := ((Real.hasDerivAt_log hy.ne').const_mul a).const_sub 1
  have h := (hr.mul hl).div (hasDerivAt_id' y) hy.ne'
  have e : y ^ (-a - 1) = y ^ (-a) / y := Real.rpow_sub_one hy.ne' _
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- `(log y) y^{-a}` is convex on `[A, B]` when `log A ≥ (2a + 1)/(a(a + 1))`. -/
lemma convexOn_logPowA {a A B : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hlA : (2 * a + 1) / (a * (a + 1)) ≤ Real.log A) : ConvexOn ℝ (Icc A B) (logPowA a) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc A B)
    (f' := fun y ↦ y ^ (-a) * (1 - a * Real.log y) / y)
    (f'' := fun y ↦ y ^ (-a) * (a * (a + 1) * Real.log y - (2 * a + 1)) / y ^ 2)
  · intro y hy
    exact (hasDerivAt_logPowA a (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPowA a (by linarith [hy.1])).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPowA' a (by linarith [hy.1])).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hl : (2 * a + 1) / (a * (a + 1)) ≤ Real.log y := hlA.trans (Real.log_le_log hA hy.1.le)
    have haa : 0 < a * (a + 1) := by positivity
    rw [div_le_iff₀ haa] at hl
    have : 0 ≤ a * (a + 1) * Real.log y - (2 * a + 1) := by nlinarith
    positivity

/-- `(log y) y^{-a}` is non-increasing on `[A, B]` when `log A ≥ 1/a`. -/
lemma antitoneOn_logPowA {a A B : ℝ} (ha : 0 < a) (hA : 0 < A) (hlA : 1 / a ≤ Real.log A) :
    AntitoneOn (logPowA a) (Icc A B) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc A B)
  · intro y hy
    exact (hasDerivAt_logPowA a (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPowA a (by linarith [hy.1])).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [(hasDerivAt_logPowA a hy0).deriv]
    have hl : 1 / a ≤ Real.log y := hlA.trans (Real.log_le_log hA hy.1.le)
    rw [div_le_iff₀ ha] at hl
    have h1 : 1 - a * Real.log y ≤ 0 := by linarith
    have h2 : 0 ≤ y ^ (-a) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2 h1) hy0.le

lemma logPowA_nonneg (a : ℝ) {y : ℝ} (hy : 1 ≤ y) : 0 ≤ logPowA a y :=
  mul_nonneg (Real.log_nonneg hy) (Real.rpow_nonneg (by linarith) _)

/-! ### `Ĩ = I(·; δ) + I(·; δ + 3/4)` -/

/-- `Ĩ(y) = I(y; δ) + I(y; δ + 3/4)`. -/
noncomputable def Isum (N δ y : ℝ) : ℝ := weightI N δ y + weightI N (δ + 3 / 4) y

lemma Isum_nonneg {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 0 < y) (hyN : y ≤ N) :
    0 ≤ Isum N δ y :=
  add_nonneg (ConvexityLog.weightI_nonneg_le hN hδ hy hyN)
    (ConvexityLog.weightI_nonneg_le hN (by linarith) hy hyN)

lemma Isum_self (N δ : ℝ) (hN : 0 < N) : Isum N δ N = 0 := by
  rw [Isum, ConvexityLog.weightI_self N δ hN, ConvexityLog.weightI_self N _ hN, add_zero]

lemma antitoneOn_Isum {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) : AntitoneOn (Isum N δ) (Ioc 1 N) :=
  fun _ h1 _ h2 h12 ↦ add_le_add (ConvexityLog.antitoneOn_weightI hN hδ h1 h2 h12)
    (ConvexityLog.antitoneOn_weightI hN (by linarith) h1 h2 h12)

lemma convexOn_Isum {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A) (hB : B < N) :
    ConvexOn ℝ (Icc A B) (Isum N δ) :=
  (Convexity.convexOn_weightI hN hδ hA hB).add (Convexity.convexOn_weightI hN (by linarith) hA hB)

/-! ### The functions of the bins -/

/-- `F(y) = (log y) y^{-7/8} Ĩ(y)`. -/
noncomputable def FQ (N δ y : ℝ) : ℝ := logPowA (7 / 8) y * Isum N δ y

/-- `(log y) y^{-5/8} Ĩ(y)`; its square is `G`. -/
noncomputable def HQ (N δ y : ℝ) : ℝ := logPowA (5 / 8) y * Isum N δ y

/-- A product `g Ĩ` with `g` convex, non-increasing and nonnegative is convex on `[A, B]`. -/
lemma convexOn_mul_Isum {N δ A B : ℝ} {g : ℝ → ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A)
    (hB : B < N) (hg : ConvexOn ℝ (Icc A B) g) (hgm : AntitoneOn g (Icc A B))
    (hg0 : ∀ y ∈ Icc A B, 0 ≤ g y) : ConvexOn ℝ (Icc A B) (fun y ↦ g y * Isum N δ y) := by
  have hI := convexOn_Isum hN hδ hA hB
  have hI0 : ∀ ⦃y⦄, y ∈ Icc A B → 0 ≤ Isum N δ y := fun y hy ↦
    Isum_nonneg hN hδ (by linarith [hy.1]) (by linarith [hy.2])
  have hIm : AntitoneOn (Isum N δ) (Icc A B) :=
    (antitoneOn_Isum hN hδ).mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact hg.mul hI (fun y hy ↦ hg0 y hy) hI0 (hgm.monovaryOn hIm)

theorem convexOn_FQ {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A) (hlA : 3 ≤ Real.log A)
    (hB : B < N) : ConvexOn ℝ (Icc A B) (FQ N δ) := by
  have hA0 : 0 < A := by linarith
  refine convexOn_mul_Isum hN hδ hA hB (convexOn_logPowA (by norm_num) hA0 ?_)
    (antitoneOn_logPowA (by norm_num) hA0 (by norm_num; linarith))
    (fun y hy ↦ logPowA_nonneg _ (by linarith [hy.1]))
  norm_num; linarith

lemma FQ_nonneg {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 1 ≤ y) (hyN : y ≤ N) : 0 ≤ FQ N δ y :=
  mul_nonneg (logPowA_nonneg _ hy) (Isum_nonneg hN hδ (by linarith) hyN)

theorem convexOn_FQ_sq {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A)
    (hlA : 3 ≤ Real.log A) (hB : B < N) : ConvexOn ℝ (Icc A B) (fun y ↦ FQ N δ y ^ 2) := by
  have h := (convexOn_FQ hN hδ hA hlA hB).pow (fun y hy ↦ FQ_nonneg hN hδ (by linarith [hy.1])
    (by linarith [hy.2])) 2
  exact h.congr fun y _ ↦ by simp [Pi.pow_apply]

theorem convexOn_HQ_sq {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A)
    (hlA : 3 ≤ Real.log A) (hB : B < N) : ConvexOn ℝ (Icc A B) (fun y ↦ HQ N δ y ^ 2) := by
  have hA0 : 0 < A := by linarith
  have hc : ConvexOn ℝ (Icc A B) (HQ N δ) := by
    refine convexOn_mul_Isum hN hδ hA hB (convexOn_logPowA (by norm_num) hA0 ?_)
      (antitoneOn_logPowA (by norm_num) hA0 (by norm_num; linarith))
      (fun y hy ↦ logPowA_nonneg _ (by linarith [hy.1]))
    norm_num; linarith
  have h := hc.pow (fun y hy ↦ mul_nonneg (logPowA_nonneg _ (by linarith [hy.1]))
    (Isum_nonneg hN hδ (by linarith [hy.1]) (by linarith [hy.2]))) 2
  exact h.congr fun y _ ↦ by simp [Pi.pow_apply]

/-- `F` is non-increasing on `[A, N]` for `A > 1`, `log A ≥ 2`. -/
theorem antitoneOn_FQ {N δ A : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A) (hlA : 2 ≤ Real.log A) :
    AntitoneOn (FQ N δ) (Icc A N) := by
  have hA0 : 0 < A := by linarith
  have hg := antitoneOn_logPowA (a := 7 / 8) (B := N) (by norm_num) hA0 (by norm_num; linarith)
  have hI : AntitoneOn (Isum N δ) (Icc A N) :=
    (antitoneOn_Isum hN hδ).mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  intro y₁ hy₁ y₂ hy₂ h12
  have hg2 : 0 ≤ logPowA (7 / 8) y₂ := logPowA_nonneg _ (by linarith [hy₂.1])
  have hI1 : 0 ≤ Isum N δ y₁ := Isum_nonneg hN hδ (by linarith [hy₁.1]) hy₁.2
  exact mul_le_mul (hg hy₁ hy₂ h12) (hI hy₁ hy₂ h12) (Isum_nonneg hN hδ (by linarith [hy₂.1]) hy₂.2)
    ((logPowA_nonneg _ (by linarith [hy₂.1])).trans (hg hy₁ hy₂ h12)) |>.trans (le_of_eq rfl)

/-- `a*_p ≤ F(p)/(1 + p^{-3/4})` (equality), and `1/(1 + p^{-3/4}) ≤ 1/(1 + B^{-3/4})` for
`p ≤ B`: `a*_p ≤ F(p) facB`. -/
lemma coeffAQ_prime_le {N δ : ℝ} {p : ℕ} (hp : p.Prime) {B : ℝ} (hpB : (p : ℝ) ≤ B)
    (hN : 1 < N) (hδ : 0 < δ) (hpN : (p : ℝ) ≤ N) :
    coeffAQ N δ p ≤ FQ N δ p * (1 / (1 + B ^ (-(3 / 4) : ℝ))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hB0 : 0 < B := by linarith
  have e := coeffAQ_prime_pow (N := N) (δ := δ) hp (j := 1) le_rfl
  rw [pow_one] at e
  rw [e]
  have hI0 : 0 ≤ Isum N δ p := Isum_nonneg hN hδ hp0 hpN
  -- `w(p) = p^{-7/8}/(1 + p^{-3/4})`
  have hw : wq (p : ℝ) = (p : ℝ) ^ (-(7 / 8) : ℝ) * (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) := by
    unfold wq
    have h78 : (p : ℝ) ^ (7 / 8 : ℝ) = (p : ℝ) ^ (1 / 8 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp0]; norm_num
    have hm78 : (p : ℝ) ^ (-(7 / 8) : ℝ) = 1 / (p : ℝ) ^ (7 / 8 : ℝ) := by
      rw [Real.rpow_neg hp0.le, one_div]
    have hm34 : (p : ℝ) ^ (-(3 / 4) : ℝ) = 1 / (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.rpow_neg hp0.le, one_div]
    have h18 : (p : ℝ) ^ (1 / 8 : ℝ) = (p : ℝ) ^ (7 / 8 : ℝ) / (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [h78]; field_simp
    have hpos1 := Real.rpow_pos_of_pos hp0 (7 / 8 : ℝ)
    have hpos2 := Real.rpow_pos_of_pos hp0 (3 / 4 : ℝ)
    rw [hm78, hm34, h18]
    field_simp
  have hfac : 1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ)) ≤ 1 / (1 + B ^ (-(3 / 4) : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have := Real.rpow_le_rpow_of_nonpos hp0 hpB (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
    linarith
  rw [hw, FQ, logPowA]
  have h1 : 0 ≤ Real.log p * (p : ℝ) ^ (-(7 / 8) : ℝ) * Isum N δ p :=
    mul_nonneg (mul_nonneg (Real.log_nonneg hp1.le) (by positivity)) hI0
  calc Real.log p * (weightI N δ ((p : ℕ) : ℝ) + weightI N (δ + 3 / 4) ((p : ℕ) : ℝ)) *
        ((p : ℝ) ^ (-(7 / 8) : ℝ) * (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))))
      = Real.log p * (p : ℝ) ^ (-(7 / 8) : ℝ) * Isum N δ p *
          (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) := by unfold Isum; ring
    _ ≤ Real.log p * (p : ℝ) ^ (-(7 / 8) : ℝ) * Isum N δ p * (1 / (1 + B ^ (-(3 / 4) : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac h1

end MertensNote.QRHNum
