/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.ISeries
import MertensNote.Proofs.Elementary
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convexity of `(log y) y^{-1/2} I(y)`, and chord bounds

For `N > 1` and `δ > 0`, `I(y) = weightI N δ y` is convex on `[A, B]` whenever `1 < A` and
`B < N`: the integrand `y^{-a} - y^a N^{-2a}` of `I` is convex in `y` on `(0, N]` for every
`a > 0` (`convexOn_integrand`). The factor `(log y) y^{-1/2}` is convex and decreasing for
`log y ≥ 8/3`, and `I` is decreasing (Lemma 3.4 (ii)), so their product
`f(y) = (log y) y^{-1/2} I(y)` is convex there (`convexOn_fI`). For a convex `f` on `[A, B]`,
`f(x) ≤ ((B - x) f(A) + (x - A) f(B))/(B - A)`; summed over the primes of a bin `(A, B]`, this
needs only their number and their sum (`sum_le_chord`).
-/

namespace MertensNote.Convexity

open Real Set MeasureTheory

/-- The integrand of `I(y)` is integrable in `a` on `(δ, ∞)`, for `1 < y < N`. -/
lemma integrableOn_integrand {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 1 < y) (hyN : y < N) :
    IntegrableOn (fun a ↦ (y ^ (-a) - y ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2) (Ioi δ) := by
  have hN0 : 0 < N := by linarith
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos hy
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlL : Real.log y < Real.log N := Real.log_lt_log hy0 hyN
  set g : ℝ → ℝ := fun a ↦
    (Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y))) /
      (1 - Real.exp (-a * Real.log N)) ^ 2 with hg
  have e : (fun a ↦ (y ^ (-a) - y ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2) = g := by
    funext a; exact ISeries.integrand_eq hN0 hy0
  rw [e]
  have hE : 0 < 1 - Real.exp (-δ * Real.log N) := by
    have : Real.exp (-δ * Real.log N) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hint : IntegrableOn (fun a ↦ Real.exp (-Real.log y * a) /
      (1 - Real.exp (-δ * Real.log N)) ^ 2) (Ioi δ) :=
    (integrableOn_exp_mul_Ioi (by linarith) δ).div_const _
  refine Integrable.mono' hint (Measurable.aestronglyMeasurable (by rw [hg]; fun_prop)) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun a ha ↦ ?_
  have ha' : δ < a := ha
  have hnum0 : 0 ≤ Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hg0 : 0 ≤ g a := by rw [hg]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hg0, hg]
  dsimp only
  have hden : (1 - Real.exp (-δ * Real.log N)) ^ 2 ≤ (1 - Real.exp (-a * Real.log N)) ^ 2 := by
    have : Real.exp (-a * Real.log N) ≤ Real.exp (-δ * Real.log N) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have : 0 ≤ 1 - Real.exp (-δ * Real.log N) := hE.le
    nlinarith
  have hnum : Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y)) ≤
      Real.exp (-Real.log y * a) := by
    rw [show -Real.log y * a = -a * Real.log y by ring]
    linarith [Real.exp_pos (-a * (2 * Real.log N - Real.log y))]
  calc _ ≤ Real.exp (-Real.log y * a) / (1 - Real.exp (-a * Real.log N)) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden

/-- The integrand of `I(y)` is nonnegative for `0 < y < N`. -/
lemma integrand_nonneg {N y a : ℝ} (hN : 1 < N) (hy : 0 < y) (hyN : y < N) (ha : 0 < a) :
    0 ≤ (y ^ (-a) - y ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  rw [ISeries.integrand_eq hN0 hy]
  have hlL : Real.log y < Real.log N := Real.log_lt_log hy hyN
  have : 0 ≤ Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  positivity

/-- `I(y) ≥ 0` for `0 < y < N`. -/
theorem weightI_nonneg {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 0 < y) (hyN : y < N) :
    0 ≤ weightI N δ y :=
  setIntegral_nonneg measurableSet_Ioi fun a ha ↦
    integrand_nonneg hN hy hyN (by have : δ < a := ha; linarith)

/-- For `a > 0`, `y ↦ y^{-a} - y^a N^{-2a}` is convex on `(0, N]`: its second derivative is
`a y^{-a-2} ((a + 1) - (a - 1)(y/N)^{2a}) ≥ 0`. -/
lemma convexOn_integrand {N a : ℝ} (hN : 0 < N) (ha : 0 < a) :
    ConvexOn ℝ (Ioc 0 N) (fun y : ℝ ↦ y ^ (-a) - y ^ a * N ^ (-2 * a)) := by
  set c := N ^ (-2 * a) with hc
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 N)
    (f' := fun y ↦ -a * y ^ (-a - 1) - a * y ^ (a - 1) * c)
    (f'' := fun y ↦ -a * ((-a - 1) * y ^ (-a - 1 - 1)) - a * ((a - 1) * y ^ (a - 1 - 1)) * c)
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy.1
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hy0)).sub
      ((Real.continuousAt_rpow_const _ _ (Or.inl hy0)).mul continuousAt_const)).continuousWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    have hy0 : y ≠ 0 := ne_of_gt hy.1
    have h1 := Real.hasDerivAt_rpow_const (p := -a) (Or.inl hy0)
    have h2 := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hy0)).mul_const c
    exact (h1.sub h2).hasDerivWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    have hy0 : y ≠ 0 := ne_of_gt hy.1
    have h1 := (Real.hasDerivAt_rpow_const (p := -a - 1) (Or.inl hy0)).const_mul (-a)
    have h2 := ((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hy0)).const_mul a).mul_const c
    exact (h1.sub h2).hasDerivWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    have hy0 : 0 < y := hy.1
    have e1 : y ^ (-a - 1 - 1) = y ^ (-a - 2) := by rw [show -a - 1 - 1 = -a - 2 by ring]
    have e2 : y ^ (a - 1 - 1) = y ^ (-a - 2) * y ^ (2 * a) := by
      rw [← Real.rpow_add hy0, show -a - 2 + 2 * a = a - 1 - 1 by ring]
    have hyc : y ^ (2 * a) * c ≤ 1 := by
      rw [hc, show (-2 * a) = -(2 * a) by ring, Real.rpow_neg hN.le, ← div_eq_mul_inv,
        div_le_one (by positivity)]
      exact Real.rpow_le_rpow hy0.le hy.2.le (by linarith)
    have hyc0 : 0 ≤ y ^ (2 * a) * c := by positivity
    have hp : 0 < y ^ (-a - 2) := by positivity
    simp only [e1, e2]
    have : 0 ≤ (a + 1) - (a - 1) * (y ^ (2 * a) * c) := by nlinarith
    have key : -a * ((-a - 1) * y ^ (-a - 2)) - a * ((a - 1) * (y ^ (-a - 2) * y ^ (2 * a))) * c =
        a * y ^ (-a - 2) * ((a + 1) - (a - 1) * (y ^ (2 * a) * c)) := by ring
    rw [key]
    positivity

/-- **`I` is convex** on `[A, B]` for `1 < A` and `B < N`. -/
theorem convexOn_weightI {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A) (hB : B < N) :
    ConvexOn ℝ (Icc A B) (weightI N δ) := by
  refine ⟨convex_Icc A B, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have hx1 : 1 < x := by linarith [hx.1]
  have hxN : x < N := by linarith [hx.2]
  have hy1 : 1 < y := by linarith [hy.1]
  have hyN : y < N := by linarith [hy.2]
  have hz := (convex_Icc A B) hx hy hs ht hst
  simp only [smul_eq_mul] at hz ⊢
  have hz1 : 1 < s * x + t * y := by linarith [hz.1]
  have hzN : s * x + t * y < N := by linarith [hz.2]
  have ix := integrableOn_integrand hN hδ hx1 hxN
  have iy := integrableOn_integrand hN hδ hy1 hyN
  unfold weightI
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ix.const_mul s) (iy.const_mul t)]
  refine setIntegral_mono_on (integrableOn_integrand hN hδ hz1 hzN)
    ((ix.const_mul s).add (iy.const_mul t)) measurableSet_Ioi fun a ha ↦ ?_
  have ha0 : 0 < a := by have : δ < a := ha; linarith
  have hc := (convexOn_integrand (by linarith : (0 : ℝ) < N) ha0).2
    (⟨by linarith, hxN.le⟩ : x ∈ Ioc 0 N) (⟨by linarith, hyN.le⟩ : y ∈ Ioc 0 N) hs ht hst
  simp only [smul_eq_mul] at hc
  have hD : 0 ≤ (1 - N ^ (-a)) ^ 2 := sq_nonneg _
  calc ((s * x + t * y) ^ (-a) - (s * x + t * y) ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2
      ≤ (s * (x ^ (-a) - x ^ a * N ^ (-2 * a)) + t * (y ^ (-a) - y ^ a * N ^ (-2 * a))) /
          (1 - N ^ (-a)) ^ 2 := div_le_div_of_nonneg_right hc hD
    _ = _ := by rw [add_div, mul_div_assoc, mul_div_assoc]

/-- `(log y) y^{-1/2}`, as a function with `rpow`. -/
noncomputable def logPow (y : ℝ) : ℝ := Real.log y * y ^ (-(1 / 2 : ℝ))

private lemma hasDerivAt_logPow {y : ℝ} (hy : 0 < y) :
    HasDerivAt logPow (y ^ (-(1 / 2 : ℝ)) * (1 - Real.log y / 2) / y) y := by
  have h : HasDerivAt (fun y ↦ Real.log y * y ^ (-(1 / 2 : ℝ)))
      (y⁻¹ * y ^ (-(1 / 2 : ℝ)) + Real.log y * (-(1 / 2) * y ^ (-(1 / 2 : ℝ) - 1))) y :=
    (Real.hasDerivAt_log hy.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
  have e : y ^ (-(1 / 2 : ℝ) - 1) = y ^ (-(1 / 2 : ℝ)) / y := Real.rpow_sub_one hy.ne' _
  rw [e] at h
  have hf : logPow = fun y ↦ Real.log y * y ^ (-(1 / 2 : ℝ)) := rfl
  rw [hf]
  convert h using 1
  field_simp
  ring

private lemma hasDerivAt_logPow' {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ y ^ (-(1 / 2 : ℝ)) * (1 - Real.log y / 2) / y)
      (y ^ (-(1 / 2 : ℝ)) * (3 / 4 * Real.log y - 2) / y ^ 2) y := by
  have hr := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy.ne')
  have hl := ((Real.hasDerivAt_log hy.ne').div_const 2).const_sub 1
  have h := (hr.mul hl).div (hasDerivAt_id' y) hy.ne'
  have e : y ^ (-(1 / 2 : ℝ) - 1) = y ^ (-(1 / 2 : ℝ)) / y := Real.rpow_sub_one hy.ne' _
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- `(log y) y^{-1/2}` is convex on `[A, B]` when `log A ≥ 8/3`. -/
lemma convexOn_logPow {A B : ℝ} (hA : 0 < A) (hlA : 8 / 3 ≤ Real.log A) :
    ConvexOn ℝ (Icc A B) logPow := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc A B)
    (f' := fun y ↦ y ^ (-(1 / 2 : ℝ)) * (1 - Real.log y / 2) / y)
    (f'' := fun y ↦ y ^ (-(1 / 2 : ℝ)) * (3 / 4 * Real.log y - 2) / y ^ 2)
  · intro y hy
    exact (hasDerivAt_logPow (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPow (by linarith [hy.1])).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPow' (by linarith [hy.1])).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have : 8 / 3 ≤ Real.log y := hlA.trans (Real.log_le_log hA hy.1.le)
    have : 0 ≤ 3 / 4 * Real.log y - 2 := by linarith
    positivity

/-- `(log y) y^{-1/2}` is decreasing on `[A, B]` when `log A ≥ 2`. -/
lemma antitoneOn_logPow {A B : ℝ} (hA : 0 < A) (hlA : 2 ≤ Real.log A) :
    AntitoneOn logPow (Icc A B) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc A B)
  · intro y hy
    exact (hasDerivAt_logPow (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (hasDerivAt_logPow (by linarith [hy.1])).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [(hasDerivAt_logPow hy0).deriv]
    have : 2 ≤ Real.log y := hlA.trans (Real.log_le_log hA hy.1.le)
    have h1 : 1 - Real.log y / 2 ≤ 0 := by linarith
    have h2 : 0 ≤ y ^ (-(1 / 2 : ℝ)) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2 h1) hy0.le

lemma logPow_eq {y : ℝ} (hy : 0 < y) : logPow y = Real.log y / Real.sqrt y := by
  rw [logPow, Real.sqrt_eq_rpow, Real.rpow_neg hy.le]
  ring

/-- **`f(y) = (log y) y^{-1/2} I(y)` is convex** on `[A, B]` for `log A ≥ 8/3` and `B < N`. -/
theorem convexOn_fI {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 2 ≤ A) (hlA : 8 / 3 ≤ Real.log A)
    (hB : B < N) :
    ConvexOn ℝ (Icc A B) (fun y ↦ Real.log y / Real.sqrt y * weightI N δ y) := by
  have hA0 : 0 < A := by linarith
  have hw := convexOn_weightI hN hδ (by linarith : 1 < A) hB
  have hg := convexOn_logPow (B := B) hA0 hlA
  have hg0 : ∀ ⦃y⦄, y ∈ Icc A B → 0 ≤ logPow y := fun y hy ↦ by
    rw [logPow]
    exact mul_nonneg (Real.log_nonneg (by linarith [hy.1]))
      (Real.rpow_nonneg (by linarith [hy.1]) _)
  have hw0 : ∀ ⦃y⦄, y ∈ Icc A B → 0 ≤ weightI N δ y := fun y hy ↦
    weightI_nonneg hN hδ (by linarith [hy.1]) (by linarith [hy.2])
  have hgm := antitoneOn_logPow (B := B) hA0 (by linarith)
  have hwm : AntitoneOn (weightI N δ) (Icc A B) :=
    (proof_lemma_3_4_ii N δ hN hδ).2.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine (hg.mul hw hg0 hw0 (hgm.monovaryOn hwm)).congr fun y hy ↦ ?_
  simp only [Pi.mul_apply]
  rw [logPow_eq (by linarith [hy.1])]

/-- **Chord bound**: for `f` convex on `[A, B]` and `x ∈ [A, B]`,
`f(x) ≤ ((B - x) f(A) + (x - A) f(B))/(B - A)`. -/
theorem chord_le {f : ℝ → ℝ} {A B x : ℝ} (hf : ConvexOn ℝ (Icc A B) f) (hAB : A < B)
    (hx : x ∈ Icc A B) : f x ≤ ((B - x) * f A + (x - A) * f B) / (B - A) := by
  have hBA : 0 < B - A := by linarith
  have h := hf.2 (left_mem_Icc.2 hAB.le) (right_mem_Icc.2 hAB.le)
    (div_nonneg (by linarith [hx.2]) hBA.le : 0 ≤ (B - x) / (B - A))
    (div_nonneg (by linarith [hx.1]) hBA.le : 0 ≤ (x - A) / (B - A))
    (by rw [← add_div, div_eq_one_iff_eq hBA.ne']; ring)
  have hx' : ((B - x) / (B - A)) • A + ((x - A) / (B - A)) • B = x := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hx'] at h
  simp only [smul_eq_mul] at h
  calc f x ≤ _ := h
    _ = _ := by field_simp

/-- **Chord bound on a bin**: summed over a finite set of naturals in `[A, B]`, the bound needs only
their number and their sum. -/
theorem sum_le_chord {f : ℝ → ℝ} {A B : ℝ} (hf : ConvexOn ℝ (Icc A B) f) (hAB : A < B)
    (s : Finset ℕ) (hs : ∀ p ∈ s, (p : ℝ) ∈ Icc A B) :
    ∑ p ∈ s, f p ≤ ((s.card * B - ∑ p ∈ s, (p : ℝ)) * f A +
      (∑ p ∈ s, (p : ℝ) - s.card * A) * f B) / (B - A) := by
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ s, ((B - p) * f A + (p - A) * f B) / (B - A) :=
        Finset.sum_le_sum fun p hp ↦ chord_le hf hAB (hs p hp)
    _ = _ := by
        rw [← Finset.sum_div]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]

end MertensNote.Convexity
