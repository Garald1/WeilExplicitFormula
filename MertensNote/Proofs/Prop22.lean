/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.ThreeLines
import MertensNote.Proofs.Majorant
import MertensNote.Proofs.Asymptotic

/-!
# Proposition 2.2 from (2.6)

The bounds (i)–(iii) in the proof of Proposition 2.2, and the limit `δ' → ∞`. The note lets
`δ' → ∞` in the identity (2.6) and then bounds its terms; here the terms of (2.6) are bounded for
finite `δ'` by the corresponding quantities with `δ' = ∞`, up to errors that tend to `0`:
* `log(1/|ζ(s')|) ≤ log(σ'/(σ' - 1))` (C2), `σ' = 1/2 + δ'`;
* `(1/2π) ∫ w = κ(N, δ) - κ(N, δ')` (Lemma 2.1), which is `κ` up to `κ(N, δ') → 0`;
* `I_n^{(δ')} → I_n`.

On the real line `w = ∫_δ^{δ'} (M_a - P_a) da ≥ 0`. In (ii) the note's
`log((|u| + 1/2)/2π) ≤ log((t + 1/2)/2π) + log(1 + |v|/(t + 1/2))` is followed by
`log(1 + y) ≤ √y` and `∫ P_a(v) √|v| dv = π √(2a)` (B2).
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-! ## `w` on the real line -/

/-- `w` on the real line: `w(v) = sin²(v log N/2) ∫_δ^{δ'} a/((a² + v²) sinh²(a log N/2)) da`. -/
noncomputable def wR (N δ δ' v : ℝ) : ℝ :=
  Real.sin (v * Real.log N / 2) ^ 2 *
    ∫ a in δ..δ', a / ((a ^ 2 + v ^ 2) * Real.sinh (a * Real.log N / 2) ^ 2)

lemma wfun_ofReal (N δ δ' v : ℝ) : wfun N δ δ' v = (wR N δ δ' v : ℂ) := by
  have h : (fun a : ℝ ↦ (a : ℂ) / ((a ^ 2 + (v : ℂ) ^ 2) *
      ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))) =
      fun a ↦ ((a / ((a ^ 2 + v ^ 2) * Real.sinh (a * Real.log N / 2) ^ 2) : ℝ) : ℂ) := by
    ext a
    push_cast
    ring
  unfold wfun wR
  rw [h, intervalIntegral.integral_ofReal]
  push_cast
  ring

lemma sinh_half_pos {N a : ℝ} (hN : 1 < N) (ha : 0 < a) : 0 < Real.sinh (a * Real.log N / 2) :=
  Real.sinh_pos_iff.2 (by have := Real.log_pos hN; positivity)

/-- The integrand of `w`, as a function of `(a, v)`. -/
noncomputable def wIntegrand (N a v : ℝ) : ℝ :=
  a * Real.sin (v * Real.log N / 2) ^ 2 / ((a ^ 2 + v ^ 2) * Real.sinh (a * Real.log N / 2) ^ 2)

lemma wR_eq_integral (N δ δ' v : ℝ) : wR N δ δ' v = ∫ a in δ..δ', wIntegrand N a v := by
  unfold wR wIntegrand
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext a
  ring

lemma wIntegrand_nonneg {N a : ℝ} (ha : 0 ≤ a) (v : ℝ) : 0 ≤ wIntegrand N a v := by
  unfold wIntegrand
  positivity

lemma wIntegrand_le {N a : ℝ} (hN : 1 < N) (ha : 0 < a) (v : ℝ) :
    wIntegrand N a v ≤ poisson a v / Real.sinh (a * Real.log N / 2) ^ 2 := by
  have hs := sinh_half_pos hN ha
  unfold wIntegrand poisson
  rw [div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := Real.sin_sq_le_one (v * Real.log N / 2)
  nlinarith

lemma wIntegrand_eq_majorant (N a v : ℝ) :
    wIntegrand N a v = (majorant a N v).re - poisson a v := by
  rw [majorant_ofReal, Complex.ofReal_re]
  unfold wIntegrand poisson
  rcases eq_or_ne (Real.sinh (a * Real.log N / 2)) 0 with h | h
  · simp [h]
  rcases eq_or_ne (a ^ 2 + v ^ 2) 0 with h' | h'
  · simp [h']
  field_simp
  ring

lemma measurable_wIntegrand (N : ℝ) : Measurable (Function.uncurry (wIntegrand N)) := by
  unfold wIntegrand
  fun_prop

lemma wR_nonneg {N δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (v : ℝ) : 0 ≤ wR N δ δ' v := by
  rw [wR_eq_integral]
  exact intervalIntegral.integral_nonneg hδδ' fun a ha ↦ wIntegrand_nonneg (hδ.le.trans ha.1) v

/-! ## Integrals over the real line -/

lemma integrable_inv_sq_add {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ ↦ 1 / (c ^ 2 + v ^ 2)) := by
  refine ((integrable_poisson hc).div_const c).congr (ae_of_all _ fun v ↦ ?_)
  have : 0 < c ^ 2 + v ^ 2 := by positivity
  field_simp

/-- `∫_ℝ ∫_δ^{δ'} f(a, v) da dv = ∫_δ^{δ'} ∫_ℝ f(a, v) dv da` for `f` dominated by `C h(v)`. -/
lemma swap_interval_real {f : ℝ → ℝ → ℝ} {δ δ' C : ℝ} {h : ℝ → ℝ} (hδδ' : δ ≤ δ')
    (hf : Measurable (Function.uncurry f)) (hh : Integrable h)
    (hbound : ∀ a ∈ Ioc δ δ', ∀ v, ‖f a v‖ ≤ C * h v) :
    Integrable (fun v ↦ ∫ a in δ..δ', f a v) ∧
      IntervalIntegrable (fun a ↦ ∫ v, f a v) volume δ δ' ∧
      ∫ v, (∫ a in δ..δ', f a v) = ∫ a in δ..δ', (∫ v, f a v) := by
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioc δ δ')).prod volume) := by
    refine Integrable.mono' (Integrable.mul_prod (integrable_const C) hh)
      hf.aestronglyMeasurable ?_
    rw [show (volume.restrict (Ioc δ δ')).prod (volume : Measure ℝ) =
        (volume.prod volume).restrict (Ioc δ δ' ×ˢ univ) by
      rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦
      hbound p.1 hp.1 p.2
  refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le hδδ').2 hint.integral_prod_left, ?_⟩
  · simp only [intervalIntegral.integral_of_le hδδ']
    exact hint.integral_prod_right
  · simp only [intervalIntegral.integral_of_le hδδ']
    exact (integral_integral_swap hint).symm

lemma sinh_half_le {N a b : ℝ} (hN : 1 < N) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sinh (a * Real.log N / 2) ^ 2 ≤ Real.sinh (b * Real.log N / 2) ^ 2 := by
  have hL := Real.log_pos hN
  have h0 : 0 ≤ Real.sinh (a * Real.log N / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  have h1 : Real.sinh (a * Real.log N / 2) ≤ Real.sinh (b * Real.log N / 2) :=
    Real.sinh_le_sinh.2 (by nlinarith)
  exact pow_le_pow_left₀ h0 h1 2

/-- The bound `f(a, v) ≤ (δ'/sinh²(δ log N/2)) / (δ² + v²)` for `δ < a ≤ δ'`. -/
lemma poisson_div_sinh_le {N δ δ' a : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : a ∈ Ioc δ δ') (v : ℝ) :
    poisson a v / Real.sinh (a * Real.log N / 2) ^ 2 ≤
      δ' / Real.sinh (δ * Real.log N / 2) ^ 2 * (1 / (δ ^ 2 + v ^ 2)) := by
  have ha0 : 0 < a := hδ.trans ha.1
  have hs := sinh_half_pos hN hδ
  have hsa := sinh_half_le hN hδ.le ha.1.le
  unfold poisson
  rw [div_div, div_mul_div_comm, mul_one]
  apply div_le_div₀ (by linarith [ha.2]) ha.2 (by positivity)
  have h1 : δ ^ 2 + v ^ 2 ≤ a ^ 2 + v ^ 2 := by nlinarith [ha.1]
  calc Real.sinh (δ * Real.log N / 2) ^ 2 * (δ ^ 2 + v ^ 2)
      ≤ Real.sinh (a * Real.log N / 2) ^ 2 * (δ ^ 2 + v ^ 2) := by gcongr
    _ ≤ Real.sinh (a * Real.log N / 2) ^ 2 * (a ^ 2 + v ^ 2) := by gcongr
    _ = (a ^ 2 + v ^ 2) * Real.sinh (a * Real.log N / 2) ^ 2 := by ring

lemma wIntegrand_bound {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    ∀ a ∈ Ioc δ δ', ∀ v, ‖wIntegrand N a v‖ ≤
      δ' / Real.sinh (δ * Real.log N / 2) ^ 2 * (1 / (δ ^ 2 + v ^ 2)) := by
  intro a ha v
  have ha0 : 0 < a := hδ.trans ha.1
  rw [Real.norm_eq_abs, abs_of_nonneg (wIntegrand_nonneg ha0.le v)]
  exact (wIntegrand_le hN ha0 v).trans (poisson_div_sinh_le hN hδ ha v)

lemma hasDerivAt_kappa_aux {N a : ℝ} (hN : 1 < N) (ha : 0 < a) :
    HasDerivAt (fun a ↦ Real.log (1 - N ^ (-a)) / Real.log N) (N ^ (-a) / (1 - N ^ (-a))) a := by
  have hL := Real.log_pos hN
  have hlt : N ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)
  have h1 : HasDerivAt (fun a ↦ N ^ (-a)) (N ^ (-a) * Real.log N * (-1)) a :=
    (Real.hasStrictDerivAt_const_rpow (by linarith : 0 < N) (-a)).hasDerivAt.comp a
      (hasDerivAt_neg a)
  have h2 := ((h1.const_sub 1).log (by linarith)).div_const (Real.log N)
  refine h2.congr_deriv ?_
  have : 1 - N ^ (-a) ≠ 0 := by linarith
  field_simp

/-- `∫_δ^{δ'} N^{-a}/(1 - N^{-a}) da = κ(N, δ) - κ(N, δ')`. -/
lemma integral_kappa {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    ∫ a in δ..δ', N ^ (-a) / (1 - N ^ (-a)) = kappa N δ - kappa N δ' := by
  have hL := Real.log_pos hN
  have hder : ∀ a ∈ uIcc δ δ', HasDerivAt (fun a ↦ Real.log (1 - N ^ (-a)) / Real.log N)
      (N ^ (-a) / (1 - N ^ (-a))) a := by
    intro a ha
    rw [uIcc_of_le hδδ'] at ha
    exact hasDerivAt_kappa_aux hN (hδ.trans_le ha.1)
  have hcont : ContinuousOn (fun a ↦ N ^ (-a) / (1 - N ^ (-a))) (uIcc δ δ') := by
    intro a ha
    rw [uIcc_of_le hδδ'] at ha
    have hlt : N ^ (-a) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith [hδ.trans_le ha.1])
    have hc : Continuous (fun a : ℝ ↦ N ^ (-a)) :=
      (Real.continuous_const_rpow (by linarith : (N : ℝ) ≠ 0)).comp continuous_neg
    exact (hc.continuousAt.div (continuousAt_const.sub hc.continuousAt)
      (show (1 : ℝ) - N ^ (-a) ≠ 0 by linarith)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  unfold kappa
  have hlt1 : N ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)
  have hlt2 : N ^ (-δ') < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)
  have hp1 : 0 < 1 - N ^ (-δ) := by linarith
  have hp2 : 0 < 1 - N ^ (-δ') := by linarith
  rw [one_div, one_div, Real.log_inv, Real.log_inv]
  ring

/-- `∫_ℝ w = 2π(κ(N, δ) - κ(N, δ'))`, by Lemma 2.1. -/
lemma integral_wR (h21 : lemma_2_1) {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Integrable (wR N δ δ') ∧ ∫ v, wR N δ δ' v = 2 * π * (kappa N δ - kappa N δ') := by
  have hsw := swap_interval_real hδδ' (measurable_wIntegrand N) (integrable_inv_sq_add hδ)
    (wIntegrand_bound hN hδ)
  have hw : wR N δ δ' = fun v ↦ ∫ a in δ..δ', wIntegrand N a v := funext (wR_eq_integral N δ δ')
  rw [hw]
  refine ⟨hsw.1, ?_⟩
  rw [hsw.2.2]
  have h1 : ∀ a ∈ uIcc δ δ', ∫ v, wIntegrand N a v = 2 * π * (N ^ (-a) / (1 - N ^ (-a))) := by
    intro a ha
    rw [uIcc_of_le hδδ'] at ha
    simp_rw [wIntegrand_eq_majorant]
    rw [(h21 a N (hδ.trans_le ha.1) hN).2.2.2.2.2]
    ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
    integral_kappa hN hδ hδδ']

lemma integral_le_weightJ {N δ δ' β : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hβ : -1 < β) :
    ∫ a in δ..δ', a ^ β / Real.sinh (a * Real.log N / 2) ^ 2 ≤ weightJ N δ β := by
  rw [intervalIntegral.integral_of_le hδδ']
  unfold weightJ
  refine setIntegral_mono_set (integrableOn_weightJ hN hδ hβ) ?_
    (Ioc_subset_Ioi_self.eventuallyLE)
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ ?_
  have ha0 : 0 < a := hδ.trans ha
  exact div_nonneg (Real.rpow_nonneg ha0.le β) (sq_nonneg _)

/-- B2 gives the integrability of `P_a(v) √|v|`, since the integral is not `0`. -/
lemma integrable_poisson_sqrt (hB2 : Inputs.IntegralPoissonSqrt) {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ a / (a ^ 2 + v ^ 2) * Real.sqrt |v|) := by
  by_contra h
  have h1 := hB2 a ha
  rw [integral_undef h] at h1
  have : 0 < π * Real.sqrt (2 * a) := by
    have := Real.sqrt_pos.2 (by linarith : 0 < 2 * a)
    positivity
  linarith

/-- `∫ w(v) √|v| dv ≤ π √2 J_{1/2}`, by B2. -/
lemma integral_wR_sqrt_le (hB2 : Inputs.IntegralPoissonSqrt) {N δ δ' : ℝ} (hN : 1 < N)
    (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Integrable (fun v ↦ wR N δ δ' v * Real.sqrt |v|) ∧
      ∫ v, wR N δ δ' v * Real.sqrt |v| ≤ π * Real.sqrt 2 * weightJ N δ (1 / 2) := by
  have hs := sinh_half_pos hN hδ
  have hbound : ∀ a ∈ Ioc δ δ', ∀ v, ‖wIntegrand N a v * Real.sqrt |v|‖ ≤
      δ' / (δ * Real.sinh (δ * Real.log N / 2) ^ 2) *
        (δ / (δ ^ 2 + v ^ 2) * Real.sqrt |v|) := by
    intro a ha v
    have ha0 : 0 < a := hδ.trans ha.1
    have h1 := (wIntegrand_le hN ha0 v).trans (poisson_div_sinh_le hN hδ ha v)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wIntegrand_nonneg ha0.le v)
      (Real.sqrt_nonneg _))]
    have h2 : δ' / (δ * Real.sinh (δ * Real.log N / 2) ^ 2) * (δ / (δ ^ 2 + v ^ 2)) =
        δ' / Real.sinh (δ * Real.log N / 2) ^ 2 * (1 / (δ ^ 2 + v ^ 2)) := by
      field_simp
    rw [← mul_assoc, h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hmeas : Measurable (Function.uncurry fun a v ↦ wIntegrand N a v * Real.sqrt |v|) := by
    unfold wIntegrand
    fun_prop
  have hsw := swap_interval_real hδδ' hmeas (integrable_poisson_sqrt hB2 hδ) hbound
  have hw : (fun v ↦ wR N δ δ' v * Real.sqrt |v|) =
      fun v ↦ ∫ a in δ..δ', wIntegrand N a v * Real.sqrt |v| := by
    ext v
    rw [wR_eq_integral, intervalIntegral.integral_mul_const]
  rw [hw]
  refine ⟨hsw.1, ?_⟩
  rw [hsw.2.2]
  have h1 : ∀ a ∈ Icc δ δ', ∫ v, wIntegrand N a v * Real.sqrt |v| ≤
      π * Real.sqrt 2 * (a ^ (1 / 2 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2) := by
    intro a ha
    have ha0 : 0 < a := hδ.trans_le ha.1
    have hsa := sinh_half_pos hN ha0
    have hg : Integrable (fun v : ℝ ↦ a / (a ^ 2 + v ^ 2) * Real.sqrt |v| /
        Real.sinh (a * Real.log N / 2) ^ 2) := (integrable_poisson_sqrt hB2 ha0).div_const _
    have hf : Integrable (fun v ↦ wIntegrand N a v * Real.sqrt |v|) := by
      refine hg.mono'
        (by unfold wIntegrand; exact (by fun_prop : Measurable _).aestronglyMeasurable)
        (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wIntegrand_nonneg ha0.le v)
        (Real.sqrt_nonneg _))]
      have := mul_le_mul_of_nonneg_right (wIntegrand_le hN ha0 v) (Real.sqrt_nonneg |v|)
      unfold poisson at this
      rw [div_mul_eq_mul_div] at this
      exact this
    calc ∫ v, wIntegrand N a v * Real.sqrt |v|
        ≤ ∫ v, a / (a ^ 2 + v ^ 2) * Real.sqrt |v| / Real.sinh (a * Real.log N / 2) ^ 2 := by
          refine integral_mono hf hg fun v ↦ ?_
          have := mul_le_mul_of_nonneg_right (wIntegrand_le hN ha0 v) (Real.sqrt_nonneg |v|)
          unfold poisson at this
          rw [div_mul_eq_mul_div] at this
          exact this
      _ = π * Real.sqrt (2 * a) / Real.sinh (a * Real.log N / 2) ^ 2 := by
          rw [integral_div, hB2 a ha0]
      _ = π * Real.sqrt 2 * (a ^ (1 / 2 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
          ring
  have hint : IntervalIntegrable (fun a ↦ π * Real.sqrt 2 *
      (a ^ (1 / 2 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2)) volume δ δ' := by
    apply ContinuousOn.intervalIntegrable
    intro a ha
    rw [uIcc_of_le hδδ'] at ha
    have ha0 : 0 < a := hδ.trans_le ha.1
    have hsa := (sinh_half_pos hN ha0).ne'
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    exact ContinuousAt.div (f := fun a : ℝ ↦ a ^ (1 / 2 : ℝ))
      (g := fun a ↦ Real.sinh (a * Real.log N / 2) ^ 2)
      (Real.continuous_rpow_const (by norm_num)).continuousAt (by fun_prop) (pow_ne_zero 2 hsa)
  have hint2 := hsw.2.1
  calc ∫ a in δ..δ', ∫ v, wIntegrand N a v * Real.sqrt |v|
      ≤ ∫ a in δ..δ', π * Real.sqrt 2 * (a ^ (1 / 2 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2) :=
        intervalIntegral.integral_mono_on hδδ' hint2 hint h1
    _ = π * Real.sqrt 2 * ∫ a in δ..δ', a ^ (1 / 2 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ π * Real.sqrt 2 * weightJ N δ (1 / 2) := by
        gcongr
        exact integral_le_weightJ hN hδ hδδ' (by norm_num)

/-! ## (ii): the integral against `Re ψ(1/4 + iu/2) - log π` -/

lemma log_one_add_le_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ Real.sqrt y := by
  have hs := Real.sqrt_nonneg y
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have h := Real.sum_le_exp_of_nonneg hs 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h1 : 1 + y ≤ Real.exp (Real.sqrt y) := by
    nlinarith [mul_nonneg hs (sq_nonneg (Real.sqrt y - 3 / 2))]
  calc Real.log (1 + y) ≤ Real.log (Real.exp (Real.sqrt y)) := Real.log_le_log (by linarith) h1
    _ = Real.sqrt y := Real.log_exp _

lemma continuousOn_digamma : ContinuousOn Complex.digamma {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs' : (0 : ℝ) < s.re := hs
    refine (Complex.differentiableAt_Gamma s fun m h ↦ ?_).differentiableWithinAt
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hderiv : ContinuousOn (deriv Complex.Gamma) {s | 0 < s.re} :=
    (hd.analyticOnNhd hU).deriv.continuousOn
  intro s hs
  exact (hderiv s hs).div (hd.continuousOn s hs) (Complex.Gamma_ne_zero_of_re_pos hs)

lemma continuous_re_digamma_line :
    Continuous fun u : ℝ ↦ (Complex.digamma (1 / 4 + I * u / 2)).re := by
  refine Complex.continuous_re.comp ?_
  refine continuousOn_digamma.comp_continuous (by fun_prop) fun u ↦ ?_
  show (0 : ℝ) < (1 / 4 + I * u / 2 : ℂ).re
  simp

/-- (ii): `(1/2π) ∫ w(t - u) (Re ψ(1/4 + iu/2) - log π) du ≤
(κ(N, δ) - κ(N, δ')) log((t + 1/2)/2π) + J_{1/2}/√(2t + 1)`. -/
lemma integral_w_digamma_le (h21 : lemma_2_1) (h24 : lemma_2_4) (hB2 : Inputs.IntegralPoissonSqrt)
    (hA5 : Inputs.DigammaReal) {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (ht : 0 < t) :
    1 / (2 * π) * ∫ u : ℝ, wR N δ δ' (t - u) *
        ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) ≤
      (kappa N δ - kappa N δ') * Real.log ((t + 1 / 2) / (2 * π)) +
        weightJ N δ (1 / 2) / Real.sqrt (2 * t + 1) := by
  have hπ := Real.pi_pos
  have htt : 0 < t + 1 / 2 := by linarith
  have hℓ : 0 < (t + 1 / 2) / (2 * π) := by positivity
  set ℓ := (t + 1 / 2) / (2 * π) with hℓdef
  set φ : ℝ → ℝ := fun u ↦ (Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π with hφ
  set c₀ := (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log π
  have hup : ∀ u : ℝ, φ u ≤ Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by
    intro u
    have h1 := h24 (u / 2)
    have he : (1 / 4 : ℂ) + ((u / 2 : ℝ) : ℂ) * I = 1 / 4 + I * u / 2 := by push_cast; ring
    rw [he] at h1
    have h2 : Real.log (1 / 4 + |u / 2|) - Real.log π = Real.log ((|u| + 1 / 2) / (2 * π)) := by
      rw [← Real.log_div (by positivity) hπ.ne']
      congr 1
      rw [abs_div, abs_two]
      field_simp
      ring
    have h3 : (|u| + 1 / 2) / (2 * π) ≤ ℓ * (1 + |t - u| / (t + 1 / 2)) := by
      have h4 : |u| ≤ t + |t - u| := by
        have := abs_sub_abs_le_abs_sub u t
        rw [abs_of_pos ht, abs_sub_comm] at this
        linarith
      have e : ℓ * (1 + |t - u| / (t + 1 / 2)) = (t + 1 / 2 + |t - u|) / (2 * π) := by
        rw [hℓdef]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h5 : Real.log ((|u| + 1 / 2) / (2 * π)) ≤
        Real.log ℓ + Real.log (1 + |t - u| / (t + 1 / 2)) := by
      rw [← Real.log_mul hℓ.ne' (by positivity)]
      exact Real.log_le_log (by positivity) h3
    have h6 := log_one_add_le_sqrt (y := |t - u| / (t + 1 / 2)) (by positivity)
    rw [Real.sqrt_div' _ htt.le] at h6
    simp only [hφ]
    linarith
  have hlow : ∀ u : ℝ, c₀ ≤ φ u := by
    intro u
    have h1 := hA5.1 (1 / 4) (u / 2) (by norm_num)
    have he : ((1 / 4 : ℝ) : ℂ) + ((u / 2 : ℝ) : ℂ) * I = 1 / 4 + I * u / 2 := by push_cast; ring
    rw [he] at h1
    simp only [hφ, c₀]
    linarith
  obtain ⟨hwi, hwint⟩ := integral_wR h21 hN hδ hδδ'
  obtain ⟨hwsi, hwsint⟩ := integral_wR_sqrt_le hB2 hN hδ hδδ'
  have hwt : Integrable (fun u ↦ wR N δ δ' (t - u)) := hwi.comp_sub_left t
  have hwst : Integrable (fun u ↦ wR N δ δ' (t - u) * Real.sqrt |t - u|) :=
    hwsi.comp_sub_left (f := fun v ↦ wR N δ δ' v * Real.sqrt |v|) t
  have hg : Integrable (fun u ↦ wR N δ δ' (t - u) *
      (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2))) := by
    have := (hwt.mul_const (Real.log ℓ)).add (hwst.div_const (Real.sqrt (t + 1 / 2)))
    refine this.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hf : Integrable (fun u ↦ wR N δ δ' (t - u) * φ u) := by
    have hb := (hwt.mul_const (|c₀| + |Real.log ℓ|)).add
      (hwst.div_const (Real.sqrt (t + 1 / 2)))
    refine hb.mono' (hwt.aestronglyMeasurable.mul
      (continuous_re_digamma_line.sub continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    have hw0 := wR_nonneg (N := N) hδ hδδ' (t - u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    have habs : |φ u| ≤ |c₀| + |Real.log ℓ| + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by
      have h1 := hup u
      have h2 := hlow u
      have h3 : 0 ≤ Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by positivity
      rw [abs_le]
      constructor
      · linarith [neg_abs_le c₀, abs_nonneg (Real.log ℓ)]
      · linarith [le_abs_self (Real.log ℓ), abs_nonneg c₀]
    calc wR N δ δ' (t - u) * |φ u|
        ≤ wR N δ δ' (t - u) * (|c₀| + |Real.log ℓ| +
          Real.sqrt |t - u| / Real.sqrt (t + 1 / 2)) := by gcongr
      _ = wR N δ δ' (t - u) * (|c₀| + |Real.log ℓ|) +
          wR N δ δ' (t - u) * Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by ring
  have hmono : ∫ u, wR N δ δ' (t - u) * φ u ≤
      ∫ u, wR N δ δ' (t - u) * (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2)) :=
    integral_mono hf hg fun u ↦ mul_le_mul_of_nonneg_left (hup u) (wR_nonneg hδ hδδ' (t - u))
  have hsplit : ∫ u, wR N δ δ' (t - u) *
      (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2)) =
      Real.log ℓ * (2 * π * (kappa N δ - kappa N δ')) +
        (∫ v, wR N δ δ' v * Real.sqrt |v|) / Real.sqrt (t + 1 / 2) := by
    have e1 : (fun u ↦ wR N δ δ' (t - u) *
        (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2))) =
        fun u ↦ wR N δ δ' (t - u) * Real.log ℓ +
          wR N δ δ' (t - u) * Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by
      ext u
      ring
    rw [e1, integral_add (hwt.mul_const _) (hwst.div_const _), integral_mul_const, integral_div,
      integral_sub_left_eq_self (fun v ↦ wR N δ δ' v) volume t,
      integral_sub_left_eq_self (fun v ↦ wR N δ δ' v * Real.sqrt |v|) volume t, hwint]
    ring
  have hsq2 : Real.sqrt (2 * t + 1) = Real.sqrt 2 * Real.sqrt (t + 1 / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hst : 0 < Real.sqrt (t + 1 / 2) := Real.sqrt_pos.2 htt
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hfinal : ∫ u, wR N δ δ' (t - u) * φ u ≤ Real.log ℓ * (2 * π * (kappa N δ - kappa N δ')) +
      π * Real.sqrt 2 * weightJ N δ (1 / 2) / Real.sqrt (t + 1 / 2) := by
    refine hmono.trans (le_of_eq_of_le hsplit ?_)
    gcongr
  have e1 : 1 / (2 * π) * (Real.log ℓ * (2 * π * (kappa N δ - kappa N δ')) +
      π * Real.sqrt 2 * weightJ N δ (1 / 2) / Real.sqrt (t + 1 / 2)) =
      (kappa N δ - kappa N δ') * Real.log ℓ +
        Real.sqrt 2 * weightJ N δ (1 / 2) / (2 * Real.sqrt (t + 1 / 2)) := by
    field_simp
  have e2 : weightJ N δ (1 / 2) / Real.sqrt (2 * t + 1) =
      Real.sqrt 2 * weightJ N δ (1 / 2) / (2 * Real.sqrt (t + 1 / 2)) := by
    rw [hsq2, div_eq_div_iff (by positivity) (by positivity)]
    rw [show Real.sqrt 2 * weightJ N δ (1 / 2) * (Real.sqrt 2 * Real.sqrt (t + 1 / 2)) =
      (Real.sqrt 2 * Real.sqrt 2) * weightJ N δ (1 / 2) * Real.sqrt (t + 1 / 2) by ring,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [e2, ← e1]
  exact mul_le_mul_of_nonneg_left hfinal (by positivity)

/-! ## (iii): the term `2 Re w(t + i/2)` -/

lemma norm_sin_sq_le (x y : ℝ) : ‖Complex.sin (x + y * I)‖ ^ 2 ≤ Real.cosh y ^ 2 := by
  have e : Complex.sin (x + y * I) = ((Real.sin x * Real.cosh y : ℝ) : ℂ) +
      ((Real.cos x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.cosh_sq y
  have h3 : Real.sin x ^ 2 * Real.sinh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 =
      Real.sinh y ^ 2 := by
    rw [← add_mul, h1, one_mul]
  rw [mul_pow, mul_pow, h2]
  nlinarith [h3, Real.sin_sq_le_one x]

lemma t_sq_le_norm {a t : ℝ} (ht : 0 < t) :
    t ^ 2 ≤ ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 2) ^ 2‖ := by
  have hsq : ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 2) ^ 2‖ ^ 2 = (a ^ 2 + t ^ 2 - 1 / 4) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
    ring
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hsq]
  nlinarith [sq_nonneg (a ^ 2 - 1 / 4), sq_nonneg a, sq_nonneg t]

/-- (iii): `2 Re w(t + i/2) ≤ 2 cosh²(log N/4) J_1/t²`. -/
lemma re_wfun_le {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ht : 0 < t) :
    2 * (wfun N δ δ' (t + I / 2)).re ≤
      2 * Real.cosh (Real.log N / 4) ^ 2 * weightJ N δ 1 / t ^ 2 := by
  have hL := Real.log_pos hN
  have hz : ((t : ℂ) + I / 2) * Real.log N / 2 =
      ((t * Real.log N / 2 : ℝ) : ℂ) + ((Real.log N / 4 : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hsin := norm_sin_sq_le (t * Real.log N / 2) (Real.log N / 4)
  rw [← hz] at hsin
  have hint : ‖∫ a in δ..δ', (a : ℂ) / ((a ^ 2 + ((t : ℂ) + I / 2) ^ 2) *
      ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))‖ ≤
      ∫ a in δ..δ', a ^ (1 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2 / t ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hδδ' (ae_of_all _ fun a ha ↦ ?_) ?_
    · have ha0 : 0 < a := hδ.trans ha.1
      have hs := sinh_half_pos hN ha0
      have hn := t_sq_le_norm (a := a) ht
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos (pow_pos hs 2), Real.rpow_one]
      rw [div_div, div_le_div_iff_of_pos_left ha0
        (mul_pos (lt_of_lt_of_le (by positivity) hn) (pow_pos hs 2)) (by positivity)]
      calc Real.sinh (a * Real.log N / 2) ^ 2 * t ^ 2
          ≤ Real.sinh (a * Real.log N / 2) ^ 2 * ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 2) ^ 2‖ := by
            gcongr
        _ = ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 2) ^ 2‖ * Real.sinh (a * Real.log N / 2) ^ 2 := by
            ring
    · apply ContinuousOn.intervalIntegrable
      intro a ha
      rw [uIcc_of_le hδδ'] at ha
      have ha0 : 0 < a := hδ.trans_le ha.1
      have hs := (sinh_half_pos hN ha0).ne'
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.div_const
      exact ContinuousAt.div (f := fun a : ℝ ↦ a ^ (1 : ℝ))
        (g := fun a ↦ Real.sinh (a * Real.log N / 2) ^ 2)
        (Real.continuous_rpow_const (by norm_num)).continuousAt (by fun_prop) (pow_ne_zero 2 hs)
  have hJ : ∫ a in δ..δ', a ^ (1 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2 / t ^ 2 ≤
      weightJ N δ 1 / t ^ 2 := by
    rw [intervalIntegral.integral_div]
    gcongr
    exact integral_le_weightJ hN hδ hδδ' (by norm_num)
  calc 2 * (wfun N δ δ' (t + I / 2)).re ≤ 2 * ‖wfun N δ δ' (t + I / 2)‖ := by
        gcongr
        exact Complex.re_le_norm _
    _ ≤ 2 * (Real.cosh (Real.log N / 4) ^ 2 * (weightJ N δ 1 / t ^ 2)) := by
        gcongr
        unfold wfun
        rw [norm_mul, norm_pow]
        exact mul_le_mul hsin (hint.trans hJ) (norm_nonneg _) (by positivity)
    _ = 2 * Real.cosh (Real.log N / 4) ^ 2 * weightJ N δ 1 / t ^ 2 := by ring

/-! ## The prime sum, `log(1/|ζ(s')|)`, and `δ' → ∞` -/

lemma prime_sum_le (N δ δ' t : ℝ) :
    -∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        weightIfin N δ δ' n * Real.cos (t * Real.log n) ≤
      dirichletX N δ t + ∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n /
        Real.sqrt n * |weightI N δ n - weightIfin N δ δ' n| := by
  unfold dirichletX coeffA
  rw [← sub_nonneg]
  have : -∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        weightI N δ n * Real.cos (t * Real.log n) +
      ∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        |weightI N δ n - weightIfin N δ δ' n| -
      -∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        weightIfin N δ δ' n * Real.cos (t * Real.log n) =
      ∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (|weightI N δ n - weightIfin N δ δ' n| -
          (weightI N δ n - weightIfin N δ δ' n) * Real.cos (t * Real.log n)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, mul_assoc]
    ring
  rw [this]
  refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.sqrt_nonneg _)) ?_
  have h1 : (weightI N δ n - weightIfin N δ δ' n) * Real.cos (t * Real.log n) ≤
      |weightI N δ n - weightIfin N δ δ' n| := by
    calc (weightI N δ n - weightIfin N δ δ' n) * Real.cos (t * Real.log n)
        ≤ |(weightI N δ n - weightIfin N δ δ' n) * Real.cos (t * Real.log n)| := le_abs_self _
      _ = |weightI N δ n - weightIfin N δ δ' n| * |Real.cos (t * Real.log n)| := abs_mul _ _
      _ ≤ |weightI N δ n - weightIfin N δ δ' n| * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = _ := mul_one _
  linarith

lemma weightIfin_eq_gI {N δ δ' y : ℝ} (hN : 0 < N) (hy : 0 < y) :
    weightIfin N δ δ' y = ∫ a in δ..δ', gI (Real.log y) (Real.log N) a := by
  unfold weightIfin gI
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  simp only [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hN]
  rw [← Real.exp_add]
  ring_nf

lemma tendsto_prime_error {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    Tendsto (fun δ' ↦ ∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n /
      Real.sqrt n * |weightI N δ n - weightIfin N δ δ' n|) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ n ∈ Finset.range ⌈N⌉₊, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun n hn ↦ ?_
  rcases eq_or_ne (ArithmeticFunction.vonMangoldt n) 0 with h | h
  · simp [h]
  have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hpp.one_lt
  have hnN : (n : ℝ) < N := (Nat.lt_ceil).1 (Finset.mem_range.1 hn)
  have hA : 0 < Real.log n := Real.log_pos hn1
  have hAB : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) hnN.le
  have hint := integrableOn_gI hA (Real.log_pos hN) hAB hδ
  have h1 : Tendsto (fun δ' ↦ weightIfin N δ δ' n) atTop (𝓝 (weightI N δ n)) := by
    simp_rw [weightIfin_eq_gI (by linarith : (0 : ℝ) < N) (by linarith : (0 : ℝ) < n),
      weightI_eq_gI (by linarith : (0 : ℝ) < N) (by linarith : (0 : ℝ) < n)]
    exact intervalIntegral_tendsto_integral_Ioi δ hint tendsto_id
  have h2 := ((tendsto_const_nhds (x := weightI N δ n)).sub h1).abs.const_mul
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
  simpa using h2

/-- `log(1/|ζ(1/2 + δ' + it)|) ≤ 1/(δ' - 1/2)` for `δ' > 1/2` (C2). -/
lemma log_inv_zeta_le (hC2 : Inputs.ZetaRightOfOne) {δ' t : ℝ} (hδ' : 1 / 2 < δ') :
    Real.log (1 / ‖riemannZeta (1 / 2 + δ' + t * I)‖) ≤ 1 / (δ' - 1 / 2) := by
  set s : ℂ := 1 / 2 + δ' + t * I
  have hre : s.re = 1 / 2 + δ' := by simp [s]
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
  have h1 := hC2.1 s hs1
  have h2 := hC2.2 s.re hs1
  have h3 : 1 ≤ (riemannZeta (2 * (s.re : ℂ))).re := by
    have := one_le_riemannZeta_re (σ := 2 * s.re) (by linarith)
    push_cast at this
    exact this
  have h4 : 1 ≤ (riemannZeta (s.re : ℂ)).re := one_le_riemannZeta_re hs1
  have h5 : 1 / ‖riemannZeta s‖ ≤ s.re / (s.re - 1) := by
    refine h1.trans ?_
    calc (riemannZeta (s.re : ℂ)).re / (riemannZeta (2 * (s.re : ℂ))).re
        ≤ (riemannZeta (s.re : ℂ)).re / 1 := div_le_div_of_nonneg_left (by linarith) one_pos h3
      _ ≤ s.re / (s.re - 1) := by rw [div_one]; exact h2
  have h6 : 0 < 1 / ‖riemannZeta s‖ := by
    have := norm_pos_iff.2 hz
    positivity
  calc Real.log (1 / ‖riemannZeta s‖) ≤ Real.log (s.re / (s.re - 1)) := Real.log_le_log h6 h5
    _ ≤ s.re / (s.re - 1) - 1 := Real.log_le_sub_one_of_pos (by
        have : 0 < s.re - 1 := by linarith
        positivity)
    _ = 1 / (δ' - 1 / 2) := by
        have hne : δ' - 1 / 2 ≠ 0 := by linarith
        rw [hre, show 1 / 2 + δ' - 1 = δ' - 1 / 2 by ring, div_sub_one hne,
          show 1 / 2 + δ' - (δ' - 1 / 2) = 1 by ring]

lemma tendsto_kappa_atTop {N : ℝ} (hN : 1 < N) : Tendsto (fun δ' ↦ kappa N δ') atTop (𝓝 0) := by
  have hL := Real.log_pos hN
  have hq : Tendsto (fun δ' : ℝ ↦ N ^ (-δ')) atTop (𝓝 0) := by
    have e : (fun δ' : ℝ ↦ N ^ (-δ')) = fun δ' ↦ Real.exp (-(δ' * Real.log N)) := by
      ext δ'
      rw [Real.rpow_def_of_pos (by linarith)]
      ring_nf
    rw [e]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hL)
  have hc : ContinuousAt (fun q : ℝ ↦ Real.log (1 / (1 - q)) / Real.log N) 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.log _ (by norm_num)
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have := hc.tendsto.comp hq
  have h0 : Real.log (1 / (1 - 0)) / Real.log N = 0 := by simp
  rw [h0] at this
  exact this

/-! ## Proposition 2.2 -/

/-- **Proposition 2.2**, from (2.6) (`ineq_2_6`), Lemmas 2.1 and 2.4, B2, A5 and C2. -/
theorem proof_proposition_2_2 (h26 : ineq_2_6) (h21 : lemma_2_1) (h24 : lemma_2_4)
    (hB2 : Inputs.IntegralPoissonSqrt) (hA5 : Inputs.DigammaReal)
    (hC2 : Inputs.ZetaRightOfOne) : proposition_2_2 := by
  intro hRH N δ hN hδ t ht
  set ℓ := (t + 1 / 2) / (2 * π) with hℓ
  set E : ℝ → ℝ := fun δ' ↦ ∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n /
      Real.sqrt n * |weightI N δ n - weightIfin N δ δ' n| with hE
  set ε : ℝ → ℝ := fun δ' ↦ 1 / (δ' - 1 / 2) + kappa N δ' * |Real.log ℓ| + E δ' with hε
  have hbound : ∀ δ', max δ 1 < δ' →
      Real.log (1 / ‖riemannZeta (1 / 2 + δ + t * I)‖) ≤
        kappa N δ * Real.log ℓ + remainderR N δ t + dirichletX N δ t + ε δ' := by
    intro δ' hδ'
    have hδδ' : δ < δ' := lt_of_le_of_lt (le_max_left _ _) hδ'
    have h1δ' : 1 < δ' := lt_of_le_of_lt (le_max_right _ _) hδ'
    have h := h26 hRH N δ δ' t hN hδ hδδ' ht
    simp_rw [wfun_ofReal, Complex.ofReal_re] at h
    have ha := log_inv_zeta_le hC2 (t := t) (by linarith : (1 : ℝ) / 2 < δ')
    have hb := re_wfun_le hN hδ hδδ'.le ht
    have hc := integral_w_digamma_le h21 h24 hB2 hA5 hN hδ hδδ'.le ht
    rw [← hℓ] at hc
    have hd := prime_sum_le N δ δ' t
    have hk : 0 ≤ kappa N δ' := kappa_nonneg hN (by linarith)
    have he : -(kappa N δ' * Real.log ℓ) ≤ kappa N δ' * |Real.log ℓ| := by
      have := neg_abs_le (Real.log ℓ)
      nlinarith
    unfold remainderR
    simp only [hε, hE]
    linarith
  have htend : Tendsto ε atTop (𝓝 0) := by
    have t0 : Tendsto (fun δ' : ℝ ↦ δ' - 1 / 2) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-(1 / 2)) tendsto_id).congr fun x ↦ by
        simp [sub_eq_add_neg]
    have t1 : Tendsto (fun δ' : ℝ ↦ 1 / (δ' - 1 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop t0
    have t2 := (tendsto_kappa_atTop hN).mul_const |Real.log ℓ|
    have t3 := tendsto_prime_error hN hδ
    have := (t1.add t2).add t3
    rw [zero_mul, add_zero, add_zero] at this
    exact this
  have := ge_of_tendsto (tendsto_const_nhds.add htend)
    ((eventually_gt_atTop (max δ 1)).mono hbound)
  simpa using this

end MertensNote
