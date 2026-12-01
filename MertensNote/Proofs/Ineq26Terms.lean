/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Ineq26

/-!
# The terms of the explicit formula for the test function of (2.5) (proof of (2.6))

For `F(x) = e^{2πitx} m̂(x)` the terms of E3 are computed here:

* on the real line `m = g + w`, with `g, w ≥ 0`, and `∫ m(v) e^{-2πivξ} dv = m̂(ξ)`;
* `Φ(0) + Φ(1) = 2 Re m(t + i/2)`, and `2 Re ∫_δ^{δ'} P_a(t + i/2) da = log|s'(s' - 1)/(s(s - 1))|`
  (`s = 1/2 + δ + it`, `s' = 1/2 + δ' + it`);
* the `Γ`-terms of E3 are `(1/2π) ∫ m(t - u) (Re ψ(1/4 + iu/2) - log π) du` (Gauss's integral A1,
  the Fourier transform of `m`, and Tonelli);
* `(1/2π) ∫ g(t - u) (Re ψ(1/4 + iu/2) - log π) du = log|Γ(s'/2)/Γ(s/2)| - ((δ' - δ)/2) log π`
  (A2);
* the sum over primes is `2π ∑_{n < N} Λ(n) n^{-1/2} I_n^{(δ')} cos(t log n)`.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-! ## `m` on the real line -/

/-- `m` on the real line: `m(v) = g(v) + w(v)`. -/
noncomputable def mR (N δ δ' v : ℝ) : ℝ := gfun δ δ' v + wR N δ δ' v

lemma poisson_add_wIntegrand (N a v : ℝ) :
    poisson a v + wIntegrand N a v = (majorant a N v).re := by
  rw [wIntegrand_eq_majorant]
  ring

lemma intervalIntegrable_wIntegrand {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (v : ℝ) : IntervalIntegrable (fun a ↦ wIntegrand N a v) volume δ δ' := by
  refine ContinuousOn.intervalIntegrable_of_Icc hδδ' ?_
  unfold wIntegrand
  refine ContinuousOn.div (by fun_prop) ?_ fun a ha ↦ ?_
  · exact (((continuous_pow 2).add continuous_const).mul
      ((Real.continuous_sinh.comp (by fun_prop)).pow 2)).continuousOn
  · have ha0 : 0 < a := hδ.trans_le ha.1
    have := sinh_half_pos hN ha0
    positivity

lemma mfun_ofReal {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (v : ℝ) :
    mfun N δ δ' v = (mR N δ δ' v : ℂ) := by
  have e : ∀ a : ℝ, majorant a N v = ((a / (a ^ 2 + v ^ 2) + wIntegrand N a v : ℝ) : ℂ) := by
    intro a
    rw [show a / (a ^ 2 + v ^ 2) = poisson a v from rfl, poisson_add_wIntegrand, majorant_ofReal,
      Complex.ofReal_re]
  unfold mfun mR
  simp_rw [e]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_add
    ((continuousOn_poisson hδ v).intervalIntegrable_of_Icc hδδ')
    (intervalIntegrable_wIntegrand hN hδ hδδ' v), ← wR_eq_integral, integral_poisson hδ hδδ' v]

lemma mR_nonneg {N δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (v : ℝ) : 0 ≤ mR N δ δ' v :=
  add_nonneg (gfun_nonneg hδ hδδ' v) (wR_nonneg hδ hδδ' v)

lemma wIntegrand_le_of_mem {N δ δ' a : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : a ∈ Icc δ δ') (v : ℝ) :
    wIntegrand N a v ≤ δ' / Real.sinh (δ * Real.log N / 2) ^ 2 * (1 / (δ ^ 2 + v ^ 2)) := by
  have ha0 : 0 < a := hδ.trans_le ha.1
  have hs := sinh_half_pos hN hδ
  have hsa := sinh_half_le hN hδ.le ha.1
  refine (wIntegrand_le hN ha0 v).trans ?_
  unfold poisson
  rw [div_div, div_mul_div_comm, mul_one]
  apply div_le_div₀ (by linarith [ha.2]) ha.2 (by positivity)
  have h1 : δ ^ 2 + v ^ 2 ≤ a ^ 2 + v ^ 2 := by nlinarith [ha.1]
  calc Real.sinh (δ * Real.log N / 2) ^ 2 * (δ ^ 2 + v ^ 2)
      ≤ Real.sinh (a * Real.log N / 2) ^ 2 * (δ ^ 2 + v ^ 2) := by gcongr
    _ ≤ Real.sinh (a * Real.log N / 2) ^ 2 * (a ^ 2 + v ^ 2) := by gcongr
    _ = (a ^ 2 + v ^ 2) * Real.sinh (a * Real.log N / 2) ^ 2 := by ring

lemma wR_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (v : ℝ) :
    wR N δ δ' v ≤
      (δ' - δ) * (δ' / Real.sinh (δ * Real.log N / 2) ^ 2) * (1 / (δ ^ 2 + v ^ 2)) := by
  rw [wR_eq_integral]
  have h := intervalIntegral.integral_mono_on hδδ' (intervalIntegrable_wIntegrand hN hδ hδδ' v)
    intervalIntegrable_const (fun a ha ↦ wIntegrand_le_of_mem hN hδ ha v)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- `0 ≤ m(v) ≤ C_m/(δ² + v²)`. -/
noncomputable def constM (N δ δ' : ℝ) : ℝ :=
  (δ' ^ 2 - δ ^ 2) / 2 + (δ' - δ) * (δ' / Real.sinh (δ * Real.log N / 2) ^ 2)

lemma mR_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (v : ℝ) :
    mR N δ δ' v ≤ constM N δ δ' * (1 / (δ ^ 2 + v ^ 2)) := by
  have h1 := gfun_le hδ hδδ' v
  have h2 := wR_le hN hδ hδδ' v
  unfold mR constM
  rw [add_mul]
  linarith

lemma measurable_wR {N δ δ' : ℝ} (hδδ' : δ ≤ δ') : Measurable (wR N δ δ') := by
  have h : wR N δ δ' = fun v ↦ ∫ a in Ioc δ δ', wIntegrand N a v := by
    funext v
    rw [wR_eq_integral, intervalIntegral.integral_of_le hδδ']
  rw [h]
  have hm : StronglyMeasurable (Function.uncurry fun v a ↦ wIntegrand N a v) :=
    ((measurable_wIntegrand N).comp measurable_swap).stronglyMeasurable
  exact (hm.integral_prod_right (ν := volume.restrict (Ioc δ δ'))).measurable

lemma measurable_mR {N δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') : Measurable (mR N δ δ') :=
  (continuous_gfun hδ (hδ.trans_le hδδ')).measurable.add (measurable_wR hδδ')

lemma integrable_of_le_inv_sq {δ C : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v) (hfC : ∀ v, f v ≤ C * (1 / (δ ^ 2 + v ^ 2))) : Integrable f :=
  ((integrable_inv_sq_add hδ).const_mul C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 v)]; exact hfC v)

lemma integrable_mR {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Integrable (mR N δ δ') :=
  integrable_of_le_inv_sq hδ (measurable_mR hδ hδδ') (mR_nonneg hδ hδδ') (mR_le hN hδ hδδ')

/-! ## The Fourier transform of `m` -/

lemma norm_majorant_le {N δ δ' a : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : a ∈ Ioc δ δ') (v : ℝ) :
    ‖majorant a N v‖ ≤
      (δ' + δ' / Real.sinh (δ * Real.log N / 2) ^ 2) * (1 / (δ ^ 2 + v ^ 2)) := by
  have ha0 : 0 < a := hδ.trans ha.1
  have e : majorant a N v = ((poisson a v + wIntegrand N a v : ℝ) : ℂ) := by
    rw [poisson_add_wIntegrand, majorant_ofReal, Complex.ofReal_re]
  have hp0 : 0 ≤ poisson a v := by unfold poisson; positivity
  rw [e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg hp0 (wIntegrand_nonneg ha0.le v))]
  have h1 : poisson a v ≤ δ' * (1 / (δ ^ 2 + v ^ 2)) := by
    unfold poisson
    rw [mul_one_div]
    apply div_le_div₀ (by linarith [ha.2]) ha.2 (by positivity)
    nlinarith [ha.1]
  have h2 := wIntegrand_le_of_mem hN hδ (Ioc_subset_Icc_self ha) v
  calc poisson a v + wIntegrand N a v
      ≤ δ' * (1 / (δ ^ 2 + v ^ 2)) +
        δ' / Real.sinh (δ * Real.log N / 2) ^ 2 * (1 / (δ ^ 2 + v ^ 2)) := add_le_add h1 h2
    _ = _ := by ring

/-- `∫ m(v) e^{-2πivξ} dv = m̂(ξ)` (B1, through `fourier_majorant_eq_hatM`). -/
lemma fourier_mfun (hB1 : Inputs.FourierPoissonKernel) {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ)
    (hδδ' : δ ≤ δ') (ξ : ℝ) :
    ∫ v : ℝ, mfun N δ δ' v * Complex.exp (-2 * π * I * v * ξ) = hatm N δ δ' ξ := by
  have e1 : ∀ v : ℝ, mfun N δ δ' v * Complex.exp (-2 * π * I * v * ξ) =
      ∫ a in δ..δ', majorant a N v * Complex.exp (-2 * π * I * v * ξ) := by
    intro v
    unfold mfun
    rw [intervalIntegral.integral_mul_const]
  simp_rw [e1]
  rw [swap_interval_complex (C := δ' + δ' / Real.sinh (δ * Real.log N / 2) ^ 2) hδδ' ?_
    (integrable_inv_sq_add hδ) (fun a ha v ↦ ?_)]
  · unfold hatm
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le hδδ'] at ha
    exact fourier_majorant_eq_hatM hB1 (hδ.trans_le ha.1) N ξ
  · unfold majorant
    fun_prop
  · rw [norm_mul, show (-2 * π * I * v * ξ : ℂ) = ((-2 * π * v * ξ : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_majorant_le hN hδ ha v

/-- `∫ m(t - u) cos(2πux) du = cos(2πtx) m̂(x)`. -/
lemma integral_mR_mul_cos (hB1 : Inputs.FourierPoissonKernel) {N δ δ' : ℝ} (hN : 1 < N)
    (hδ : 0 < δ) (hδδ' : δ ≤ δ') (t x : ℝ) :
    Integrable (fun u ↦ mR N δ δ' (t - u) * Real.cos (2 * π * u * x)) ∧
      ∫ u, mR N δ δ' (t - u) * Real.cos (2 * π * u * x) =
        Real.cos (2 * π * t * x) * hatm N δ δ' x := by
  have hint : Integrable (fun u ↦ mR N δ δ' (t - u)) :=
    (integrable_mR hN hδ hδδ').comp_sub_left t
  have hmeas : Measurable fun u : ℝ ↦ mR N δ δ' (t - u) :=
    (measurable_mR hδ hδδ').comp (measurable_const.sub measurable_id)
  refine ⟨hint.mul_bdd (by fun_prop) (ae_of_all _ fun u ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _), ?_⟩
  have hCint : Integrable
      (fun u : ℝ ↦ (mR N δ δ' (t - u) : ℂ) * Complex.exp (2 * π * I * u * x)) := by
    refine hint.mono' ((Complex.measurable_ofReal.comp hmeas).mul
      (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mR_nonneg hδ hδδ' _),
      show (2 * π * I * u * x : ℂ) = ((2 * π * u * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hC : ∫ u : ℝ, (mR N δ δ' (t - u) : ℂ) * Complex.exp (2 * π * I * u * x) =
      Complex.exp (2 * π * I * t * x) * hatm N δ δ' x := by
    have h1 := integral_sub_left_eq_self
      (fun v : ℝ ↦ (mR N δ δ' v : ℂ) * Complex.exp (2 * π * I * ((t - v : ℝ) : ℂ) * x)) volume t
    simp only [sub_sub_cancel] at h1
    rw [h1, ← fourier_mfun hB1 hN hδ hδδ' x, ← integral_const_mul]
    congr 1
    funext v
    have e : Complex.exp (2 * π * I * ((t - v : ℝ) : ℂ) * x) =
        Complex.exp (2 * π * I * t * x) * Complex.exp (-2 * π * I * v * x) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e, mfun_ofReal hN hδ hδδ']
    ring
  have e2 : ∀ u : ℝ, ((mR N δ δ' (t - u) : ℂ) * Complex.exp (2 * π * I * u * x)).re =
      mR N δ δ' (t - u) * Real.cos (2 * π * u * x) := by
    intro u
    rw [show (2 * π * I * u * x : ℂ) = ((2 * π * u * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have e3 : (Complex.exp (2 * π * I * t * x) * (hatm N δ δ' x : ℂ)).re =
      Real.cos (2 * π * t * x) * hatm N δ δ' x := by
    rw [mul_comm, show (2 * π * I * t * x : ℂ) = ((2 * π * t * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
  have hre := integral_re hCint
  simp only [RCLike.re_to_complex, e2] at hre
  rw [hre, hC, e3]

/-! ## `Φ(0) + Φ(1)` -/

lemma majorant_conj (a N : ℝ) (z : ℂ) :
    majorant a N ((starRingEnd ℂ) z) = (starRingEnd ℂ) (majorant a N z) := by
  have h1 : Complex.sin ((starRingEnd ℂ) z * Real.log N / 2) =
      (starRingEnd ℂ) (Complex.sin (z * Real.log N / 2)) := by
    rw [← Complex.sin_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  unfold majorant
  rw [h1]
  simp only [map_mul, map_div₀, map_add, map_pow, map_one, Complex.conj_ofReal]

lemma mfun_conj {N δ δ' : ℝ} (hδδ' : δ ≤ δ') (z : ℂ) :
    mfun N δ δ' ((starRingEnd ℂ) z) = (starRingEnd ℂ) (mfun N δ δ' z) := by
  unfold mfun
  simp_rw [majorant_conj]
  rw [intervalIntegral.integral_of_le hδδ', intervalIntegral.integral_of_le hδδ', integral_conj]

/-- `g̃(z) = ∫_δ^{δ'} a/(a² + z²) da`. -/
noncomputable def gC (δ δ' : ℝ) (z : ℂ) : ℂ := ∫ a in δ..δ', (a : ℂ) / (a ^ 2 + z ^ 2)

/-- `m = g̃ + w` where `a² + z² ≠ 0` on `[δ, δ']`. -/
lemma mfun_eq_add {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {z : ℂ}
    (hz : ∀ a ∈ Icc δ δ', (a : ℂ) ^ 2 + z ^ 2 ≠ 0) :
    mfun N δ δ' z = gC δ δ' z + wfun N δ δ' z := by
  have hc1 : ContinuousOn (fun a : ℝ ↦ (a : ℂ) / (a ^ 2 + z ^ 2)) (Icc δ δ') :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hz
  have hc2 : ContinuousOn (fun a : ℝ ↦ (a : ℂ) / ((a ^ 2 + z ^ 2) *
      ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))) (Icc δ δ') := by
    refine ContinuousOn.div (by fun_prop) ?_ fun a ha ↦ mul_ne_zero (hz a ha) ?_
    · exact ((by fun_prop : Continuous fun a : ℝ ↦ ((a : ℂ) ^ 2 + z ^ 2)).mul
        (Complex.continuous_ofReal.comp
          ((Real.continuous_sinh.comp (by fun_prop)).pow 2))).continuousOn
    · have := sinh_half_pos hN (hδ.trans_le ha.1)
      exact_mod_cast (by positivity : (0 : ℝ) < Real.sinh (a * Real.log N / 2) ^ 2).ne'
  unfold mfun gC wfun
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (hc1.intervalIntegrable_of_Icc hδδ') ((hc2.intervalIntegrable_of_Icc hδδ').const_mul _)]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  rw [← div_div]
  unfold majorant
  ring

/-- `2 Re g̃(z) = log|δ'² + z²| - log|δ² + z²|`. -/
lemma two_re_gC {δ δ' : ℝ} (hδδ' : δ ≤ δ') {z : ℂ}
    (hz : ∀ a ∈ Icc δ δ', (a : ℂ) ^ 2 + z ^ 2 ≠ 0) :
    2 * (gC δ δ' z).re = Real.log ‖(δ' : ℂ) ^ 2 + z ^ 2‖ - Real.log ‖(δ : ℂ) ^ 2 + z ^ 2‖ := by
  have hc1 : ContinuousOn (fun a : ℝ ↦ (a : ℂ) / (a ^ 2 + z ^ 2)) (Icc δ δ') :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hz
  have hderiv : ∀ a ∈ uIcc δ δ', HasDerivAt (fun a : ℝ ↦ Real.log ‖(a : ℂ) ^ 2 + z ^ 2‖)
      (2 * ((a : ℂ) / (a ^ 2 + z ^ 2)).re) a := by
    intro a ha
    rw [uIcc_of_le hδδ'] at ha
    have hf : HasDerivAt (fun a : ℝ ↦ (a : ℂ) ^ 2 + z ^ 2) (2 * (a : ℂ)) a := by
      have := ((hasDerivAt_id a).ofReal_comp.pow 2).add_const (z ^ 2)
      simpa using this
    have h := hasDerivAt_log_norm hf (hz a ha)
    convert h using 1
    rw [mul_div_assoc, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hint : IntervalIntegrable (fun a : ℝ ↦ 2 * ((a : ℂ) / (a ^ 2 + z ^ 2)).re) volume δ δ' :=
    ((Complex.continuous_re.comp_continuousOn hc1).const_mul 2).intervalIntegrable_of_Icc hδδ'
  unfold gC
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
    (hc1.intervalIntegrable_of_Icc hδδ')]
  simp only [Complex.reCLM_apply]
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hint]

lemma sq_add_eq_mul_conj (a t : ℝ) :
    (a : ℂ) ^ 2 + (t + I / 2) ^ 2 =
      ((1 / 2 + a + t * I : ℂ) - 1) * (starRingEnd ℂ) (1 / 2 + a + t * I) := by
  apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im, map_ofNat] <;> ring

lemma norm_sq_add (a t : ℝ) :
    ‖(a : ℂ) ^ 2 + (t + I / 2) ^ 2‖ = ‖(1 / 2 + a + t * I : ℂ) * (1 / 2 + a + t * I - 1)‖ := by
  rw [sq_add_eq_mul_conj, norm_mul, norm_mul, Complex.norm_conj, mul_comm]

lemma sq_add_ne_zero {a t : ℝ} (ht : t ≠ 0) : (a : ℂ) ^ 2 + (t + I / 2) ^ 2 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [sq] at this
  exact ht (by linarith)

/-- `Φ(0) + Φ(1) = 2 Re m(t + i/2)`. -/
lemma Phi_testF_zero_add_one {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (ht : t ≠ 0) :
    Inputs.Phi (testF N δ δ' t) 0 + Inputs.Phi (testF N δ δ' t) 1 =
      ((2 * (mfun N δ δ' (t + I / 2)).re : ℝ) : ℂ) := by
  have h1 := Phi_testF (s := 1) hN hδ hδδ' (fun a _ ↦ by
    rw [show (t : ℂ) + I * (1 - 1 / 2) = t + I / 2 by ring]
    exact sq_add_ne_zero ht)
  have hc : (t : ℂ) + I * (0 - 1 / 2) = (starRingEnd ℂ) (t + I / 2) := by
    rw [map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have h0 := Phi_testF (s := 0) hN hδ hδδ' (fun a _ ↦ by
    rw [hc, show (a : ℂ) = (starRingEnd ℂ) a by simp, ← map_pow, ← map_pow, ← map_add]
    exact (map_ne_zero _).2 (sq_add_ne_zero ht))
  rw [h0, h1, hc, mfun_conj hδδ', show (t : ℂ) + I * (1 - 1 / 2) = t + I / 2 by ring, add_comm,
    Complex.add_conj]

/-! ## The `Γ`-terms -/

/-- `K(x) = e^{-πx}/(1 - e^{-4πx})`, the kernel of the `Γ`-terms of E3. -/
noncomputable def gaussK (x : ℝ) : ℝ := Real.exp (-(π * x)) / (1 - Real.exp (-(4 * π * x)))

lemma gaussK_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ gaussK x := by
  have hπ := Real.pi_pos
  have : Real.exp (-(4 * π * x)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  exact div_nonneg (Real.exp_pos _).le (by linarith)

/-- Gauss's integral (A1) for `Re ψ(1/4 + iu/2) - Re ψ(1/4)`, with `w = 4πx`. -/
lemma gauss_digamma (hA1 : Inputs.GaussIntegral) (u : ℝ) :
    IntegrableOn (fun x ↦ gaussK x * (1 - Real.cos (2 * π * u * x))) (Ioi 0) ∧
      (Complex.digamma (1 / 4 + I * u / 2)).re - (Complex.digamma (1 / 4)).re =
        4 * π * ∫ x in Ioi 0, gaussK x * (1 - Real.cos (2 * π * u * x)) := by
  have hπ := Real.pi_pos
  obtain ⟨i1, e1⟩ := hA1 (1 / 4 + I * u / 2) (by simp)
  obtain ⟨i0, e0⟩ := hA1 (1 / 4) (by norm_num)
  set h : ℝ → ℝ := fun w ↦ Real.exp (-(w / 4)) * (1 - Real.cos (u * w / 2)) / (1 - Real.exp (-w))
    with hh
  have hre : ∀ w : ℝ, ((((Real.exp (-w) / w : ℝ) : ℂ) -
        Complex.exp (-(1 / 4 + I * u / 2) * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)) -
      (((Real.exp (-w) / w : ℝ) : ℂ) -
        Complex.exp (-(1 / 4) * w) / ((1 - Real.exp (-w) : ℝ) : ℂ))).re = h w := by
    intro w
    rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.div_ofReal_re,
      Complex.div_ofReal_re, Complex.exp_re, Complex.exp_re]
    simp only [hh]
    simp
    ring_nf
  have hD := i1.sub i0
  have hhint : IntegrableOn h (Ioi 0) := by
    have := hD.re
    simp only [RCLike.re_to_complex, Pi.sub_apply, hre] at this
    exact this
  have hdiff : (Complex.digamma (1 / 4 + I * u / 2)).re - (Complex.digamma (1 / 4)).re =
      ∫ w in Ioi 0, h w := by
    rw [e1, e0, ← Complex.sub_re, ← integral_sub i1 i0]
    have := integral_re hD
    simp only [RCLike.re_to_complex, Pi.sub_apply, hre] at this
    exact this.symm
  have hsub : ∫ w in Ioi 0, h w = 4 * π * ∫ x in Ioi 0, h (4 * π * x) := by
    rw [integral_comp_mul_left_Ioi h 0 (by positivity : (0 : ℝ) < 4 * π), mul_zero, smul_eq_mul]
    field_simp
  have hpt : ∀ x : ℝ, h (4 * π * x) = gaussK x * (1 - Real.cos (2 * π * u * x)) := by
    intro x
    simp only [hh, gaussK]
    rw [show 4 * π * x / 4 = π * x by ring, show u * (4 * π * x) / 2 = 2 * π * u * x by ring]
    ring
  refine ⟨?_, ?_⟩
  · have := (integrableOn_Ioi_comp_mul_left_iff h 0 (by positivity : (0 : ℝ) < 4 * π)).2
      (by rwa [mul_zero])
    simp only [hpt] at this
    exact this
  · rw [hdiff, hsub]
    simp only [hpt]

/-- From A2: `f(t - u) (Re ψ(1/4 + iu/2) - log π)` is integrable when `0 ≤ f ≤ C/(δ² + v²)`. -/
lemma integrable_mul_digamma (hA2 : Inputs.PoissonIntegralDigamma) {δ C : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hfC : ∀ v, f v ≤ C * (1 / (δ ^ 2 + v ^ 2))) (t : ℝ) :
    Integrable (fun u ↦ f (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π)) := by
  have hC0 : 0 ≤ C := by
    have h := (hf0 0).trans (hfC 0)
    have hx : 0 < 1 / (δ ^ 2 + 0 ^ 2) := by positivity
    nlinarith
  have hP : Integrable (fun u : ℝ ↦ δ / (δ ^ 2 + (t - u) ^ 2)) :=
    (integrable_poisson hδ).comp_sub_left t
  have hPψ := (hA2 δ hδ t).1
  have hb : Integrable (fun u : ℝ ↦ C / δ * (|δ / (δ ^ 2 + (t - u) ^ 2) *
      (Complex.digamma (1 / 4 + I * u / 2)).re| + |Real.log π| * (δ / (δ ^ 2 + (t - u) ^ 2)))) :=
    (hPψ.abs.add (hP.const_mul _)).const_mul _
  refine hb.mono' ((hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
    (continuous_re_digamma_line.sub continuous_const).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  have hP0 : 0 ≤ δ / (δ ^ 2 + (t - u) ^ 2) := by positivity
  have h1 : f (t - u) ≤ C / δ * (δ / (δ ^ 2 + (t - u) ^ 2)) := by
    calc f (t - u) ≤ C * (1 / (δ ^ 2 + (t - u) ^ 2)) := hfC (t - u)
      _ = C / δ * (δ / (δ ^ 2 + (t - u) ^ 2)) := by field_simp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 _), abs_mul, abs_of_nonneg hP0]
  calc f (t - u) * |(Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π|
      ≤ C / δ * (δ / (δ ^ 2 + (t - u) ^ 2)) *
        (|(Complex.digamma (1 / 4 + I * u / 2)).re| + |Real.log π|) :=
        mul_le_mul h1 (abs_sub _ _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The `Γ`-terms: `∫ m(t - u) (Re ψ(1/4 + iu/2) - log π) du =
(Re ψ(1/4) - log π) m̂(0) + 4π ∫_0^∞ K(x) (m̂(0) - cos(2πtx) m̂(x)) dx`. -/
lemma integral_mR_digamma (hA1 : Inputs.GaussIntegral) (hA2 : Inputs.PoissonIntegralDigamma)
    (hB1 : Inputs.FourierPoissonKernel) {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (t : ℝ) :
    ∫ u, mR N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) =
      ((Complex.digamma (1 / 4)).re - Real.log π) * hatm N δ δ' 0 +
        4 * π * ∫ x in Ioi 0,
          gaussK x * (hatm N δ δ' 0 - Real.cos (2 * π * t * x) * hatm N δ δ' x) := by
  have hπ := Real.pi_pos
  set c₀ := (Complex.digamma (1 / 4)).re - Real.log π with hc₀
  set Kint : ℝ → ℝ := fun u ↦ ∫ x in Ioi 0, gaussK x * (1 - Real.cos (2 * π * u * x)) with hKint
  have hφ : ∀ u : ℝ, (Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π =
      c₀ + 4 * π * Kint u := by
    intro u
    have := (gauss_digamma hA1 u).2
    simp only [hc₀, hKint]
    linarith
  have hmint : Integrable (fun u ↦ mR N δ δ' (t - u)) :=
    (integrable_mR hN hδ hδδ').comp_sub_left t
  have hmψ := integrable_mul_digamma hA2 hδ (measurable_mR hδ hδδ') (mR_nonneg hδ hδδ')
    (mR_le hN hδ hδδ') t
  have hmK : Integrable (fun u ↦ mR N δ δ' (t - u) * Kint u) := by
    have := (hmψ.sub (hmint.mul_const c₀)).div_const (4 * π)
    refine this.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.sub_apply]
    rw [hφ u]
    field_simp
    ring
  have hm0 : ∫ u, mR N δ δ' (t - u) = hatm N δ δ' 0 := by
    have := (integral_mR_mul_cos hB1 hN hδ hδδ' t 0).2
    simpa using this
  have hswap : ∫ u, mR N δ δ' (t - u) * Kint u =
      ∫ x in Ioi 0, gaussK x * (hatm N δ δ' 0 - Real.cos (2 * π * t * x) * hatm N δ δ' x) := by
    set F2 : ℝ → ℝ → ℝ :=
      fun u x ↦ mR N δ δ' (t - u) * (gaussK x * (1 - Real.cos (2 * π * u * x))) with hF2
    have hmeasF : Measurable (Function.uncurry F2) := by
      have h1 : Measurable fun p : ℝ × ℝ ↦ mR N δ δ' (t - p.1) :=
        (measurable_mR hδ hδδ').comp (measurable_const.sub measurable_fst)
      have h2 : Measurable fun p : ℝ × ℝ ↦ gaussK p.2 * (1 - Real.cos (2 * π * p.1 * p.2)) := by
        unfold gaussK
        fun_prop
      exact h1.mul h2
    have hF2int : Integrable (Function.uncurry F2) (volume.prod (volume.restrict (Ioi 0))) := by
      rw [integrable_prod_iff hmeasF.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun u ↦ (gauss_digamma hA1 u).1.const_mul (mR N δ δ' (t - u)), ?_⟩
      refine hmK.congr (ae_of_all _ fun u ↦ ?_)
      simp only [Function.uncurry_apply_pair, hF2, hKint]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [Real.norm_of_nonneg]
      exact mul_nonneg (mR_nonneg hδ hδδ' _) (mul_nonneg (gaussK_nonneg hx)
        (by linarith [Real.cos_le_one (2 * π * u * x)]))
    have hL : ∀ u, ∫ x in Ioi 0, F2 u x = mR N δ δ' (t - u) * Kint u :=
      fun u ↦ integral_const_mul _ _
    have hR : ∀ x, ∫ u, F2 u x =
        gaussK x * (hatm N δ δ' 0 - Real.cos (2 * π * t * x) * hatm N δ δ' x) := by
      intro x
      obtain ⟨hci, hcv⟩ := integral_mR_mul_cos hB1 hN hδ hδδ' t x
      have e : ∀ u, F2 u x = gaussK x * (mR N δ δ' (t - u) -
          mR N δ δ' (t - u) * Real.cos (2 * π * u * x)) := by
        intro u
        simp only [hF2]
        ring
      simp_rw [e]
      rw [integral_const_mul, integral_sub hmint hci, hm0, hcv]
    have := integral_integral_swap hF2int
    simp_rw [hL, hR] at this
    exact this
  calc ∫ u, mR N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π)
      = ∫ u, (c₀ * mR N δ δ' (t - u) + 4 * π * (mR N δ δ' (t - u) * Kint u)) := by
        congr 1
        funext u
        rw [hφ u]
        ring
    _ = c₀ * (∫ u, mR N δ δ' (t - u)) + 4 * π * ∫ u, mR N δ δ' (t - u) * Kint u := by
        rw [integral_add (hmint.const_mul c₀) (hmK.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = _ := by rw [hm0, hswap]

end MertensNote
