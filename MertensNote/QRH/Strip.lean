/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Majorant
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# The majorant dominates the Poisson kernel on the strip `|Im z| ≤ 3/8`

The note: `Re M̃_a(x ± iη) = (M_{a-η} + M_{a+η})(x)/2 ≥ (P_{a-η} + P_{a+η})(x)/2 = Re P_a(x ± iη)`,
and the minimum principle gives `Re M̃_a ≥ Re P_a` on the strip. Here this is done for the integrals
over `a`: with `g(z) = ∫_{δ+η}^{δ'+η} P_a(z) da` (`gC`), `Re g(z) ≤ Re m̃(z)` for `|Im z| ≤ η = 3/8`
(`re_gC_le_re_mfunQ`).

* `m̃` is entire (`differentiable_mfunQ`) and bounded on horizontal strips (`norm_mfunQ_le`).
* On `|Im z| < δ + η`, `g(z) = (log(b'² + z²) - log(b² + z²))/2` with the principal logarithm
  (`gC_eq_log`), so `g` is holomorphic there and bounded on `|Im z| ≤ η`.
* On the lines `Im z = ±η`: `Re m̃(x ± iη) = (m_δ(x) + m_δ̄(x))/2`, because
  `sech(2πηξ) e^{∓2πηξ} = 1 ∓ tanh(2πηξ)` and the `tanh` part, odd, contributes only to the
  imaginary part (`re_mfunQ_boundary`); and `Re g(x ± iη) = (g_δ(x) + g_δ̄(x))/2`
  (`re_gC_boundary`). Since `m_δ ≥ g_δ` on `ℝ`, `Re g ≤ Re m̃` there.
* Phragmén–Lindelöf on the strip (Mathlib's `PhragmenLindelof.horizontal_strip`) for the bounded
  function `exp(g - m̃)`.
-/

open Real MeasureTheory Filter Topology Set Asymptotics
open Complex (I)

noncomputable section

namespace MertensNote

namespace QRH

/-! ## `m̃` is entire and bounded on horizontal strips -/

lemma integrable_indicator_Icc_const (A c : ℝ) :
    Integrable ((Icc (-A) A).indicator fun _ : ℝ ↦ c) :=
  (integrableOn_const (C := c) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

lemma norm_exp_two_pi_I_le {ξ A Y : ℝ} {z : ℂ} (hξ : |ξ| ≤ A) (hz : |z.im| ≤ Y) :
    ‖Complex.exp (2 * π * I * ξ * z)‖ ≤ Real.exp (2 * π * A * Y) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (2 * π * I * ξ * z).re = -(2 * π * ξ * z.im) := by simp
  rw [this]
  have hπ := Real.pi_pos
  have hA : 0 ≤ A := (abs_nonneg ξ).trans hξ
  calc -(2 * π * ξ * z.im) ≤ |2 * π * ξ * z.im| := neg_le_abs _
    _ = 2 * π * |ξ| * |z.im| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * π * A * Y := by
        have := abs_nonneg ξ
        have := abs_nonneg z.im
        gcongr

/-- `z ↦ ∫ φ(ξ) e^{2πiξz} dξ` is entire for `φ` continuous, bounded and supported in `[-A, A]`. -/
lemma differentiable_integral_mul_exp {φ : ℝ → ℂ} {A C : ℝ} (hφc : Continuous φ)
    (hφb : ∀ ξ, ‖φ ξ‖ ≤ C) (hsupp : ∀ ξ, A < |ξ| → φ ξ = 0) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ ξ : ℝ, φ ξ * Complex.exp (2 * π * I * ξ * z)) := by
  intro z₀
  have hC : 0 ≤ C := (norm_nonneg _).trans (hφb 0)
  have hπ := Real.pi_pos
  set B := Real.exp (2 * π * |A| * (|z₀.im| + 1)) with hB
  set bound : ℝ → ℝ := (Icc (-|A|) |A|).indicator fun _ ↦ C * (2 * π * |A|) * B with hbound
  have hzball : ∀ z ∈ Metric.ball z₀ 1, |z.im| ≤ |z₀.im| + 1 := by
    intro z hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have h2 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have := abs_sub_abs_le_abs_sub z.im z₀.im
    linarith
  have hφ0 : ∀ ξ, ξ ∉ Icc (-|A|) |A| → φ ξ = 0 := by
    intro ξ hξ
    apply hsupp
    rw [mem_Icc, not_and_or, not_le, not_le] at hξ
    rcases hξ with h | h
    · have := neg_abs_le ξ
      have := le_abs_self A
      rw [abs_of_neg (by linarith [abs_nonneg A])]
      linarith
    · have := le_abs_self A
      rw [abs_of_pos (by linarith [abs_nonneg A])]
      linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z₀)
    (F := fun z ξ ↦ φ ξ * Complex.exp (2 * π * I * ξ * z))
    (F' := fun z ξ ↦ φ ξ * (2 * π * I * ξ * Complex.exp (2 * π * I * ξ * z)))
    (bound := bound) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (hφc.mul (by fun_prop)).aestronglyMeasurable) ?_
    (hφc.mul (by fun_prop)).aestronglyMeasurable ?_ (integrable_indicator_Icc_const _ _) ?_
  · exact key.2.differentiableAt
  · -- integrability at `z₀`
    refine (integrable_indicator_Icc_const |A| (C * B)).mono'
      (hφc.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Icc (-|A|) |A|
    · rw [indicator_of_mem hξ, norm_mul]
      refine mul_le_mul (hφb ξ) ((norm_exp_two_pi_I_le (abs_le.2 hξ)
        (show |z₀.im| ≤ |z₀.im| + 1 by linarith)).trans (le_of_eq rfl)) (norm_nonneg _) hC
    · rw [indicator_of_notMem hξ, hφ0 ξ hξ, zero_mul, norm_zero]
  · -- the bound on the derivative
    refine Eventually.of_forall fun ξ z hz ↦ ?_
    by_cases hξ : ξ ∈ Icc (-|A|) |A|
    · rw [hbound, indicator_of_mem hξ, norm_mul, norm_mul]
      have h1 : ‖(2 * π * I * ξ : ℂ)‖ ≤ 2 * π * |A| := by
        rw [show (2 * π * I * ξ : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        exact mul_le_mul_of_nonneg_left (abs_le.2 hξ) (by positivity)
      have h2 := norm_exp_two_pi_I_le (abs_le.2 hξ) (hzball z hz)
      calc ‖φ ξ‖ * (‖(2 * π * I * ξ : ℂ)‖ * ‖Complex.exp (2 * π * I * ξ * z)‖)
          ≤ C * (2 * π * |A| * B) := by
            gcongr
            · exact hφb ξ
      _ = C * (2 * π * |A|) * B := by ring
    · rw [hbound, indicator_of_notMem hξ, hφ0 ξ hξ, zero_mul, norm_zero]
  · -- the derivative
    refine Eventually.of_forall fun ξ z _ ↦ ?_
    have := ((hasDerivAt_id z).const_mul (2 * π * I * ξ)).cexp.const_mul (φ ξ)
    simpa [mul_comm] using this

lemma differentiable_mfunQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Differentiable ℂ (mfunQ N δ δ') := by
  refine differentiable_integral_mul_exp (A := Real.log N / (2 * π)) (C := bndH N δ δ')
    (Complex.continuous_ofReal.comp (continuous_hatmQ hN hδ hδδ')) (fun ξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_hatmQ_le hN hδ hδδ' ξ
  · rw [hatmQ_eq_zero hN hδ hδδ' hξ.le, Complex.ofReal_zero]

lemma norm_mfunQ_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {z : ℂ} {Y : ℝ}
    (hz : |z.im| ≤ Y) :
    ‖mfunQ N δ δ' z‖ ≤ bndH N δ δ' * Real.exp (2 * π * (Real.log N / (2 * π)) * Y) *
      (2 * (Real.log N / (2 * π))) := by
  set A := Real.log N / (2 * π) with hA
  have hA0 : 0 ≤ A := by have := Real.log_pos hN; have := Real.pi_pos; positivity
  have hB := bndH_nonneg hN hδ hδδ'
  unfold mfunQ
  refine (norm_integral_le_of_norm_le (integrable_indicator_Icc_const A
    (bndH N δ δ' * Real.exp (2 * π * A * Y))) (Eventually.of_forall fun ξ ↦ ?_)).trans
    (le_of_eq ?_)
  · by_cases hξ : ξ ∈ Icc (-A) A
    · rw [indicator_of_mem hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_hatmQ_le hN hδ hδδ' ξ) (norm_exp_two_pi_I_le (abs_le.2 hξ) hz)
        (norm_nonneg _) hB
    · rw [indicator_of_notMem hξ]
      have : A < |ξ| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hξ
        rcases hξ with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      rw [hatmQ_eq_zero hN hδ hδδ' this.le, Complex.ofReal_zero, zero_mul, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    ring

/-! ## `g` on the strip -/

lemma re_sq_add_pos {a : ℝ} {z : ℂ} (h : |z.im| < a) : 0 < ((a : ℂ) ^ 2 + z ^ 2).re := by
  have : ((a : ℂ) ^ 2 + z ^ 2).re = a ^ 2 + z.re ^ 2 - z.im ^ 2 := by
    simp [sq]
    ring
  rw [this]
  have h1 := abs_lt.1 h
  nlinarith [sq_nonneg z.re]

lemma hasDerivAt_log_sq_add {a : ℝ} {z : ℂ} (h : |z.im| < a) :
    HasDerivAt (fun a : ℝ ↦ Complex.log ((a : ℂ) ^ 2 + z ^ 2) / 2)
      ((a : ℂ) / (a ^ 2 + z ^ 2)) a := by
  have hf : HasDerivAt (fun a : ℝ ↦ (a : ℂ) ^ 2 + z ^ 2) (2 * (a : ℂ)) a := by
    have := ((hasDerivAt_id a).ofReal_comp.pow 2).add_const (z ^ 2)
    simpa using this
  have hl := (hf.clog_real (Or.inl (re_sq_add_pos h))).div_const 2
  convert hl using 1 <;> first | rfl | ring

lemma sq_add_ne_zero_of_lt {a : ℝ} {z : ℂ} (h : |z.im| < a) : (a : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
  intro h0
  have := re_sq_add_pos h
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

/-- `g(z) = (log(b'² + z²) - log(b² + z²))/2` for `|Im z| < b ≤ b'`. -/
lemma gC_eq_log {b b' : ℝ} (hbb' : b ≤ b') {z : ℂ} (hz : |z.im| < b) :
    gC b b' z = (Complex.log ((b' : ℂ) ^ 2 + z ^ 2) - Complex.log ((b : ℂ) ^ 2 + z ^ 2)) / 2 := by
  unfold gC
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a : ℝ ↦
    Complex.log ((a : ℂ) ^ 2 + z ^ 2) / 2)]
  · ring
  · intro a ha
    rw [uIcc_of_le hbb'] at ha
    exact hasDerivAt_log_sq_add (hz.trans_le ha.1)
  · refine ContinuousOn.intervalIntegrable_of_Icc hbb' ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha ↦
      sq_add_ne_zero_of_lt (hz.trans_le ha.1)

lemma differentiableOn_gC {b b' : ℝ} (hbb' : b ≤ b') :
    DifferentiableOn ℂ (gC b b') {z : ℂ | |z.im| < b} := by
  have hopen : IsOpen {z : ℂ | |z.im| < b} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine DifferentiableOn.congr (f := fun z : ℂ ↦
    (Complex.log ((b' : ℂ) ^ 2 + z ^ 2) - Complex.log ((b : ℂ) ^ 2 + z ^ 2)) / 2) ?_
    fun z hz ↦ gC_eq_log hbb' hz
  intro z hz
  have h1 : (b' : ℂ) ^ 2 + z ^ 2 ∈ Complex.slitPlane :=
    Or.inl (re_sq_add_pos (lt_of_lt_of_le hz hbb'))
  have h2 : (b : ℂ) ^ 2 + z ^ 2 ∈ Complex.slitPlane := Or.inl (re_sq_add_pos hz)
  have d1 := (Complex.differentiableAt_log h1).comp z
    (g := Complex.log) (f := fun w : ℂ ↦ (b' : ℂ) ^ 2 + w ^ 2) (by fun_prop)
  have d2 := (Complex.differentiableAt_log h2).comp z
    (g := Complex.log) (f := fun w : ℂ ↦ (b : ℂ) ^ 2 + w ^ 2) (by fun_prop)
  exact ((d1.sub d2).div_const 2).differentiableWithinAt

lemma norm_sq_add_ge {a : ℝ} {z : ℂ} (h : |z.im| ≤ a) :
    (a - |z.im|) ^ 2 ≤ ‖(a : ℂ) ^ 2 + z ^ 2‖ := by
  have hprod : (a : ℂ) ^ 2 + z ^ 2 = ((a : ℂ) + I * z) * ((a : ℂ) - I * z) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hprod, norm_mul, sq]
  have h1 : a - |z.im| ≤ ‖(a : ℂ) + I * z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : ((a : ℂ) + I * z).re = a - z.im := by simp; ring
    rw [this]
    have := le_abs_self z.im
    exact le_trans (by linarith) (le_abs_self _)
  have h2 : a - |z.im| ≤ ‖(a : ℂ) - I * z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : ((a : ℂ) - I * z).re = a + z.im := by simp
    rw [this]
    have := neg_abs_le z.im
    exact le_trans (by linarith) (le_abs_self _)
  exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)

lemma norm_gC_le {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') {z : ℂ} (hz : |z.im| ≤ 3 / 8) :
    ‖gC (δ + 3 / 8) (δ' + 3 / 8) z‖ ≤ (δ' - δ) * ((δ' + 3 / 8) / δ ^ 2) := by
  unfold gC
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ + 3 / 8) (b := δ' + 3 / 8)
    (f := fun a : ℝ ↦ (a : ℂ) / (a ^ 2 + z ^ 2)) (C := (δ' + 3 / 8) / δ ^ 2) (fun a ha ↦ by
      rw [uIoc_of_le (by linarith)] at ha
      have ha0 : 0 < a := by linarith [ha.1]
      have hge := norm_sq_add_ge (a := a) (z := z) (by linarith [ha.1])
      have hpos : 0 < (a - |z.im|) ^ 2 := by
        have : 0 < a - |z.im| := by linarith [ha.1]
        positivity
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      calc a / ‖(a : ℂ) ^ 2 + z ^ 2‖ ≤ a / (a - |z.im|) ^ 2 :=
            div_le_div_of_nonneg_left ha0.le hpos hge
        _ ≤ (δ' + 3 / 8) / δ ^ 2 := by
            apply div_le_div₀ (by linarith) ha.2 (by positivity)
            have : δ ≤ a - |z.im| := by linarith [ha.1]
            nlinarith)
  rwa [abs_of_nonneg (by linarith), show δ' + 3 / 8 - (δ + 3 / 8) = δ' - δ by ring,
    mul_comm] at this

/-! ## The boundary values -/

/-- `Re P_a(x + iy₀) = (P_{a - y₀}(x) + P_{a + y₀}(x))/2` for `|y₀| < a`. -/
lemma re_poissonC_shift {a y₀ : ℝ} (h : |y₀| < a) (x : ℝ) :
    ((a : ℂ) / (a ^ 2 + ((x : ℂ) + y₀ * I) ^ 2)).re =
      (poisson (a - y₀) x + poisson (a + y₀) x) / 2 := by
  have h1 := abs_lt.1 h
  have hp1 : (0 : ℝ) < (a - y₀) ^ 2 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hp2 : (0 : ℝ) < (a + y₀) ^ 2 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hsplit : (a : ℂ) / (a ^ 2 + ((x : ℂ) + y₀ * I) ^ 2) =
      (1 / (((a - y₀ : ℝ) : ℂ) + x * I) + 1 / (((a + y₀ : ℝ) : ℂ) - x * I)) / 2 := by
    have hA : ((a - y₀ : ℝ) : ℂ) + x * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hB : ((a + y₀ : ℝ) : ℂ) - x * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hprod : (a : ℂ) ^ 2 + ((x : ℂ) + y₀ * I) ^ 2 =
        (((a - y₀ : ℝ) : ℂ) + x * I) * (((a + y₀ : ℝ) : ℂ) - x * I) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hprod]
    field_simp
    push_cast
    ring
  rw [hsplit, Complex.div_ofNat_re, Complex.add_re]
  unfold poisson
  congr 1
  have hre : ∀ u v : ℝ, (1 / ((u : ℂ) + v * I)).re = u / (u ^ 2 + v ^ 2) := by
    intro u v
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  have e : ((a + y₀ : ℝ) : ℂ) - x * I = ((a + y₀ : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hre, e, hre, neg_sq]

lemma re_gC_boundary {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) {y₀ : ℝ}
    (hy₀ : y₀ = 3 / 8 ∨ y₀ = -(3 / 8)) :
    (gC (δ + 3 / 8) (δ' + 3 / 8) ((x : ℂ) + y₀ * I)).re =
      (gfun δ δ' x + gfun (δ + 3 / 4) (δ' + 3 / 4) x) / 2 := by
  have hy : |y₀| = 3 / 8 := by rcases hy₀ with rfl | rfl <;> norm_num [abs_of_pos]
  have hle : δ + 3 / 8 ≤ δ' + 3 / 8 := by linarith
  have hc : ContinuousOn (fun a : ℝ ↦ (a : ℂ) / (a ^ 2 + ((x : ℂ) + y₀ * I) ^ 2))
      (Icc (δ + 3 / 8) (δ' + 3 / 8)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha ↦
      sq_add_ne_zero_of_lt (by simp [hy]; linarith [ha.1])
  unfold gC
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
    (hc.intervalIntegrable_of_Icc hle)]
  simp only [Complex.reCLM_apply]
  rw [intervalIntegral.integral_congr (g := fun a : ℝ ↦
    (poisson (a - y₀) x + poisson (a + y₀) x) / 2) fun a ha ↦ by
      rw [uIcc_of_le hle] at ha
      exact re_poissonC_shift (by rw [hy]; linarith [ha.1]) x]
  have hpos : ∀ a ∈ Icc (δ + 3 / 8) (δ' + 3 / 8), 0 < a - y₀ ∧ 0 < a + y₀ := by
    intro a ha
    have := abs_le.1 hy.le
    constructor <;> linarith [ha.1]
  have hP1 : IntervalIntegrable (fun a : ℝ ↦ poisson (a - y₀) x) volume (δ + 3 / 8) (δ' + 3 / 8) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    unfold poisson
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha ↦ by
      have := (hpos a ha).1
      positivity
  have hP2 : IntervalIntegrable (fun a : ℝ ↦ poisson (a + y₀) x) volume (δ + 3 / 8) (δ' + 3 / 8) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    unfold poisson
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha ↦ by
      have := (hpos a ha).2
      positivity
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hP1 hP2,
    intervalIntegral.integral_comp_sub_right (fun c ↦ poisson c x),
    intervalIntegral.integral_comp_add_right (fun c ↦ poisson c x)]
  unfold poisson
  rcases hy₀ with rfl | rfl
  · rw [show δ + 3 / 8 - 3 / 8 = δ by ring, show δ' + 3 / 8 - 3 / 8 = δ' by ring,
      show δ + 3 / 8 + 3 / 8 = δ + 3 / 4 by ring, show δ' + 3 / 8 + 3 / 8 = δ' + 3 / 4 by ring,
      integral_poisson hδ hδδ', integral_poisson (by linarith) (by linarith)]
  · rw [show δ + 3 / 8 - -(3 / 8) = δ + 3 / 4 by ring,
      show δ' + 3 / 8 - -(3 / 8) = δ' + 3 / 4 by ring,
      show δ + 3 / 8 + -(3 / 8) = δ by ring, show δ' + 3 / 8 + -(3 / 8) = δ' by ring,
      integral_poisson hδ hδδ', integral_poisson (by linarith) (by linarith)]
    ring


/-! ## `Re m̃` on the boundary lines -/

lemma integrable_of_continuous_supp {φ : ℝ → ℂ} {A : ℝ} (hc : Continuous φ)
    (hs : ∀ ξ, A < |ξ| → φ ξ = 0) : Integrable φ := by
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -|A|)
    (b := |A|)) fun ξ hξ ↦ hs ξ ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hξ
  have := le_abs_self A
  rcases hξ with h | h
  · rw [abs_of_neg (by linarith [abs_nonneg A])]; linarith
  · rw [abs_of_pos (by linarith [abs_nonneg A])]; linarith

lemma continuous_hatm {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Continuous (hatm N δ δ') := by
  set K := (δ' - δ) * (2 * π * δ' * π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2))
  have hK : 0 ≤ K := by
    have := Real.pi_pos
    have : 0 ≤ δ' - δ := by linarith
    have : 0 ≤ δ' := by linarith
    positivity
  have hL : LipschitzWith K.toNNReal (hatm N δ δ') := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
    exact abs_hatm_sub_le hN hδ hδδ'
  exact hL.continuous

/-- `∫ m̂(ξ) e^{2πiξx} dξ = m(x)` for real `x` (the inverse transform, from `Phi_testF`). -/
lemma integral_hatm_exp_real {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) :
    ∫ ξ : ℝ, (hatm N δ δ' ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) = (mR N δ δ' x : ℂ) := by
  have h := Phi_testF (t := x) (s := 1 / 2) hN hδ hδδ' (fun a ha ↦ by
    rw [show (x : ℂ) + I * (1 / 2 - 1 / 2) = x by ring]
    have : (0 : ℝ) < a ^ 2 + x ^ 2 := by have := hδ.trans_le ha.1; positivity
    exact_mod_cast this.ne')
  rw [show (x : ℂ) + I * (1 / 2 - 1 / 2) = x by ring, mfun_ofReal hN hδ hδδ'] at h
  rw [← h]
  unfold Inputs.Phi testF
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [sub_self, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_comm]
  congr 2
  ring

/-- For an odd real `G`, `∫ G(ξ) e^{2πiξx} dξ` is purely imaginary. -/
lemma re_integral_odd {G : ℝ → ℝ} (hG : ∀ ξ, G (-ξ) = -G ξ) (x : ℝ) :
    (∫ ξ : ℝ, (G ξ : ℂ) * Complex.exp (2 * π * I * ξ * x)).re = 0 := by
  set f : ℝ → ℂ := fun ξ ↦ (G ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) with hf
  have h2 : ∀ ξ, f (-ξ) = -(starRingEnd ℂ) (f ξ) := by
    intro ξ
    simp only [hf, hG, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_ofNat, Complex.conj_I]
    push_cast
    ring_nf
  have h1 : ∫ ξ, f ξ = -(starRingEnd ℂ) (∫ ξ, f ξ) := by
    calc ∫ ξ, f ξ = ∫ ξ, f (-ξ) := (integral_neg_eq_self f volume).symm
      _ = ∫ ξ, -(starRingEnd ℂ) (f ξ) := integral_congr_ae (Eventually.of_forall h2)
      _ = -∫ ξ, (starRingEnd ℂ) (f ξ) := integral_neg _
      _ = -(starRingEnd ℂ) (∫ ξ, f ξ) := by rw [integral_conj]
  have := congrArg Complex.re h1
  rw [Complex.neg_re, Complex.conj_re] at this
  linarith

lemma continuous_tanh' : Continuous Real.tanh := by
  have : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

lemma sechQ_mul_exp_neg (ξ : ℝ) :
    sechQ ξ * Real.exp (-(2 * π * (3 / 8) * ξ)) = 1 - Real.tanh (3 * π / 4 * ξ) := by
  unfold sechQ
  rw [Real.tanh_eq_sinh_div_cosh, show 2 * π * (3 / 8) * ξ = 3 * π / 4 * ξ by ring,
    ← Real.cosh_sub_sinh]
  have := Real.cosh_pos (3 * π / 4 * ξ)
  field_simp

lemma sechQ_mul_exp_pos (ξ : ℝ) :
    sechQ ξ * Real.exp (-(2 * π * (-(3 / 8)) * ξ)) = 1 + Real.tanh (3 * π / 4 * ξ) := by
  unfold sechQ
  rw [Real.tanh_eq_sinh_div_cosh, show -(2 * π * (-(3 / 8)) * ξ) = 3 * π / 4 * ξ by ring,
    ← Real.cosh_add_sinh]
  have := Real.cosh_pos (3 * π / 4 * ξ)
  field_simp

/-- `Re m̃(x ± iη) = (m_δ(x) + m_δ̄(x))/2`. -/
lemma re_mfunQ_boundary {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ)
    {y₀ : ℝ} (hy₀ : y₀ = 3 / 8 ∨ y₀ = -(3 / 8)) :
    (mfunQ N δ δ' ((x : ℂ) + y₀ * I)).re =
      (mR N δ δ' x + mR N (δ + 3 / 4) (δ' + 3 / 4) x) / 2 := by
  set A := Real.log N / (2 * π)
  have hδ2 : 0 < δ + 3 / 4 := by linarith
  have hδδ2 : δ + 3 / 4 ≤ δ' + 3 / 4 := by linarith
  set H : ℝ → ℝ := fun ξ ↦ (hatm N δ δ' ξ + hatm N (δ + 3 / 4) (δ' + 3 / 4) ξ) / 2 with hH
  set s : ℝ := if y₀ = 3 / 8 then 1 else -1 with hs
  have hfac : ∀ ξ : ℝ, sechQ ξ * Real.exp (-(2 * π * y₀ * ξ)) = 1 - s * Real.tanh (3 * π / 4 * ξ) := by
    intro ξ
    rcases hy₀ with rfl | rfl
    · simp only [hs, ite_true, one_mul]; exact sechQ_mul_exp_neg ξ
    · simp only [hs, show (-(3 / 8) : ℝ) ≠ 3 / 8 by norm_num, ite_false, neg_one_mul, sub_neg_eq_add]
      exact sechQ_mul_exp_pos ξ
  have hHc : Continuous H := by
    simp only [hH]
    exact ((continuous_hatm hN hδ hδδ').add (continuous_hatm hN hδ2 hδδ2)).div_const 2
  have hHs : ∀ ξ, A < |ξ| → H ξ = 0 := by
    intro ξ hξ
    simp only [hH]
    rw [hatm_eq_zero hN hδ hδδ' hξ.le, hatm_eq_zero hN hδ2 hδδ2 hξ.le]
    ring
  have hexp : ∀ ξ : ℝ, Complex.exp (2 * π * I * ξ * ((x : ℂ) + y₀ * I)) =
      ((Real.exp (-(2 * π * y₀ * ξ)) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * x) := by
    intro ξ
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hrw : ∀ ξ : ℝ, (hatmQ N δ δ' ξ : ℂ) * Complex.exp (2 * π * I * ξ * ((x : ℂ) + y₀ * I)) =
      (H ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) -
        (s : ℂ) * ((H ξ * Real.tanh (3 * π / 4 * ξ) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * x) := by
    intro ξ
    rw [hexp]
    have : hatmQ N δ δ' ξ * Real.exp (-(2 * π * y₀ * ξ)) =
        H ξ - s * (H ξ * Real.tanh (3 * π / 4 * ξ)) := by
      unfold hatmQ
      rw [mul_assoc, hfac]
      simp only [hH]
      ring
    calc (hatmQ N δ δ' ξ : ℂ) * (((Real.exp (-(2 * π * y₀ * ξ)) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * ξ * x))
        = ((hatmQ N δ δ' ξ * Real.exp (-(2 * π * y₀ * ξ)) : ℝ) : ℂ) *
            Complex.exp (2 * π * I * ξ * x) := by push_cast; ring
      _ = _ := by rw [this]; push_cast; ring
  have hi1 : Integrable fun ξ : ℝ ↦ (H ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) :=
    integrable_of_continuous_supp (A := A) ((Complex.continuous_ofReal.comp hHc).mul (by fun_prop))
      fun ξ hξ ↦ by rw [hHs ξ hξ, Complex.ofReal_zero, zero_mul]
  have hi2 : Integrable fun ξ : ℝ ↦
      (s : ℂ) * ((H ξ * Real.tanh (3 * π / 4 * ξ) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * x) :=
    integrable_of_continuous_supp (A := A)
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (hHc.mul (continuous_tanh'.comp (continuous_const.mul continuous_id))))).mul
        (by fun_prop)) fun ξ hξ ↦ by
      rw [hHs ξ hξ, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
  have hi3 : ∀ δ₁ δ₁' : ℝ, 0 < δ₁ → δ₁ ≤ δ₁' →
      Integrable fun ξ : ℝ ↦ (hatm N δ₁ δ₁' ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) :=
    fun δ₁ δ₁' h1 h2 ↦ integrable_of_continuous_supp (A := A)
      ((Complex.continuous_ofReal.comp (continuous_hatm hN h1 h2)).mul (by fun_prop))
      fun ξ hξ ↦ by rw [hatm_eq_zero hN h1 h2 hξ.le, Complex.ofReal_zero, zero_mul]
  unfold mfunQ
  simp_rw [hrw]
  rw [integral_sub hi1 hi2, Complex.sub_re]
  have hodd : (∫ ξ : ℝ, (s : ℂ) * ((H ξ * Real.tanh (3 * π / 4 * ξ) : ℝ) : ℂ) *
      Complex.exp (2 * π * I * ξ * x)).re = 0 := by
    have e : ∀ ξ : ℝ, (s : ℂ) * ((H ξ * Real.tanh (3 * π / 4 * ξ) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ξ * x) = (s : ℂ) * (((H ξ * Real.tanh (3 * π / 4 * ξ) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ξ * x)) := fun ξ ↦ mul_assoc _ _ _
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul, Complex.re_ofReal_mul,
      re_integral_odd (G := fun ξ ↦ H ξ * Real.tanh (3 * π / 4 * ξ)) (fun ξ ↦ by
        simp only [hH, hatm_neg, mul_neg, Real.tanh_neg]) x, mul_zero]
  have heven : ∫ ξ : ℝ, (H ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) =
      ((mR N δ δ' x + mR N (δ + 3 / 4) (δ' + 3 / 4) x) / 2 : ℝ) := by
    have e : ∀ ξ : ℝ, (H ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) =
        ((hatm N δ δ' ξ : ℂ) * Complex.exp (2 * π * I * ξ * x) +
          (hatm N (δ + 3 / 4) (δ' + 3 / 4) ξ : ℂ) * Complex.exp (2 * π * I * ξ * x)) / 2 := by
      intro ξ
      simp only [hH]
      push_cast
      ring
    simp_rw [e]
    rw [integral_div, integral_add (hi3 δ δ' hδ hδδ') (hi3 _ _ hδ2 hδδ2),
      integral_hatm_exp_real hN hδ hδδ', integral_hatm_exp_real hN hδ2 hδδ2]
    push_cast
    ring
  rw [hodd, heven, Complex.ofReal_re, sub_zero]

/-! ## Phragmén–Lindelöf -/

/-- **The majorant on the strip**: `Re g(z) ≤ Re m̃(z)` for `|Im z| ≤ 3/8`, where
`g(z) = ∫_{δ+3/8}^{δ'+3/8} P_a(z) da`. -/
theorem re_gC_le_re_mfunQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {z : ℂ}
    (hz : |z.im| ≤ 3 / 8) :
    (gC (δ + 3 / 8) (δ' + 3 / 8) z).re ≤ (mfunQ N δ δ' z).re := by
  set F : ℂ → ℂ := fun w ↦ Complex.exp (gC (δ + 3 / 8) (δ' + 3 / 8) w - mfunQ N δ δ' w) with hF
  have hle : δ + 3 / 8 ≤ δ' + 3 / 8 := by linarith
  have hd : DifferentiableOn ℂ F {w : ℂ | |w.im| < δ + 3 / 8} :=
    ((differentiableOn_gC hle).sub (differentiable_mfunQ hN hδ hδδ').differentiableOn).cexp
  have hDC : DiffContOnCl ℂ F (Complex.im ⁻¹' Ioo (-(3 / 8)) (3 / 8)) := by
    apply DifferentiableOn.diffContOnCl
    refine hd.mono ?_
    have hcl : closure (Complex.im ⁻¹' Ioo (-(3 / 8) : ℝ) (3 / 8)) ⊆
        Complex.im ⁻¹' Icc (-(3 / 8) : ℝ) (3 / 8) :=
      closure_minimal (fun w hw ↦ Ioo_subset_Icc_self hw)
        (isClosed_Icc.preimage Complex.continuous_im)
    intro w hw
    have := hcl hw
    simp only [mem_preimage, mem_Icc] at this
    show |w.im| < δ + 3 / 8
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  set Mg := (δ' - δ) * ((δ' + 3 / 8) / δ ^ 2)
  set Mm := bndH N δ δ' * Real.exp (2 * π * (Real.log N / (2 * π)) * (3 / 8)) *
    (2 * (Real.log N / (2 * π)))
  have hbdd : ∀ w : ℂ, |w.im| ≤ 3 / 8 → ‖F w‖ ≤ Real.exp (Mg + Mm) := by
    intro w hw
    rw [hF, Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h1 := norm_gC_le hδ hδδ' hw
    have h2 := norm_mfunQ_le hN hδ hδδ' hw
    rw [Complex.sub_re]
    have h3 := Complex.re_le_norm (gC (δ + 3 / 8) (δ' + 3 / 8) w)
    have h4 := Complex.abs_re_le_norm (mfunQ N δ δ' w)
    have h5 := neg_abs_le (mfunQ N δ δ' w).re
    linarith
  have hB : ∃ c < π / (3 / 8 - -(3 / 8)), ∃ B, F =O[comap (_root_.abs ∘ Complex.re) atTop ⊓
      𝓟 (Complex.im ⁻¹' Ioo (-(3 / 8)) (3 / 8))] fun w ↦ Real.exp (B * Real.exp (c * |w.re|)) := by
    refine ⟨0, by have := Real.pi_pos; positivity, 0, ?_⟩
    simp only [zero_mul, Real.exp_zero]
    refine IsBigO.of_bound (Real.exp (Mg + Mm)) ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw ↦ ?_)
    rw [norm_one, mul_one]
    exact hbdd w (abs_le.2 ⟨hw.1.le, hw.2.le⟩)
  have hbdry : ∀ w : ℂ, (w.im = 3 / 8 ∨ w.im = -(3 / 8)) → ‖F w‖ ≤ 1 := by
    intro w hw
    have hw' : w = (w.re : ℂ) + w.im * I := (Complex.re_add_im w).symm
    rw [hF, Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, hw',
      re_gC_boundary hδ hδδ' w.re hw, re_mfunQ_boundary hN hδ hδδ' w.re hw]
    unfold mR
    have := wR_nonneg (N := N) hδ hδδ' w.re
    have := wR_nonneg (N := N) (δ := δ + 3 / 4) (δ' := δ' + 3 / 4) (by linarith) (by linarith) w.re
    linarith
  have key := PhragmenLindelof.horizontal_strip hDC hB (fun w hw ↦ hbdry w (Or.inr hw))
    (fun w hw ↦ hbdry w (Or.inl hw)) (abs_le.1 hz).1 (abs_le.1 hz).2
  rw [hF, Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re] at key
  linarith

end QRH

end MertensNote
