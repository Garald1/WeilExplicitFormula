/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Transform
import MertensNote.Proofs.Identity24
import MertensNote.Proofs.TestFunction

/-!
# The test function of (2.5) (proof of (2.6))

`m̂(ξ) = ∫_δ^{δ'} M̂_a(ξ) da` and `F(x) = e^{2πitx} m̂(x)`. `F` is Lipschitz with support in
`[-log N/2π, log N/2π]`, so it is a test function of Montgomery–Vaughan's Theorem 12.13
(`isTestFunctionNode_of_lipschitzWith`), and `Φ(s) = ∫_δ^{δ'} M_a(t + i(s - 1/2)) da`.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-- `m̂(ξ) = ∫_δ^{δ'} M̂_a(ξ) da`. -/
noncomputable def hatm (N δ δ' ξ : ℝ) : ℝ := ∫ a in δ..δ', hatM a N ξ

/-- The test function `F(x) = e^{2πitx} m̂(x)`. -/
noncomputable def testF (N δ δ' t x : ℝ) : ℂ := Complex.exp (2 * π * I * t * x) * hatm N δ δ' x

/-! ## Bounds for `M̂_a`, uniform in `a ∈ [δ, δ']` -/

lemma abs_exp_neg_sub_le {c x y d : ℝ} (hc : 0 ≤ c) :
    |Real.exp (-c * |x - d|) - Real.exp (-c * |y - d|)| ≤ c * |x - y| := by
  have h := abs_exp_sub_exp_le (u := -c * |x - d|) (v := -c * |y - d|)
    (c := 0) (by nlinarith [abs_nonneg (x - d)]) (by nlinarith [abs_nonneg (y - d)])
  rw [Real.exp_zero, one_mul] at h
  refine h.trans ?_
  rw [show -c * |x - d| - -c * |y - d| = -(c * (|x - d| - |y - d|)) by ring, abs_neg, abs_mul,
    abs_of_nonneg hc]
  have h3 : |(|x - d| - |y - d|)| ≤ |x - y| := by
    have := abs_abs_sub_abs_le (x - d) (y - d)
    rwa [sub_sub_sub_cancel_right] at this
  exact mul_le_mul_of_nonneg_left h3 hc

/-- `|M̂_a(ξ)| ≤ π(1 + 1/sinh²(δ log N/2))` for `δ ≤ a`. -/
lemma abs_hatM_le {N δ a ξ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : δ ≤ a) :
    |hatM a N ξ| ≤ π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2) := by
  have hs := sinh_half_pos hN hδ
  have hsa := sinh_half_le hN hδ.le ha
  have hπ := Real.pi_pos
  have h1 : 1 / Real.sinh (a * Real.log N / 2) ^ 2 ≤ 1 / Real.sinh (δ * Real.log N / 2) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hsa
  have he : ∀ u : ℝ, 0 < Real.exp (-2 * π * a * |u|) ∧ Real.exp (-2 * π * a * |u|) ≤ 1 := by
    intro u
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 ?_⟩
    have : 0 ≤ 2 * π * a * |u| := by have := hδ.trans_le ha; positivity
    linarith
  obtain ⟨e1, e1'⟩ := he ξ
  obtain ⟨e2, e2'⟩ := he (ξ - Real.log N / (2 * π))
  obtain ⟨e3, e3'⟩ := he (ξ + Real.log N / (2 * π))
  set K := 1 / Real.sinh (a * Real.log N / 2) ^ 2 with hKdef
  have hk : 0 ≤ K := by positivity
  have hk2 : 1 / (2 * Real.sinh (a * Real.log N / 2) ^ 2) = K / 2 := by rw [hKdef]; ring
  have hk4 : 1 / (4 * Real.sinh (a * Real.log N / 2) ^ 2) = K / 4 := by rw [hKdef]; ring
  set E1 := Real.exp (-2 * π * a * |ξ|)
  set E2 := Real.exp (-2 * π * a * |ξ - Real.log N / (2 * π)|)
  set E3 := Real.exp (-2 * π * a * |ξ + Real.log N / (2 * π)|)
  have hX : |(1 + K / 2) * E1 - K / 4 * E2 - K / 4 * E3| ≤
      1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2 := by
    have p1 : K * E1 ≤ K := mul_le_of_le_one_right hk e1'
    have p2 : K * E2 ≤ K := mul_le_of_le_one_right hk e2'
    have p3 : K * E3 ≤ K := mul_le_of_le_one_right hk e3'
    have q2 : 0 ≤ K * E2 := mul_nonneg hk e2.le
    have q3 : 0 ≤ K * E3 := mul_nonneg hk e3.le
    have q1 : 0 ≤ K * E1 := mul_nonneg hk e1.le
    rw [abs_le]
    constructor <;> nlinarith
  have e : hatM a N ξ = π * ((1 + K / 2) * E1 - K / 4 * E2 - K / 4 * E3) := by
    unfold hatM
    rw [hk2, hk4]
    ring
  rw [e, abs_mul, abs_of_pos hπ]
  exact mul_le_mul_of_nonneg_left hX hπ.le

/-- `M̂_a` is Lipschitz in `ξ`, uniformly in `a ∈ [δ, δ']`. -/
lemma abs_hatM_sub_le {N δ δ' a x y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : a ∈ Icc δ δ') :
    |hatM a N x - hatM a N y| ≤
      2 * π * δ' * π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2) * |x - y| := by
  have hs := sinh_half_pos hN hδ
  have hsa := sinh_half_le hN hδ.le ha.1
  have hπ := Real.pi_pos
  have ha0 : 0 < a := hδ.trans_le ha.1
  have hk : 1 / Real.sinh (a * Real.log N / 2) ^ 2 ≤ 1 / Real.sinh (δ * Real.log N / 2) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hsa
  have hk0 : 0 ≤ 1 / Real.sinh (a * Real.log N / 2) ^ 2 := by positivity
  have hc : 0 ≤ 2 * π * a := by positivity
  have h0 := abs_exp_neg_sub_le (x := x) (y := y) (d := 0) hc
  have h1 := abs_exp_neg_sub_le (x := x) (y := y) (d := Real.log N / (2 * π)) hc
  have h2 := abs_exp_neg_sub_le (x := x) (y := y) (d := -(Real.log N / (2 * π))) hc
  simp only [sub_zero, sub_neg_eq_add] at h0 h2
  have e : hatM a N x - hatM a N y =
      π * ((1 + 1 / (2 * Real.sinh (a * Real.log N / 2) ^ 2)) *
        (Real.exp (-(2 * π * a) * |x|) - Real.exp (-(2 * π * a) * |y|)) -
      1 / (4 * Real.sinh (a * Real.log N / 2) ^ 2) *
        (Real.exp (-(2 * π * a) * |x - Real.log N / (2 * π)|) -
          Real.exp (-(2 * π * a) * |y - Real.log N / (2 * π)|)) -
      1 / (4 * Real.sinh (a * Real.log N / 2) ^ 2) *
        (Real.exp (-(2 * π * a) * |x + Real.log N / (2 * π)|) -
          Real.exp (-(2 * π * a) * |y + Real.log N / (2 * π)|))) := by
    unfold hatM
    ring_nf
  rw [e, abs_mul, abs_of_pos hπ]
  have hk2 : 1 / (2 * Real.sinh (a * Real.log N / 2) ^ 2) =
      1 / Real.sinh (a * Real.log N / 2) ^ 2 / 2 := by ring
  have hk4 : 1 / (4 * Real.sinh (a * Real.log N / 2) ^ 2) =
      1 / Real.sinh (a * Real.log N / 2) ^ 2 / 4 := by ring
  rw [hk2, hk4]
  set K := 1 / Real.sinh (a * Real.log N / 2) ^ 2
  set D0 := Real.exp (-(2 * π * a) * |x|) - Real.exp (-(2 * π * a) * |y|)
  set D1 := Real.exp (-(2 * π * a) * |x - Real.log N / (2 * π)|) -
    Real.exp (-(2 * π * a) * |y - Real.log N / (2 * π)|)
  set D2 := Real.exp (-(2 * π * a) * |x + Real.log N / (2 * π)|) -
    Real.exp (-(2 * π * a) * |y + Real.log N / (2 * π)|)
  have hD : |(1 + K / 2) * D0 - K / 4 * D1 - K / 4 * D2| ≤ (1 + K) * (2 * π * a * |x - y|) := by
    calc |(1 + K / 2) * D0 - K / 4 * D1 - K / 4 * D2|
        ≤ |(1 + K / 2) * D0| + |K / 4 * D1| + |K / 4 * D2| := by
          have := abs_sub (((1 + K / 2) * D0 - K / 4 * D1)) (K / 4 * D2)
          have := abs_sub ((1 + K / 2) * D0) (K / 4 * D1)
          linarith
      _ = (1 + K / 2) * |D0| + K / 4 * |D1| + K / 4 * |D2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + K / 2),
            abs_of_nonneg (by positivity : 0 ≤ K / 4)]
      _ ≤ (1 + K / 2) * (2 * π * a * |x - y|) + K / 4 * (2 * π * a * |x - y|) +
          K / 4 * (2 * π * a * |x - y|) := by gcongr
      _ = (1 + K) * (2 * π * a * |x - y|) := by ring
  calc π * |(1 + K / 2) * D0 - K / 4 * D1 - K / 4 * D2|
      ≤ π * ((1 + K) * (2 * π * a * |x - y|)) := by gcongr
    _ ≤ π * ((1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2) * (2 * π * δ' * |x - y|)) := by
        gcongr
        exact ha.2
    _ = _ := by ring

/-! ## `m̂` and `F` -/

lemma hatm_eq_zero {N δ δ' ξ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hξ : Real.log N / (2 * π) ≤ |ξ|) : hatm N δ δ' ξ = 0 := by
  unfold hatm
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun a ha ↦ by
    rw [uIcc_of_le hδδ'] at ha
    exact hatM_eq_zero (hδ.trans_le ha.1) hN hξ]
  simp

lemma hatm_neg (N δ δ' ξ : ℝ) : hatm N δ δ' (-ξ) = hatm N δ δ' ξ := by
  unfold hatm
  simp_rw [hatM_neg]

lemma abs_hatm_sub_le {N δ δ' x y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    |hatm N δ δ' x - hatm N δ δ' y| ≤
      (δ' - δ) * (2 * π * δ' * π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2)) * |x - y| := by
  have hint : ∀ ξ, IntervalIntegrable (fun a ↦ hatM a N ξ) volume δ δ' := by
    intro ξ
    apply ContinuousOn.intervalIntegrable
    intro a ha
    rw [uIcc_of_le hδδ'] at ha
    have hs := (sinh_half_pos hN (hδ.trans_le ha.1)).ne'
    have hS : Continuous (fun a : ℝ ↦ Real.sinh (a * Real.log N / 2) ^ 2) :=
      (Real.continuous_sinh.comp (by fun_prop)).pow 2
    have hE : ∀ c : ℝ, Continuous (fun a : ℝ ↦ π * Real.exp (-2 * π * a * c)) := fun c ↦ by
      fun_prop
    have h2 : (2 : ℝ) * Real.sinh (a * Real.log N / 2) ^ 2 ≠ 0 := by positivity
    have h4 : (4 : ℝ) * Real.sinh (a * Real.log N / 2) ^ 2 ≠ 0 := by positivity
    have c2 : ContinuousAt (fun a : ℝ ↦ 1 / (2 * Real.sinh (a * Real.log N / 2) ^ 2)) a :=
      continuousAt_const.div (hS.continuousAt.const_mul 2) h2
    have c4 : ContinuousAt (fun a : ℝ ↦ 1 / (4 * Real.sinh (a * Real.log N / 2) ^ 2)) a :=
      continuousAt_const.div (hS.continuousAt.const_mul 4) h4
    unfold hatM
    exact ((((continuousAt_const.add c2).mul (hE |ξ|).continuousAt).sub
      (c4.mul (hE _).continuousAt)).sub (c4.mul (hE _).continuousAt)).continuousWithinAt
  unfold hatm
  rw [← intervalIntegral.integral_sub (hint x) (hint y)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := δ')
    (f := fun a ↦ hatM a N x - hatM a N y)
    (C := 2 * π * δ' * π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2) * |x - y|)
    (fun a ha ↦ by
      rw [uIoc_of_le hδδ'] at ha
      rw [Real.norm_eq_abs]
      exact abs_hatM_sub_le hN hδ ⟨ha.1.le, ha.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ δ' - δ by linarith)] at this
  calc _ ≤ 2 * π * δ' * π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2) * |x - y| * (δ' - δ) :=
        this
    _ = _ := by ring

lemma abs_hatm_le {N δ δ' ξ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    |hatm N δ δ' ξ| ≤ (δ' - δ) * (π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2)) := by
  unfold hatm
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := δ')
    (f := fun a ↦ hatM a N ξ) (C := π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2))
    (fun a ha ↦ by
      rw [uIoc_of_le hδδ'] at ha
      rw [Real.norm_eq_abs]
      exact abs_hatM_le hN hδ ha.1.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ δ' - δ by linarith)] at this
  linarith

lemma lipschitzWith_exp_mul (t : ℝ) :
    LipschitzWith (2 * π * |t|).toNNReal (fun x : ℝ ↦ Complex.exp (2 * π * I * t * x)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (2 * π * I * t * x))
      (Complex.exp (2 * π * I * t * x) * (2 * π * I * t)) x := by
    intro x
    have := (((hasDerivAt_id x).ofReal_comp).const_mul (2 * π * I * t)).cexp
    simpa using this
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
    norm_mul, Complex.norm_exp]
  simp [abs_of_pos Real.pi_pos]

lemma lipschitzWith_testF {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    ∃ K : NNReal, LipschitzWith K (testF N δ δ' t) := by
  set Km := (δ' - δ) * (2 * π * δ' * π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2))
  set B := (δ' - δ) * (π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2))
  have hKm : 0 ≤ Km := by
    have := Real.pi_pos
    have : 0 ≤ δ' - δ := by linarith
    have : 0 ≤ δ' := by linarith
    positivity
  have hB : 0 ≤ B := by
    have := Real.pi_pos
    have : 0 ≤ δ' - δ := by linarith
    positivity
  refine ⟨(Km + B * (2 * π * |t|)).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
  have he : ‖Complex.exp (2 * π * I * t * x) - Complex.exp (2 * π * I * t * y)‖ ≤
      2 * π * |t| * |x - y| := by
    have := (lipschitzWith_exp_mul t).dist_le_mul x y
    rwa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at this
  have hh := abs_hatm_sub_le (x := x) (y := y) hN hδ hδδ'
  have hb := abs_hatm_le (ξ := y) hN hδ hδδ'
  have hn : ‖Complex.exp (2 * π * I * t * x)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  unfold testF
  calc ‖Complex.exp (2 * π * I * t * x) * hatm N δ δ' x -
        Complex.exp (2 * π * I * t * y) * hatm N δ δ' y‖
      = ‖Complex.exp (2 * π * I * t * x) * ((hatm N δ δ' x - hatm N δ δ' y : ℝ) : ℂ) +
          (Complex.exp (2 * π * I * t * x) - Complex.exp (2 * π * I * t * y)) *
            (hatm N δ δ' y : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ ‖Complex.exp (2 * π * I * t * x)‖ * |hatm N δ δ' x - hatm N δ δ' y| +
          ‖Complex.exp (2 * π * I * t * x) - Complex.exp (2 * π * I * t * y)‖ *
            |hatm N δ δ' y| := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 1 * (Km * |x - y|) + 2 * π * |t| * |x - y| * B := by
        rw [hn]
        gcongr
    _ = (Km + B * (2 * π * |t|)) * |x - y| := by ring

lemma hasCompactSupport_testF {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    HasCompactSupport (testF N δ δ' t) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log N / (2 * π)))
    (b := Real.log N / (2 * π))) fun x hx ↦ ?_
  have hA : 0 ≤ Real.log N / (2 * π) := by
    have := Real.log_pos hN
    have := Real.pi_pos
    positivity
  have hx' : Real.log N / (2 * π) ≤ |x| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      exact h.le
  unfold testF
  rw [hatm_eq_zero hN hδ hδδ' hx', Complex.ofReal_zero, mul_zero]

lemma isTestFunctionNode_testF {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Inputs.IsTestFunctionNode (testF N δ δ' t) 1 := by
  obtain ⟨K, hK⟩ := lipschitzWith_testF (t := t) hN hδ hδδ'
  exact isTestFunctionNode_of_lipschitzWith hK (hasCompactSupport_testF hN hδ hδδ') one_pos

/-! ## `Φ(s)` -/

/-- `m(z) = ∫_δ^{δ'} M_a(z) da`. -/
noncomputable def mfun (N δ δ' : ℝ) (z : ℂ) : ℂ := ∫ a in δ..δ', majorant a N z

/-- `∫_ℝ ∫_δ^{δ'} f(a, v) da dv = ∫_δ^{δ'} ∫_ℝ f(a, v) dv da` for complex `f` dominated by
`C h(v)`. -/
lemma swap_interval_complex {f : ℝ → ℝ → ℂ} {δ δ' C : ℝ} {h : ℝ → ℝ} (hδδ' : δ ≤ δ')
    (hf : Measurable (Function.uncurry f)) (hh : Integrable h)
    (hbound : ∀ a ∈ Ioc δ δ', ∀ v, ‖f a v‖ ≤ C * h v) :
    ∫ v, (∫ a in δ..δ', f a v) = ∫ a in δ..δ', (∫ v, f a v) := by
  have hint : Integrable (Function.uncurry f) ((volume.restrict (Ioc δ δ')).prod volume) := by
    refine Integrable.mono' (Integrable.mul_prod (integrable_const C) hh)
      hf.aestronglyMeasurable ?_
    rw [show (volume.restrict (Ioc δ δ')).prod (volume : Measure ℝ) =
        (volume.prod volume).restrict (Ioc δ δ' ×ˢ univ) by
      rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦
      hbound p.1 hp.1 p.2
  simp only [intervalIntegral.integral_of_le hδδ']
  exact (integral_integral_swap hint).symm

lemma norm_hatM_exp_le {N δ δ' a x : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : a ∈ Ioc δ δ') (z : ℂ) :
    ‖(hatM a N x : ℂ) * Complex.exp (2 * π * I * x * z)‖ ≤
      π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2) *
        Real.exp (2 * π * (Real.log N / (2 * π)) * |z.im|) *
        Set.indicator (Icc (-(Real.log N / (2 * π))) (Real.log N / (2 * π))) (fun _ ↦ (1 : ℝ))
          x := by
  have hA0 : 0 ≤ Real.log N / (2 * π) := by
    have := Real.log_pos hN
    have := Real.pi_pos
    positivity
  by_cases hx : x ∈ Icc (-(Real.log N / (2 * π))) (Real.log N / (2 * π))
  · rw [Set.indicator_of_mem hx, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have h1 := abs_hatM_le (ξ := x) hN hδ ha.1.le
    have h2 : (2 * π * I * x * z).re ≤ 2 * π * (Real.log N / (2 * π)) * |z.im| := by
      have : (2 * π * I * x * z).re = -(2 * π * x * z.im) := by simp; try ring
      rw [this]
      have hxA : |x| ≤ Real.log N / (2 * π) := abs_le.2 hx
      have := Real.pi_pos
      calc -(2 * π * x * z.im) ≤ |2 * π * x * z.im| := neg_le_abs _
        _ = 2 * π * |x| * |z.im| := by rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
        _ ≤ 2 * π * (Real.log N / (2 * π)) * |z.im| := by gcongr
    exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)
  · rw [Set.indicator_of_notMem hx, mul_zero]
    have hx' : Real.log N / (2 * π) ≤ |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact h.le
    rw [hatM_eq_zero (hδ.trans ha.1) hN hx', Complex.ofReal_zero, zero_mul, norm_zero]

/-- `Φ(s) = m(t + i(s - 1/2))`, when `a² + (t + i(s - 1/2))² ≠ 0` for `δ ≤ a ≤ δ'`. -/
lemma Phi_testF {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {s : ℂ}
    (hs : ∀ a ∈ Icc δ δ', (a : ℂ) ^ 2 + (t + I * (s - 1 / 2)) ^ 2 ≠ 0) :
    Inputs.Phi (testF N δ δ' t) s = mfun N δ δ' (t + I * (s - 1 / 2)) := by
  set z : ℂ := t + I * (s - 1 / 2) with hz
  have e1 : ∀ x : ℝ, testF N δ δ' t x * Complex.exp (-(s - 1 / 2) * (2 * π * x)) =
      ∫ a in δ..δ', (hatM a N x : ℂ) * Complex.exp (2 * π * I * x * z) := by
    intro x
    unfold testF hatm
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    have : Complex.exp (2 * π * I * t * x) * Complex.exp (-(s - 1 / 2) * (2 * π * x)) =
        Complex.exp (2 * π * I * x * z) := by
      rw [← Complex.exp_add, hz]
      congr 1
      linear_combination (-(2 * π * x * (s - 1 / 2))) * Complex.I_sq
    rw [mul_comm (Complex.exp (2 * π * I * t * x)), mul_assoc, this]
  unfold Inputs.Phi
  simp_rw [e1]
  have hA0 : 0 ≤ Real.log N / (2 * π) := by
    have := Real.log_pos hN
    have := Real.pi_pos
    positivity
  rw [swap_interval_complex hδδ' (by unfold hatM; fun_prop)
    ((integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc)
    (fun a ha v ↦ norm_hatM_exp_le hN hδ ha z)]
  unfold mfun
  refine intervalIntegral.integral_congr fun a ha ↦ ?_
  rw [uIcc_of_le hδδ'] at ha
  exact integral_hatM_exp (hδ.trans_le ha.1) hN (hs a ha)

end MertensNote
