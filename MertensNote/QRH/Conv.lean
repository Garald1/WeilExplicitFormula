/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Strip
import Mathlib.Analysis.Fourier.Convolution

/-!
# `w = f ∗ S_η` on horizontal lines, and the identity for the pole term

With `g(z) = ∫_{δ+η}^{δ'+η} P_a(z) da` (`gC`) and `w̃ = m̃ - g` (`wfunQ`), the note writes `w̃ = f ∗ S_η`
on `ℝ`, where `f = (w_δ + w_δ̄)/2` and `w_δ = wR N δ δ'` is the function `w` of the proof of
Proposition 2.2 (`fR`). Here, more generally (`wfunQ_eq_conv`), for `|y| < η = 3/8`:
`w̃(x + iy) = ∫ f(v) S_η(x - v + iy) dv`.

Proof: both sides are inverse Fourier transforms of `f̂(ξ) sech(2πηξ) e^{-2πyξ}`. For the right
side this is the convolution theorem and Fourier inversion (`fourier_kerS` gives the transform of
`S_η(· + iy)`); for the left side it is the definition of `m̃`, the Fourier representation of
`g(x + iy)` (`gC_eq_fourier`, from `integral_expNegAbs_shift`), and the identities
`ĝ_{δ+η} = (ĝ_δ + ĝ_δ̄)/2 · sech(2πηξ)` (`ghat_shift`) and `ŵ_δ = m̂_δ - ĝ_δ` (`fourier_wR`).

The pole term: `w̃(z) + w̃(z + 2iη) = w_δ(z + iη) + w_δ̄(z + iη)` for complex `z` (`wfunQ_add_shift`),
from `sech(2πηξ)(1 + e^{-4πηξ}) = 2e^{-2πηξ}` on the Fourier side and the same identity for the
Poisson kernel. With `z = t - i/4` this gives the note's formula for `w̃(t + i/2)` without moving a
line of integration past the pole of `S_η`.
-/

open Real MeasureTheory Filter Topology Set FourierTransform
open Complex (I)
open scoped Convolution

noncomputable section

namespace MertensNote

namespace QRH

/-! ## The Fourier transforms of `g` and `w` on `ℝ` -/

/-- `ĝ(ξ) = ∫_δ^{δ'} π e^{-2πa|ξ|} da`, the Fourier transform of `g = ∫_δ^{δ'} P_a da`. -/
def ghat (δ δ' ξ : ℝ) : ℝ := ∫ a in δ..δ', π * Real.exp (-2 * π * a * |ξ|)

lemma ghat_nonneg {δ δ' : ℝ} (hδδ' : δ ≤ δ') (ξ : ℝ) : 0 ≤ ghat δ δ' ξ := by
  unfold ghat
  exact intervalIntegral.integral_nonneg hδδ' fun a _ ↦ by have := Real.pi_pos; positivity

lemma ghat_le {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    ghat δ δ' ξ ≤ (δ' - δ) * (π * Real.exp (-2 * π * δ * |ξ|)) := by
  unfold ghat
  have hπ := Real.pi_pos
  have := intervalIntegral.integral_mono_on hδδ'
    ((by fun_prop : Continuous fun a : ℝ ↦ π * Real.exp (-2 * π * a * |ξ|)).intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume)) (fun a ha ↦ by
      have : -2 * π * a * |ξ| ≤ -2 * π * δ * |ξ| := by
        have h := mul_nonneg (mul_nonneg two_pos.le hπ.le)
          (mul_nonneg (sub_nonneg.2 ha.1) (abs_nonneg ξ))
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hπ.le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  exact this

/-- The Fourier transform of `g`: `∫ g(v) e^{-2πivξ} dv = ĝ(ξ)` (B1). -/
lemma fourier_gfun {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    ∫ v : ℝ, (gfun δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) = (ghat δ δ' ξ : ℂ) := by
  have e1 : ∀ v : ℝ, (gfun δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) =
      ∫ a in δ..δ', (((a / (a ^ 2 + v ^ 2) : ℝ) : ℂ)) * Complex.exp (-2 * π * I * v * ξ) := by
    intro v
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      integral_poisson hδ hδδ']
  simp_rw [e1]
  rw [swap_interval_complex (C := δ') (h := fun v ↦ 1 / (δ ^ 2 + v ^ 2)) hδδ' (by fun_prop)
    (integrable_inv_sq_add hδ) (fun a ha v ↦ ?_)]
  · unfold ghat
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le hδδ'] at ha
    exact Inputs.fourierPoissonKernel a (hδ.trans_le ha.1) ξ
  · have ha0 : 0 < a := hδ.trans ha.1
    rw [norm_mul, show (-2 * π * I * v * ξ : ℂ) = ((-2 * π * v * ξ : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div]
    apply div_le_div₀ (by linarith [ha.2]) ha.2 (by positivity)
    nlinarith [ha.1]

lemma integrable_ofReal_mul_exp {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    Integrable fun v : ℝ ↦ (f v : ℂ) * Complex.exp (-2 * π * I * v * ξ) := by
  refine hf.norm.mono' (hf.ofReal.aestronglyMeasurable.mul
    (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (-2 * π * I * v * ξ)).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, Complex.norm_real, show (-2 * π * I * v * ξ : ℂ) = ((-2 * π * v * ξ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma integrable_gfun {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') : Integrable (gfun δ δ') :=
  integrable_of_le_inv_sq hδ (continuous_gfun hδ (hδ.trans_le hδδ')).measurable
    (gfun_nonneg hδ hδδ') fun v ↦ by
      have := gfun_le hδ hδδ' v
      calc gfun δ δ' v ≤ (δ' ^ 2 - δ ^ 2) / 2 * (1 / (δ ^ 2 + v ^ 2)) := this
        _ = _ := rfl

lemma integrable_wR {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Integrable (wR N δ δ') :=
  integrable_of_le_inv_sq hδ (measurable_wR hδδ') (wR_nonneg hδ hδδ') (wR_le hN hδ hδδ')

/-- The Fourier transform of `w`: `ŵ = m̂ - ĝ`. -/
lemma fourier_wR {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    ∫ v : ℝ, (wR N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) =
      ((hatm N δ δ' ξ - ghat δ δ' ξ : ℝ) : ℂ) := by
  have hm := fourier_mfun Inputs.fourierPoissonKernel hN hδ hδδ' ξ
  simp_rw [mfun_ofReal hN hδ hδδ'] at hm
  have e : ∀ v : ℝ, (wR N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) =
      (mR N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) -
        (gfun δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) := by
    intro v
    unfold mR
    push_cast
    ring
  simp_rw [e]
  rw [integral_sub (integrable_ofReal_mul_exp (integrable_mR hN hδ hδδ') ξ)
    (integrable_ofReal_mul_exp (integrable_gfun hδ hδδ') ξ), hm, fourier_gfun hδ hδδ']
  push_cast
  ring

/-! ## `ĝ` at `δ + η` -/

lemma exp_shift_sechQ (a ξ : ℝ) :
    Real.exp (-2 * π * a * |ξ|) =
      (Real.exp (-2 * π * (a - 3 / 8) * |ξ|) + Real.exp (-2 * π * (a + 3 / 8) * |ξ|)) / 2 *
        sechQ ξ := by
  unfold sechQ
  rw [← Real.cosh_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π / 4), Real.cosh_eq]
  have h1 : Real.exp (-2 * π * (a - 3 / 8) * |ξ|) =
      Real.exp (-2 * π * a * |ξ|) * Real.exp (3 * π / 4 * |ξ|) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-2 * π * (a + 3 / 8) * |ξ|) =
      Real.exp (-2 * π * a * |ξ|) * Real.exp (-(3 * π / 4 * |ξ|)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2]
  have hc : 0 < Real.exp (3 * π / 4 * |ξ|) + Real.exp (-(3 * π / 4 * |ξ|)) := by positivity
  field_simp

lemma ghat_shift {δ δ' : ℝ} (hδδ' : δ ≤ δ') (ξ : ℝ) :
    ghat (δ + 3 / 8) (δ' + 3 / 8) ξ =
      (ghat δ δ' ξ + ghat (δ + 3 / 4) (δ' + 3 / 4) ξ) / 2 * sechQ ξ := by
  unfold ghat
  have hc : ∀ c : ℝ, IntervalIntegrable (fun a : ℝ ↦ π * Real.exp (-2 * π * (a + c) * |ξ|)) volume
      (δ + 3 / 8) (δ' + 3 / 8) := fun c ↦ (by fun_prop : Continuous fun a : ℝ ↦
        π * Real.exp (-2 * π * (a + c) * |ξ|)).intervalIntegrable _ _
  have e : ∀ a : ℝ, π * Real.exp (-2 * π * a * |ξ|) =
      (π * Real.exp (-2 * π * (a + -(3 / 8)) * |ξ|) + π * Real.exp (-2 * π * (a + 3 / 8) * |ξ|)) /
        2 * sechQ ξ := by
    intro a
    rw [exp_shift_sechQ a ξ, ← sub_eq_add_neg]
    ring
  rw [intervalIntegral.integral_congr (g := fun a : ℝ ↦
    (π * Real.exp (-2 * π * (a + -(3 / 8)) * |ξ|) + π * Real.exp (-2 * π * (a + 3 / 8) * |ξ|)) /
      2 * sechQ ξ) (fun a _ ↦ e a)]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_add (hc _) (hc _),
    intervalIntegral.integral_comp_add_right (fun a ↦ π * Real.exp (-2 * π * a * |ξ|)),
    intervalIntegral.integral_comp_add_right (fun a ↦ π * Real.exp (-2 * π * a * |ξ|))]
  rw [show δ + 3 / 8 + -(3 / 8) = δ by ring, show δ' + 3 / 8 + -(3 / 8) = δ' by ring,
    show δ + 3 / 8 + 3 / 8 = δ + 3 / 4 by ring, show δ' + 3 / 8 + 3 / 8 = δ' + 3 / 4 by ring]

/-! ## Fourier representations of `g` and `m̃` on horizontal lines -/

/-- `g(x + iy) = ∫ ĝ(ξ) e^{-2πyξ} e^{2πiξx} dξ` for `|y| < b ≤ b'`. -/
lemma gC_eq_fourier {b b' y : ℝ} (hbb' : b ≤ b') (hy : |y| < b) (x : ℝ) :
    gC b b' ((x : ℂ) + y * I) =
      ∫ ξ : ℝ, ((ghat b b' ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ξ * x) := by
  have hb : 0 < b := (abs_nonneg y).trans_lt hy
  have hπ := Real.pi_pos
  have e1 : ∀ ξ : ℝ, ((ghat b b' ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
      Complex.exp (2 * π * I * ξ * x) =
      ∫ a in b..b', (π : ℂ) * (((Real.exp (-2 * π * a * |ξ|) * Real.exp (-2 * π * y * ξ) : ℝ) :
        ℂ) * Complex.exp (2 * π * I * ξ * x)) := by
    intro ξ
    rw [intervalIntegral.integral_congr (g := fun a : ℝ ↦ ((π * Real.exp (-2 * π * a * |ξ|) : ℝ) :
      ℂ) * (((Real.exp (-2 * π * y * ξ)) : ℝ) * Complex.exp (2 * π * I * ξ * x)))
      (fun a _ ↦ by push_cast; ring), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
    unfold ghat
    push_cast
    ring
  simp_rw [e1]
  rw [swap_interval_complex (C := π) (h := fun ξ ↦ Real.exp (-2 * π * (b - |y|) * |ξ|)) hbb'
    (by fun_prop) ?_ (fun a ha ξ ↦ ?_)]
  · unfold gC
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le hbb'] at ha
    rw [integral_const_mul, integral_expNegAbs_shift (hy.trans_le ha.1)]
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  · have := (Inputs.integrable_expNegAbs (a := b - |y|) (by linarith)).re
    refine this.congr (Eventually.of_forall fun ξ ↦ ?_)
    exact Complex.ofReal_re _
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hπ, abs_of_pos (by positivity)]
    have hre : (2 * π * I * ξ * x : ℂ).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hπ.le
    have h1 := neg_abs_le (y * ξ)
    rw [abs_mul] at h1
    have h2 := mul_nonneg (mul_nonneg two_pos.le hπ.le)
      (mul_nonneg (sub_nonneg.2 ha.1.le) (abs_nonneg ξ))
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le hπ.le)
    nlinarith

/-- `m̃(x + iy) = ∫ m̃̂(ξ) e^{-2πyξ} e^{2πiξx} dξ`. -/
lemma mfunQ_shift (N δ δ' x y : ℝ) :
    mfunQ N δ δ' ((x : ℂ) + y * I) =
      ∫ ξ : ℝ, ((hatmQ N δ δ' ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ξ * x) := by
  unfold mfunQ
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (2 * π * ξ * y) * Complex.I_sq


/-! ## The convolution -/

/-- `f = (w_δ + w_δ̄)/2` on `ℝ`. -/
def fR (N δ δ' v : ℝ) : ℝ := (wR N δ δ' v + wR N (δ + 3 / 4) (δ' + 3 / 4) v) / 2

/-- `w̃ = m̃ - g`, `g = ∫_{δ+3/8}^{δ'+3/8} P_a da`. -/
def wfunQ (N δ δ' : ℝ) (z : ℂ) : ℂ := mfunQ N δ δ' z - gC (δ + 3 / 8) (δ' + 3 / 8) z

/-- `f̂ = (m̂_δ - ĝ_δ + m̂_δ̄ - ĝ_δ̄)/2`. -/
def fhat (N δ δ' ξ : ℝ) : ℝ :=
  (hatm N δ δ' ξ - ghat δ δ' ξ + (hatm N (δ + 3 / 4) (δ' + 3 / 4) ξ -
    ghat (δ + 3 / 4) (δ' + 3 / 4) ξ)) / 2

lemma fR_nonneg {N δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (v : ℝ) : 0 ≤ fR N δ δ' v := by
  unfold fR
  have := wR_nonneg (N := N) hδ hδδ' v
  have := wR_nonneg (N := N) (δ := δ + 3 / 4) (δ' := δ' + 3 / 4) (by linarith) (by linarith) v
  positivity

lemma integrable_fR {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Integrable (fR N δ δ') := by
  unfold fR
  exact ((integrable_wR hN hδ hδδ').add
    (integrable_wR hN (by linarith : 0 < δ + 3 / 4) (by linarith))).div_const 2

lemma fourier_fR {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    ∫ v : ℝ, (fR N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) = (fhat N δ δ' ξ : ℂ) := by
  have e : ∀ v : ℝ, (fR N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) =
      ((wR N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) +
        (wR N (δ + 3 / 4) (δ' + 3 / 4) v : ℂ) * Complex.exp (-2 * π * I * v * ξ)) / 2 := by
    intro v
    unfold fR
    push_cast
    ring
  simp_rw [e]
  rw [integral_div, integral_add (integrable_ofReal_mul_exp (integrable_wR hN hδ hδδ') ξ)
    (integrable_ofReal_mul_exp (integrable_wR hN (by linarith : 0 < δ + 3 / 4) (by linarith)) ξ),
    fourier_wR hN hδ hδδ', fourier_wR hN (by linarith : 0 < δ + 3 / 4) (by linarith)]
  unfold fhat
  push_cast
  ring

lemma hatmQ_sub_ghat (N δ δ' : ℝ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    hatmQ N δ δ' ξ - ghat (δ + 3 / 8) (δ' + 3 / 8) ξ = fhat N δ δ' ξ * sechQ ξ := by
  rw [ghat_shift hδδ']
  unfold hatmQ fhat
  ring

lemma continuous_ghat (δ δ' : ℝ) : Continuous (ghat δ δ') := by
  unfold ghat
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ξ a ↦ π * Real.exp (-2 * π * a * |ξ|)) (by fun_prop) δ δ'

lemma integrable_sechQ_exp {y : ℝ} (hy : |y| < 3 / 8) :
    Integrable fun ξ : ℝ ↦ sechQ ξ * Real.exp (-2 * π * y * ξ) := by
  have hb : Integrable fun ξ : ℝ ↦ Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) * 2 := by
    have := (Inputs.integrable_expNegAbs (a := 3 / 8 - |y|) (by linarith)).re
    refine (this.mul_const 2).congr (Eventually.of_forall fun x ↦ ?_)
    show (((Real.exp (-2 * π * (3 / 8 - |y|) * |x|) : ℝ) : ℂ)).re * 2 = _
    rw [Complex.ofReal_re]
  refine hb.mono' (continuous_sechQ.mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (sechQ_pos ξ) (Real.exp_pos _)), sechQ_eq]
  set E := Real.exp (-(3 * π / 4) * |ξ|) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : 2 * E / (1 + E ^ 2) ≤ 2 * E := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg E]
  have h2 : E * Real.exp (-2 * π * y * ξ) ≤ Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) := by
    rw [hE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := neg_abs_le (y * ξ)
    rw [abs_mul] at this
    have hπ := Real.pi_pos
    have := mul_le_mul_of_nonneg_left this (mul_nonneg two_pos.le hπ.le)
    nlinarith [abs_nonneg ξ]
  calc 2 * E / (1 + E ^ 2) * Real.exp (-2 * π * y * ξ) ≤ 2 * E * Real.exp (-2 * π * y * ξ) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) * 2 := by nlinarith

lemma abs_fhat_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    |fhat N δ δ' ξ| ≤ ∫ v, fR N δ δ' v := by
  have h := fourier_fR hN hδ hδδ' ξ
  have hn : ‖∫ v : ℝ, (fR N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ)‖ ≤
      ∫ v, fR N δ δ' v := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fR_nonneg hδ hδδ' v),
      show (-2 * π * I * v * ξ : ℂ) = ((-2 * π * v * ξ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rwa [h, Complex.norm_real, Real.norm_eq_abs] at hn

/-- **`w̃ = f ∗ S_η` on horizontal lines**: `w̃(x + iy) = ∫ f(v) S_η(x - v + iy) dv` for
`|y| < 3/8`. -/
theorem wfunQ_eq_conv {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {y : ℝ}
    (hy : |y| < 3 / 8) (x : ℝ) :
    wfunQ N δ δ' ((x : ℂ) + y * I) =
      ∫ v : ℝ, (fR N δ δ' v : ℂ) * kerS (((x - v : ℝ) : ℂ) + y * I) := by
  have hπ := Real.pi_pos
  set f₁ : ℝ → ℂ := fun v ↦ (fR N δ δ' v : ℂ) with hf₁def
  set f₂ : ℝ → ℂ := fun u ↦ kerS ((u : ℂ) + y * I) with hf₂def
  have hf₁ : Integrable f₁ := (integrable_fR hN hδ hδδ').ofReal
  have hf₂ : Integrable f₂ := integrable_kerS_line hy
  set C := f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ with hCdef
  have hCx : ∀ x : ℝ, C x = ∫ v : ℝ, (fR N δ δ' v : ℂ) * kerS (((x - v : ℝ) : ℂ) + y * I) := by
    intro x
    rw [hCdef, convolution_def]
    rfl
  have hbdd : BddAbove (range fun u ↦ ‖f₂ u‖) := by
    refine ⟨8 / 3 / Real.cos (4 * π / 3 * y), ?_⟩
    rintro _ ⟨u, rfl⟩
    refine (norm_kerS_le hy u).trans ?_
    have hc := cos_pos_of_abs_lt hy
    have : Real.exp (-2 * π * (2 / 3) * |u|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := abs_nonneg u
      nlinarith
    calc 8 / 3 / Real.cos (4 * π / 3 * y) * Real.exp (-2 * π * (2 / 3) * |u|)
        ≤ 8 / 3 / Real.cos (4 * π / 3 * y) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := mul_one _
  have hCc : Continuous C :=
    hbdd.continuous_convolution_right_of_integrable _ hf₁ (continuous_kerS_line hy)
  have hCi : Integrable C := hf₁.integrable_convolution _ hf₂
  have hFC : ∀ ξ : ℝ, 𝓕 C ξ = (fhat N δ δ' ξ : ℂ) *
      ((sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) := by
    intro ξ
    rw [hCdef, Real.fourier_mul_convolution_eq hf₁ hf₂ ξ, fourier_real_eq_integral_exp_smul,
      fourier_real_eq_integral_exp_smul]
    congr 1
    · rw [← fourier_fR hN hδ hδδ' ξ]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [hf₁def, smul_eq_mul]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    · rw [← fourier_kerS hy ξ]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [hf₂def, smul_eq_mul]
      rw [mul_comm]
      congr 2
      push_cast
      ring
  have hFCi : Integrable (𝓕 C) := by
    have := (integrable_sechQ_exp hy).const_mul (∫ v, fR N δ δ' v)
    refine this.mono' (by
      rw [show 𝓕 C = fun ξ ↦ (fhat N δ δ' ξ : ℂ) * ((sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ)
        from funext hFC]
      exact Continuous.aestronglyMeasurable (by
        have h1 : Continuous (fhat N δ δ') := by
          unfold fhat
          exact (((continuous_hatm hN hδ hδδ').sub (continuous_ghat δ δ')).add
            ((continuous_hatm hN (by linarith) (by linarith)).sub
              (continuous_ghat _ _))).div_const 2
        exact (Complex.continuous_ofReal.comp h1).mul (Complex.continuous_ofReal.comp
          (continuous_sechQ.mul (by fun_prop))))) (Eventually.of_forall fun ξ ↦ ?_)
    rw [hFC, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (sechQ_pos ξ) (Real.exp_pos _))]
    have h := abs_fhat_le hN hδ hδδ' ξ
    exact mul_le_mul_of_nonneg_right h (mul_pos (sechQ_pos ξ) (Real.exp_pos _)).le
  have hinv := hCc.fourierInv_fourier_eq hCi hFCi
  have hCx' : C x = ∫ ξ : ℝ, ((fhat N δ δ' ξ * sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
      Complex.exp (2 * π * I * ξ * x) := by
    rw [← hinv, fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [hFC, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    push_cast
    congr 1
    · ring
    · congr 1
      ring
  rw [← hCx, hCx']
  -- the left side
  unfold wfunQ
  rw [mfunQ_shift, gC_eq_fourier (by linarith) (by rw [abs_lt] at hy ⊢; constructor <;> linarith)]
  have hi1 : Integrable fun ξ : ℝ ↦ ((hatmQ N δ δ' ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
      Complex.exp (2 * π * I * ξ * x) :=
    integrable_of_continuous_supp (A := Real.log N / (2 * π))
      ((Complex.continuous_ofReal.comp ((continuous_hatmQ hN hδ hδδ').mul (by fun_prop))).mul
        (by fun_prop)) fun ξ hξ ↦ by
          rw [hatmQ_eq_zero hN hδ hδδ' hξ.le, zero_mul, Complex.ofReal_zero, zero_mul]
  have hi2 : Integrable fun ξ : ℝ ↦
      ((ghat (δ + 3 / 8) (δ' + 3 / 8) ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ξ * x) := by
    have hb : Integrable fun ξ : ℝ ↦
        (δ' - δ) * π * (sechQ ξ * Real.exp (-2 * π * y * ξ)) * 2 := by
      exact ((integrable_sechQ_exp hy).const_mul ((δ' - δ) * π)).mul_const 2
    refine hb.mono' ((Complex.continuous_ofReal.comp ((continuous_ghat _ _).mul
      (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_real, show (2 * π * I * ξ * x : ℂ) = ((2 * π * ξ * x : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (ghat_nonneg (by linarith) ξ) (Real.exp_pos _).le)]
    -- `ĝ_{δ+η} = (ĝ_δ + ĝ_δ̄)/2 · sech ≤ 2 (δ' - δ) π sech`
    rw [ghat_shift hδδ']
    have h1 := ghat_le hδ hδδ' ξ
    have h2 := ghat_le (δ := δ + 3 / 4) (δ' := δ' + 3 / 4) (by linarith) (by linarith) ξ
    have he1 : Real.exp (-2 * π * δ * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg (mul_nonneg hπ.le hδ.le) (abs_nonneg ξ)
      linarith
    have he2 : Real.exp (-2 * π * (δ + 3 / 4) * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg (mul_nonneg hπ.le (by linarith : (0 : ℝ) ≤ δ + 3 / 4)) (abs_nonneg ξ)
      linarith
    rw [show δ' + 3 / 4 - (δ + 3 / 4) = δ' - δ by ring] at h2
    have hs := sechQ_pos ξ
    have hex := Real.exp_pos (-2 * π * y * ξ)
    have hd : 0 ≤ δ' - δ := by linarith
    have hsum : (ghat δ δ' ξ + ghat (δ + 3 / 4) (δ' + 3 / 4) ξ) / 2 ≤ (δ' - δ) * π * 2 := by
      have : (δ' - δ) * (π * Real.exp (-2 * π * δ * |ξ|)) ≤ (δ' - δ) * π := by
        have := mul_le_mul_of_nonneg_left he1 hπ.le
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_left this hd
      have : (δ' - δ) * (π * Real.exp (-2 * π * (δ + 3 / 4) * |ξ|)) ≤ (δ' - δ) * π := by
        have := mul_le_mul_of_nonneg_left he2 hπ.le
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_left this hd
      have := mul_nonneg hd hπ.le
      linarith
    calc (ghat δ δ' ξ + ghat (δ + 3 / 4) (δ' + 3 / 4) ξ) / 2 * sechQ ξ *
          Real.exp (-2 * π * y * ξ)
        ≤ (δ' - δ) * π * 2 * sechQ ξ * Real.exp (-2 * π * y * ξ) := by gcongr
      _ = _ := by ring
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only
  rw [← sub_mul, ← Complex.ofReal_sub, ← sub_mul, hatmQ_sub_ghat N δ δ' hδδ' ξ]


/-! ## The identity for the pole term -/

/-- `∫ m̂(ξ) e^{2πiξw} dξ = m(w)` for complex `w` with `a² + w² ≠ 0` on `[δ, δ']`. -/
lemma integral_hatm_exp {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {w : ℂ}
    (hw : ∀ a ∈ Icc δ δ', (a : ℂ) ^ 2 + w ^ 2 ≠ 0) :
    ∫ ξ : ℝ, (hatm N δ δ' ξ : ℂ) * Complex.exp (2 * π * I * ξ * w) = mfun N δ δ' w := by
  have hs : (w.re : ℂ) + I * (((1 / 2 + w.im : ℝ) : ℂ) - 1 / 2) = w := by
    apply Complex.ext <;> simp
  have h := Phi_testF (t := w.re) (s := ((1 / 2 + w.im : ℝ) : ℂ)) hN hδ hδδ' (fun a ha ↦ by
    rw [hs]; exact hw a ha)
  rw [hs] at h
  rw [← h]
  unfold Inputs.Phi testF
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only
  rw [show Complex.exp (2 * π * I * w.re * ξ) * (hatm N δ δ' ξ : ℂ) *
      Complex.exp (-(((1 / 2 + w.im : ℝ) : ℂ) - 1 / 2) * (2 * π * ξ)) = (hatm N δ δ' ξ : ℂ) *
      (Complex.exp (2 * π * I * w.re * ξ) *
        Complex.exp (-(((1 / 2 + w.im : ℝ) : ℂ) - 1 / 2) * (2 * π * ξ))) by ring,
    ← Complex.exp_add]
  congr 2
  conv_lhs => rw [← Complex.re_add_im w]
  push_cast
  linear_combination (2 * π * ξ * w.im) * Complex.I_sq

lemma poissonC_split {a : ℝ} {w : ℂ} (h1 : (a : ℂ) + I * w ≠ 0) (h2 : (a : ℂ) - I * w ≠ 0) :
    (a : ℂ) / (a ^ 2 + w ^ 2) = (1 / ((a : ℂ) + I * w) + 1 / ((a : ℂ) - I * w)) / 2 := by
  have hprod : (a : ℂ) ^ 2 + w ^ 2 = ((a : ℂ) + I * w) * ((a : ℂ) - I * w) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hprod]
  field_simp
  ring

lemma linfac_ne_zero {c : ℝ} {z : ℂ} (hz : z.re ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) (y : ℝ) :
    (c : ℂ) + s * I * (z + y * I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rcases hs with rfl | rfl <;> simp at this <;> exact hz this

/-- `P_a(z) + P_a(z + 2iη) = P_{a-η}(z + iη) + P_{a+η}(z + iη)` for `Re z ≠ 0`, `η = 3/8`. -/
lemma poissonC_add_shift (a : ℝ) {z : ℂ} (hz : z.re ≠ 0) :
    (a : ℂ) / (a ^ 2 + z ^ 2) + (a : ℂ) / (a ^ 2 + (z + 3 / 4 * I) ^ 2) =
      ((a - 3 / 8 : ℝ) : ℂ) / (((a - 3 / 8 : ℝ) : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2) +
        ((a + 3 / 8 : ℝ) : ℂ) / (((a + 3 / 8 : ℝ) : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2) := by
  have nz : ∀ (c y : ℝ) (s : ℝ), (s = 1 ∨ s = -1) → (c : ℂ) + s * I * (z + y * I) ≠ 0 :=
    fun c y s hs ↦ linfac_ne_zero hz s hs y
  have e1 : ∀ (c : ℝ) (y : ℝ), (c : ℂ) + I * (z + y * I) = (c : ℂ) + (1 : ℝ) * I * (z + y * I) := by
    intro c y; push_cast; ring
  have e2 : ∀ (c : ℝ) (y : ℝ), (c : ℂ) - I * (z + y * I) = (c : ℂ) + (-1 : ℝ) * I * (z + y * I) := by
    intro c y; push_cast; ring
  have hz0 : z = z + ((0 : ℝ) : ℂ) * I := by simp
  have s1 := poissonC_split (a := a) (w := z) (by rw [hz0, e1]; exact nz _ _ _ (Or.inl rfl))
    (by rw [hz0, e2]; exact nz _ _ _ (Or.inr rfl))
  have s2 := poissonC_split (a := a) (w := z + 3 / 4 * I)
    (by rw [show (z + 3 / 4 * I) = z + ((3 / 4 : ℝ) : ℂ) * I by push_cast; ring, e1]
        exact nz _ _ _ (Or.inl rfl))
    (by rw [show (z + 3 / 4 * I) = z + ((3 / 4 : ℝ) : ℂ) * I by push_cast; ring, e2]
        exact nz _ _ _ (Or.inr rfl))
  have s3 := poissonC_split (a := a - 3 / 8) (w := z + 3 / 8 * I)
    (by rw [show (z + 3 / 8 * I) = z + ((3 / 8 : ℝ) : ℂ) * I by push_cast; ring, e1]
        exact nz _ _ _ (Or.inl rfl))
    (by rw [show (z + 3 / 8 * I) = z + ((3 / 8 : ℝ) : ℂ) * I by push_cast; ring, e2]
        exact nz _ _ _ (Or.inr rfl))
  have s4 := poissonC_split (a := a + 3 / 8) (w := z + 3 / 8 * I)
    (by rw [show (z + 3 / 8 * I) = z + ((3 / 8 : ℝ) : ℂ) * I by push_cast; ring, e1]
        exact nz _ _ _ (Or.inl rfl))
    (by rw [show (z + 3 / 8 * I) = z + ((3 / 8 : ℝ) : ℂ) * I by push_cast; ring, e2]
        exact nz _ _ _ (Or.inr rfl))
  rw [s1, s2, s3, s4]
  have f1 : ((a : ℂ) + I * (z + 3 / 4 * I)) = ((a - 3 / 8 : ℝ) : ℂ) + I * (z + 3 / 8 * I) := by
    push_cast; linear_combination (3 / 8 : ℂ) * Complex.I_sq
  have f2 : ((a : ℂ) - I * (z + 3 / 4 * I)) = ((a + 3 / 8 : ℝ) : ℂ) - I * (z + 3 / 8 * I) := by
    push_cast; linear_combination (-(3 / 8) : ℂ) * Complex.I_sq
  have f3 : ((a - 3 / 8 : ℝ) : ℂ) - I * (z + 3 / 8 * I) = (a : ℂ) - I * z := by
    push_cast; linear_combination (-(3 / 8) : ℂ) * Complex.I_sq
  have f4 : ((a + 3 / 8 : ℝ) : ℂ) + I * (z + 3 / 8 * I) = (a : ℂ) + I * z := by
    push_cast; linear_combination (3 / 8 : ℂ) * Complex.I_sq
  rw [f1, f2, f3, f4]
  ring

/-- `g_{δ+η}(z) + g_{δ+η}(z + 2iη) = g_δ(z + iη) + g_δ̄(z + iη)` for `Re z ≠ 0`. -/
lemma gC_add_shift {δ δ' : ℝ} (hδδ' : δ ≤ δ') {z : ℂ} (hz : z.re ≠ 0) :
    gC (δ + 3 / 8) (δ' + 3 / 8) z + gC (δ + 3 / 8) (δ' + 3 / 8) (z + 3 / 4 * I) =
      gC δ δ' (z + 3 / 8 * I) + gC (δ + 3 / 4) (δ' + 3 / 4) (z + 3 / 8 * I) := by
  have hne : ∀ (c : ℝ) (w : ℂ), w.re ≠ 0 → (c : ℂ) ^ 2 + w ^ 2 ≠ 0 := by
    intro c w hw h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp [sq] at him hre
    have hwi : w.im = 0 := by
      have : w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hw
      · exact h
    rw [hwi] at hre
    nlinarith [sq_pos_of_ne_zero hw, sq_nonneg c]
  have hz2 : (z + 3 / 4 * I).re ≠ 0 := by simpa using hz
  have hz3 : (z + 3 / 8 * I).re ≠ 0 := by simpa using hz
  have hc : ∀ w : ℂ, w.re ≠ 0 → ∀ lo hi : ℝ, IntervalIntegrable
      (fun a : ℝ ↦ (a : ℂ) / (a ^ 2 + w ^ 2)) volume lo hi := fun w hw lo hi ↦
    (Continuous.div (by fun_prop) (by fun_prop) fun a ↦ hne a w hw).intervalIntegrable lo hi
  have hc' : ∀ (w : ℂ), w.re ≠ 0 → ∀ (d lo hi : ℝ), IntervalIntegrable
      (fun a : ℝ ↦ ((a + d : ℝ) : ℂ) / (((a + d : ℝ) : ℂ) ^ 2 + w ^ 2)) volume lo hi :=
    fun w hw d lo hi ↦ (Continuous.div (by fun_prop) (by fun_prop)
      fun a ↦ hne (a + d) w hw).intervalIntegrable lo hi
  unfold gC
  rw [← intervalIntegral.integral_add (hc z hz _ _) (hc _ hz2 _ _),
    intervalIntegral.integral_congr (g := fun a : ℝ ↦
      ((a + -(3 / 8) : ℝ) : ℂ) / (((a + -(3 / 8) : ℝ) : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2) +
        ((a + 3 / 8 : ℝ) : ℂ) / (((a + 3 / 8 : ℝ) : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2))
      (fun a _ ↦ by beta_reduce; rw [poissonC_add_shift a hz, sub_eq_add_neg]),
    intervalIntegral.integral_add (hc' _ hz3 _ _ _) (hc' _ hz3 _ _ _),
    intervalIntegral.integral_comp_add_right (fun a : ℝ ↦
      (a : ℂ) / ((a : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2)),
    intervalIntegral.integral_comp_add_right (fun a : ℝ ↦
      (a : ℂ) / ((a : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2))]
  rw [show δ + 3 / 8 + -(3 / 8) = δ by ring, show δ' + 3 / 8 + -(3 / 8) = δ' by ring,
    show δ + 3 / 8 + 3 / 8 = δ + 3 / 4 by ring, show δ' + 3 / 8 + 3 / 8 = δ' + 3 / 4 by ring]

lemma sechQ_mul_one_add_exp (ξ : ℝ) :
    sechQ ξ * (1 + Real.exp (-(3 * π / 2) * ξ)) = 2 * Real.exp (-(3 * π / 4) * ξ) := by
  unfold sechQ
  rw [Real.cosh_eq]
  have h1 : Real.exp (-(3 * π / 2) * ξ) = Real.exp (-(3 * π / 4) * ξ) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (3 * π / 4 * ξ) = 1 / Real.exp (-(3 * π / 4) * ξ) := by
    rw [neg_mul, Real.exp_neg, one_div, inv_inv]
  have h3 : -(3 * π / 4 * ξ) = -(3 * π / 4) * ξ := by ring
  rw [h1, h2, h3]
  have := Real.exp_pos (-(3 * π / 4) * ξ)
  field_simp

/-- `m̃(z) + m̃(z + 2iη) = m_δ(z + iη) + m_δ̄(z + iη)` when `a² + (z + iη)² ≠ 0` on both ranges. -/
lemma mfunQ_add_shift {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {z : ℂ}
    (hw1 : ∀ a ∈ Icc δ δ', (a : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2 ≠ 0)
    (hw2 : ∀ a ∈ Icc (δ + 3 / 4) (δ' + 3 / 4), (a : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2 ≠ 0) :
    mfunQ N δ δ' z + mfunQ N δ δ' (z + 3 / 4 * I) =
      mfun N δ δ' (z + 3 / 8 * I) + mfun N (δ + 3 / 4) (δ' + 3 / 4) (z + 3 / 8 * I) := by
  have hδ2 : 0 < δ + 3 / 4 := by linarith
  have hδδ2 : δ + 3 / 4 ≤ δ' + 3 / 4 := by linarith
  set A := Real.log N / (2 * π)
  have hiQ : ∀ w : ℂ, Integrable fun ξ : ℝ ↦ (hatmQ N δ δ' ξ : ℂ) * Complex.exp (2 * π * I * ξ * w) :=
    fun w ↦ integrable_of_continuous_supp (A := A)
      ((Complex.continuous_ofReal.comp (continuous_hatmQ hN hδ hδδ')).mul (by fun_prop))
      fun ξ hξ ↦ by rw [hatmQ_eq_zero hN hδ hδδ' hξ.le, Complex.ofReal_zero, zero_mul]
  have hi : ∀ (δ₁ δ₁' : ℝ), 0 < δ₁ → δ₁ ≤ δ₁' → ∀ w : ℂ,
      Integrable fun ξ : ℝ ↦ (hatm N δ₁ δ₁' ξ : ℂ) * Complex.exp (2 * π * I * ξ * w) :=
    fun δ₁ δ₁' h1 h2 w ↦ integrable_of_continuous_supp (A := A)
      ((Complex.continuous_ofReal.comp (continuous_hatm hN h1 h2)).mul (by fun_prop))
      fun ξ hξ ↦ by rw [hatm_eq_zero hN h1 h2 hξ.le, Complex.ofReal_zero, zero_mul]
  unfold mfunQ
  rw [← integral_add (hiQ _) (hiQ _), ← integral_hatm_exp hN hδ hδδ' hw1,
    ← integral_hatm_exp hN hδ2 hδδ2 hw2, ← integral_add (hi _ _ hδ hδδ' _) (hi _ _ hδ2 hδδ2 _)]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only
  have hk : hatmQ N δ δ' ξ * (1 + Real.exp (-(3 * π / 2) * ξ)) =
      (hatm N δ δ' ξ + hatm N (δ + 3 / 4) (δ' + 3 / 4) ξ) * Real.exp (-(3 * π / 4) * ξ) := by
    unfold hatmQ
    rw [mul_assoc, sechQ_mul_one_add_exp]
    ring
  have ea : Complex.exp (2 * π * I * ξ * (z + 3 / 4 * I)) =
      ((Real.exp (-(3 * π / 2) * ξ) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * z) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (3 * π / 2 * ξ : ℂ) * Complex.I_sq
  have eb : Complex.exp (2 * π * I * ξ * (z + 3 / 8 * I)) =
      ((Real.exp (-(3 * π / 4) * ξ) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * z) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (3 * π / 4 * ξ : ℂ) * Complex.I_sq
  rw [ea, eb]
  have := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.exp (2 * π * I * ξ * z)) hk
  push_cast at this ⊢
  linear_combination this

/-- **The identity for the pole term**: `w̃(z) + w̃(z + 2iη) = w_δ(z + iη) + w_δ̄(z + iη)` for
`Re z ≠ 0`. -/
theorem wfunQ_add_shift {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {z : ℂ}
    (hz : z.re ≠ 0) :
    wfunQ N δ δ' z + wfunQ N δ δ' (z + 3 / 4 * I) =
      wfun N δ δ' (z + 3 / 8 * I) + wfun N (δ + 3 / 4) (δ' + 3 / 4) (z + 3 / 8 * I) := by
  have hne : ∀ a : ℝ, (a : ℂ) ^ 2 + (z + 3 / 8 * I) ^ 2 ≠ 0 := by
    intro a h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp [sq] at him hre
    have hwi : z.im + 3 / 8 = 0 := by
      have : z.re * (z.im + 3 / 8) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hz
      · exact h
    have : (z.im + 3 / 8) * (z.im + 3 / 8) = 0 := by rw [hwi]; ring
    nlinarith [sq_pos_of_ne_zero hz, sq_nonneg a]
  have hm := mfunQ_add_shift hN hδ hδδ' (fun a _ ↦ hne a) (fun a _ ↦ hne a)
  have hg := gC_add_shift hδδ' hz
  have e1 := mfun_eq_add hN hδ hδδ' (z := z + 3 / 8 * I) (fun a _ ↦ hne a)
  have e2 := mfun_eq_add hN (by linarith : 0 < δ + 3 / 4) (by linarith : δ + 3 / 4 ≤ δ' + 3 / 4)
    (z := z + 3 / 8 * I) (fun a _ ↦ hne a)
  unfold wfunQ
  rw [e1, e2] at hm
  linear_combination hm - hg

end QRH

end MertensNote
