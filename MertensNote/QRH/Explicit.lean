/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Conv
import MertensNote.Proofs.Ineq26Proof

/-!
# (2.6) under QRH(7/8)

E3 applied to `F(x) = e^{2πitx} m̃̂(x)` (`testFQ`). With `s = 7/8 + δ + it = 1/2 + b + it`,
`b = δ + 3/8`, and `s' = 7/8 + δ' + it`, `ineq_2_6_qrh` is
`log(1/|ζ(s)|) ≤ log(1/|ζ(s')|) + 2 Re w̃(t + i/2) + (1/2π) ∫ w̃(t - u) (Re ψ(1/4 + iu/2) - log π) du
  - ∑_{n<N} a*_n(δ') cos(t log n)`,
where `w̃ = m̃ - g` and, on `ℝ`, `w̃ = f ∗ S_η` (`wRQ`). The proof is that of `proof_ineq_2_6`:
* the zeros: `Φ(ρ) = m̃(t + i(ρ - 1/2))`, and `Re g ≤ Re m̃` on `|Im z| ≤ 3/8`
  (`re_gC_le_re_mfunQ`), which contains `t + i(ρ - 1/2)` since `1/8 ≤ Re ρ ≤ 7/8`; (2.4) is
  `identity_2_4_qrh`;
* the `Γ`-terms: on `ℝ`, `m̃ = g + f ∗ S_η` is nonnegative and `O(1/(δ² + v²))`, because
  `S_η(x) ≤ (4/3)/(1 + x²)`; and its Fourier transform is `m̃̂` (Fourier inversion). The
  computation of the `Γ`-terms in `integral_mR_digamma` uses nothing else (`integral_digamma_of`).
-/

open Real MeasureTheory Filter Topology Set FourierTransform MertensNote.ZetaVocab
open Complex (I)

noncomputable section

namespace MertensNote

namespace QRH

/-! ## `S_η` on `ℝ` -/

/-- `S_η(x) = (4/3)/cosh(4πx/3)` on `ℝ`. -/
def kerR (x : ℝ) : ℝ := 4 / 3 / Real.cosh (4 * π / 3 * x)

lemma kerR_pos (x : ℝ) : 0 < kerR x := by
  unfold kerR
  have := Real.cosh_pos (4 * π / 3 * x)
  positivity

lemma continuous_kerR : Continuous kerR := by
  unfold kerR
  exact continuous_const.div (by fun_prop) fun x ↦ (Real.cosh_pos _).ne'

lemma kerS_ofReal (x : ℝ) : kerS (x : ℂ) = (kerR x : ℂ) := by
  unfold kerS kerR
  push_cast
  ring

lemma one_add_sq_div_four_le_cosh (y : ℝ) : 1 + y ^ 2 / 4 ≤ Real.cosh y := by
  rw [← Real.cosh_abs, ← sq_abs y]
  have hz0 : 0 ≤ |y| := abs_nonneg y
  have h1 := Real.sum_le_exp_of_nonneg hz0 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h2 := Real.add_one_le_exp (-|y|)
  have h3 := sq_abs y
  rw [Real.cosh_eq]
  linarith

/-- `S_η(x) ≤ (4/3)/(1 + x²)`. -/
lemma kerR_le (x : ℝ) : kerR x ≤ 4 / 3 * (1 + x ^ 2)⁻¹ := by
  unfold kerR
  have h := one_add_sq_div_four_le_cosh (4 * π / 3 * x)
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have h2 : 1 + x ^ 2 ≤ Real.cosh (4 * π / 3 * x) := by
    have e : (4 * π / 3 * x) ^ 2 / 4 = 4 * π ^ 2 / 9 * x ^ 2 := by ring
    have h3 : 1 ≤ 4 * π ^ 2 / 9 := by nlinarith
    have h4 : x ^ 2 ≤ 4 * π ^ 2 / 9 * x ^ 2 := by nlinarith [sq_nonneg x]
    linarith
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫ f(v) S_η(x - v) dv ≤ C (8π/3)(1 + 1/c)/(c² + x²)` when `0 ≤ f ≤ C/(c² + v²)`, from
`1/((c² + v²)(1 + (x - v)²)) ≤ (2/(1 + (x - v)²) + 2/(c² + v²))/(c² + x²)`. -/
lemma integral_mul_kerR_le {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (hf : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v) (hfC : ∀ v, f v ≤ C * (1 / (c ^ 2 + v ^ 2))) (x : ℝ) :
    Integrable (fun v ↦ f v * kerR (x - v)) ∧
      ∫ v, f v * kerR (x - v) ≤ C * (8 / 3 * π * (1 + 1 / c)) * (1 / (c ^ 2 + x ^ 2)) := by
  have hπ := Real.pi_pos
  have hC : 0 ≤ C := by
    have h := (hf0 0).trans (hfC 0)
    have hx : 0 < 1 / (c ^ 2 + 0 ^ 2) := by positivity
    nlinarith
  have hI1 : Integrable fun v : ℝ ↦ (1 + (x - v) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_left x
  set B : ℝ → ℝ := fun v ↦ C * (4 / 3) * (2 * (1 + (x - v) ^ 2)⁻¹ + 2 * (1 / (c ^ 2 + v ^ 2))) *
    (1 / (c ^ 2 + x ^ 2)) with hB
  have hBi : Integrable B :=
    (((hI1.const_mul 2).add ((integrable_inv_sq_add hc).const_mul 2)).const_mul
      (C * (4 / 3))).mul_const _
  have hpt : ∀ v, f v * kerR (x - v) ≤ B v := by
    intro v
    have ha : 0 < c ^ 2 + v ^ 2 := by positivity
    have hb : 0 < 1 + (x - v) ^ 2 := by positivity
    have hd : 0 < c ^ 2 + x ^ 2 := by positivity
    have h3 : f v * kerR (x - v) ≤ C * (1 / (c ^ 2 + v ^ 2)) * (4 / 3 * (1 + (x - v) ^ 2)⁻¹) :=
      mul_le_mul (hfC v) (kerR_le _) (kerR_pos _).le (by positivity)
    have hkey : 1 / (c ^ 2 + v ^ 2) * (1 + (x - v) ^ 2)⁻¹ ≤
        (2 * (1 + (x - v) ^ 2)⁻¹ + 2 * (1 / (c ^ 2 + v ^ 2))) * (1 / (c ^ 2 + x ^ 2)) := by
      have e : (2 * (1 + (x - v) ^ 2)⁻¹ + 2 * (1 / (c ^ 2 + v ^ 2))) * (1 / (c ^ 2 + x ^ 2)) -
          1 / (c ^ 2 + v ^ 2) * (1 + (x - v) ^ 2)⁻¹ =
          (c ^ 2 + 2 + (x - 2 * v) ^ 2) /
            ((c ^ 2 + v ^ 2) * (1 + (x - v) ^ 2) * (c ^ 2 + x ^ 2)) := by
        field_simp
        ring
      have : 0 ≤ (c ^ 2 + 2 + (x - 2 * v) ^ 2) /
          ((c ^ 2 + v ^ 2) * (1 + (x - v) ^ 2) * (c ^ 2 + x ^ 2)) := by positivity
      linarith
    calc f v * kerR (x - v) ≤ C * (1 / (c ^ 2 + v ^ 2)) * (4 / 3 * (1 + (x - v) ^ 2)⁻¹) := h3
      _ = C * (4 / 3) * (1 / (c ^ 2 + v ^ 2) * (1 + (x - v) ^ 2)⁻¹) := by ring
      _ ≤ C * (4 / 3) * ((2 * (1 + (x - v) ^ 2)⁻¹ + 2 * (1 / (c ^ 2 + v ^ 2))) *
          (1 / (c ^ 2 + x ^ 2))) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = B v := by simp only [hB]; ring
  have hmeas : Measurable fun v ↦ f v * kerR (x - v) :=
    hf.mul (continuous_kerR.measurable.comp (measurable_const.sub measurable_id))
  have hint : Integrable (fun v ↦ f v * kerR (x - v)) :=
    hBi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 v) (kerR_pos _).le)]
      exact hpt v)
  refine ⟨hint, (integral_mono hint hBi hpt).trans (le_of_eq ?_)⟩
  have hP : ∫ v : ℝ, 1 / (c ^ 2 + v ^ 2) = π / c := by
    have h := integral_poisson_eq_pi hc
    have e : ∀ v : ℝ, c / (c ^ 2 + v ^ 2) = c * (1 / (c ^ 2 + v ^ 2)) := fun v ↦ by ring
    simp_rw [e] at h
    rw [integral_const_mul] at h
    field_simp
    linarith
  simp only [hB]
  rw [integral_mul_const, integral_const_mul,
    integral_add (hI1.const_mul 2) ((integrable_inv_sq_add hc).const_mul 2), integral_const_mul,
    integral_const_mul, integral_sub_left_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume x,
    integral_univ_inv_one_add_sq, hP]
  field_simp
  ring

/-! ## `w̃` and `m̃` on `ℝ` -/

/-- `w̃ = f ∗ S_η` on `ℝ`. -/
def wRQ (N δ δ' x : ℝ) : ℝ := ∫ v, fR N δ δ' v * kerR (x - v)

/-- `m̃ = g + w̃` on `ℝ`, `g = ∫_{δ+3/8}^{δ'+3/8} P_a da`. -/
def mRQ (N δ δ' x : ℝ) : ℝ := gfun (δ + 3 / 8) (δ' + 3 / 8) x + wRQ N δ δ' x

lemma measurable_fR {N δ δ' : ℝ} (hδδ' : δ ≤ δ') : Measurable (fR N δ δ') := by
  unfold fR
  exact ((measurable_wR hδδ').add (measurable_wR (by linarith))).div_const 2

lemma fR_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    ∃ C, ∀ v, fR N δ δ' v ≤ C * (1 / (δ ^ 2 + v ^ 2)) := by
  set A := (δ' - δ) * (δ' / Real.sinh (δ * Real.log N / 2) ^ 2)
  set B := (δ' + 3 / 4 - (δ + 3 / 4)) *
    ((δ' + 3 / 4) / Real.sinh ((δ + 3 / 4) * Real.log N / 2) ^ 2)
  refine ⟨(A + B) / 2, fun v ↦ ?_⟩
  have h1 := wR_le hN hδ hδδ' v
  have h2 := wR_le hN (by linarith : 0 < δ + 3 / 4) (by linarith : δ + 3 / 4 ≤ δ' + 3 / 4) v
  have h3 : 1 / ((δ + 3 / 4) ^ 2 + v ^ 2) ≤ 1 / (δ ^ 2 + v ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hB : 0 ≤ B := mul_nonneg (by linarith) (div_nonneg (by linarith) (sq_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left h3 hB
  unfold fR
  calc (wR N δ δ' v + wR N (δ + 3 / 4) (δ' + 3 / 4) v) / 2
      ≤ (A * (1 / (δ ^ 2 + v ^ 2)) + B * (1 / (δ ^ 2 + v ^ 2))) / 2 := by linarith
    _ = (A + B) / 2 * (1 / (δ ^ 2 + v ^ 2)) := by ring

lemma wRQ_nonneg {N δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) : 0 ≤ wRQ N δ δ' x :=
  integral_nonneg fun v ↦ mul_nonneg (fR_nonneg hδ hδδ' v) (kerR_pos _).le

lemma wRQ_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    ∃ C, ∀ x, wRQ N δ δ' x ≤ C * (1 / (δ ^ 2 + x ^ 2)) := by
  obtain ⟨C, hC⟩ := fR_le hN hδ hδδ'
  exact ⟨C * (8 / 3 * π * (1 + 1 / δ)), fun x ↦
    (integral_mul_kerR_le hδ (measurable_fR hδδ') (fR_nonneg hδ hδδ') hC x).2⟩

lemma wfunQ_ofReal {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) :
    wfunQ N δ δ' x = (wRQ N δ δ' x : ℂ) := by
  have h := wfunQ_eq_conv hN hδ hδδ' (y := 0) (by norm_num) x
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
  rw [h]
  simp_rw [kerS_ofReal, ← Complex.ofReal_mul]
  exact integral_complex_ofReal

lemma gC_ofReal {b b' : ℝ} (hb : 0 < b) (hbb' : b ≤ b') (x : ℝ) :
    gC b b' x = (gfun b b' x : ℂ) := by
  unfold gC
  rw [← integral_poisson hb hbb' x, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  norm_cast

lemma mfunQ_ofReal {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) :
    mfunQ N δ δ' x = (mRQ N δ δ' x : ℂ) := by
  have hw : mfunQ N δ δ' x = gC (δ + 3 / 8) (δ' + 3 / 8) x + wfunQ N δ δ' x := by
    unfold wfunQ
    ring
  rw [hw, wfunQ_ofReal hN hδ hδδ', gC_ofReal (by linarith) (by linarith)]
  unfold mRQ
  push_cast
  ring

lemma continuous_mRQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Continuous (mRQ N δ δ') := by
  have e : mRQ N δ δ' = fun x : ℝ ↦ (mfunQ N δ δ' x).re := by
    funext x
    rw [mfunQ_ofReal hN hδ hδδ', Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.comp ((differentiable_mfunQ hN hδ hδδ').continuous.comp
    Complex.continuous_ofReal)

lemma measurable_wRQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Measurable (wRQ N δ δ') := by
  have e : wRQ N δ δ' = fun x ↦ mRQ N δ δ' x - gfun (δ + 3 / 8) (δ' + 3 / 8) x := by
    funext x
    unfold mRQ
    ring
  rw [e]
  exact ((continuous_mRQ hN hδ hδδ').sub
    (continuous_gfun (by linarith) (by linarith))).measurable

lemma mRQ_nonneg {N δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) : 0 ≤ mRQ N δ δ' x :=
  add_nonneg (gfun_nonneg (by linarith) (by linarith) x) (wRQ_nonneg hδ hδδ' x)

lemma mRQ_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    ∃ C, ∀ x, mRQ N δ δ' x ≤ C * (1 / (δ ^ 2 + x ^ 2)) := by
  obtain ⟨C, hC⟩ := wRQ_le hN hδ hδδ'
  refine ⟨((δ' + 3 / 8) ^ 2 - (δ + 3 / 8) ^ 2) / 2 + C, fun x ↦ ?_⟩
  have h1 := gfun_le (by linarith : 0 < δ + 3 / 8) (by linarith : δ + 3 / 8 ≤ δ' + 3 / 8) x
  have h3 : 1 / ((δ + 3 / 8) ^ 2 + x ^ 2) ≤ 1 / (δ ^ 2 + x ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hc : 0 ≤ ((δ' + 3 / 8) ^ 2 - (δ + 3 / 8) ^ 2) / 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hc
  have h2 := hC x
  unfold mRQ
  linarith

lemma integrable_mRQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Integrable (mRQ N δ δ') := by
  obtain ⟨C, hC⟩ := mRQ_le hN hδ hδδ'
  exact integrable_of_le_inv_sq hδ (continuous_mRQ hN hδ hδδ').measurable (mRQ_nonneg hδ hδδ') hC

/-- **The Fourier transform of `m̃` on `ℝ`** is `m̃̂` (Fourier inversion: `m̃ = 𝓕⁻ m̃̂` and both
are integrable). -/
lemma fourier_mRQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    ∫ v : ℝ, (mRQ N δ δ' v : ℂ) * Complex.exp (-2 * π * I * v * ξ) = hatmQ N δ δ' ξ := by
  set f : ℝ → ℂ := fun ξ ↦ (hatmQ N δ δ' ξ : ℂ) with hfdef
  have hfc : Continuous f := Complex.continuous_ofReal.comp (continuous_hatmQ hN hδ hδδ')
  have hfi : Integrable f := integrable_of_continuous_supp (A := Real.log N / (2 * π)) hfc
    fun ξ hξ ↦ by
      simp only [hfdef]
      rw [hatmQ_eq_zero hN hδ hδδ' hξ.le, Complex.ofReal_zero]
  have hinv : ∀ x : ℝ, 𝓕⁻ f x = (mRQ N δ δ' x : ℂ) := by
    intro x
    rw [← mfunQ_ofReal hN hδ hδδ', fourierInv_eq']
    unfold mfunQ
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [hfdef, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hF : ∀ w : ℝ, 𝓕 f w = (mRQ N δ δ' (-w) : ℂ) := by
    intro w
    rw [← mfunQ_ofReal hN hδ hδδ', fourier_real_eq_integral_exp_smul]
    unfold mfunQ
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [hfdef, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hFi : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun w ↦ (mRQ N δ δ' (-w) : ℂ) from funext hF]
    exact ((integrable_mRQ hN hδ hδδ').comp_neg).ofReal
  have h2 := congrFun (hfc.fourier_fourierInv_eq hfi hFi) ξ
  rw [show 𝓕⁻ f = fun x ↦ (mRQ N δ δ' x : ℂ) from funext hinv,
    fourier_real_eq_integral_exp_smul] at h2
  refine Eq.trans ?_ h2
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- `∫ m̃(t - u) cos(2πux) du = cos(2πtx) m̃̂(x)`. -/
lemma integral_mRQ_mul_cos {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (t x : ℝ) :
    ∫ u, mRQ N δ δ' (t - u) * Real.cos (2 * π * u * x) =
      Real.cos (2 * π * t * x) * hatmQ N δ δ' x := by
  have hint : Integrable (fun u ↦ mRQ N δ δ' (t - u)) :=
    (integrable_mRQ hN hδ hδδ').comp_sub_left t
  have hmeas : Measurable fun u : ℝ ↦ mRQ N δ δ' (t - u) :=
    (continuous_mRQ hN hδ hδδ').measurable.comp (measurable_const.sub measurable_id)
  have hCint : Integrable
      (fun u : ℝ ↦ (mRQ N δ δ' (t - u) : ℂ) * Complex.exp (2 * π * I * u * x)) := by
    refine hint.mono' ((Complex.measurable_ofReal.comp hmeas).mul
      (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mRQ_nonneg hδ hδδ' _),
      show (2 * π * I * u * x : ℂ) = ((2 * π * u * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hC : ∫ u : ℝ, (mRQ N δ δ' (t - u) : ℂ) * Complex.exp (2 * π * I * u * x) =
      Complex.exp (2 * π * I * t * x) * hatmQ N δ δ' x := by
    have h1 := integral_sub_left_eq_self
      (fun v : ℝ ↦ (mRQ N δ δ' v : ℂ) * Complex.exp (2 * π * I * ((t - v : ℝ) : ℂ) * x)) volume t
    simp only [sub_sub_cancel] at h1
    rw [h1, ← fourier_mRQ hN hδ hδδ' x, ← integral_const_mul]
    congr 1
    funext v
    have e : Complex.exp (2 * π * I * ((t - v : ℝ) : ℂ) * x) =
        Complex.exp (2 * π * I * t * x) * Complex.exp (-2 * π * I * v * x) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  have e2 : ∀ u : ℝ, ((mRQ N δ δ' (t - u) : ℂ) * Complex.exp (2 * π * I * u * x)).re =
      mRQ N δ δ' (t - u) * Real.cos (2 * π * u * x) := by
    intro u
    rw [show (2 * π * I * u * x : ℂ) = ((2 * π * u * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have e3 : (Complex.exp (2 * π * I * t * x) * (hatmQ N δ δ' x : ℂ)).re =
      Real.cos (2 * π * t * x) * hatmQ N δ δ' x := by
    rw [mul_comm, show (2 * π * I * t * x : ℂ) = ((2 * π * t * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
  have hre := integral_re hCint
  simp only [RCLike.re_to_complex, e2] at hre
  rw [hre, hC, e3]

/-! ## The `Γ`-terms -/

/-- The computation of `integral_mR_digamma`, for any `F ≥ 0` with `F = O(1/(c² + v²))` and
`∫ F(t - u) cos(2πux) du = cos(2πtx) H(x)`:
`∫ F(t - u) (Re ψ(1/4 + iu/2) - log π) du = (Re ψ(1/4) - log π) H(0) +
  4π ∫_0^∞ K(x) (H(0) - cos(2πtx) H(x)) dx`. -/
lemma integral_digamma_of (hA1 : Inputs.GaussIntegral) (hA2 : Inputs.PoissonIntegralDigamma)
    {F H : ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (hFm : Measurable F) (hF0 : ∀ v, 0 ≤ F v)
    (hFC : ∀ v, F v ≤ C * (1 / (c ^ 2 + v ^ 2)))
    (hcos : ∀ t x : ℝ, ∫ u, F (t - u) * Real.cos (2 * π * u * x) =
      Real.cos (2 * π * t * x) * H x) (t : ℝ) :
    ∫ u, F (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) =
      ((Complex.digamma (1 / 4)).re - Real.log π) * H 0 +
        4 * π * ∫ x in Ioi 0, gaussK x * (H 0 - Real.cos (2 * π * t * x) * H x) := by
  have hπ := Real.pi_pos
  set c₀ := (Complex.digamma (1 / 4)).re - Real.log π with hc₀
  set Kint : ℝ → ℝ := fun u ↦ ∫ x in Ioi 0, gaussK x * (1 - Real.cos (2 * π * u * x)) with hKint
  have hφ : ∀ u : ℝ, (Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π =
      c₀ + 4 * π * Kint u := by
    intro u
    have := (gauss_digamma hA1 u).2
    simp only [hc₀, hKint]
    linarith
  have hFi : Integrable F := integrable_of_le_inv_sq hc hFm hF0 hFC
  have hmint : Integrable (fun u ↦ F (t - u)) := hFi.comp_sub_left t
  have hmψ := integrable_mul_digamma hA2 hc hFm hF0 hFC t
  have hmK : Integrable (fun u ↦ F (t - u) * Kint u) := by
    have := (hmψ.sub (hmint.mul_const c₀)).div_const (4 * π)
    refine this.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.sub_apply]
    rw [hφ u]
    field_simp
    ring
  have hci : ∀ x : ℝ, Integrable (fun u ↦ F (t - u) * Real.cos (2 * π * u * x)) := fun x ↦
    hmint.mul_bdd (by fun_prop) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hm0 : ∫ u, F (t - u) = H 0 := by
    have := hcos t 0
    simpa using this
  have hswap : ∫ u, F (t - u) * Kint u =
      ∫ x in Ioi 0, gaussK x * (H 0 - Real.cos (2 * π * t * x) * H x) := by
    set F2 : ℝ → ℝ → ℝ :=
      fun u x ↦ F (t - u) * (gaussK x * (1 - Real.cos (2 * π * u * x))) with hF2
    have hmeasF : Measurable (Function.uncurry F2) := by
      have h1 : Measurable fun p : ℝ × ℝ ↦ F (t - p.1) :=
        hFm.comp (measurable_const.sub measurable_fst)
      have h2 : Measurable fun p : ℝ × ℝ ↦ gaussK p.2 * (1 - Real.cos (2 * π * p.1 * p.2)) := by
        unfold gaussK
        fun_prop
      exact h1.mul h2
    have hF2int : Integrable (Function.uncurry F2) (volume.prod (volume.restrict (Ioi 0))) := by
      rw [integrable_prod_iff hmeasF.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun u ↦ (gauss_digamma hA1 u).1.const_mul (F (t - u)), ?_⟩
      refine hmK.congr (ae_of_all _ fun u ↦ ?_)
      simp only [Function.uncurry_apply_pair, hF2, hKint]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [Real.norm_of_nonneg]
      exact mul_nonneg (hF0 _) (mul_nonneg (gaussK_nonneg hx)
        (by linarith [Real.cos_le_one (2 * π * u * x)]))
    have hL : ∀ u, ∫ x in Ioi 0, F2 u x = F (t - u) * Kint u :=
      fun u ↦ integral_const_mul _ _
    have hR : ∀ x, ∫ u, F2 u x = gaussK x * (H 0 - Real.cos (2 * π * t * x) * H x) := by
      intro x
      have e : ∀ u, F2 u x = gaussK x * (F (t - u) - F (t - u) * Real.cos (2 * π * u * x)) := by
        intro u
        simp only [hF2]
        ring
      simp_rw [e]
      rw [integral_const_mul, integral_sub hmint (hci x), hm0, hcos]
    have := integral_integral_swap hF2int
    simp_rw [hL, hR] at this
    exact this
  calc ∫ u, F (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π)
      = ∫ u, (c₀ * F (t - u) + 4 * π * (F (t - u) * Kint u)) := by
        congr 1
        funext u
        rw [hφ u]
        ring
    _ = c₀ * (∫ u, F (t - u)) + 4 * π * ∫ u, F (t - u) * Kint u := by
        rw [integral_add (hmint.const_mul c₀) (hmK.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = _ := by rw [hm0, hswap]

/-- The `Γ`-terms for `m̃`. -/
lemma integral_mRQ_digamma (hA1 : Inputs.GaussIntegral) (hA2 : Inputs.PoissonIntegralDigamma)
    {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (t : ℝ) :
    ∫ u, mRQ N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) =
      ((Complex.digamma (1 / 4)).re - Real.log π) * hatmQ N δ δ' 0 +
        4 * π * ∫ x in Ioi 0,
          gaussK x * (hatmQ N δ δ' 0 - Real.cos (2 * π * t * x) * hatmQ N δ δ' x) := by
  obtain ⟨C, hC⟩ := mRQ_le hN hδ hδδ'
  exact integral_digamma_of hA1 hA2 hδ (continuous_mRQ hN hδ hδδ').measurable
    (mRQ_nonneg hδ hδδ') hC (integral_mRQ_mul_cos hN hδ hδδ') t

/-! ## The zeros -/

lemma im_zpt (t : ℝ) (ρ : ℂ) : (zpt t ρ).im = ρ.re - 1 / 2 := by
  simp [zpt]

lemma gQ_nonneg {b b' t : ℝ} (hb : 3 / 8 < b) (hbb' : b ≤ b') {ρ : ℂ} (hr1 : 1 / 8 ≤ ρ.re)
    (hr2 : ρ.re ≤ 7 / 8) : 0 ≤ gQ b b' (zpt t ρ) :=
  intervalIntegral.integral_nonneg hbb' fun _ ha ↦
    re_poissonC_zpt_nonneg (hb.trans_le ha.1) hr1 hr2

lemma re_gC_eq_gQ {b b' : ℝ} (hbb' : b ≤ b') {z : ℂ}
    (hz : ∀ a ∈ Icc b b', (a : ℂ) ^ 2 + z ^ 2 ≠ 0) : (gC b b' z).re = gQ b b' z := by
  have hc : ContinuousOn (fun a : ℝ ↦ (a : ℂ) / (a ^ 2 + z ^ 2)) (Icc b b') :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hz
  unfold gC gQ poissonC
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
    (hc.intervalIntegrable_of_Icc hbb')]
  simp only [Complex.reCLM_apply]

/-- Under QRH(7/8), `Re g(t - γ) ≤ Re Φ(ρ)` at a nontrivial zero, since `Φ(ρ) = m̃(t - γ)` and
`|Im(t - γ)| = |Re ρ - 1/2| ≤ 3/8`. -/
lemma gQ_le_re_Phi {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {ρ : ℂ}
    (hr1 : 1 / 8 ≤ ρ.re) (hr2 : ρ.re ≤ 7 / 8) :
    gQ (δ + 3 / 8) (δ' + 3 / 8) (zpt t ρ) ≤ (Inputs.Phi (testFQ N δ δ' t) ρ).re := by
  rw [Phi_testFQ]
  have hz : |(zpt t ρ).im| ≤ 3 / 8 := by
    rw [im_zpt, abs_le]
    constructor <;> linarith
  have h := re_gC_le_re_mfunQ hN hδ hδδ' hz
  rw [re_gC_eq_gQ (by linarith) fun a ha ↦ sq_add_zpt_ne_zero (by linarith [ha.1]) hr1 hr2] at h
  exact h

/-- `∑_{|γ| ≤ T} m_ρ Re g(t - γ) ≤ Re ∑_{|γ| ≤ T} m_ρ Φ(ρ)`. -/
lemma gQsum_le_re_zetaZeroesSum {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hQ : QuasiRH (7 / 8)) (t T : ℝ) :
    ∑' ρ : zetaZeroesIn (Ioo 0 1) (Icc (-T) T),
        (zetaOrder (ρ : ℂ) : ℝ) * gQ (δ + 3 / 8) (δ' + 3 / 8) (zpt t (ρ : ℂ)) ≤
      (zetaZeroesSum (Ioo 0 1) (Icc (-T) T) (Inputs.Phi (testFQ N δ δ' t))).re := by
  have hfin : (zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T)).Finite :=
    zetaZeroesIn_finite Ioo_subset_Icc_self subset_rfl
  have := hfin.to_subtype
  unfold zetaZeroesSum
  rw [Complex.re_tsum Summable.of_finite]
  refine Summable.tsum_le_tsum (fun ρ ↦ ?_) Summable.of_finite Summable.of_finite
  have hρ : (ρ : ℂ) ∈ zetaZeroesIn (Ioo 0 1) univ := ⟨ρ.2.1, mem_univ _, ρ.2.2.2⟩
  have hord : (0 : ℝ) ≤ (zetaOrder (ρ : ℂ) : ℝ) := by
    exact_mod_cast zetaOrder_nonneg (ne_one_of_mem hρ)
  have hr1 := le_re_of_quasiRH hQ ⟨ρ, hρ⟩
  have hr2 := re_le_of_quasiRH hQ ⟨ρ, hρ⟩
  have h := gQ_le_re_Phi (t := t) hN hδ hδδ' hr1 hr2
  rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left h hord]

/-- The partial sums `∑_{|γ| ≤ T} m_ρ Re g(t - γ)` tend to the sum of (2.4). -/
lemma tendsto_gQsum {b b' t Z : ℝ} (hQ : QuasiRH (7 / 8)) (hb : 3 / 8 < b) (hbb' : b ≤ b')
    (hZ : HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gQ b b' (zpt t (ρ : ℂ))) Z) :
    Tendsto (fun T : ℝ ↦ ∑' ρ : zetaZeroesIn (Ioo 0 1) (Icc (-T) T),
      (zetaOrder (ρ : ℂ) : ℝ) * gQ b b' (zpt t (ρ : ℂ))) atTop (𝓝 Z) := by
  set f : ℂ → ℝ := fun ρ ↦ (zetaOrder ρ : ℝ) * gQ b b' (zpt t ρ) with hf
  have hZ' : HasSum ((zetaZeroesIn (Ioo 0 1) univ).indicator f) Z :=
    (hasSum_subtype_iff_indicator (f := f) (s := zetaZeroesIn (Ioo 0 1) univ)).1 hZ
  have hf0 : ∀ ρ ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) univ, 0 ≤ f ρ := fun ρ hρ ↦
    mul_nonneg (by exact_mod_cast zetaOrder_nonneg (ne_one_of_mem hρ))
      (gQ_nonneg hb hbb' (le_re_of_quasiRH hQ ⟨ρ, hρ⟩) (re_le_of_quasiRH hQ ⟨ρ, hρ⟩))
  have hT : ∀ T : ℝ, ∑' ρ : zetaZeroesIn (Ioo 0 1) (Icc (-T) T),
      (zetaOrder (ρ : ℂ) : ℝ) * gQ b b' (zpt t (ρ : ℂ)) =
      ∑' z, (zetaZeroesIn (Ioo 0 1) (Icc (-T) T)).indicator f z :=
    fun T ↦ tsum_subtype (zetaZeroesIn (Ioo 0 1) (Icc (-T) T)) f
  simp_rw [hT]
  rw [← hZ'.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := (zetaZeroesIn (Ioo 0 1) univ).indicator f)
    hZ'.summable (fun z ↦ ?_) (Eventually.of_forall fun T z ↦ ?_)
  · by_cases hz : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) univ
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |z.im|] with T hT
      have hzT : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T) := ⟨hz.1, abs_le.1 hT, hz.2.2⟩
      rw [indicator_of_mem hz, indicator_of_mem hzT]
    · have hzT : ∀ T : ℝ, z ∉ zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T) :=
        fun T h ↦ hz ⟨h.1, mem_univ _, h.2.2⟩
      simp only [indicator_of_notMem hz, indicator_of_notMem (hzT _)]
      exact tendsto_const_nhds
  · by_cases hzT : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T)
    · have hz : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) univ := ⟨hzT.1, mem_univ _, hzT.2.2⟩
      rw [indicator_of_mem hzT, indicator_of_mem hz, Real.norm_of_nonneg (hf0 z hz)]
    · rw [indicator_of_notMem hzT, norm_zero]
      exact indicator_nonneg hf0 z

/-! ## (2.6) under QRH(7/8) -/

/-- **(2.6) under QRH(7/8)**, from E3, E2, C1, A1 and A2. For `N > 1`, `0 < δ < δ'` and `t > 0`,
with `s = 7/8 + δ + it` and `s' = 7/8 + δ' + it`,
`log(1/|ζ(s)|) ≤ log(1/|ζ(s')|) + 2 Re w̃(t + i/2) + (1/2π) ∫ w̃(t - u) (Re ψ(1/4 + iu/2) - log π) du
  - ∑_{n<N} a*_n(δ') cos(t log n)`. -/
theorem ineq_2_6_qrh (hE3 : Inputs.WeilExplicitFormula) (hH : Inputs.ZetaPartialFractions)
    (hC1 : Inputs.SumReInvZeros) (hA1 : Inputs.GaussIntegral)
    (hA2 : Inputs.PoissonIntegralDigamma) (hQ : QuasiRH (7 / 8)) {N δ δ' t : ℝ} (hN : 1 < N)
    (hδ : 0 < δ) (hδδ' : δ < δ') (ht : 0 < t) :
    Real.log (1 / ‖riemannZeta (7 / 8 + δ + t * I)‖) ≤
      Real.log (1 / ‖riemannZeta (7 / 8 + δ' + t * I)‖) + 2 * (wfunQ N δ δ' (t + I / 2)).re +
      1 / (2 * π) * (∫ u : ℝ, wRQ N δ δ' (t - u) *
        ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π)) -
      ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQfin N δ δ' n * Real.cos (t * Real.log n) := by
  have hπ := Real.pi_pos
  have hle : δ ≤ δ' := hδδ'.le
  have hb : (3 : ℝ) / 8 < δ + 3 / 8 := by linarith
  have hbb' : δ + 3 / 8 < δ' + 3 / 8 := by linarith
  have hb0 : (0 : ℝ) < δ + 3 / 8 := by linarith
  have e1 : (1 / 2 + ((δ + 3 / 8 : ℝ) : ℂ) + t * I) = 7 / 8 + δ + t * I := by push_cast; ring
  have e2 : (1 / 2 + ((δ' + 3 / 8 : ℝ) : ℂ) + t * I) = 7 / 8 + δ' + t * I := by push_cast; ring
  rw [← e1, ← e2]
  -- (2.4) under QRH
  have hZ := identity_2_4_qrh hH hC1 hQ hb hbb' ht.ne'
  -- E3, and the zeros
  have hlim := hE3 (testFQ N δ δ' t) 1 (isTestFunctionNode_testFQ hN hδ hle)
  have hZle := le_of_tendsto_of_tendsto' (tendsto_gQsum hQ hb hbb'.le hZ)
    ((Complex.continuous_re.tendsto _).comp hlim) (gQsum_le_re_zetaZeroesSum hN hδ hle hQ t)
  -- the right side of E3
  have hΦ := congrArg Complex.re (Phi_testFQ_zero_add_one N δ δ' t)
  rw [Complex.add_re, Complex.ofReal_re] at hΦ
  have hΓ := re_gamma_terms_Q N δ δ' t
  rw [Complex.add_re] at hΓ
  have hB : ((∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (testFQ N δ δ' t (-(Real.log n / (2 * Real.pi))) +
          testFQ N δ δ' t (Real.log n / (2 * Real.pi)))) / (2 * Real.pi)).re =
      ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQfin N δ δ' n * Real.cos (t * Real.log n) := by
    rw [prime_sum_testFQ hN hδ hle t, show (2 * (Real.pi : ℂ)) = ((2 * π : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp
  unfold Inputs.rhsNode at hZle
  simp only [Complex.add_re, Complex.sub_re] at hZle
  unfold rhs24 at hZle
  -- `2 Re m̃(t + i/2)`
  have hz : ∀ a ∈ Icc (δ + 3 / 8) (δ' + 3 / 8), (a : ℂ) ^ 2 + (t + I / 2) ^ 2 ≠ 0 :=
    fun a _ ↦ sq_add_ne_zero ht.ne'
  have hmre : (mfunQ N δ δ' (t + I / 2)).re =
      (gC (δ + 3 / 8) (δ' + 3 / 8) (t + I / 2)).re + (wfunQ N δ δ' (t + I / 2)).re := by
    unfold wfunQ
    rw [Complex.sub_re]
    ring
  have hg := two_re_gC hbb'.le hz
  rw [norm_sq_add, norm_sq_add] at hg
  -- the `Γ`-terms
  have hint := integral_mRQ_digamma hA1 hA2 hN hδ hle t
  obtain ⟨hgi, hgv⟩ := integral_gfun_digamma hA2 hb0 hbb'.le t
  obtain ⟨C, hC⟩ := wRQ_le hN hδ hle
  have hwi := integrable_mul_digamma hA2 hδ (measurable_wRQ hN hδ hle) (wRQ_nonneg hδ hle) hC t
  have hsplit : 1 / (2 * π) *
      ∫ u, mRQ N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) =
      1 / (2 * π) * (∫ u, gfun (δ + 3 / 8) (δ' + 3 / 8) (t - u) *
        ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π)) +
      1 / (2 * π) *
        ∫ u, wRQ N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) := by
    rw [← mul_add, ← integral_add hgi hwi]
    congr 2
    funext u
    unfold mRQ
    ring
  have key : 1 / (2 * π) *
      ∫ u, mRQ N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) =
      ((Complex.digamma (1 / 4)).re - Real.log π) * hatmQ N δ δ' 0 / (2 * π) +
        2 * ∫ x in Ioi 0,
          gaussK x * (hatmQ N δ δ' 0 - Real.cos (2 * π * t * x) * hatmQ N δ δ' x) := by
    rw [hint]
    field_simp
    ring
  -- the logarithms of (2.4)
  have hs0 : ∀ a : ℝ, ‖(1 / 2 + a + t * I : ℂ) * (1 / 2 + a + t * I - 1)‖ ≠ 0 := fun a ↦ by
    rw [← norm_sq_add]
    exact norm_ne_zero_iff.2 (sq_add_ne_zero ht.ne')
  have hG0 : ∀ a : ℝ, 0 < a → ‖Complex.Gamma ((1 / 2 + a + t * I) / 2)‖ ≠ 0 := fun a ha ↦ by
    refine norm_ne_zero_iff.2 (Complex.Gamma_ne_zero_of_re_pos ?_)
    simp
    linarith
  rw [Real.log_div (hs0 (δ + 3 / 8)) (hs0 (δ' + 3 / 8)),
    Real.log_div (hG0 (δ + 3 / 8) hb0) (hG0 (δ' + 3 / 8) (by linarith))] at hZle
  linarith

end QRH

end MertensNote
