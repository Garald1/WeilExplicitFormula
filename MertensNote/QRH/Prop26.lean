/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.SechSqrt
import MertensNote.Discharge

/-!
# Proposition 2.6

From (2.6) under QRH(7/8) (`ineq_2_6_qrh`), as Proposition 2.2 follows from (2.6):
* (ii) `(1/2π) ∫ w̃(t - u) (Re ψ(1/4 + iu/2) - log π) du ≤ κ*(δ') log((t + 1/2)/2π) +
  (J_{1/2}(δ)/2 + J_{1/2}(δ̄)/2 + 0.675 κ*(δ'))/√(2t + 1)`, where on `ℝ`, `w̃ = f ∗ S_η` with
  `f = (w_δ + w_δ̄)/2`: `∫ w̃ = ∫ f` and `∫ w̃ √|·| ≤ ∫ f √|·| + (∫ f) ∫ S_η √|·|`
  (`√|x| ≤ √|v| + √|x - v|`), and `√2 ∫ S_η √|·| ≤ 0.675` (`kerR_sqrt_bound`);
* (iii) `2 Re w̃(t + i/2) ≤ 2 cosh²(log N/16) (J₁(δ) + J₁(δ̄))/t²`, by
  `w̃(t - i/4) + w̃(t + i/2) = w_δ(t + i/8) + w_δ̄(t + i/8)` (`wfunQ_add_shift`) and
  `Re w̃(t - i/4) ≥ 0`, since `w̃ = f ∗ S_η` on the line `Im z = -1/4` and `Re S_η > 0` there. This is
  half of the term `4 cosh²(log N/16)(J₁(δ) + J₁(δ̄))/t²` of `R*`, and it needs neither `t ≥ t₀`
  nor the numerical integrals of `|S_η(v + i/2)|` used in the note;
* `δ' → ∞`, with `log(1/|ζ(s')|) ≤ 1/(δ' - 1/8)` (C2).
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

noncomputable section

namespace MertensNote

namespace QRH

/-! ## Integrals of `S_η` and of `w̃` over `ℝ` -/

/-- `∫ S_η = 1`. -/
lemma integral_kerR : Integrable kerR ∧ ∫ x, kerR x = 1 := by
  have hi := integrable_kerS_line (y := 0) (by norm_num)
  have hf := fourier_kerS (y := 0) (by norm_num) 0
  have e1 : ∀ x : ℝ, kerS ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = (kerR x : ℂ) := fun x ↦ by
    rw [Complex.ofReal_zero, zero_mul, add_zero, kerS_ofReal]
  have e2 : ∀ x : ℝ, kerS ((x : ℂ) + ((0 : ℝ) : ℂ) * I) *
      Complex.exp (-2 * π * I * x * ((0 : ℝ) : ℂ)) = (kerR x : ℂ) := fun x ↦ by
    rw [e1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  simp_rw [e1] at hi
  simp_rw [e2] at hf
  rw [integral_complex_ofReal, show sechQ 0 * Real.exp (-2 * π * 0 * 0) = 1 by simp [sechQ]] at hf
  refine ⟨?_, by exact_mod_cast hf⟩
  have := hi.re
  simpa using this

/-- `∫ w̃ = ∫ f`. -/
lemma integral_wRQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Integrable (wRQ N δ δ') ∧ ∫ x, wRQ N δ δ' x = ∫ v, fR N δ δ' v := by
  obtain ⟨hki, hk1⟩ := integral_kerR
  have hfi := integrable_fR hN hδ hδδ'
  set F : ℝ × ℝ → ℝ := fun p ↦ fR N δ δ' p.2 * kerR (p.1 - p.2) with hF
  have hFm : Measurable F :=
    ((measurable_fR hδδ').comp measurable_snd).mul
      (continuous_kerR.measurable.comp (measurable_fst.sub measurable_snd))
  have hFx : ∀ v, ∫ x, F (x, v) = fR N δ δ' v := by
    intro v
    simp only [hF]
    rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ kerR x) v, hk1, mul_one]
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun v ↦ (hki.comp_sub_right v).const_mul (fR N δ δ' v), ?_⟩
    refine hfi.congr (ae_of_all _ fun v ↦ ?_)
    simp only
    rw [← hFx v]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hF]
    rw [Real.norm_of_nonneg (mul_nonneg (fR_nonneg hδ hδδ' v) (kerR_pos _).le)]
  refine ⟨hFi.integral_prod_left, ?_⟩
  have hsw := integral_integral_swap (f := fun x v ↦ F (x, v)) hFi
  simp only [hFx] at hsw
  exact hsw

lemma sqrt_abs_le_add (x v : ℝ) : Real.sqrt |x| ≤ Real.sqrt |v| + Real.sqrt |x - v| := by
  have h1 : |x| ≤ |v| + |x - v| := by
    calc |x| = |v + (x - v)| := by congr 1; ring
      _ ≤ |v| + |x - v| := abs_add_le _ _
  have ha := Real.sq_sqrt (abs_nonneg v)
  have hb := Real.sq_sqrt (abs_nonneg (x - v))
  have hab := mul_nonneg (Real.sqrt_nonneg |v|) (Real.sqrt_nonneg |x - v|)
  apply sqrt_le_of_le_sq (by positivity)
  nlinarith

/-- `∫ w̃(x) √|x| dx ≤ ∫ f(v) √|v| dv + (∫ f) ∫ S_η(y) √|y| dy`. -/
lemma integral_wRQ_sqrt_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hfs : Integrable (fun v ↦ fR N δ δ' v * Real.sqrt |v|)) :
    Integrable (fun x ↦ wRQ N δ δ' x * Real.sqrt |x|) ∧
      ∫ x, wRQ N δ δ' x * Real.sqrt |x| ≤
        (∫ v, fR N δ δ' v * Real.sqrt |v|) + (∫ v, fR N δ δ' v) * ∫ y, kerR y * Real.sqrt |y| := by
  obtain ⟨hki, hk1⟩ := integral_kerR
  obtain ⟨hksi, -⟩ := kerR_sqrt_bound
  have hfi := integrable_fR hN hδ hδδ'
  set K := ∫ y, kerR y * Real.sqrt |y| with hK
  set G : ℝ × ℝ → ℝ := fun p ↦
    fR N δ δ' p.2 * kerR (p.1 - p.2) * (Real.sqrt |p.2| + Real.sqrt |p.1 - p.2|) with hG
  have hGm : Measurable G :=
    (((measurable_fR hδδ').comp measurable_snd).mul
      (continuous_kerR.measurable.comp (measurable_fst.sub measurable_snd))).mul (by fun_prop)
  have hG0 : ∀ p, 0 ≤ G p := fun p ↦
    mul_nonneg (mul_nonneg (fR_nonneg hδ hδδ' _) (kerR_pos _).le) (by positivity)
  have hGx : ∀ v, Integrable (fun x ↦ G (x, v)) ∧
      ∫ x, G (x, v) = fR N δ δ' v * Real.sqrt |v| + fR N δ δ' v * K := by
    intro v
    have h1 : Integrable (fun x ↦ kerR (x - v)) := hki.comp_sub_right v
    have h2 : Integrable (fun x ↦ kerR (x - v) * Real.sqrt |x - v|) :=
      hksi.comp_sub_right (f := fun y ↦ kerR y * Real.sqrt |y|) v
    have e : (fun x ↦ G (x, v)) = fun x ↦ fR N δ δ' v * Real.sqrt |v| * kerR (x - v) +
        fR N δ δ' v * (kerR (x - v) * Real.sqrt |x - v|) := by
      funext x
      simp only [hG]
      ring
    rw [e]
    refine ⟨(h1.const_mul _).add (h2.const_mul _), ?_⟩
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun x ↦ kerR x) v, hk1,
      integral_sub_right_eq_self (fun y ↦ kerR y * Real.sqrt |y|) v]
    ring
  have hGi : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff' hGm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun v ↦ (hGx v).1, ?_⟩
    have e : (fun v ↦ ∫ x, ‖G (x, v)‖) =
        fun v ↦ fR N δ δ' v * Real.sqrt |v| + fR N δ δ' v * K := by
      funext v
      simp_rw [Real.norm_of_nonneg (hG0 _)]
      exact (hGx v).2
    rw [e]
    exact hfs.add (hfi.mul_const K)
  -- `w̃(x) √|x| ≤ ∫ G(x, v) dv`
  have hpt : ∀ᵐ x, wRQ N δ δ' x * Real.sqrt |x| ≤ ∫ v, G (x, v) := by
    filter_upwards [hGi.prod_right_ae] with x hx
    have hc := (integral_mul_kerR_le (c := δ) hδ (measurable_fR hδδ') (fR_nonneg hδ hδδ')
      (Classical.choose_spec (fR_le hN hδ hδδ')) x).1
    unfold wRQ
    rw [← integral_mul_const]
    refine integral_mono (hc.mul_const _) hx fun v ↦ ?_
    simp only [hG]
    exact mul_le_mul_of_nonneg_left (sqrt_abs_le_add x v)
      (mul_nonneg (fR_nonneg hδ hδδ' v) (kerR_pos _).le)
  have hwm : Measurable fun x ↦ wRQ N δ δ' x * Real.sqrt |x| :=
    (measurable_wRQ hN hδ hδδ').mul (by fun_prop)
  have hwi : Integrable (fun x ↦ wRQ N δ δ' x * Real.sqrt |x|) := by
    refine hGi.integral_prod_left.mono' hwm.aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (wRQ_nonneg hδ hδδ' x) (Real.sqrt_nonneg _))]
    exact hx
  refine ⟨hwi, ?_⟩
  have hsw := integral_integral_swap (f := fun x v ↦ G (x, v)) hGi
  calc ∫ x, wRQ N δ δ' x * Real.sqrt |x| ≤ ∫ x, ∫ v, G (x, v) :=
        integral_mono_ae hwi hGi.integral_prod_left hpt
    _ = ∫ v, ∫ x, G (x, v) := hsw
    _ = ∫ v, (fR N δ δ' v * Real.sqrt |v| + fR N δ δ' v * K) :=
        integral_congr_ae (ae_of_all _ fun v ↦ (hGx v).2)
    _ = (∫ v, fR N δ δ' v * Real.sqrt |v|) + (∫ v, fR N δ δ' v) * K := by
        rw [integral_add hfs (hfi.mul_const K), integral_mul_const]

/-! ## (ii) -/

/-- (ii) under QRH: with `κ*(δ') = (κ(δ) - κ(δ') + κ(δ̄) - κ(δ̄'))/2`,
`(1/2π) ∫ w̃(t - u) (Re ψ(1/4 + iu/2) - log π) du ≤
  κ*(δ') log((t + 1/2)/2π) + (J_{1/2}(δ)/2 + J_{1/2}(δ̄)/2 + 0.675 κ*(δ'))/√(2t + 1)`. -/
lemma integral_wRQ_digamma_le {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (ht : 0 < t) :
    1 / (2 * π) * ∫ u : ℝ, wRQ N δ δ' (t - u) *
        ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) ≤
      (kappa N δ - kappa N δ' + (kappa N (δ + 3 / 4) - kappa N (δ' + 3 / 4))) / 2 *
          Real.log ((t + 1 / 2) / (2 * π)) +
        (weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 +
          0.675 * ((kappa N δ - kappa N δ' + (kappa N (δ + 3 / 4) - kappa N (δ' + 3 / 4))) / 2)) /
          Real.sqrt (2 * t + 1) := by
  have hπ := Real.pi_pos
  have htt : 0 < t + 1 / 2 := by linarith
  have hℓ : 0 < (t + 1 / 2) / (2 * π) := by positivity
  set ℓ := (t + 1 / 2) / (2 * π) with hℓdef
  set κf := (kappa N δ - kappa N δ' + (kappa N (δ + 3 / 4) - kappa N (δ' + 3 / 4))) / 2 with hκf
  set J1 := weightJ N δ (1 / 2) with hJ1
  set J2 := weightJ N (δ + 3 / 4) (1 / 2) with hJ2
  set φ : ℝ → ℝ := fun u ↦ (Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π with hφ
  set c₀ := (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log π
  have hup : ∀ u : ℝ, φ u ≤ Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by
    intro u
    have h1 := lemma_2_4_holds (u / 2)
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
    have h1 := Inputs.digammaReal.1 (1 / 4) (u / 2) (by norm_num)
    have he : ((1 / 4 : ℝ) : ℂ) + ((u / 2 : ℝ) : ℂ) * I = 1 / 4 + I * u / 2 := by push_cast; ring
    rw [he] at h1
    simp only [hφ, c₀]
    linarith
  -- `∫ f = 2π κ*(δ')` and `∫ f √|·| ≤ π √2 (J_{1/2}(δ) + J_{1/2}(δ̄))/2`
  have hδ2 : 0 < δ + 3 / 4 := by linarith
  have hδδ2 : δ + 3 / 4 ≤ δ' + 3 / 4 := by linarith
  obtain ⟨hw1i, hw1⟩ := integral_wR lemma_2_1_holds hN hδ hδδ'
  obtain ⟨hw2i, hw2⟩ := integral_wR lemma_2_1_holds hN hδ2 hδδ2
  have hfint : ∫ v, fR N δ δ' v = 2 * π * κf := by
    unfold fR
    rw [integral_div, integral_add hw1i hw2i, hw1, hw2, hκf]
    ring
  obtain ⟨hs1i, hs1⟩ := integral_wR_sqrt_le Inputs.integralPoissonSqrt hN hδ hδδ'
  obtain ⟨hs2i, hs2⟩ := integral_wR_sqrt_le Inputs.integralPoissonSqrt hN hδ2 hδδ2
  have hfsi : Integrable (fun v ↦ fR N δ δ' v * Real.sqrt |v|) := by
    refine ((hs1i.add hs2i).div_const 2).congr (ae_of_all _ fun v ↦ ?_)
    simp only [Pi.add_apply, fR]
    ring
  have hfs : ∫ v, fR N δ δ' v * Real.sqrt |v| ≤ π * Real.sqrt 2 * (J1 + J2) / 2 := by
    have e : ∫ v, fR N δ δ' v * Real.sqrt |v| = ((∫ v, wR N δ δ' v * Real.sqrt |v|) +
        ∫ v, wR N (δ + 3 / 4) (δ' + 3 / 4) v * Real.sqrt |v|) / 2 := by
      rw [← integral_add hs1i hs2i, ← integral_div]
      congr 1
      funext v
      simp only [fR]
      ring
    rw [e]
    linarith
  obtain ⟨hwi, hwint⟩ := integral_wRQ hN hδ hδδ'
  obtain ⟨hwsi, hwsint⟩ := integral_wRQ_sqrt_le hN hδ hδδ' hfsi
  obtain ⟨-, hK⟩ := kerR_sqrt_bound
  set K := ∫ y, kerR y * Real.sqrt |y| with hKdef
  have hκf0 : 0 ≤ κf := by
    have : 0 ≤ ∫ v, fR N δ δ' v := integral_nonneg (fR_nonneg hδ hδδ')
    rw [hfint] at this
    nlinarith
  have hW : ∫ v, wRQ N δ δ' v * Real.sqrt |v| ≤
      π * Real.sqrt 2 * (J1 + J2) / 2 + 2 * π * κf * K := by
    rw [hfint] at hwsint
    linarith
  -- as in `integral_w_digamma_le`
  have hwt : Integrable (fun u ↦ wRQ N δ δ' (t - u)) := hwi.comp_sub_left t
  have hwst : Integrable (fun u ↦ wRQ N δ δ' (t - u) * Real.sqrt |t - u|) :=
    hwsi.comp_sub_left (f := fun v ↦ wRQ N δ δ' v * Real.sqrt |v|) t
  have hg : Integrable (fun u ↦ wRQ N δ δ' (t - u) *
      (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2))) := by
    have := (hwt.mul_const (Real.log ℓ)).add (hwst.div_const (Real.sqrt (t + 1 / 2)))
    refine this.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hf : Integrable (fun u ↦ wRQ N δ δ' (t - u) * φ u) := by
    have hb := (hwt.mul_const (|c₀| + |Real.log ℓ|)).add
      (hwst.div_const (Real.sqrt (t + 1 / 2)))
    refine hb.mono' (hwt.aestronglyMeasurable.mul
      (continuous_re_digamma_line.sub continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    have hw0 := wRQ_nonneg (N := N) hδ hδδ' (t - u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    have habs : |φ u| ≤ |c₀| + |Real.log ℓ| + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by
      have h1 := hup u
      have h2 := hlow u
      have h3 : 0 ≤ Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by positivity
      rw [abs_le]
      constructor
      · linarith [neg_abs_le c₀, abs_nonneg (Real.log ℓ)]
      · linarith [le_abs_self (Real.log ℓ), abs_nonneg c₀]
    calc wRQ N δ δ' (t - u) * |φ u|
        ≤ wRQ N δ δ' (t - u) * (|c₀| + |Real.log ℓ| +
          Real.sqrt |t - u| / Real.sqrt (t + 1 / 2)) := by gcongr
      _ = wRQ N δ δ' (t - u) * (|c₀| + |Real.log ℓ|) +
          wRQ N δ δ' (t - u) * Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by ring
  have hmono : ∫ u, wRQ N δ δ' (t - u) * φ u ≤
      ∫ u, wRQ N δ δ' (t - u) * (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2)) :=
    integral_mono hf hg fun u ↦ mul_le_mul_of_nonneg_left (hup u) (wRQ_nonneg hδ hδδ' (t - u))
  have hsplit : ∫ u, wRQ N δ δ' (t - u) *
      (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2)) =
      Real.log ℓ * (2 * π * κf) +
        (∫ v, wRQ N δ δ' v * Real.sqrt |v|) / Real.sqrt (t + 1 / 2) := by
    have e1 : (fun u ↦ wRQ N δ δ' (t - u) *
        (Real.log ℓ + Real.sqrt |t - u| / Real.sqrt (t + 1 / 2))) =
        fun u ↦ wRQ N δ δ' (t - u) * Real.log ℓ +
          wRQ N δ δ' (t - u) * Real.sqrt |t - u| / Real.sqrt (t + 1 / 2) := by
      ext u
      ring
    rw [e1, integral_add (hwt.mul_const _) (hwst.div_const _), integral_mul_const, integral_div,
      integral_sub_left_eq_self (fun v ↦ wRQ N δ δ' v) volume t,
      integral_sub_left_eq_self (fun v ↦ wRQ N δ δ' v * Real.sqrt |v|) volume t, hwint, hfint]
    ring
  have hst : 0 < Real.sqrt (t + 1 / 2) := Real.sqrt_pos.2 htt
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hfinal : ∫ u, wRQ N δ δ' (t - u) * φ u ≤ Real.log ℓ * (2 * π * κf) +
      (π * Real.sqrt 2 * (J1 + J2) / 2 + 2 * π * κf * K) / Real.sqrt (t + 1 / 2) := by
    refine hmono.trans (le_of_eq_of_le hsplit ?_)
    gcongr
  have hsq2 : Real.sqrt (2 * t + 1) = Real.sqrt 2 * Real.sqrt (t + 1 / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e1 : 1 / (2 * π) * (Real.log ℓ * (2 * π * κf) +
      (π * Real.sqrt 2 * (J1 + J2) / 2 + 2 * π * κf * K) / Real.sqrt (t + 1 / 2)) =
      κf * Real.log ℓ + ((J1 + J2) / 2 + κf * (Real.sqrt 2 * K)) / Real.sqrt (2 * t + 1) := by
    rw [hsq2, show (J1 + J2) / 2 = Real.sqrt 2 * Real.sqrt 2 * (J1 + J2) / 4 by rw [h22]; ring]
    field_simp
    ring
  have hKb : κf * (Real.sqrt 2 * K) ≤ κf * 0.675 := mul_le_mul_of_nonneg_left hK hκf0
  calc 1 / (2 * π) * ∫ u, wRQ N δ δ' (t - u) * φ u
      ≤ 1 / (2 * π) * (Real.log ℓ * (2 * π * κf) +
        (π * Real.sqrt 2 * (J1 + J2) / 2 + 2 * π * κf * K) / Real.sqrt (t + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = κf * Real.log ℓ + ((J1 + J2) / 2 + κf * (Real.sqrt 2 * K)) / Real.sqrt (2 * t + 1) := e1
    _ ≤ κf * Real.log ℓ + ((J1 + J2) / 2 + κf * 0.675) / Real.sqrt (2 * t + 1) := by gcongr
    _ = κf * Real.log ℓ + (J1 / 2 + J2 / 2 + 0.675 * κf) / Real.sqrt (2 * t + 1) := by ring

/-! ## (iii) -/

/-- `Re S_η(x + iy) ≥ 0` for `|y| < 3/8`. -/
lemma re_kerS_nonneg {y : ℝ} (hy : |y| < 3 / 8) (x : ℝ) : 0 ≤ (kerS ((x : ℂ) + y * I)).re := by
  rw [kerS_add, Complex.div_re]
  have hpos : 0 ≤ (Complex.cosh (((4 * π / 3 * x : ℝ) : ℂ) + (4 * π / 3 * y : ℝ) * I)).re := by
    rw [cosh_add_mul_I_re]
    exact mul_nonneg (Real.cosh_pos _).le (cos_pos_of_abs_lt hy).le
  have h43re : (4 / 3 : ℂ).re = 4 / 3 := by norm_num
  have h43im : (4 / 3 : ℂ).im = 0 := by norm_num
  rw [h43re, h43im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (by norm_num) hpos) (Complex.normSq_nonneg _)

/-- `Re w̃(x + iy) ≥ 0` for `|y| < 3/8`, since `w̃ = f ∗ S_η` on that line. -/
lemma re_wfunQ_nonneg {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {y : ℝ}
    (hy : |y| < 3 / 8) (x : ℝ) : 0 ≤ (wfunQ N δ δ' ((x : ℂ) + y * I)).re := by
  rw [wfunQ_eq_conv hN hδ hδδ' hy x]
  by_cases hi : Integrable fun v : ℝ ↦ (fR N δ δ' v : ℂ) * kerS (((x - v : ℝ) : ℂ) + y * I)
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hi]
    refine integral_nonneg fun v ↦ ?_
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    exact mul_nonneg (fR_nonneg hδ hδδ' v) (re_kerS_nonneg hy (x - v))
  · rw [integral_undef hi, Complex.zero_re]

lemma t_sq_le_norm_eighth (a t : ℝ) : t ^ 2 ≤ ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 8) ^ 2‖ := by
  have hsq : ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 8) ^ 2‖ ^ 2 =
      (a ^ 2 + t ^ 2 - 1 / 64) ^ 2 + t ^ 2 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
    ring
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hsq]
  nlinarith [sq_nonneg (a ^ 2 - 1 / 64), sq_nonneg a, sq_nonneg t,
    mul_nonneg (sq_nonneg a) (sq_nonneg t)]

/-- `Re w_δ(t + i/8) ≤ cosh²(log N/16) J₁/t²`. -/
lemma re_wfun_le_eighth {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ht : 0 < t) :
    (wfun N δ δ' (t + I / 8)).re ≤ Real.cosh (Real.log N / 16) ^ 2 * weightJ N δ 1 / t ^ 2 := by
  have hz : ((t : ℂ) + I / 8) * Real.log N / 2 =
      ((t * Real.log N / 2 : ℝ) : ℂ) + ((Real.log N / 16 : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hsin := norm_sin_sq_le (t * Real.log N / 2) (Real.log N / 16)
  rw [← hz] at hsin
  have hint : ‖∫ a in δ..δ', (a : ℂ) / ((a ^ 2 + ((t : ℂ) + I / 8) ^ 2) *
      ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))‖ ≤
      ∫ a in δ..δ', a ^ (1 : ℝ) / Real.sinh (a * Real.log N / 2) ^ 2 / t ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hδδ' (ae_of_all _ fun a ha ↦ ?_) ?_
    · have ha0 : 0 < a := hδ.trans ha.1
      have hs := sinh_half_pos hN ha0
      have hn := t_sq_le_norm_eighth a t
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos (pow_pos hs 2), Real.rpow_one]
      rw [div_div, div_le_div_iff_of_pos_left ha0
        (mul_pos (lt_of_lt_of_le (by positivity) hn) (pow_pos hs 2)) (by positivity)]
      calc Real.sinh (a * Real.log N / 2) ^ 2 * t ^ 2
          ≤ Real.sinh (a * Real.log N / 2) ^ 2 * ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 8) ^ 2‖ := by
            gcongr
        _ = ‖(a : ℂ) ^ 2 + ((t : ℂ) + I / 8) ^ 2‖ * Real.sinh (a * Real.log N / 2) ^ 2 := by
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
  calc (wfun N δ δ' (t + I / 8)).re ≤ ‖wfun N δ δ' (t + I / 8)‖ := Complex.re_le_norm _
    _ ≤ Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 / t ^ 2) := by
        unfold wfun
        rw [norm_mul, norm_pow]
        exact mul_le_mul hsin (hint.trans hJ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- (iii) under QRH: `2 Re w̃(t + i/2) ≤ 2 cosh²(log N/16) (J₁(δ) + J₁(δ̄))/t²`. -/
lemma re_wfunQ_le {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ht : 0 < t) :
    2 * (wfunQ N δ δ' (t + I / 2)).re ≤
      2 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) / t ^ 2 := by
  have hz : ((t : ℂ) - I / 4).re ≠ 0 := by simp [ht.ne']
  have hp := wfunQ_add_shift hN hδ hδδ' hz
  rw [show (t : ℂ) - I / 4 + 3 / 4 * I = t + I / 2 by ring,
    show (t : ℂ) - I / 4 + 3 / 8 * I = t + I / 8 by ring] at hp
  have hpos := re_wfunQ_nonneg hN hδ hδδ' (y := -(1 / 4))
    (by rw [abs_lt]; constructor <;> norm_num) t
  rw [show (t : ℂ) + ((-(1 / 4) : ℝ) : ℂ) * I = t - I / 4 by push_cast; ring] at hpos
  have h1 := re_wfun_le_eighth hN hδ hδδ' ht
  have h2 := re_wfun_le_eighth hN (by linarith : 0 < δ + 3 / 4)
    (by linarith : δ + 3 / 4 ≤ δ' + 3 / 4) ht
  have hre := congrArg Complex.re hp
  rw [Complex.add_re, Complex.add_re] at hre
  have e : 2 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
      t ^ 2 = 2 * (Real.cosh (Real.log N / 16) ^ 2 * weightJ N δ 1 / t ^ 2) +
        2 * (Real.cosh (Real.log N / 16) ^ 2 * weightJ N (δ + 3 / 4) 1 / t ^ 2) := by ring
  rw [e]
  linarith

/-! ## The prime sum and `δ' → ∞` -/

lemma prime_sum_le_Q (N δ δ' t : ℝ) :
    -∑ n ∈ Finset.range ⌈N⌉₊, coeffAQfin N δ δ' n * Real.cos (t * Real.log n) ≤
      dirichletXQ N δ t + ∑ n ∈ Finset.range ⌈N⌉₊, |coeffAQ N δ n - coeffAQfin N δ δ' n| := by
  have h : ∀ n ∈ Finset.range ⌈N⌉₊, -(coeffAQfin N δ δ' n * Real.cos (t * Real.log n)) ≤
      -(coeffAQ N δ n * Real.cos (t * Real.log n)) + |coeffAQ N δ n - coeffAQfin N δ δ' n| := by
    intro n _
    have h1 : (coeffAQ N δ n - coeffAQfin N δ δ' n) * Real.cos (t * Real.log n) ≤
        |coeffAQ N δ n - coeffAQfin N δ δ' n| := by
      calc (coeffAQ N δ n - coeffAQfin N δ δ' n) * Real.cos (t * Real.log n)
          ≤ |(coeffAQ N δ n - coeffAQfin N δ δ' n) * Real.cos (t * Real.log n)| := le_abs_self _
        _ = |coeffAQ N δ n - coeffAQfin N δ δ' n| * |Real.cos (t * Real.log n)| := abs_mul _ _
        _ ≤ |coeffAQ N δ n - coeffAQfin N δ δ' n| * 1 := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = _ := mul_one _
    linarith
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hs
  unfold dirichletXQ
  linarith

lemma tendsto_weightIfin {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) {y : ℝ} (hy1 : 1 < y)
    (hyN : y < N) : Tendsto (fun δ' ↦ weightIfin N δ δ' y) atTop (𝓝 (weightI N δ y)) := by
  have hA : 0 < Real.log y := Real.log_pos hy1
  have hAB : Real.log y ≤ Real.log N := Real.log_le_log (by linarith) hyN.le
  have hint := integrableOn_gI hA (Real.log_pos hN) hAB hδ
  simp_rw [weightIfin_eq_gI (by linarith : (0 : ℝ) < N) (by linarith : (0 : ℝ) < y),
    weightI_eq_gI (by linarith : (0 : ℝ) < N) (by linarith : (0 : ℝ) < y)]
  exact intervalIntegral_tendsto_integral_Ioi δ hint tendsto_id

lemma tendsto_prime_error_Q {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    Tendsto (fun δ' ↦ ∑ n ∈ Finset.range ⌈N⌉₊, |coeffAQ N δ n - coeffAQfin N δ δ' n|) atTop
      (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ n ∈ Finset.range ⌈N⌉₊, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun n hn ↦ ?_
  rcases eq_or_ne (ArithmeticFunction.vonMangoldt n) 0 with h | h
  · simp [coeffAQ, coeffAQfin, h]
  have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hpp.one_lt
  have hnN : (n : ℝ) < N := (Nat.lt_ceil).1 (Finset.mem_range.1 hn)
  have t1 := tendsto_weightIfin hN hδ hn1 hnN
  have t2 := (tendsto_weightIfin hN (by linarith : 0 < δ + 3 / 4) hn1 hnN).comp
    (tendsto_atTop_add_const_right atTop (3 / 4) tendsto_id)
  have t3 : Tendsto (fun δ' ↦ coeffAQfin N δ δ' n) atTop (𝓝 (coeffAQ N δ n)) := by
    unfold coeffAQfin coeffAQ
    exact ((t1.add t2).const_mul _).div_const _
  have := ((tendsto_const_nhds (x := coeffAQ N δ n)).sub t3).abs
  simpa using this

/-! ## Proposition 2.6 -/

/-- Proposition 2.6 for every `t > 0`: the proof does not use `t ≥ t₀`. -/
def proposition_2_6_pos : Prop :=
  QuasiRH (7 / 8) → ∀ N δ : ℝ, 1 < N → 0 < δ → ∀ t : ℝ, 0 < t →
    Real.log (1 / ‖riemannZeta (7 / 8 + δ + t * I)‖) ≤
      kappaQ N δ * Real.log ((t + 1 / 2) / (2 * π)) + remainderRQ N δ t + dirichletXQ N δ t

/-- **Proposition 2.6** for `t > 0`, from `ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1`
(E3). -/
theorem proof_proposition_2_6_pos (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : proposition_2_6_pos := by
  intro hQ N δ hN hδ t ht0
  set ℓ := (t + 1 / 2) / (2 * π) with hℓ
  set E : ℝ → ℝ := fun δ' ↦
    ∑ n ∈ Finset.range ⌈N⌉₊, |coeffAQ N δ n - coeffAQfin N δ δ' n| with hE
  set ε : ℝ → ℝ := fun δ' ↦ 1 / (δ' + 3 / 8 - 1 / 2) +
    (kappa N δ' + kappa N (δ' + 3 / 4)) / 2 * |Real.log ℓ| + E δ' with hε
  have hbound : ∀ δ', max δ 1 < δ' →
      Real.log (1 / ‖riemannZeta (7 / 8 + δ + t * I)‖) ≤
        kappaQ N δ * Real.log ℓ + remainderRQ N δ t + dirichletXQ N δ t + ε δ' := by
    intro δ' hδ'
    have hδδ' : δ < δ' := lt_of_le_of_lt (le_max_left _ _) hδ'
    have h1δ' : 1 < δ' := lt_of_le_of_lt (le_max_right _ _) hδ'
    have h := ineq_2_6_qrh hE3 hE2 Inputs.sumReInvZeros Inputs.gaussIntegral
      Inputs.poissonIntegralDigamma hQ hN hδ hδδ' ht0
    have ha : Real.log (1 / ‖riemannZeta (7 / 8 + δ' + t * I)‖) ≤ 1 / (δ' + 3 / 8 - 1 / 2) := by
      have := log_inv_zeta_le Inputs.zetaRightOfOne (δ' := δ' + 3 / 8) (t := t) (by linarith)
      rwa [show (1 / 2 + ((δ' + 3 / 8 : ℝ) : ℂ) + t * I) = 7 / 8 + δ' + t * I by
        push_cast; ring] at this
    have hb := re_wfunQ_le hN hδ hδδ'.le ht0
    have hc := integral_wRQ_digamma_le hN hδ hδδ'.le ht0
    rw [← hℓ] at hc
    have hd := prime_sum_le_Q N δ δ' t
    have hk1 : 0 ≤ kappa N δ' := kappa_nonneg hN (by linarith)
    have hk2 : 0 ≤ kappa N (δ' + 3 / 4) := kappa_nonneg hN (by linarith)
    have he : -((kappa N δ' + kappa N (δ' + 3 / 4)) / 2 * Real.log ℓ) ≤
        (kappa N δ' + kappa N (δ' + 3 / 4)) / 2 * |Real.log ℓ| := by
      have := neg_abs_le (Real.log ℓ)
      nlinarith
    have hJ : (weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 +
          0.675 * ((kappa N δ - kappa N δ' + (kappa N (δ + 3 / 4) - kappa N (δ' + 3 / 4))) / 2)) /
          Real.sqrt (2 * t + 1) ≤
        (weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 +
          0.675 * ((kappa N δ + kappa N (δ + 3 / 4)) / 2)) / Real.sqrt (2 * t + 1) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hX : 0 ≤ Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
        t ^ 2 := by
      have := weightJ_nonneg N hδ.le 1
      have := weightJ_nonneg N (by linarith : (0 : ℝ) ≤ δ + 3 / 4) 1
      positivity
    have hiii : 2 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
          t ^ 2 ≤
        4 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
          t ^ 2 := by
      rw [show 2 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
          t ^ 2 = 2 * (Real.cosh (Real.log N / 16) ^ 2 *
            (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) / t ^ 2) by ring,
        show 4 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
          t ^ 2 = 4 * (Real.cosh (Real.log N / 16) ^ 2 *
            (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) / t ^ 2) by ring]
      linarith
    unfold remainderRQ kappaQ
    simp only [hε, hE]
    linarith
  have htend : Tendsto ε atTop (𝓝 0) := by
    have t0 : Tendsto (fun δ' : ℝ ↦ δ' + 3 / 8 - 1 / 2) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (3 / 8 - 1 / 2) tendsto_id).congr fun x ↦ by
        simp only [id]
        ring
    have t1 : Tendsto (fun δ' : ℝ ↦ 1 / (δ' + 3 / 8 - 1 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop t0
    have tk1 := tendsto_kappa_atTop hN
    have tk2 := (tendsto_kappa_atTop hN).comp
      (tendsto_atTop_add_const_right atTop (3 / 4) tendsto_id)
    have t2 := ((tk1.add tk2).div_const 2).mul_const |Real.log ℓ|
    have t3 := tendsto_prime_error_Q hN hδ
    have := (t1.add t2).add t3
    simp only [add_zero, zero_div, zero_mul] at this
    exact this
  have := ge_of_tendsto (tendsto_const_nhds.add htend)
    ((eventually_gt_atTop (max δ 1)).mono hbound)
  simpa using this

/-- **Proposition 2.6**, from `ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3). -/
theorem proof_proposition_2_6 (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : proposition_2_6 :=
  fun hQ N δ hN hδ t ht ↦ proof_proposition_2_6_pos hE2 hE3 hQ N δ hN hδ t
    (lt_of_lt_of_le (Real.exp_pos 2) ht)

end QRH

end MertensNote
