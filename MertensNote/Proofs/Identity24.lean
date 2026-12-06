/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import MertensNote.Inputs
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Identity (2.4)

The note derives (2.4) from Hadamard's factorization of `ξ`. Here it comes from the partial fractions
of `ζ'/ζ` in paired form (E2, IEANTN's `ZetaHadamard.v1`, a hypothesis) and C1:

* with `w = 0` in E2, and C1 to fix the constant (with `ζ'(0)/ζ(0) = log 2π` and `ψ(1) = -γ`),
  `∑_ρ m_ρ Re 1/(z - ρ) = Re(ζ'/ζ(z) + ψ(z/2 + 1)/2 + 1/(z - 1)) - (1/2) log π` for `Re z > 1/2`,
  `z ≠ 1`; under RH, `Re 1/(z - ρ) = P_a(t - γ)` for `z = 1/2 + a + it` (`hasSum_poisson`);
* integrating over `a ∈ [δ, δ']` gives `∑_ρ m_ρ g(t - γ)` on the left (the interchange is justified
  by `∑_ρ |m_ρ|/(1/4 + γ²) < ∞`, from C1) and, for `t ≠ 0`, the right side of (2.4)
  (`log|ζ|`, `log|z - 1|` and `log|Γ(z/2 + 1)|` have derivatives `Re ζ'/ζ`, `Re 1/(z - 1)` and
  `Re ψ(z/2 + 1)/2` along the segment);
* the case `t = 0` follows by continuity in `t`.
-/

open Real MeasureTheory MertensNote.ZetaVocab Filter Topology
open Complex (I)

namespace MertensNote

/-- The non-trivial zeros, as a type. -/
abbrev NTZero := zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ

section Zeros

lemma re_eq_half_of_RH (hRH : RiemannHypothesis) (ρ : NTZero) : (ρ : ℂ).re = 1 / 2 := by
  obtain ⟨hre, -, hz⟩ := ρ.2
  refine hRH _ hz ?_ ?_
  · rintro ⟨n, hn⟩
    have h0 := hre.1
    rw [hn] at h0
    simp at h0
    linarith
  · intro h1
    have h0 := hre.2
    rw [h1] at h0
    simp at h0

lemma riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {z : ℂ} (hz : 1 / 2 < z.re) :
    riemannZeta z ≠ 0 := by
  rcases le_or_gt 1 z.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  intro h0
  have := hRH z h0 (by
    rintro ⟨n, rfl⟩
    simp at hz
    linarith) (by
    rintro rfl
    simp at h1)
  linarith

lemma countable_NTZero : (zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ).Countable := by
  have h : zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ⊆
      ⋃ n : ℕ, Metric.closedBall (0 : ℂ) n ∩ riemannZetaZeros := by
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_ge ‖s‖
    exact Set.mem_iUnion.2 ⟨n, Metric.mem_closedBall.2 (by simpa using hn),
      mem_riemannZetaZeros.2 hs.2.2⟩
  exact (Set.countable_iUnion fun n : ℕ ↦
    ((isCompact_closedBall (0 : ℂ) (n : ℝ)).inter_riemannZetaZeros_finite).countable).mono h

instance : Countable NTZero := countable_NTZero.to_subtype

/-- Under RH, `Re(1/ρ) = (1/2)/(1/4 + γ²)`. -/
lemma re_inv_of_RH (hRH : RiemannHypothesis) (ρ : NTZero) :
    (1 / (ρ : ℂ)).re = 1 / 2 / (1 / 4 + (ρ : ℂ).im ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, re_eq_half_of_RH hRH ρ]
  ring

/-- Under RH and C1, `∑_ρ |m_ρ|/(1/4 + γ²) < ∞`. -/
lemma summable_order_div (hRH : RiemannHypothesis) (hC1 : Inputs.SumReInvZeros) :
    Summable fun ρ : NTZero ↦ |(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2) := by
  have h := hC1.summable.abs.mul_left 2
  refine h.congr fun ρ ↦ ?_
  rw [re_inv_of_RH hRH ρ, abs_mul, abs_of_pos (by positivity)]
  field_simp

end Zeros

section StepA

/-- **The sum over zeros of the Poisson kernel.** Under RH, for `a > 0`, real `t` and
`z = 1/2 + a + it ≠ 1`,
`∑_ρ m_ρ a/(a² + (t - γ)²) = Re(ζ'/ζ(z) + ψ(z/2 + 1)/2 + 1/(z - 1)) - (1/2) log π`. -/
lemma hasSum_poisson (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros)
    (hRH : RiemannHypothesis) {a t : ℝ} (ha : 0 < a) (hz : (1 / 2 + a + t * I : ℂ) ≠ 1) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * (a / (a ^ 2 + (t - (ρ : ℂ).im) ^ 2)))
      ((deriv riemannZeta (1 / 2 + a + t * I) / riemannZeta (1 / 2 + a + t * I) +
          Complex.digamma ((1 / 2 + a + t * I) / 2 + 1) / 2 + 1 / ((1 / 2 + a + t * I) - 1)).re -
        Real.log π / 2) := by
  set z : ℂ := 1 / 2 + a + t * I with hz_def
  have hzre : z.re = 1 / 2 + a := by simp [z]
  have hζz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_RH hRH (by rw [hzre]; linarith)
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have h := (Complex.reCLM.hasSum (hH z 0 hz zero_ne_one hζz hζ0)).sub hC1
  have hf : ∀ ρ : NTZero, (zetaOrder (ρ : ℂ) : ℝ) * (a / (a ^ 2 + (t - (ρ : ℂ).im) ^ 2)) =
      Complex.reCLM ((1 / (z - (ρ : ℂ)) - 1 / (0 - (ρ : ℂ))) * (zetaOrder (ρ : ℂ) : ℂ)) -
        (1 / (ρ : ℂ)).re * (zetaOrder (ρ : ℂ) : ℝ) := by
    intro ρ
    have hρ := re_eq_half_of_RH hRH ρ
    have hzρ : z - (ρ : ℂ) = a + (t - (ρ : ℂ).im) * I := by
      apply Complex.ext <;> simp [z, hρ]
    have hre1 : (1 / (z - (ρ : ℂ))).re = a / (a ^ 2 + (t - (ρ : ℂ).im) ^ 2) := by
      rw [hzρ, one_div, Complex.inv_re, Complex.normSq_apply]
      simp
      ring
    have hre2 : (1 / (0 - (ρ : ℂ))).re = -(1 / (ρ : ℂ)).re := by
      rw [zero_sub, one_div, one_div, inv_neg, Complex.neg_re]
    simp only [Complex.reCLM_apply]
    rw [Complex.mul_re, Complex.sub_re, hre1, hre2]
    simp only [Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]
    ring
  have hv : (deriv riemannZeta z / riemannZeta z + Complex.digamma (z / 2 + 1) / 2 +
        1 / (z - 1)).re - Real.log π / 2 =
      Complex.reCLM (deriv riemannZeta z / riemannZeta z - deriv riemannZeta 0 / riemannZeta 0 +
          (Complex.digamma (z / 2 + 1) - Complex.digamma (0 / 2 + 1)) / 2 + 1 / (z - 1) -
            1 / (0 - 1)) -
        (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * π) / 2) := by
    rw [deriv_riemannZeta_zero, riemannZeta_zero, show (0 : ℂ) / 2 + 1 = 1 by norm_num,
      Complex.digamma_one]
    have hlog : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by positivity)]
      push_cast
      rfl
    rw [hlog]
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.sub_re]
    have h4 : Real.log (4 * π) = 2 * Real.log 2 + Real.log π := by
      rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      push_cast
      ring
    have h2 : Real.log (2 * π) = Real.log 2 + Real.log π :=
      Real.log_mul (by norm_num) Real.pi_ne_zero
    have e1 : (-((Real.log (2 * π) : ℝ) : ℂ) / 2 / (-1 / 2)).re = Real.log (2 * π) := by
      rw [show -((Real.log (2 * π) : ℝ) : ℂ) / 2 / (-1 / 2) = ((Real.log (2 * π) : ℝ) : ℂ) by
        field_simp]
      simp
    have e2 : ((Complex.digamma (z / 2 + 1) - -(Real.eulerMascheroniConstant : ℂ)) / 2).re =
        (Complex.digamma (z / 2 + 1) / 2).re + Real.eulerMascheroniConstant / 2 := by
      rw [sub_neg_eq_add, add_div, Complex.add_re]
      simp
    have e3 : (1 / ((0 : ℂ) - 1)).re = -1 := by norm_num
    rw [e1, e2, e3, h4, h2]
    ring
  simp_rw [hf]
  rw [hv]
  exact h

end StepA

section StepB

/-- `W(z) = ζ'/ζ(z) + ψ(z/2 + 1)/2 + 1/(z - 1)`. -/
noncomputable def logDerivW (z : ℂ) : ℂ :=
  deriv riemannZeta z / riemannZeta z + Complex.digamma (z / 2 + 1) / 2 + 1 / (z - 1)

lemma gfun_nonneg {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) : 0 ≤ gfun δ δ' x := by
  unfold gfun
  have h1 : 0 < δ ^ 2 + x ^ 2 := by positivity
  refine div_nonneg (Real.log_nonneg ?_) (by norm_num)
  rw [le_div_iff₀ h1, one_mul]
  nlinarith

lemma gfun_le {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) :
    gfun δ δ' x ≤ (δ' ^ 2 - δ ^ 2) / 2 * (1 / (δ ^ 2 + x ^ 2)) := by
  unfold gfun
  have h1 : 0 < δ ^ 2 + x ^ 2 := by positivity
  have h2 : 0 < (δ' ^ 2 + x ^ 2) / (δ ^ 2 + x ^ 2) := div_pos (by nlinarith) h1
  have h := Real.log_le_sub_one_of_pos h2
  have h3 : (δ' ^ 2 + x ^ 2) / (δ ^ 2 + x ^ 2) - 1 = (δ' ^ 2 - δ ^ 2) * (1 / (δ ^ 2 + x ^ 2)) := by
    field_simp
    ring
  rw [h3] at h
  linarith

lemma inv_shift_le {δ t γ : ℝ} (hδ : 0 < δ) :
    1 / (δ ^ 2 + (t - γ) ^ 2) ≤ (2 * δ ^ 2 + 1 / 4 + 2 * t ^ 2) / δ ^ 2 / (1 / 4 + γ ^ 2) := by
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (2 * t - γ)), sq_nonneg δ, sq_nonneg (t - γ),
    sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg (t - γ)),
    mul_nonneg (sq_nonneg δ) (sq_nonneg (t - γ)), mul_nonneg (sq_nonneg δ) (sq_nonneg δ)]

lemma continuousOn_poisson {δ δ' : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ContinuousOn (fun a : ℝ ↦ a / (a ^ 2 + x ^ 2)) (Set.Icc δ δ') :=
  continuousOn_id.div (by fun_prop) fun a ha ↦ by
    have : 0 < a := lt_of_lt_of_le hδ ha.1
    positivity

/-- `∫_δ^{δ'} a/(a² + x²) da = g(x)`. -/
lemma integral_poisson {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x : ℝ) :
    ∫ a in δ..δ', a / (a ^ 2 + x ^ 2) = gfun δ δ' x := by
  have hδ' : 0 < δ' := lt_of_lt_of_le hδ hδδ'
  have hderiv : ∀ a ∈ Set.uIcc δ δ',
      HasDerivAt (fun a ↦ Real.log (a ^ 2 + x ^ 2) / 2) (a / (a ^ 2 + x ^ 2)) a := by
    intro a ha
    rw [Set.uIcc_of_le hδδ'] at ha
    have ha0 : 0 < a := lt_of_lt_of_le hδ ha.1
    have hpos : 0 < a ^ 2 + x ^ 2 := by positivity
    have h := (((hasDerivAt_pow 2 a).add_const (x ^ 2)).log hpos.ne').div_const 2
    refine h.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_poisson hδ x).intervalIntegrable_of_Icc hδδ')]
  unfold gfun
  rw [Real.log_div (by positivity) (by positivity)]
  ring

/-- **The integral over `a`.** For `t ≠ 0`,
`∑_ρ m_ρ g(t - γ) = ∫_δ^{δ'} (Re W(1/2 + a + it) - (1/2) log π) da`. -/
lemma hasSum_gfun_integral (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros)
    (hRH : RiemannHypothesis) {δ δ' t : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ht : t ≠ 0) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im))
      (∫ a in δ..δ', ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2)) := by
  have hz : ∀ a : ℝ, (1 / 2 + a + t * I : ℂ) ≠ 1 := fun a h ↦ ht (by
    simpa using congrArg Complex.im h)
  set F : NTZero → ℝ → ℝ :=
    fun ρ a ↦ (zetaOrder (ρ : ℂ) : ℝ) * (a / (a ^ 2 + (t - (ρ : ℂ).im) ^ 2)) with hF
  have hint : ∀ ρ, Integrable (F ρ) (volume.restrict (Set.Ioc δ δ')) := fun ρ ↦
    (((continuousOn_poisson hδ _).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul _
  have hnorm : ∀ ρ : NTZero, ∫ a in Set.Ioc δ δ', ‖F ρ a‖ =
      |(zetaOrder (ρ : ℂ) : ℝ)| * gfun δ δ' (t - (ρ : ℂ).im) := by
    intro ρ
    rw [← integral_poisson hδ hδδ', intervalIntegral.integral_of_le hδδ', ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    have ha0 : 0 < a := lt_trans hδ ha.1
    simp only [F, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ a / (a ^ 2 + (t - (ρ : ℂ).im) ^ 2))]
  have hsum : Summable fun ρ : NTZero ↦ ∫ a in Set.Ioc δ δ', ‖F ρ a‖ := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun ρ ↦ mul_nonneg (abs_nonneg _) (gfun_nonneg hδ hδδ' _))
      (fun ρ ↦ ?_) ((summable_order_div hRH hC1).mul_left
        ((δ' ^ 2 - δ ^ 2) / 2 * ((2 * δ ^ 2 + 1 / 4 + 2 * t ^ 2) / δ ^ 2)))
    have h1 := gfun_le hδ hδδ' (t - (ρ : ℂ).im)
    have h2 := inv_shift_le hδ (t := t) (γ := (ρ : ℂ).im)
    have hc : 0 ≤ (δ' ^ 2 - δ ^ 2) / 2 := by nlinarith
    calc |(zetaOrder (ρ : ℂ) : ℝ)| * gfun δ δ' (t - (ρ : ℂ).im)
        ≤ |(zetaOrder (ρ : ℂ) : ℝ)| * ((δ' ^ 2 - δ ^ 2) / 2 *
            ((2 * δ ^ 2 + 1 / 4 + 2 * t ^ 2) / δ ^ 2 / (1 / 4 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hc)) (abs_nonneg _)
      _ = (δ' ^ 2 - δ ^ 2) / 2 * ((2 * δ ^ 2 + 1 / 4 + 2 * t ^ 2) / δ ^ 2) *
            (|(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2)) := by ring
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  have h1 : ∀ ρ : NTZero, ∫ a in Set.Ioc δ δ', F ρ a =
      (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im) := by
    intro ρ
    simp only [F]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hδδ', integral_poisson hδ hδδ']
  have h2 : ∫ a in Set.Ioc δ δ', ∑' ρ, F ρ a =
      ∫ a in δ..δ', ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2) := by
    rw [intervalIntegral.integral_of_le hδδ']
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    exact (hasSum_poisson hH hC1 hRH (lt_trans hδ ha.1) (hz a)).tsum_eq
  simp_rw [h1] at key
  rw [h2] at key
  exact key

end StepB

section StepC

lemma hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {a : ℝ} (hf : HasDerivAt f f' a) (h0 : f a ≠ 0) :
    HasDerivAt (fun x ↦ Real.log ‖f x‖) (f' / f a).re a := by
  have hre : HasDerivAt (fun x ↦ (f x).re) f'.re a :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hf
  have him : HasDerivAt (fun x ↦ (f x).im) f'.im a :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hf
  have hpos : 0 < (f a).re * (f a).re + (f a).im * (f a).im := by
    rw [← Complex.normSq_apply]
    exact Complex.normSq_pos.2 h0
  have hlog := (((hre.mul hre).add (him.mul him)).log hpos.ne').div_const 2
  have heq : (fun x ↦ Real.log ‖f x‖) =
      fun x ↦ Real.log ((f x).re * (f x).re + (f x).im * (f x).im) / 2 := by
    funext x
    rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  rw [heq]
  refine hlog.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [Complex.div_re, Complex.normSq_apply]
  field_simp
  ring

lemma gamma_ne_neg_nat {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -m := by
  intro m hm
  rw [hm] at hw
  simp at hw
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The antiderivative `Φ(a) = log|ζ(z)| + log|z - 1| + log|Γ(z/2 + 1)| - a log π/2`, where
`z = 1/2 + a + it`. -/
noncomputable def Phi24 (t a : ℝ) : ℝ :=
  Real.log ‖riemannZeta (1 / 2 + a + t * I)‖ + Real.log ‖(1 / 2 + a + t * I : ℂ) - 1‖ +
    Real.log ‖Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1)‖ - a * (Real.log π / 2)

lemma hasDerivAt_Phi24 (hRH : RiemannHypothesis) {t a : ℝ} (ha : 0 < a)
    (hz : (1 / 2 + a + t * I : ℂ) ≠ 1) :
    HasDerivAt (Phi24 t) ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2) a := by
  have hzre : (1 / 2 + a + t * I : ℂ).re = 1 / 2 + a := by simp
  have hlin : HasDerivAt (fun y : ℝ ↦ (1 / 2 + (y : ℂ) + t * I)) 1 a := by
    have h := ((hasDerivAt_id a).ofReal_comp.const_add (1 / 2 : ℂ)).add_const ((t : ℂ) * I)
    simpa using h
  have hζ := (differentiableAt_riemannZeta hz).hasDerivAt.comp a hlin
  have hζ0 : riemannZeta (1 / 2 + a + t * I) ≠ 0 :=
    riemannZeta_ne_zero_of_RH hRH (by rw [hzre]; linarith)
  have hwre : ((1 / 2 + a + t * I : ℂ) / 2 + 1).re = (1 / 2 + a) / 2 + 1 := by simp
  have hwpos : 0 < ((1 / 2 + a + t * I : ℂ) / 2 + 1).re := by rw [hwre]; linarith
  have hΓ := (Complex.differentiableAt_Gamma _ (gamma_ne_neg_nat hwpos)).hasDerivAt.comp a
    ((hlin.div_const 2).add_const 1)
  have hΓ0 : Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hwpos
  have h1 := hasDerivAt_log_norm hζ hζ0
  have h2 := hasDerivAt_log_norm (hlin.sub_const 1) (sub_ne_zero.2 hz)
  have h3 := hasDerivAt_log_norm hΓ hΓ0
  have key := ((h1.add h2).add h3).sub ((hasDerivAt_id a).mul_const (Real.log π / 2))
  refine key.congr_deriv ?_
  have e1 : deriv riemannZeta (1 / 2 + a + t * I) * 1 / riemannZeta (1 / 2 + a + t * I) =
      deriv riemannZeta (1 / 2 + a + t * I) / riemannZeta (1 / 2 + a + t * I) := by ring
  have e2 : deriv Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) * (1 / 2) /
      Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) =
      Complex.digamma ((1 / 2 + a + t * I) / 2 + 1) / 2 := by
    rw [Complex.digamma, logDeriv_apply]
    ring
  simp only [Function.comp_def] at e1 e2 ⊢
  rw [e1, e2]
  simp only [logDerivW, Complex.add_re, one_mul]
  ring

lemma continuousOn_logDerivW (hRH : RiemannHypothesis) {δ δ' t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    ContinuousOn (fun a : ℝ ↦ (logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2)
      (Set.Icc δ δ') := by
  have hz : ∀ a : ℝ, (1 / 2 + a + t * I : ℂ) ≠ 1 := fun a h ↦ ht (by
    simpa using congrArg Complex.im h)
  have hlin : Continuous fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ) := by fun_prop
  have hζd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz ↦
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hΓd : DifferentiableOn ℂ Complex.Gamma {w | 0 < w.re} := fun w hw ↦
    (Complex.differentiableAt_Gamma w (gamma_ne_neg_nat hw)).differentiableWithinAt
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmaps1 : Set.MapsTo (fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ)) (Set.Icc δ δ') {1}ᶜ :=
    fun a _ ↦ hz a
  have hmaps2 : Set.MapsTo (fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ) / 2 + 1) (Set.Icc δ δ')
      {w | 0 < w.re} := by
    intro a ha
    have : 0 < a := lt_of_lt_of_le hδ ha.1
    show 0 < ((1 / 2 + a + t * I : ℂ) / 2 + 1).re
    simp
    linarith
  have hζ0 : ∀ a ∈ Set.Icc δ δ', riemannZeta (1 / 2 + a + t * I) ≠ 0 := fun a ha ↦
    riemannZeta_ne_zero_of_RH hRH (by simp; linarith [ha.1])
  have hΓ0 : ∀ a ∈ Set.Icc δ δ', Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) ≠ 0 := fun a ha ↦
    Complex.Gamma_ne_zero_of_re_pos (hmaps2 ha)
  have c1 : ContinuousOn (fun a : ℝ ↦ deriv riemannZeta (1 / 2 + a + t * I) /
      riemannZeta (1 / 2 + a + t * I)) (Set.Icc δ δ') :=
    ((hζd.deriv isOpen_compl_singleton).continuousOn.comp hlin.continuousOn hmaps1).div
      (hζd.continuousOn.comp hlin.continuousOn hmaps1) hζ0
  have c2 : ContinuousOn (fun a : ℝ ↦ Complex.digamma ((1 / 2 + a + t * I) / 2 + 1) / 2)
      (Set.Icc δ δ') := by
    have hw : Continuous fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ) / 2 + 1 := by fun_prop
    simp only [Complex.digamma, logDeriv_apply]
    exact (((hΓd.deriv hopen).continuousOn.comp hw.continuousOn hmaps2).div
      (hΓd.continuousOn.comp hw.continuousOn hmaps2) hΓ0).div_const 2
  have c3 : ContinuousOn (fun a : ℝ ↦ 1 / ((1 / 2 + a + t * I : ℂ) - 1)) (Set.Icc δ δ') :=
    continuousOn_const.div (by fun_prop) fun a _ ↦ sub_ne_zero.2 (hz a)
  exact (Complex.continuous_re.comp_continuousOn ((c1.add c2).add c3)).sub continuousOn_const

lemma integral_logDerivW (hRH : RiemannHypothesis) {δ δ' t : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (ht : t ≠ 0) :
    ∫ a in δ..δ', ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2) =
      Phi24 t δ' - Phi24 t δ := by
  have hz : ∀ a : ℝ, (1 / 2 + a + t * I : ℂ) ≠ 1 := fun a h ↦ ht (by
    simpa using congrArg Complex.im h)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a ha ↦ ?_)
    ((continuousOn_logDerivW hRH hδ ht).intervalIntegrable_of_Icc hδδ')
  rw [Set.uIcc_of_le hδδ'] at ha
  exact hasDerivAt_Phi24 hRH (lt_of_lt_of_le hδ ha.1) (hz a)

end StepC

section Assembly

/-- The right side of (2.4). -/
noncomputable def rhs24 (δ δ' t : ℝ) : ℝ :=
  Real.log (1 / ‖riemannZeta (1 / 2 + δ + t * I)‖) -
    Real.log (1 / ‖riemannZeta (1 / 2 + δ' + t * I)‖) -
    Real.log (‖(1 / 2 + δ + t * I) * (1 / 2 + δ + t * I - 1)‖ /
      ‖(1 / 2 + δ' + t * I) * (1 / 2 + δ' + t * I - 1)‖) -
    (δ' - δ) / 2 * Real.log π -
    Real.log (‖Complex.Gamma ((1 / 2 + δ + t * I) / 2)‖ /
      ‖Complex.Gamma ((1 / 2 + δ' + t * I) / 2)‖)

lemma re_half_add {a t : ℝ} : (1 / 2 + a + t * I : ℂ).re = 1 / 2 + a := by simp

lemma phi24_eq {a t : ℝ} (ha : 0 < a) :
    Phi24 t a = Real.log ‖riemannZeta (1 / 2 + a + t * I)‖ +
      Real.log ‖(1 / 2 + a + t * I : ℂ) - 1‖ + Real.log ‖(1 / 2 + a + t * I : ℂ)‖ - Real.log 2 +
      Real.log ‖Complex.Gamma ((1 / 2 + a + t * I) / 2)‖ - a * (Real.log π / 2) := by
  have hre : 0 < ((1 / 2 + a + t * I : ℂ) / 2).re := by simp; linarith
  have hz2 : (1 / 2 + a + t * I : ℂ) / 2 ≠ 0 := fun h ↦ by rw [h] at hre; simp at hre
  have hz : (1 / 2 + a + t * I : ℂ) ≠ 0 := fun h ↦ by rw [h] at hz2; simp at hz2
  have hΓ : Complex.Gamma ((1 / 2 + a + t * I) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  unfold Phi24
  rw [Complex.Gamma_add_one _ hz2, norm_mul, norm_div,
    Real.log_mul (div_ne_zero (norm_ne_zero_iff.2 hz) (by norm_num)) (norm_ne_zero_iff.2 hΓ),
    Real.log_div (norm_ne_zero_iff.2 hz) (by norm_num)]
  simp only [Complex.norm_ofNat]
  ring

/-- (2.4) for `t ≠ 0`. -/
lemma identity_2_4_of_ne (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros)
    (hRH : RiemannHypothesis) {δ δ' t : ℝ} (hδ : 0 < δ) (hδδ' : δ < δ') (ht : t ≠ 0) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im))
      (rhs24 δ δ' t) := by
  have h := hasSum_gfun_integral hH hC1 hRH hδ hδδ'.le ht
  rw [integral_logDerivW hRH hδ hδδ'.le ht] at h
  have hδ' : 0 < δ' := hδ.trans hδδ'
  have hv : rhs24 δ δ' t = Phi24 t δ' - Phi24 t δ := by
    have hne : ∀ a : ℝ, 0 < a →
        ‖riemannZeta (1 / 2 + a + t * I)‖ ≠ 0 ∧ ‖(1 / 2 + a + t * I : ℂ)‖ ≠ 0 ∧
          ‖(1 / 2 + a + t * I : ℂ) - 1‖ ≠ 0 ∧ ‖Complex.Gamma ((1 / 2 + a + t * I) / 2)‖ ≠ 0 := by
      intro a ha
      have hre : 0 < ((1 / 2 + a + t * I : ℂ) / 2).re := by simp; linarith
      refine ⟨norm_ne_zero_iff.2 (riemannZeta_ne_zero_of_RH hRH (by rw [re_half_add]; linarith)),
        norm_ne_zero_iff.2 fun h ↦ ?_, norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ht ?_),
        norm_ne_zero_iff.2 (Complex.Gamma_ne_zero_of_re_pos hre)⟩
      · have := congrArg Complex.re h
        simp at this
        linarith
      · simpa using congrArg Complex.im h
    obtain ⟨a1, a2, a3, a4⟩ := hne δ hδ
    obtain ⟨b1, b2, b3, b4⟩ := hne δ' hδ'
    rw [phi24_eq hδ, phi24_eq hδ']
    unfold rhs24
    rw [Real.log_div one_ne_zero a1, Real.log_div one_ne_zero b1, norm_mul, norm_mul,
      Real.log_div (mul_ne_zero a2 a3) (mul_ne_zero b2 b3), Real.log_mul a2 a3,
      Real.log_mul b2 b3, Real.log_div a4 b4, Real.log_one]
    ring
  rw [hv]
  exact h

end Assembly

section TZero

lemma norm_term_le {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ') {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (ρ : NTZero) :
    ‖(zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im)‖ ≤
      (δ' ^ 2 - δ ^ 2) / 2 * ((2 * δ ^ 2 + 1 / 4 + 2) / δ ^ 2) *
        (|(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gfun_nonneg hδ hδδ' _)]
  have h1 := gfun_le hδ hδδ' (t - (ρ : ℂ).im)
  have h2 := inv_shift_le hδ (t := t) (γ := (ρ : ℂ).im)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have h3 : (2 * δ ^ 2 + 1 / 4 + 2 * t ^ 2) / δ ^ 2 / (1 / 4 + (ρ : ℂ).im ^ 2) ≤
      (2 * δ ^ 2 + 1 / 4 + 2) / δ ^ 2 / (1 / 4 + (ρ : ℂ).im ^ 2) := by
    gcongr
    linarith
  have hc : 0 ≤ (δ' ^ 2 - δ ^ 2) / 2 := by nlinarith
  calc |(zetaOrder (ρ : ℂ) : ℝ)| * gfun δ δ' (t - (ρ : ℂ).im)
      ≤ |(zetaOrder (ρ : ℂ) : ℝ)| * ((δ' ^ 2 - δ ^ 2) / 2 *
          ((2 * δ ^ 2 + 1 / 4 + 2) / δ ^ 2 / (1 / 4 + (ρ : ℂ).im ^ 2))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hc))
          (abs_nonneg _)
    _ = _ := by ring

lemma continuous_gfun {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    Continuous fun x : ℝ ↦ gfun δ δ' x := by
  unfold gfun
  refine Continuous.div_const (Continuous.log ?_ fun x ↦ by positivity) 2
  exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity

/-- The right side of (2.4) is continuous in `t` at `t = 0` when `s, s' ≠ 1` there. -/
lemma continuousAt_rhs24 (hRH : RiemannHypothesis) {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ < δ')
    (hs : (1 / 2 + δ + ((0 : ℝ) : ℂ) * I : ℂ) ≠ 1)
    (hs' : (1 / 2 + δ' + ((0 : ℝ) : ℂ) * I : ℂ) ≠ 1) :
    ContinuousAt (rhs24 δ δ') 0 := by
  have hδ' : 0 < δ' := hδ.trans hδδ'
  have hlin : ∀ a : ℝ, Continuous fun t : ℝ ↦ (1 / 2 + a + t * I : ℂ) := fun a ↦ by fun_prop
  -- the zeta terms
  have hζ : ∀ a : ℝ, 0 < a → (1 / 2 + a + ((0 : ℝ) : ℂ) * I : ℂ) ≠ 1 →
      ContinuousAt (fun t : ℝ ↦ Real.log (1 / ‖riemannZeta (1 / 2 + a + t * I)‖)) 0 := by
    intro a ha h1
    have hc : ContinuousAt (fun t : ℝ ↦ riemannZeta (1 / 2 + a + t * I)) 0 :=
      (differentiableAt_riemannZeta h1).continuousAt.comp_of_eq (hlin a).continuousAt rfl
    have hne : ‖riemannZeta (1 / 2 + a + ((0 : ℝ) : ℂ) * I)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (riemannZeta_ne_zero_of_RH hRH (by simp; linarith))
    exact (continuousAt_const.div hc.norm hne).log (one_div_ne_zero hne)
  -- the polynomial terms
  have hpoly : ∀ a : ℝ, 0 < a → (1 / 2 + a + ((0 : ℝ) : ℂ) * I : ℂ) ≠ 1 →
      ‖(1 / 2 + a + ((0 : ℝ) : ℂ) * I) * (1 / 2 + a + ((0 : ℝ) : ℂ) * I - 1)‖ ≠ 0 := by
    intro a ha h1
    refine norm_ne_zero_iff.2 (mul_ne_zero (fun h ↦ ?_) (sub_ne_zero.2 h1))
    have := congrArg Complex.re h
    simp at this
    linarith
  -- the Gamma terms
  have hΓ : ∀ a : ℝ, 0 < a →
      ContinuousAt (fun t : ℝ ↦ ‖Complex.Gamma ((1 / 2 + a + t * I) / 2)‖) 0 ∧
        ‖Complex.Gamma ((1 / 2 + a + ((0 : ℝ) : ℂ) * I) / 2)‖ ≠ 0 := by
    intro a ha
    have hre : 0 < ((1 / 2 + a + ((0 : ℝ) : ℂ) * I : ℂ) / 2).re := by simp; linarith
    refine ⟨((Complex.differentiableAt_Gamma _ (gamma_ne_neg_nat hre)).continuousAt.comp_of_eq
      (by fun_prop : Continuous fun t : ℝ ↦ (1 / 2 + a + t * I : ℂ) / 2).continuousAt rfl).norm,
      norm_ne_zero_iff.2 (Complex.Gamma_ne_zero_of_re_pos hre)⟩
  obtain ⟨hΓ1, hΓ1'⟩ := hΓ δ hδ
  obtain ⟨hΓ2, hΓ2'⟩ := hΓ δ' hδ'
  have hP1 : ContinuousAt (fun t : ℝ ↦
      ‖(1 / 2 + δ + t * I : ℂ) * (1 / 2 + δ + t * I - 1)‖) 0 := by fun_prop
  have hP2 : ContinuousAt (fun t : ℝ ↦
      ‖(1 / 2 + δ' + t * I : ℂ) * (1 / 2 + δ' + t * I - 1)‖) 0 := by fun_prop
  unfold rhs24
  refine ((((hζ δ hδ hs).sub (hζ δ' hδ' hs')).sub ((hP1.div hP2 (hpoly δ' hδ' hs')).log
    (div_ne_zero (hpoly δ hδ hs) (hpoly δ' hδ' hs')))).sub continuousAt_const).sub
    ((hΓ1.div hΓ2 hΓ2').log (div_ne_zero hΓ1' hΓ2'))

/-- (2.4) at `t = 0`, by continuity in `t`. -/
lemma identity_2_4_zero (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros)
    (hRH : RiemannHypothesis) {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ < δ')
    (hs : (1 / 2 + δ + ((0 : ℝ) : ℂ) * I : ℂ) ≠ 1)
    (hs' : (1 / 2 + δ' + ((0 : ℝ) : ℂ) * I : ℂ) ≠ 1) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (0 - (ρ : ℂ).im))
      (rhs24 δ δ' 0) := by
  have hδ' : 0 < δ' := hδ.trans hδδ'
  have hu : Summable fun ρ : NTZero ↦ (δ' ^ 2 - δ ^ 2) / 2 * ((2 * δ ^ 2 + 1 / 4 + 2) / δ ^ 2) *
      (|(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2)) :=
    (summable_order_div hRH hC1).mul_left _
  have hsum0 : Summable fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (0 - (ρ : ℂ).im) :=
    Summable.of_norm_bounded hu fun ρ ↦ norm_term_le hδ hδδ'.le ⟨by norm_num, by norm_num⟩ ρ
  have hS : ContinuousOn (fun t : ℝ ↦ ∑' ρ : NTZero,
      (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im)) (Set.Icc (-1) 1) :=
    continuousOn_tsum (fun ρ ↦ (continuous_const.mul ((continuous_gfun hδ hδ').comp
      (continuous_id.sub continuous_const))).continuousOn) hu
      fun ρ t ht ↦ norm_term_le hδ hδδ'.le ht ρ
  have hSat := hS.continuousAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  have hR := continuousAt_rhs24 hRH hδ hδδ' hs hs'
  have hlim : ∑' ρ : NTZero, (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (0 - (ρ : ℂ).im) =
      rhs24 δ δ' 0 := by
    refine tendsto_nhds_unique (l := 𝓝[≠] (0 : ℝ))
      (hSat.tendsto.mono_left nhdsWithin_le_nhds) ?_
    refine (hR.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((identity_2_4_of_ne hH hC1 hRH hδ hδδ' ht).tsum_eq).symm
  rw [← hlim]
  exact hsum0.hasSum

end TZero

/-- **Identity (2.4)**, from the partial fractions of `ζ'/ζ` (E2) and C1. -/
theorem proof_identity_2_4 (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros) :
    identity_2_4 := by
  intro hRH δ δ' t hδ hδδ' hs hs'
  rcases eq_or_ne t 0 with rfl | ht
  · exact identity_2_4_zero hH hC1 hRH hδ hδδ' hs hs'
  · exact identity_2_4_of_ne hH hC1 hRH hδ hδδ' ht

end MertensNote
