/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Identity24
import MertensNote.Proofs.Averaging
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The bound for `1/ζ` near the circle (proof of Lemma 4.1)

On the strip `σ ≤ Re s ≤ c₁`, the function `f(s) = x^s (2π/(s + 2π - σ))^κ / ζ(s)` is at most
`max(M_σ x^σ, e c₁ L x)` (three lines). The note: "On the line `Re s = c₁` we have
`|f(s)| ≤ ex ζ(c₁) ≤ e c₁ L x`. On the line `Re s = σ` we have `|f(s)| ≤ M_σ x^σ` ...; hence `f` is
bounded on the strip." The boundedness comes from Proposition 2.2 applied with `Re s - 1/2` in place
of `δ`, since `κ`, the `J_β` and the `a_n` decrease as `δ` increases.

`1/ζ` is used in the form `invZeta`, which is `1/ζ(s)` for `s ≠ 1` and `0` at `s = 1`: Lean's
`riemannZeta 1` is a junk value, and `invZeta` is the holomorphic function (under RH, on
`Re s > 1/2`).
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-! ## `1/ζ` as a holomorphic function -/

/-- `1/ζ(s)`, with the value `0` at `s = 1`. -/
noncomputable def invZeta : ℂ → ℂ := Function.update (fun s ↦ (riemannZeta s)⁻¹) 1 0

lemma invZeta_of_ne {s : ℂ} (hs : s ≠ 1) : invZeta s = (riemannZeta s)⁻¹ := by
  simp [invZeta, Function.update_of_ne hs]

lemma tendsto_inv_riemannZeta_one :
    Tendsto (fun s ↦ (riemannZeta s)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have : Tendsto (fun s : ℂ ↦ s - 1) (𝓝 (1 : ℂ)) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (h1.mul (riemannZeta_residue_one.inv₀ one_ne_zero))
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]

/-- Under RH, `invZeta` is holomorphic on `Re s > 1/2`. -/
lemma differentiableOn_invZeta (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZeta {s | 1 / 2 < s.re} := by
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ s : ℂ, s ≠ 1 → 1 / 2 < s.re → DifferentiableAt ℂ invZeta s := by
    intro s hs1 hs
    have h : DifferentiableAt ℂ (fun s ↦ (riemannZeta s)⁻¹) s :=
      (differentiableAt_riemannZeta hs1).inv (riemannZeta_ne_zero_of_RH hRH hs)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact invZeta_of_ne hz
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · -- the removable singularity at `1`
    have hball : Metric.ball (1 : ℂ) (1 / 4) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
    have hd : DifferentiableOn ℂ invZeta (Metric.ball (1 : ℂ) (1 / 4)) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1 ⟨fun z hz ↦ ?_, ?_⟩
      · have hz1 : z ≠ 1 := hz.2
        have hzre : 1 / 2 < z.re := by
          have h := hz.1
          rw [Metric.mem_ball, Complex.dist_eq] at h
          have := Complex.abs_re_le_norm (z - 1)
          rw [Complex.sub_re, Complex.one_re] at this
          linarith [abs_le.1 (this.trans h.le)]
        exact (hne z hz1 hzre).differentiableWithinAt
      · unfold invZeta
        rw [continuousAt_update_same]
        exact tendsto_inv_riemannZeta_one
    exact (hd.differentiableAt hball).differentiableWithinAt
  · exact (hne s hs1 hs).differentiableWithinAt

/-! ## Monotonicity in `δ` -/

lemma kappa_nonneg {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) : 0 ≤ kappa N δ := by
  unfold kappa
  have hu : N ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)
  have hu0 : 0 < N ^ (-δ) := Real.rpow_pos_of_pos (by linarith) _
  refine div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg hN.le)
  rw [le_div_iff₀ (by linarith), one_mul]
  linarith

lemma kappa_le_of_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    kappa N δ' ≤ kappa N δ := by
  unfold kappa
  have hu : N ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith)
  have hu' : N ^ (-δ') ≤ N ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
  have hu0' : 0 < N ^ (-δ') := Real.rpow_pos_of_pos (by linarith) _
  refine div_le_div_of_nonneg_right (Real.log_le_log (by
    have : N ^ (-δ') < 1 := lt_of_le_of_lt hu' hu
    exact one_div_pos.2 (by linarith)) ?_) (Real.log_nonneg hN.le)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The integrand of `J_β` is integrable on `(δ, ∞)` for `δ > 0`, `-1 < β`. -/
lemma integrableOn_weightJ {N δ β : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hβ : -1 < β) :
    IntegrableOn (fun a : ℝ ↦ a ^ β / Real.sinh (a * Real.log N / 2) ^ 2) (Ioi δ) := by
  have hL : 0 < Real.log N / 2 := by have := Real.log_pos hN; linarith
  set ℓ := Real.log N / 2 with hℓ
  have hq : 0 < 1 - Real.exp (-(2 * ℓ * δ)) := by
    have : Real.exp (-(2 * ℓ * δ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  set C := 4 / (1 - Real.exp (-(2 * ℓ * δ))) ^ 2
  have hmaj : IntegrableOn (fun a : ℝ ↦ C * (a ^ β * Real.exp (-(2 * ℓ) * a ^ (1 : ℝ)))) (Ioi δ) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow hβ one_pos (by linarith)).mono_set
      (Ioi_subset_Ioi hδ.le)).const_mul C
  refine hmaj.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div (continuousOn_id.rpow_const fun a ha ↦ Or.inl ?_) (by fun_prop)
      fun a ha ↦ ?_
    · exact (lt_trans hδ ha).ne'
    · have ha0 : 0 < a := lt_trans hδ ha
      have : 0 < Real.sinh (a * Real.log N / 2) := Real.sinh_pos_iff.2 (by
        have := Real.log_pos hN; positivity)
      positivity
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ ?_
    have ha0 : 0 < a := lt_trans hδ ha
    have hsinh : Real.exp (a * ℓ) * (1 - Real.exp (-(2 * ℓ * δ))) / 2 ≤ Real.sinh (a * ℓ) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(2 * ℓ * a)) ≤ Real.exp (-(2 * ℓ * δ)) :=
        Real.exp_le_exp.2 (by have : δ < a := ha; nlinarith)
      have h2 : Real.exp (-(a * ℓ)) = Real.exp (a * ℓ) * Real.exp (-(2 * ℓ * a)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [h2]
      have h3 := Real.exp_pos (a * ℓ)
      nlinarith
    have hpos : 0 < Real.exp (a * ℓ) * (1 - Real.exp (-(2 * ℓ * δ))) / 2 := by positivity
    have hsq : (Real.exp (a * ℓ) * (1 - Real.exp (-(2 * ℓ * δ))) / 2) ^ 2 ≤
        Real.sinh (a * ℓ) ^ 2 := pow_le_pow_left₀ hpos.le hsinh 2
    have hrw : a * Real.log N / 2 = a * ℓ := by rw [hℓ]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hrw, Real.rpow_one]
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hsq)]
    have hexp : Real.exp (-(2 * ℓ) * a) * Real.exp (a * ℓ) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have key : 1 ≤ C * Real.exp (-(2 * ℓ) * a) * Real.sinh (a * ℓ) ^ 2 := by
      have h1 : C * Real.exp (-(2 * ℓ) * a) * (Real.exp (a * ℓ) * (1 - Real.exp (-(2 * ℓ * δ))) / 2) ^ 2 =
          (Real.exp (-(2 * ℓ) * a) * Real.exp (a * ℓ) ^ 2) *
            (4 / (1 - Real.exp (-(2 * ℓ * δ))) ^ 2 * ((1 - Real.exp (-(2 * ℓ * δ))) ^ 2 / 4)) := by
        simp only [C]
        ring
      have h2 : C * Real.exp (-(2 * ℓ) * a) * (Real.exp (a * ℓ) * (1 - Real.exp (-(2 * ℓ * δ))) / 2) ^ 2
          = 1 := by
        rw [h1, hexp]
        field_simp
      rw [← h2]
      have hC : 0 ≤ C := by positivity
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hC (Real.exp_pos _).le)
    calc a ^ β = a ^ β * 1 := (mul_one _).symm
      _ ≤ a ^ β * (C * Real.exp (-(2 * ℓ) * a) * Real.sinh (a * ℓ) ^ 2) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = C * (a ^ β * Real.exp (-(2 * ℓ) * a)) * Real.sinh (a * ℓ) ^ 2 := by ring

lemma weightJ_le_of_le {N δ δ' β : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (hβ : 0 ≤ β) :
    weightJ N δ' β ≤ weightJ N δ β := by
  unfold weightJ
  refine setIntegral_mono_set (integrableOn_weightJ hN hδ (by linarith)) ?_
    (Ioi_subset_Ioi hδδ').eventuallyLE
  refine (ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ ?_
  have : 0 < a := lt_trans hδ ha
  positivity

lemma weightI_le_of_le {N δ δ' y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (hy1 : 1 < y)
    (hyN : y ≤ N) : weightI N δ' y ≤ weightI N δ y := by
  have hlog : Real.log y ≤ Real.log N := Real.log_le_log (by linarith) hyN
  rw [weightI_eq_gI (by linarith) (by linarith), weightI_eq_gI (by linarith) (by linarith)]
  refine setIntegral_mono_set (integrableOn_gI (Real.log_pos hy1) (Real.log_pos hN) hlog hδ) ?_
    (Ioi_subset_Ioi hδδ').eventuallyLE
  exact (ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ gI_nonneg hlog (lt_trans hδ ha).le

lemma coeffA_le_of_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {n : ℕ}
    (hn : (n : ℝ) ≤ N) : coeffA N δ' n ≤ coeffA N δ n := by
  unfold coeffA
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n <;> simp
  · refine mul_le_mul_of_nonneg_left (weightI_le_of_le hN hδ hδδ' ?_ hn)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith

lemma dirichletX_le_sum_abs (N δ t : ℝ) :
    dirichletX N δ t ≤ ∑ n ∈ Finset.range ⌈N⌉₊, |coeffA N δ n| := by
  unfold dirichletX
  refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ ↦ ?_))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- `X_δ(t) ≤ ∑_{n<N} a_n(δ₀)` for `δ ≥ δ₀ > 0`. -/
lemma dirichletX_le_of_le {N δ₀ δ : ℝ} (hN : 1 < N) (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ δ) (t : ℝ) :
    dirichletX N δ t ≤ ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ₀ n := by
  refine (dirichletX_le_sum_abs N δ t).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hnN : (n : ℝ) ≤ N := (Nat.lt_ceil.1 (Finset.mem_range.1 hn)).le
  rw [abs_of_nonneg (coeffA_nonneg (by linarith) (lt_of_lt_of_le hδ₀ hδ) hnN)]
  exact coeffA_le_of_le hN hδ₀ hδ hnN

/-- `R_δ(t) ≤ R_{δ₀}(t)` for `δ ≥ δ₀ > 0` and `t > 0`. -/
lemma remainderR_le_of_le {N δ₀ δ : ℝ} (hN : 1 < N) (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ δ) {t : ℝ}
    (ht : 0 < t) : remainderR N δ t ≤ remainderR N δ₀ t := by
  unfold remainderR
  have h1 := weightJ_le_of_le hN hδ₀ hδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := weightJ_le_of_le hN hδ₀ hδ (by norm_num : (0 : ℝ) ≤ 1)
  have hs : 0 < Real.sqrt (2 * t + 1) := Real.sqrt_pos.2 (by linarith)
  have hc : 0 ≤ 2 * Real.cosh (Real.log N / 4) ^ 2 := by positivity
  gcongr

/-! ## Prop 2.2 for both signs of `t`, and `ζ` to the right of `1` -/

/-- Proposition 2.2 for `t ≠ 0` of either sign (`|ζ(s̄)| = |ζ(s)|`). -/
lemma inv_norm_zeta_le_abs (h22 : proposition_2_2) (hRH : RiemannHypothesis) {N δ t : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (ht : t ≠ 0) :
    1 / ‖riemannZeta (1 / 2 + δ + t * I)‖ ≤
      ((|t| + 1 / 2) / (2 * π)) ^ kappa N δ * Real.exp (remainderR N δ |t|) *
        Real.exp (dirichletX N δ |t|) := by
  have h := inv_norm_zeta_le h22 hRH hN hδ (abs_pos.2 ht)
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact h
  · have hconj : riemannZeta (1 / 2 + δ + t * I) =
        (starRingEnd ℂ) (riemannZeta (1 / 2 + δ + |t| * I)) := by
      rw [← riemannZeta_conj]
      congr 1
      apply Complex.ext <;> simp [abs_of_neg h0]
    rw [hconj, Complex.norm_conj]
    exact h

lemma one_le_riemannZeta_re {σ : ℝ} (hσ : 1 < σ) : 1 ≤ (riemannZeta σ).re := by
  have hσ' : 1 < (σ : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hσ']
  have hsum : Summable fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (σ : ℂ) := by
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hσ')
    simpa using this
  rw [Complex.re_tsum hsum]
  have hterm : ∀ n : ℕ, (1 / ((n : ℂ) + 1) ^ (σ : ℂ)).re = 1 / ((n : ℝ) + 1) ^ σ := by
    intro n
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    simp
  have hsum' : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ σ :=
    (Complex.reCLM.summable hsum).congr fun n ↦ hterm n
  simp_rw [hterm]
  calc (1 : ℝ) = 1 / (((0 : ℕ) : ℝ) + 1) ^ σ := by simp
    _ ≤ _ := hsum'.le_tsum 0 fun j _ ↦ by positivity

/-- On `Re s = c₁ = 1 + 1/L`: `1/|ζ(s)| ≤ c₁ L` (C2). -/
lemma inv_norm_zeta_le_of_re (hC2 : Inputs.ZetaRightOfOne) {x : ℝ} (hx : 1 < x) {s : ℂ}
    (hs : s.re = 1 + 1 / Real.log x) :
    1 / ‖riemannZeta s‖ ≤ (1 + 1 / Real.log x) * Real.log x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : 0 < 1 / Real.log x := by positivity
  have hs1 : 1 < s.re := by rw [hs]; linarith
  have h1 := hC2.1 s hs1
  have h2 := hC2.2 s.re hs1
  have h3 := one_le_riemannZeta_re (by linarith : 1 < 2 * s.re)
  have h4 : 0 ≤ (riemannZeta s.re).re := le_trans (by norm_num) (one_le_riemannZeta_re hs1)
  have h5 : (riemannZeta (s.re : ℂ)).re / (riemannZeta ((2 * s.re : ℝ) : ℂ)).re ≤
      (riemannZeta s.re).re := div_le_self h4 h3
  have h6 : s.re / (s.re - 1) = (1 + 1 / Real.log x) * Real.log x := by
    rw [hs]
    field_simp
    ring
  push_cast at h5
  linarith

/-! ## The function on the strip -/

/-- `f(s) = x^s (2π/(s + 2π - σ))^κ (1/ζ)(s)`. -/
noncomputable def fStrip (x σ κ : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s * ((2 * π : ℂ) / (s + 2 * π - σ)) ^ (κ : ℂ) * invZeta s

lemma two_pi_le_norm {σ : ℝ} {s : ℂ} (hs : σ ≤ s.re) : 2 * π ≤ ‖s + 2 * π - σ‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp
  linarith

lemma ne_zero_of_re {σ : ℝ} {s : ℂ} (hs : σ ≤ s.re) : s + 2 * π - σ ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (two_pi_le_norm hs))

lemma norm_fStrip {x σ κ : ℝ} (hx : 0 < x) {s : ℂ} (hs : σ ≤ s.re) :
    ‖fStrip x σ κ s‖ = x ^ s.re * (2 * π / ‖s + 2 * π - σ‖) ^ κ * ‖invZeta s‖ := by
  have h2π : (2 * π : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * π := by positivity
    exact_mod_cast this.ne'
  unfold fStrip
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.norm_cpow_of_ne_zero (div_ne_zero h2π (ne_zero_of_re hs)), norm_div]
  simp [abs_of_pos Real.pi_pos]

lemma differentiableAt_fStrip (hRH : RiemannHypothesis) {x σ κ : ℝ} (hx : 0 < x)
    (hσ : 1 / 2 < σ) {s : ℂ} (hs : σ ≤ s.re) : DifferentiableAt ℂ (fStrip x σ κ) s := by
  have hw := ne_zero_of_re hs
  have hbase : (2 * π : ℂ) / (s + 2 * π - σ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : 0 < (s + 2 * π - σ).re := by simp; linarith [Real.pi_pos]
    have hn : 0 < Complex.normSq (s + 2 * π - σ) := Complex.normSq_pos.2 hw
    rw [Complex.div_re]
    have h1 : (2 * π : ℂ).re = 2 * π := by simp
    have h2 : (2 * π : ℂ).im = 0 := by simp
    rw [h1, h2, zero_mul, zero_div, add_zero]
    positivity
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  have hd : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * π : ℂ) / (s + 2 * π - σ)) s :=
    (differentiableAt_const _).div ((differentiableAt_id.add_const _).sub_const _) hw
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * π : ℂ) / (s + 2 * π - σ)) ^ (κ : ℂ)) s :=
    hd.cpow_const hbase
  have h3 : DifferentiableAt ℂ invZeta s :=
    (differentiableOn_invZeta hRH).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show 1 / 2 < s.re by linarith))
  exact (h1.mul h2).mul h3

lemma rpow_two_pi_div_le_one {σ κ : ℝ} (hκ : 0 ≤ κ) {s : ℂ} (hs : σ ≤ s.re) :
    (2 * π / ‖s + 2 * π - σ‖) ^ κ ≤ 1 := by
  have h := two_pi_le_norm hs
  exact Real.rpow_le_one (by positivity) ((div_le_one (by linarith [Real.pi_pos])).2 h) hκ

lemma exp_one_lt_of {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 < x :=
  lt_of_lt_of_le (by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith) hx

/-- `x^{1 + 1/log x} = e x`. -/
lemma rpow_c1 {x : ℝ} (hx : 1 < x) : x ^ (1 + 1 / Real.log x) = Real.exp 1 * x := by
  have hL := Real.log_pos hx
  rw [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_def_of_pos (by linarith),
    mul_one_div_cancel hL.ne']
  ring

/-- The bound on the line `Re s = c₁`. -/
lemma norm_fStrip_le_right (hC2 : Inputs.ZetaRightOfOne) {x σ κ : ℝ} (hx : 1 < x) (hκ : 0 ≤ κ)
    (hσ : σ ≤ 1) {s : ℂ} (hs : s.re = 1 + 1 / Real.log x) :
    ‖fStrip x σ κ s‖ ≤ Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : 0 < 1 / Real.log x := by positivity
  have hσs : σ ≤ s.re := by rw [hs]; linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp only [Complex.one_re] at hs
    linarith
  rw [norm_fStrip (by linarith) hσs, invZeta_of_ne hs1, norm_inv, hs, rpow_c1 hx]
  have h1 := rpow_two_pi_div_le_one hκ hσs
  have h2 := inv_norm_zeta_le_of_re hC2 hx hs
  rw [one_div] at h2
  have h3 : 0 ≤ (2 * π / ‖s + 2 * π - σ‖) ^ κ := by positivity
  have h4 : 0 ≤ ‖riemannZeta s‖⁻¹ := by positivity
  calc Real.exp 1 * x * (2 * π / ‖s + 2 * π - σ‖) ^ κ * ‖riemannZeta s‖⁻¹
      ≤ Real.exp 1 * x * 1 * ((1 + 1 / Real.log x) * Real.log x) := by gcongr
    _ = _ := by ring

/-- `M_σ = max(Z₀, (1 + 1/(2t₀))^κ exp(R(t₀) + S))`, with `Z₀ = 16.34` and `t₀ = e²`. -/
noncomputable def Msig (N σ S : ℝ) : ℝ :=
  max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
    Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) + S))

lemma abs_le_norm_two_pi_add (t : ℝ) : |t| ≤ ‖(2 * π : ℂ) + t * I‖ := by
  have := Complex.abs_im_le_norm ((2 * π : ℂ) + t * I)
  simpa using this

lemma two_pi_le_norm_add (t : ℝ) : 2 * π ≤ ‖(2 * π : ℂ) + t * I‖ := by
  have := Complex.abs_re_le_norm ((2 * π : ℂ) + t * I)
  have h : ((2 * π : ℂ) + t * I).re = 2 * π := by simp
  rw [h, abs_of_pos (by positivity)] at this
  exact this

/-- `(2π/|w|)^κ ((|t| + 1/2)/2π)^κ ≤ (1 + 1/(2t₀))^κ` when `|t| ≤ |w|` and `t₀ ≤ |t|`. -/
lemma rpow_mul_rpow_le {κ t w : ℝ} (hκ : 0 ≤ κ) (ht : Real.exp 2 ≤ |t|) (hw : |t| ≤ w) :
    (2 * π / w) ^ κ * ((|t| + 1 / 2) / (2 * π)) ^ κ ≤ (1 + 1 / (2 * Real.exp 2)) ^ κ := by
  have hpos : 0 < |t| := lt_of_lt_of_le (Real.exp_pos 2) ht
  have hwpos : 0 < w := lt_of_lt_of_le hpos hw
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hκ
  have h1 : 2 * π / w * ((|t| + 1 / 2) / (2 * π)) = (|t| + 1 / 2) / w := by
    field_simp
  rw [h1]
  calc (|t| + 1 / 2) / w ≤ (|t| + 1 / 2) / |t| := div_le_div_of_nonneg_left (by positivity) hpos hw
    _ = 1 + 1 / (2 * |t|) := by field_simp
    _ ≤ 1 + 1 / (2 * Real.exp 2) := by gcongr

/-- The bound on the line `Re s = σ`: Lemma 2.5 for `|t| ≤ t₀`, Proposition 2.2 beyond. -/
lemma norm_fStrip_le_left (h22 : proposition_2_2) (h25 : lemma_2_5) (hRH : RiemannHypothesis)
    {x σ N S : ℝ} (hx : 0 < x) (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hN : 1 < N)
    (hS : ∀ t, dirichletX N (σ - 1 / 2) t ≤ S) (t : ℝ) :
    ‖fStrip x σ (kappa N (σ - 1 / 2)) (σ + t * I)‖ ≤ Msig N σ S * x ^ σ := by
  have hδ : 0 < σ - 1 / 2 := by linarith
  have hκ : 0 ≤ kappa N (σ - 1 / 2) := kappa_nonneg hN hδ
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have hs1 : (σ : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [norm_fStrip hx hre.ge, invZeta_of_ne hs1, norm_inv, hre]
  have hw : (σ : ℂ) + t * I + 2 * π - σ = (2 * π : ℂ) + t * I := by ring
  rw [hw]
  have hxσ : 0 < x ^ σ := Real.rpow_pos_of_pos hx σ
  have h2πw := two_pi_le_norm_add t
  have hM0 : (16.34 : ℝ) ≤ Msig N σ S := le_max_left _ _
  have hM1 : (1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
      Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) + S) ≤ Msig N σ S := le_max_right _ _
  rcases le_or_gt |t| (Real.exp 2) with ht | ht
  · have h := h25 hRH σ t hσ hσ1.le ht (Or.inl hσ1)
    rw [one_div] at h
    have h1 : (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappa N (σ - 1 / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity)
        ((div_le_one (lt_of_lt_of_le (by positivity) h2πw)).2 h2πw) hκ
    calc x ^ σ * (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappa N (σ - 1 / 2) *
          ‖riemannZeta (σ + t * I)‖⁻¹
        ≤ x ^ σ * 1 * 16.34 := by gcongr
      _ ≤ Msig N σ S * x ^ σ := by nlinarith
  · have ht0 : t ≠ 0 := by
      intro h
      rw [h, abs_zero] at ht
      linarith [Real.exp_pos 2]
    have h := inv_norm_zeta_le_abs h22 hRH hN hδ ht0
    have heq : (1 / 2 : ℂ) + ((σ - 1 / 2 : ℝ) : ℂ) + t * I = σ + t * I := by push_cast; ring
    rw [heq, one_div] at h
    have hR : remainderR N (σ - 1 / 2) |t| ≤ remainderR N (σ - 1 / 2) (Real.exp 2) :=
      remainderR_antitoneOn N hδ.le (Real.exp_pos 2) (lt_trans (Real.exp_pos 2) ht) ht.le
    have hX : dirichletX N (σ - 1 / 2) |t| ≤ S := hS |t|
    have hprod := rpow_mul_rpow_le hκ ht.le (abs_le_norm_two_pi_add t)
    calc x ^ σ * (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappa N (σ - 1 / 2) *
          ‖riemannZeta (σ + t * I)‖⁻¹
        ≤ x ^ σ * (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappa N (σ - 1 / 2) *
          (((|t| + 1 / 2) / (2 * π)) ^ kappa N (σ - 1 / 2) *
            Real.exp (remainderR N (σ - 1 / 2) |t|) * Real.exp (dirichletX N (σ - 1 / 2) |t|)) := by
          gcongr
      _ = x ^ σ * ((2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappa N (σ - 1 / 2) *
            ((|t| + 1 / 2) / (2 * π)) ^ kappa N (σ - 1 / 2)) *
            Real.exp (remainderR N (σ - 1 / 2) |t| + dirichletX N (σ - 1 / 2) |t|) := by
          rw [Real.exp_add]; ring
      _ ≤ x ^ σ * (1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
            Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) + S) := by
          gcongr
      _ = x ^ σ * ((1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
            Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) + S)) := by ring
      _ ≤ x ^ σ * Msig N σ S := by gcongr
      _ = Msig N σ S * x ^ σ := by ring

/-- `f` is bounded on the strip `σ ≤ Re s ≤ c`, `|Im s| ≥ t₀` (Proposition 2.2 with `Re s - 1/2`
in place of `δ`). -/
lemma fStrip_bounded (h22 : proposition_2_2) (hRH : RiemannHypothesis) {x σ c N : ℝ} (hx : 1 < x)
    (hσ : 1 / 2 < σ) (hN : 1 < N) :
    ∃ C₀, ∀ s : ℂ, σ ≤ s.re → s.re ≤ c → Real.exp 2 ≤ |s.im| →
      ‖fStrip x σ (kappa N (σ - 1 / 2)) s‖ ≤ C₀ := by
  have hδ : 0 < σ - 1 / 2 := by linarith
  have hκ : 0 ≤ kappa N (σ - 1 / 2) := kappa_nonneg hN hδ
  refine ⟨x ^ c * (1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
    Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) +
      ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N (σ - 1 / 2) n), ?_⟩
  intro s hs1 hs2 ht
  have hδδ' : σ - 1 / 2 ≤ s.re - 1 / 2 := by linarith
  have hδ' : 0 < s.re - 1 / 2 := by linarith
  have hpos : 0 < |s.im| := lt_of_lt_of_le (Real.exp_pos 2) ht
  have ht0 : s.im ≠ 0 := abs_pos.1 hpos
  have hsne1 : s ≠ 1 := by
    rintro rfl
    simp at ht0
  rw [norm_fStrip (by linarith) hs1, invZeta_of_ne hsne1, norm_inv]
  have h := inv_norm_zeta_le_abs h22 hRH hN hδ' ht0
  have hs_eq : (1 / 2 : ℂ) + ((s.re - 1 / 2 : ℝ) : ℂ) + s.im * I = s := by
    apply Complex.ext <;> simp
  rw [hs_eq, one_div] at h
  have hxs : x ^ s.re ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le hx.le hs2
  have hκ' : kappa N (s.re - 1 / 2) ≤ kappa N (σ - 1 / 2) := kappa_le_of_le hN hδ hδδ'
  have hbase : 1 ≤ (|s.im| + 1 / 2) / (2 * π) := by
    rw [one_le_div (by positivity)]
    have : 2 * π < Real.exp 2 := by
      have h1 := Real.add_one_le_exp 2
      have h2 := Real.pi_lt_d2
      have h3 : (7.3 : ℝ) < Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h4]; nlinarith
      linarith
    linarith
  have h1 : ((|s.im| + 1 / 2) / (2 * π)) ^ kappa N (s.re - 1 / 2) ≤
      ((|s.im| + 1 / 2) / (2 * π)) ^ kappa N (σ - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hbase hκ'
  have hR : remainderR N (s.re - 1 / 2) |s.im| ≤ remainderR N (σ - 1 / 2) (Real.exp 2) :=
    (remainderR_le_of_le hN hδ hδδ' hpos).trans
      (remainderR_antitoneOn N hδ.le (Real.exp_pos 2) hpos ht)
  have hX : dirichletX N (s.re - 1 / 2) |s.im| ≤ ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N (σ - 1 / 2) n :=
    dirichletX_le_of_le hN hδ hδδ' |s.im|
  have hw : |s.im| ≤ ‖s + 2 * π - σ‖ := by
    have := Complex.abs_im_le_norm (s + 2 * π - σ)
    simpa using this
  have hprod := rpow_mul_rpow_le hκ ht hw
  have hxpos : 0 < x ^ s.re := Real.rpow_pos_of_pos (by linarith) _
  calc x ^ s.re * (2 * π / ‖s + 2 * π - σ‖) ^ kappa N (σ - 1 / 2) * ‖riemannZeta s‖⁻¹
      ≤ x ^ s.re * (2 * π / ‖s + 2 * π - σ‖) ^ kappa N (σ - 1 / 2) *
        (((|s.im| + 1 / 2) / (2 * π)) ^ kappa N (s.re - 1 / 2) *
          Real.exp (remainderR N (s.re - 1 / 2) |s.im|) *
          Real.exp (dirichletX N (s.re - 1 / 2) |s.im|)) := by gcongr
    _ ≤ x ^ s.re * (2 * π / ‖s + 2 * π - σ‖) ^ kappa N (σ - 1 / 2) *
        (((|s.im| + 1 / 2) / (2 * π)) ^ kappa N (σ - 1 / 2) *
          Real.exp (remainderR N (s.re - 1 / 2) |s.im|) *
          Real.exp (dirichletX N (s.re - 1 / 2) |s.im|)) := by gcongr
    _ = x ^ s.re * ((2 * π / ‖s + 2 * π - σ‖) ^ kappa N (σ - 1 / 2) *
          ((|s.im| + 1 / 2) / (2 * π)) ^ kappa N (σ - 1 / 2)) *
        Real.exp (remainderR N (s.re - 1 / 2) |s.im| + dirichletX N (s.re - 1 / 2) |s.im|) := by
        rw [Real.exp_add]; ring
    _ ≤ x ^ c * (1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
        Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) +
          ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N (σ - 1 / 2) n) := by gcongr

/-- **Three lines.** On the strip `σ ≤ Re s ≤ c₁`, `|f(s)| ≤ max(M_σ x^σ, e c₁ L x)`. -/
lemma norm_fStrip_le_strip (h22 : proposition_2_2) (h25 : lemma_2_5)
    (hC2 : Inputs.ZetaRightOfOne) (hRH : RiemannHypothesis) {x σ N S : ℝ} (hx : 1 < x)
    (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hN : 1 < N) (hS : ∀ t, dirichletX N (σ - 1 / 2) t ≤ S)
    {s : ℂ} (hs1 : σ ≤ s.re) (hs2 : s.re ≤ 1 + 1 / Real.log x) :
    ‖fStrip x σ (kappa N (σ - 1 / 2)) s‖ ≤
      max (Msig N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : 0 < 1 / Real.log x := by positivity
  have hc : σ < 1 + 1 / Real.log x := by linarith
  have hκ : 0 ≤ kappa N (σ - 1 / 2) := kappa_nonneg hN (by linarith)
  apply PhragmenLindelof.vertical_strip (a := σ) (b := 1 + 1 / Real.log x)
  · apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re, closure_Ioo hc.ne]
    intro z hz
    exact (differentiableAt_fStrip hRH (by linarith) hσ hz.1).differentiableWithinAt
  · obtain ⟨C₀, hC₀⟩ := fStrip_bounded h22 hRH (c := 1 + 1 / Real.log x) hx hσ hN
    refine ⟨0, by have : 0 < 1 + 1 / Real.log x - σ := by linarith
                  positivity, 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound C₀ ?_
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.preimage_mem_comap (Filter.Ici_mem_atTop (Real.exp 2))] with z hz hzS
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact hC₀ z hzS.1.le hzS.2.le hz
  · intro z hz
    have hz' : z = (σ : ℂ) + (z.im : ℂ) * I := by
      rw [← hz]
      exact (Complex.re_add_im z).symm
    rw [hz']
    exact (norm_fStrip_le_left h22 h25 hRH (by linarith) hσ hσ1 hN hS z.im).trans
      (le_max_left _ _)
  · intro z hz
    exact (norm_fStrip_le_right hC2 hx hκ hσ1.le hz).trans (le_max_right _ _)
  · exact hs1
  · exact hs2

/-- The bound used on the arc `σ ≤ Re s ≤ c₁` of the circle `|s| = T`:
`|x^s/ζ(s)| ≤ ((T + 2π)/2π)^κ max(M_σ x^σ, e c₁ L x)`. -/
lemma norm_cpow_invZeta_le (h22 : proposition_2_2) (h25 : lemma_2_5)
    (hC2 : Inputs.ZetaRightOfOne) (hRH : RiemannHypothesis) {x σ N S T : ℝ} (hx : 1 < x)
    (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hN : 1 < N) (hS : ∀ t, dirichletX N (σ - 1 / 2) t ≤ S)
    {s : ℂ} (hs1 : σ ≤ s.re) (hs2 : s.re ≤ 1 + 1 / Real.log x) (hsT : ‖s‖ ≤ T) :
    ‖(x : ℂ) ^ s * invZeta s‖ ≤ ((T + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
      max (Msig N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hκ : 0 ≤ kappa N (σ - 1 / 2) := kappa_nonneg hN (by linarith)
  have h := norm_fStrip_le_strip h22 h25 hC2 hRH hx hσ hσ1 hN hS hs1 hs2
  rw [norm_fStrip (by linarith) hs1] at h
  set C := max (Msig N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x)
  set κ := kappa N (σ - 1 / 2)
  set w := ‖s + 2 * π - σ‖
  have hw0 : 2 * π ≤ w := two_pi_le_norm hs1
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw0
  have hwT : w ≤ T + 2 * π := by
    have h1 : s + 2 * π - σ = s + ((2 * π - σ : ℝ) : ℂ) := by push_cast; ring
    have h2 : ‖((2 * π - σ : ℝ) : ℂ)‖ = 2 * π - σ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.pi_gt_three])]
    calc w = ‖s + ((2 * π - σ : ℝ) : ℂ)‖ := by rw [← h1]
      _ ≤ ‖s‖ + ‖((2 * π - σ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ T + 2 * π := by rw [h2]; linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  have hk : (2 * π / w) ^ κ * (w / (2 * π)) ^ κ = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, mul_comm (2 * π) w,
      div_self (by positivity), Real.one_rpow]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  calc x ^ s.re * ‖invZeta s‖
      = x ^ s.re * (2 * π / w) ^ κ * ‖invZeta s‖ * (w / (2 * π)) ^ κ := by
        rw [mul_right_comm _ _ ‖invZeta s‖, mul_assoc _ ((2 * π / w) ^ κ), hk, mul_one]
    _ ≤ C * (w / (2 * π)) ^ κ := by gcongr
    _ ≤ C * ((T + 2 * π) / (2 * π)) ^ κ := by gcongr
    _ = ((T + 2 * π) / (2 * π)) ^ κ * C := by ring

end MertensNote
