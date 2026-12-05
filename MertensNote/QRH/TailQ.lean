/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.AsymptoticQ
import MertensNote.QRH.NewmanQ
import MertensNote.Proofs.Prop43

/-!
# Theorem 1.2, the bound for `log x ≥ 10^10`

The note (end of §4.2): "Let `L ≥ 10^10`, `D = 8(log L - log 3000)`, `N = e^D`, `u = 16/17`,
`δ = log(1/u)/D`, `V = log(17/16) + (1/16) log 17` and `T = 8x^{1/8}e^{-VL/D}`, and apply Lemma 4.1
with `σ = 7/8 + δ` and Proposition 2.6." Then `4x/3T = (1/6) x^{7/8} e^{VL/D}`, and the other terms of
Lemma 4.1 are smaller by a large factor.

Here `s = √(L/3000) = N^{1/16}`, so that `D = 16 log s`, `N^{1/8} = s² = L/3000`, and the comparisons
of exponents come down to `s ≥ 24.8 (log s)²` for `s ≥ 1825`. As for Proposition 4.3, every term of
Lemma 4.1 other than `4x/3T` is shown to be at most `e^{-6} x^{7/8} e^{VL/D}`. The term with the
integral over the segment is the one that needs the constants: with `y = L/D²`, its exponent
contains `-(κ*V)(L/D) ≤ -(log 17 · V/2) y ≤ -0.33672 y`, against `0.22495 y` from `R*(t₀)` and from
the bound for `∑ a*_n` (`sum_coeffAQ_le`); the note has `-0.111`.

`J_{1/2}`, `J_1` and `κ` at `δ̄ = δ + 3/4` are bounded by their values at `δ` (they decrease in `δ`),
except in `κ* ≥ κ(N, δ)/2 = log 17/(2D)`, and in `κ* ≤ κ(N, δ)`.
-/

open Real MeasureTheory Set Filter
open Complex (I)

namespace MertensNote

namespace QRHTail

/-! ## Constants -/

lemma log_17_16_bounds : 0.0606246 ≤ log (17 / 16) ∧ log (17 / 16) ≤ 0.0606247 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 17) (by norm_num [abs_of_pos]) 6
  have e : log (1 - 1 / 17) = -log (17 / 16) := by
    rw [show (1 : ℝ) - 1 / 17 = (17 / 16)⁻¹ by norm_num, log_inv]
  rw [e] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

lemma log_17_eq : log 17 = 4 * log 2 + log (17 / 16) := by
  rw [show (17 : ℝ) = 2 ^ 4 * (17 / 16) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  norm_num

lemma log_17_bounds : 2.8332124 ≤ log 17 ∧ log 17 ≤ 2.8332141 := by
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  have h3 := log_17_16_bounds
  rw [log_17_eq]
  constructor <;> linarith [h3.1, h3.2]

/-- `log 17 · V/2 ≥ 0.33672`, `V = log(17/16) + log 17/16`. -/
lemma log_17_mul_V : 0.33672 ≤ log 17 * constV / 2 := by
  have h1 := log_17_bounds
  have h2 := log_17_16_bounds
  unfold constV
  nlinarith [h1.1, h2.1]

lemma constV_bounds : 0.2376 ≤ constV ∧ constV ≤ 0.2378 := by
  have h1 := log_17_bounds
  have h2 := log_17_16_bounds
  unfold constV
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `α = 16 log(17/16) + log 17 ≤ 3.8033`. -/
lemma alpha_le : 16 * log (17 / 16) + log 17 ≤ 3.8033 := by
  have h1 := log_17_bounds
  have h2 := log_17_16_bounds
  linarith [h1.2, h2.2]

lemma exp_seven_lt : exp 7 < 1097 := by
  have h : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  have := exp_one_lt_d9
  have h0 := exp_pos 1
  calc exp 1 ^ 7 < 2.7182818286 ^ 7 := pow_lt_pow_left₀ this h0.le (by norm_num)
    _ < 1097 := by norm_num

lemma exp_seven_gt : 1096 < exp 7 := by
  have h : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  have := exp_one_gt_d9
  calc (1096 : ℝ) < 2.7182818283 ^ 7 := by norm_num
    _ < exp 1 ^ 7 := pow_lt_pow_left₀ this (by norm_num) (by norm_num)

lemma exp_half_bounds : 1.6487 ≤ exp (1 / 2) ∧ exp (1 / 2) ≤ 1.6488 := by
  have h2 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have h0 := exp_pos (1 / 2 : ℝ)
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  constructor <;> nlinarith

/-- `24.8 (log s)² ≤ s` for `s ≥ 1825`. -/
lemma log_sq_le {s : ℝ} (hs : 1825 ≤ s) : 24.8 * log s ^ 2 ≤ s := by
  have hs0 : 0 < s := by linarith
  have h75 : exp (15 / 2) = exp 7 * exp (1 / 2) := by rw [← exp_add]; norm_num
  have hh := exp_half_bounds
  have h7 := exp_seven_lt
  have h7' := exp_seven_gt
  have hup : exp (15 / 2) ≤ 1825 := by rw [h75]; nlinarith
  have hlo : 1800 ≤ exp (15 / 2) := by rw [h75]; nlinarith
  have ht : 15 / 2 ≤ log s := by
    rw [le_log_iff_exp_le hs0]
    linarith
  set d := log s - 15 / 2 with hd
  have hd0 : 0 ≤ d := by linarith
  have hse : s = exp (15 / 2) * exp d := by
    rw [← exp_add, show 15 / 2 + d = log s by rw [hd]; ring, exp_log hs0]
  have hq := quadratic_le_exp_of_nonneg hd0
  have hlog : log s = 15 / 2 + d := by rw [hd]; ring
  rw [hlog, hse]
  have : 1800 * (1 + d + d ^ 2 / 2) ≤ exp (15 / 2) * exp d :=
    mul_le_mul hlo hq (by positivity) (by positivity)
  nlinarith

/-! ## The parameters -/

/-- `coth v = 33` and `v coth v - log(2 sinh v) = 16 log(17/16) + log 17` at
`v = (1/2) log(17/16)`. -/
lemma coth_valuesQ :
    cosh (log (17 / 16) / 2) / sinh (log (17 / 16) / 2) = 33 ∧
      log (17 / 16) / 2 * (cosh (log (17 / 16) / 2) / sinh (log (17 / 16) / 2)) -
        log (2 * sinh (log (17 / 16) / 2)) = 16 * log (17 / 16) + log 17 := by
  set v := log (17 / 16) / 2 with hv
  have he0 : 0 < exp v := exp_pos v
  have hee : exp v * exp v = 17 / 16 := by
    rw [← exp_add, show v + v = log (17 / 16) by rw [hv]; ring, exp_log (by norm_num)]
  have hsinh : sinh v = (exp v * exp v - 1) / (2 * exp v) := by
    rw [sinh_eq, exp_neg]
    field_simp
  have hcosh : cosh v = (exp v * exp v + 1) / (2 * exp v) := by
    rw [cosh_eq, exp_neg]
    field_simp
  have hcoth : cosh v / sinh v = 33 := by
    rw [hcosh, hsinh, hee]
    field_simp
    norm_num
  refine ⟨hcoth, ?_⟩
  have h2s : 2 * sinh v = (16 * exp v)⁻¹ := by
    rw [hsinh, hee]
    field_simp
    norm_num
  have hl16 : log 16 = log 17 - log (17 / 16) := by
    rw [log_div (by norm_num) (by norm_num)]
    ring
  rw [hcoth, h2s, log_inv, log_mul (by norm_num) he0.ne', log_exp, hl16, hv]
  ring

/-- The parameters of the note for `L ≥ 10^10`, with `s = √(L/3000)`. -/
structure Params (L : ℝ) where
  s : ℝ
  hs2 : s ^ 2 = L / 3000
  hs : 1825 ≤ s

lemma params_exists {L : ℝ} (hL : 10 ^ 10 ≤ L) : Nonempty (Params L) := by
  refine ⟨⟨√(L / 3000), sq_sqrt (by positivity), ?_⟩⟩
  rw [le_sqrt (by norm_num) (by positivity)]
  linarith

end QRHTail

/-- The integral of Lemma 4.1 under QRH, bounded by Proposition 2.6:
`∫_{t₀}^{T+σ} ((T+σ)² - t²)/(T²t) |ζ(σ+it)|^{-1} dt ≤ 4 e^{R(t₀)+S} T^κ/κ`. -/
lemma integral_segment_le_Q (h26 : QRH.proposition_2_6_pos) (hQ : QuasiRH (7 / 8)) {N δ T S : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 16) (hT : exp 10 ≤ T)
    (hS : ∀ t, dirichletXQ N δ t ≤ S) (hκ0 : 0 < kappaQ N δ) (hκ1 : kappaQ N δ ≤ 1) :
    ∫ t in exp 2..T + (7 / 8 + δ), ((T + (7 / 8 + δ)) ^ 2 - t ^ 2) / (T ^ 2 * t) /
        ‖riemannZeta (((7 / 8 + δ : ℝ) : ℂ) + t * I)‖ ≤
      4 * exp (remainderRQ N δ (exp 2) + S) * T ^ kappaQ N δ / kappaQ N δ := by
  set σ := 7 / 8 + δ with hσ
  set κ := kappaQ N δ with hκ
  set C := exp (remainderRQ N δ (exp 2) + S) with hC
  have hT3 : 3 ≤ T := by
    have := add_one_le_exp (10 : ℝ)
    linarith
  have hT0 : 0 < T := by linarith
  have ht₀pos : 0 < exp 2 := exp_pos _
  have ht₀1 : 1 ≤ exp 2 := one_le_exp (by norm_num)
  have ht₀T : exp 2 ≤ T + σ := by
    have := exp_le_exp.2 (show (2 : ℝ) ≤ 10 by norm_num)
    linarith
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 15 / 16 := by linarith
  have hC0 : 0 < C := exp_pos _
  rw [intervalIntegral.integral_of_le ht₀T]
  have hgint : IntegrableOn (fun t ↦ 2 * C * t ^ (κ - 1)) (Ioc (exp 2) (T + σ)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := exp 2) (b := T + σ)
      (r := κ - 1) (by linarith)).const_mul (2 * C)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀T).1 this
  have hle : ∫ t in Ioc (exp 2) (T + σ), ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
      ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ ∫ t in Ioc (exp 2) (T + σ), 2 * C * t ^ (κ - 1) := by
    refine integral_mono_of_nonneg ?_ hgint ?_
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans ht₀pos ht.1
      have : t ^ 2 ≤ (T + σ) ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
      have : 0 ≤ (T + σ) ^ 2 - t ^ 2 := by linarith
      simp only [Pi.zero_apply]
      positivity
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans ht₀pos ht.1
      have ht1 : exp 2 ≤ t := ht.1.le
      -- `1/|ζ| ≤ t^κ C`
      have hz := QRH.inv_norm_zeta_le_Q h26 hQ hN hδ ht0
      have hcast : ((σ : ℝ) : ℂ) + t * I = 7 / 8 + δ + t * I := by rw [hσ]; push_cast; ring
      rw [← hcast] at hz
      have hpow : ((t + 1 / 2) / (2 * π)) ^ κ ≤ t ^ κ := by
        refine rpow_le_rpow (by positivity) ?_ hκ0.le
        rw [div_le_iff₀ (by positivity)]
        nlinarith [pi_gt_three]
      have hR : exp (remainderRQ N δ t) ≤ exp (remainderRQ N δ (exp 2)) :=
        exp_le_exp.2 (QRH.remainderRQ_antitoneOn hN hδ (mem_Ioi.2 ht₀pos) (mem_Ioi.2 ht0) ht1)
      have hX : exp (dirichletXQ N δ t) ≤ exp S := exp_le_exp.2 (hS t)
      have hz' : 1 / ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ t ^ κ * C := by
        rw [hC, exp_add]
        calc 1 / ‖riemannZeta ((σ : ℂ) + t * I)‖
            ≤ ((t + 1 / 2) / (2 * π)) ^ κ * exp (remainderRQ N δ t) *
                exp (dirichletXQ N δ t) := hz
          _ ≤ t ^ κ * exp (remainderRQ N δ (exp 2)) * exp S := by gcongr
          _ = t ^ κ * (exp (remainderRQ N δ (exp 2)) * exp S) := by ring
      have hsq : t ^ 2 ≤ (T + σ) ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
      have ha0 : 0 ≤ ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) := by
        have : 0 ≤ (T + σ) ^ 2 - t ^ 2 := by linarith
        positivity
      have ha : ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) ≤ 2 / t := by
        rw [div_le_div_iff₀ (by positivity) ht0]
        have hTσ : (T + σ) ^ 2 ≤ 2 * T ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hTσ ht0.le, mul_nonneg (sq_nonneg t) ht0.le]
      have hinv0 : 0 ≤ 1 / ‖riemannZeta ((σ : ℂ) + t * I)‖ := by positivity
      calc ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta ((σ : ℂ) + t * I)‖
          = ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) * (1 / ‖riemannZeta ((σ : ℂ) + t * I)‖) := by
            ring
        _ ≤ 2 / t * (t ^ κ * C) := mul_le_mul ha hz' hinv0 (by positivity)
        _ = 2 * C * t ^ (κ - 1) := by
            rw [rpow_sub_one ht0.ne']
            ring
  refine hle.trans ?_
  have hint : ∫ t in Ioc (exp 2) (T + σ), 2 * C * t ^ (κ - 1) =
      2 * C * (((T + σ) ^ κ - exp 2 ^ κ) / κ) := by
    rw [← intervalIntegral.integral_of_le ht₀T, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel]
  rw [hint]
  have h1 : (T + σ) ^ κ ≤ 2 * T ^ κ := by
    calc (T + σ) ^ κ ≤ (2 * T) ^ κ := rpow_le_rpow (by positivity) (by linarith) hκ0.le
      _ = 2 ^ κ * T ^ κ := mul_rpow (by norm_num) hT0.le
      _ ≤ 2 ^ (1 : ℝ) * T ^ κ :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hκ1)
            (by positivity)
      _ = 2 * T ^ κ := by rw [rpow_one]
  have h2 : 0 ≤ exp 2 ^ κ := by positivity
  rw [mul_div_assoc]
  calc 2 * C * (((T + σ) ^ κ - exp 2 ^ κ) / κ) ≤ 2 * C * ((2 * T ^ κ) / κ) := by
        gcongr
        linarith
    _ = 4 * C * (T ^ κ / κ) := by ring


/-! ## The parameters for `L ≥ 10^10` -/

/-- `u = 16/17` for `N^{-δ}`, `δ = log(17/16)/D`, `log N = D`. -/
lemma rpow_neg_delta_eqQ {D N δ : ℝ} (hD : 0 < D) (hN0 : 0 < N) (hND : log N = D)
    (hδ : δ = log (17 / 16) / D) : N ^ (-δ) = 16 / 17 := by
  rw [rpow_def_of_pos hN0, hND, hδ, show D * -(log (17 / 16) / D) = -log (17 / 16) by field_simp,
    exp_neg, exp_log (by norm_num)]
  norm_num

lemma kappa_eq_ofQ {D N δ : ℝ} (hND : log N = D) (hu : N ^ (-δ) = 16 / 17) :
    kappa N δ = log 17 / D := by
  unfold kappa
  rw [hu, hND]
  norm_num

/-- `J₀ = 64/D`, `J₁ = 4α/D²` and `J_{1/2} ≤ (J₀ + J₁)/2` for `δ = log(17/16)/D`,
`α = 16 log(17/16) + log 17`. -/
lemma weightJ_valuesQ {N δ D : ℝ} (hN : 1 < N) (hND : log N = D) (hD : 0 < D)
    (hδ : δ = log (17 / 16) / D) :
    weightJ N δ 0 = 64 / D ∧ weightJ N δ 1 = 4 * (16 * log (17 / 16) + log 17) / D ^ 2 ∧
      weightJ N δ (1 / 2) ≤ (64 / D + 4 * (16 * log (17 / 16) + log 17) / D ^ 2) / 2 := by
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (log_pos (by norm_num)) hD
  obtain ⟨h0, h1, hh⟩ := proof_weightJ_closed N δ hN hδ0
  have hv : δ * D / 2 = log (17 / 16) / 2 := by rw [hδ]; field_simp
  obtain ⟨hc, hc1⟩ := QRHTail.coth_valuesQ
  simp only [hND] at h0 h1
  rw [hv] at h0 h1
  rw [hc] at h0
  rw [hc1] at h1
  have e0 : weightJ N δ 0 = 64 / D := by rw [h0]; ring
  have e1 : weightJ N δ 1 = 4 * (16 * log (17 / 16) + log 17) / D ^ 2 := by rw [h1]; ring
  refine ⟨e0, e1, hh.trans ?_⟩
  rw [e0, e1]
  have hα : 0 ≤ 16 * log (17 / 16) + log 17 := by
    have := log_pos (show (1 : ℝ) < 17 / 16 by norm_num)
    have := log_pos (show (1 : ℝ) < 17 by norm_num)
    positivity
  have ha : 0 ≤ 64 / D := by positivity
  have hb : 0 ≤ 4 * (16 * log (17 / 16) + log 17) / D ^ 2 := by positivity
  calc √(64 / D * (4 * (16 * log (17 / 16) + log 17) / D ^ 2))
      ≤ √(((64 / D + 4 * (16 * log (17 / 16) + log 17) / D ^ 2) / 2) ^ 2) :=
        sqrt_le_sqrt (by nlinarith [sq_nonneg (64 / D - 4 * (16 * log (17 / 16) + log 17) / D ^ 2)])
    _ = (64 / D + 4 * (16 * log (17 / 16) + log 17) / D ^ 2) / 2 := sqrt_sq (by positivity)

/-- `R*(t₀) ≤ 2 + 0.000188 y`, `y = L/D²`, when `e^{D/16} = s`, `s² = L/3000`, `D ≥ 120`. -/
lemma remainderRQ_le_of {N δ D L s : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hND : log N = D)
    (hD : 120 ≤ D) (hs : 1 ≤ s) (he : exp (D / 16) = s) (hs2 : s ^ 2 = L / 3000)
    (hδdef : δ = log (17 / 16) / D) :
    remainderRQ N δ (exp 2) ≤ 2 + 0.000188 * (L / D ^ 2) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨hJ0, hJ1, hJh⟩ := weightJ_valuesQ hN hND hD0 hδdef
  have hα := QRHTail.alpha_le
  have hα0 : 0 ≤ 16 * log (17 / 16) + log 17 := by
    have := log_pos (show (1 : ℝ) < 17 / 16 by norm_num)
    have := log_pos (show (1 : ℝ) < 17 by norm_num)
    positivity
  have hδ' : δ ≤ δ + 3 / 4 := by linarith
  have hJh' := weightJ_le_of_le hN hδ hδ' (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hJ1' := weightJ_le_of_le hN hδ hδ' (by norm_num : (0 : ℝ) ≤ 1)
  have hJh0 := weightJ_nonneg N hδ.le (1 / 2)
  have hJh0' := weightJ_nonneg N (by linarith : (0 : ℝ) ≤ δ + 3 / 4) (1 / 2)
  have hJ10' := weightJ_nonneg N (by linarith : (0 : ℝ) ≤ δ + 3 / 4) 1
  have hκ0 := QRH.kappaQ_nonneg hN hδ
  have hu : N ^ (-δ) = 16 / 17 := rpow_neg_delta_eqQ hD0 (by linarith) hND hδdef
  have hκ1 : kappaQ N δ ≤ log 17 / D := by
    unfold kappaQ
    rw [kappa_eq_ofQ hND hu]
    have := kappa_le_of_le hN hδ hδ'
    rw [kappa_eq_ofQ hND hu] at this
    linarith
  have hl17 := QRHTail.log_17_bounds
  have hκs : kappaQ N δ ≤ 0.03 := by
    refine hκ1.trans ?_
    rw [div_le_iff₀ hD0]
    linarith [hl17.2]
  unfold remainderRQ
  rw [hND]
  have hsq : 1 ≤ √(2 * exp 2 + 1) := by
    rw [le_sqrt' one_pos]
    have := exp_pos 2
    linarith
  -- the first term
  have t1 : (weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 + 0.675 * kappaQ N δ) /
      √(2 * exp 2 + 1) ≤ 1 := by
    have h1 : 64 / D ≤ 64 / 120 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
    have h2 : 4 * (16 * log (17 / 16) + log 17) / D ^ 2 ≤ 4 * 3.8033 / 120 ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hα, hD, hα0]
    have hnum : weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 + 0.675 * kappaQ N δ ≤
        1 := by
      linarith only [hJh', hJh, h1, h2, hκs]
    exact (div_le_self (by positivity) hsq).trans hnum
  -- the second term
  have hcosh : cosh (D / 16) ^ 2 ≤ (s ^ 2 + 3) / 4 := by
    rw [cosh_eq, ← he]
    have h2 : exp (D / 16) * exp (-(D / 16)) = 1 := by rw [← exp_add]; simp
    have h3 : exp (-(D / 16)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h4 : 0 < exp (-(D / 16)) := exp_pos _
    nlinarith [mul_le_mul h3 h3 h4.le zero_le_one]
  have hexp2 : exp 2 ^ 2 = exp 4 := by rw [← exp_nat_mul]; norm_num
  have h4 := exp_four_gt
  have t2 : 4 * cosh (D / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) / exp 2 ^ 2 ≤
      1 + 0.000188 * (L / D ^ 2) := by
    rw [hexp2]
    have hJsum : weightJ N δ 1 + weightJ N (δ + 3 / 4) 1 ≤
        2 * (4 * (16 * log (17 / 16) + log 17) / D ^ 2) := by linarith
    have hJ0' : 0 ≤ weightJ N δ 1 + weightJ N (δ + 3 / 4) 1 := by
      have := weightJ_nonneg N hδ.le 1
      linarith
    have e1 : 4 * cosh (D / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) / exp 4 ≤
        4 * ((s ^ 2 + 3) / 4) * (2 * (4 * 3.8033 / D ^ 2)) / exp 4 := by
      apply div_le_div_of_nonneg_right _ (exp_pos 4).le
      have h5 : 2 * (4 * (16 * log (17 / 16) + log 17) / D ^ 2) ≤ 2 * (4 * 3.8033 / D ^ 2) := by
        gcongr
      have hc0 : 0 ≤ cosh (D / 16) ^ 2 := sq_nonneg _
      calc 4 * cosh (D / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1)
          ≤ 4 * ((s ^ 2 + 3) / 4) * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) := by gcongr
        _ ≤ 4 * ((s ^ 2 + 3) / 4) * (2 * (4 * 3.8033 / D ^ 2)) := by
            gcongr
            linarith
    have e2 : 4 * ((s ^ 2 + 3) / 4) * (2 * (4 * 3.8033 / D ^ 2)) / exp 4 =
        8 * 3.8033 / (3000 * exp 4) * (L / D ^ 2) + 3 * 8 * 3.8033 / (D ^ 2 * exp 4) := by
      rw [show s ^ 2 = L / 3000 from hs2]
      field_simp
      ring
    have e3 : 3 * 8 * 3.8033 / (D ^ 2 * exp 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hD2 : 14400 ≤ D ^ 2 := by nlinarith only [hD]
      nlinarith only [hD2, h4]
    have e4 : 8 * 3.8033 / (3000 * exp 4) ≤ 0.000188 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [h4]
    have hy0 : 0 ≤ L / D ^ 2 := by
      have : 0 ≤ L := by nlinarith only [hs2, sq_nonneg s]
      positivity
    linarith only [e1, e2, e3, mul_le_mul_of_nonneg_right e4 hy0]
  linarith

/-- The bound for `∑ a*_n` for these parameters: `S ≤ 390 + 23.98 s + 0.2248 y`. -/
lemma sum_rhs_leQ {N δ D L s : ℝ} (hN : N = s ^ 16) (hs : 1825 ≤ s) (hND : log N = D)
    (hD : 120 ≤ D) (hs2 : s ^ 2 = L / 3000) (hu : N ^ (-δ) = 16 / 17) (hδ : 0 < δ) :
    1.03883 * (√2 / 2 / log 2 *
          (1 / (1 - N ^ (-δ)) ^ 2 + 1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) +
        512 / 3 * (N ^ (-δ) / (1 - N ^ (-δ)) * log (1 / N ^ (-δ)) +
          log (1 / (1 - N ^ (-δ)))) * N ^ (1 / 8 : ℝ) / log N ^ 2 +
        16 / log 2 * (N ^ (1 / 16 : ℝ) / (1 - N ^ (-(1 / 16) : ℝ)) ^ 2) +
        1.5 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) ≤
      390 + 23.98 * s + 0.2248 * (L / D ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hN0 : 0 < N := by rw [hN]; positivity
  have hD0 : 0 < D := by linarith
  -- `N^{1/8} = s²`, `N^{1/16} = s`, `N^{-1/16} = 1/s`, `ū ≤ 1/2`
  have h8 : N ^ (1 / 8 : ℝ) = s ^ 2 := by
    rw [hN, ← rpow_natCast, ← rpow_mul hs0.le]
    norm_num
  have h16 : N ^ (1 / 16 : ℝ) = s := by
    rw [hN, ← rpow_natCast, ← rpow_mul hs0.le]
    norm_num
  have h16' : N ^ (-(1 / 16) : ℝ) = 1 / s := by
    rw [rpow_neg hN0.le, h16, one_div]
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact one_le_pow₀ (by linarith)
  have hub : N ^ (-(δ + 3 / 4)) ≤ 1 / 2 := by
    have hex : -(δ + 3 / 4) ≤ (-(1 / 16) : ℝ) := by linarith
    have h1 : N ^ (-(δ + 3 / 4)) ≤ N ^ (-(1 / 16) : ℝ) := rpow_le_rpow_of_exponent_le hN1 hex
    rw [h16'] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ hs0 (by norm_num)]
    linarith
  have hub0 : 0 ≤ N ^ (-(δ + 3 / 4)) := by positivity
  have hb : 1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have hα : (16 / 17 : ℝ) / (1 - 16 / 17) * log (1 / (16 / 17)) + log (1 / (1 - 16 / 17)) =
      16 * log (17 / 16) + log 17 := by
    norm_num
  rw [hu, hα, h8, h16, h16', hND]
  have hl2 := log_two_gt_d9
  have hs2' : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hα3 := QRHTail.alpha_le
  have hα0 : 0 ≤ 16 * log (17 / 16) + log 17 := by
    have := log_pos (show (1 : ℝ) < 17 / 16 by norm_num)
    have := log_pos (show (1 : ℝ) < 17 by norm_num)
    positivity
  -- the four terms
  have t1 : √2 / 2 / log 2 * (1 / (1 - 16 / 17) ^ 2 + 1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) ≤ 299 := by
    have hc : √2 / 2 / log 2 ≤ 1.0203 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hl2, hs2']
    have h289 : (1 : ℝ) / (1 - 16 / 17) ^ 2 = 289 := by norm_num
    rw [h289]
    have hc0 : 0 ≤ √2 / 2 / log 2 := by positivity
    have hb0 : 0 ≤ 1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2 := by positivity
    nlinarith only [hc, hc0, hb, hb0]
  have t2 : 512 / 3 * (16 * log (17 / 16) + log 17) * s ^ 2 / D ^ 2 ≤
      0.21637 * (L / D ^ 2) := by
    rw [hs2]
    have hy : 0 ≤ L / D ^ 2 := by
      have : 0 ≤ L := by nlinarith
      positivity
    have e : 512 / 3 * (16 * log (17 / 16) + log 17) * (L / 3000) / D ^ 2 =
        512 / 9000 * (16 * log (17 / 16) + log 17) * (L / D ^ 2) := by ring
    rw [e]
    have hk : 512 / 9000 * (16 * log (17 / 16) + log 17) ≤ 0.21637 := by linarith only [hα3]
    nlinarith only [hk, hy]
  have t3 : 16 / log 2 * (s / (1 - 1 / s) ^ 2) ≤ 23.0834 * s + 70 := by
    have hls : 16 / log 2 ≤ 23.0834 := by
      rw [div_le_iff₀ (by linarith)]
      linarith only [hl2]
    have hi : 1 / s ≤ 1 / 1825 := one_div_le_one_div_of_le (by norm_num) hs
    have hi0 : 0 < 1 / s := by positivity
    have hq : s / (1 - 1 / s) ^ 2 ≤ s + 3 := by
      have hpos : 0 < (1 - 1 / s) ^ 2 := by nlinarith only [hi, hi0]
      rw [div_le_iff₀ hpos]
      have e : s * (1 / s) = 1 := by field_simp
      nlinarith only [e, hi, hi0, hs]
    have h0 : 0 ≤ s / (1 - 1 / s) ^ 2 := by positivity
    calc 16 / log 2 * (s / (1 - 1 / s) ^ 2) ≤ 23.0834 * (s + 3) :=
          mul_le_mul hls hq h0 (by norm_num)
      _ ≤ 23.0834 * s + 70 := by linarith
  have t4 : 1.5 / (1 - N ^ (-(δ + 3 / 4))) ^ 2 ≤ 6 := by
    have : 1.5 / (1 - N ^ (-(δ + 3 / 4))) ^ 2 = 1.5 * (1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) := by
      ring
    rw [this]
    linarith only [hb]
  have hy : 0 ≤ L / D ^ 2 := by
    have : 0 ≤ L := by nlinarith only [hs2, sq_nonneg s]
    positivity
  linarith only [t1, t2, t3, t4, hs0, hy]

/-! ## The other comparisons -/

/-- The factor `K'` of Lemma 4.1 lies in `[0, 1]` (for `7/8 < σ < 1`). -/
lemma tail_K {L σ T : ℝ} (hL : 100 ≤ L) (hσ : 7 / 8 < σ) (hσ' : σ < 1) (hT : 100 ≤ T) :
    0 ≤ 2 * (1 + 1 / L) * (1 + 1 / L - σ) / (π * √(1 - (1 + 1 / L) ^ 2 / T ^ 2)) ∧
      2 * (1 + 1 / L) * (1 + 1 / L - σ) / (π * √(1 - (1 + 1 / L) ^ 2 / T ^ 2)) ≤ 1 := by
  have hL0 : 0 < L := by linarith
  have hc1 : 1 ≤ 1 + 1 / L := by
    have : 0 ≤ 1 / L := by positivity
    linarith
  have hc2 : 1 + 1 / L ≤ 1.01 := by
    have : 1 / L ≤ 0.01 := by rw [div_le_iff₀ hL0]; linarith
    linarith
  have hq : 1 / 4 ≤ 1 - (1 + 1 / L) ^ 2 / T ^ 2 := by
    have : (1 + 1 / L) ^ 2 / T ^ 2 ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hs : 1 / 2 ≤ √(1 - (1 + 1 / L) ^ 2 / T ^ 2) := by
    rw [le_sqrt (by norm_num) (by linarith)]
    linarith
  have hden : 3 / 2 ≤ π * √(1 - (1 + 1 / L) ^ 2 / T ^ 2) := by
    nlinarith [pi_gt_three]
  constructor
  · have : 0 ≤ 1 + 1 / L - σ := by linarith
    positivity
  · rw [div_le_one (by linarith)]
    nlinarith

/-- `log L ≤ L/1000` for `L ≥ 10^10`. -/
lemma log_le_div {L : ℝ} (hL : 10 ^ 10 ≤ L) : log L ≤ L / 1000 := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hsL : (10 : ℝ) ^ 5 ≤ √L := by
    rw [le_sqrt (by norm_num) hL0.le]
    calc ((10 : ℝ) ^ 5) ^ 2 = 10 ^ 10 := by norm_num
      _ ≤ L := hL
  have hsq : √L * √L = L := mul_self_sqrt hL0.le
  have h1 : log L = 2 * log √L := by
    rw [Real.log_sqrt hL0.le]
    ring
  have h2 := log_le_sub_one_of_pos (sqrt_pos.2 hL0)
  nlinarith only [h1, h2, hsq, hsL]

/-- The factor `η` of Lemma 4.1 is at most `e^{-6}`. -/
lemma tail_eta {L τ : ℝ} (hL : 10 ^ 10 ≤ L) (hτ_lo : 0.12 * L ≤ τ) (hτ_hi : τ ≤ 3 + L / 8) :
    (1 + 1 / L) * L * log (2 * exp τ / (1 + 1 / L)) / (π * exp τ) ≤ exp (-6) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hc1 : 1 ≤ 1 + 1 / L := by
    have : 0 ≤ 1 / L := by positivity
    linarith
  have hc2 : 1 + 1 / L ≤ 2 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith
    linarith
  have hT1 : 1 ≤ exp τ := one_le_exp (by linarith)
  have hlog0 : 0 ≤ log (2 * exp τ / (1 + 1 / L)) :=
    log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hlogT : log (2 * exp τ / (1 + 1 / L)) ≤ L := by
    calc log (2 * exp τ / (1 + 1 / L)) ≤ log (2 * exp τ) :=
          log_le_log (by positivity) (div_le_self (by positivity) hc1)
      _ = log 2 + τ := by rw [log_mul (by norm_num) (exp_pos τ).ne', log_exp]
      _ ≤ L := by have := log_two_lt; linarith
  have hnum : (1 + 1 / L) * L * log (2 * exp τ / (1 + 1 / L)) ≤ 2 * L * L := by
    have h1 : (1 + 1 / L) * L ≤ 2 * L := mul_le_mul_of_nonneg_right hc2 hL0.le
    exact mul_le_mul h1 hlogT hlog0 (by positivity)
  have hLL : L * L = exp (2 * log L) := by
    rw [show 2 * log L = log L + log L by ring, exp_add, exp_log hL0]
  have hll := log_le_div hL
  calc (1 + 1 / L) * L * log (2 * exp τ / (1 + 1 / L)) / (π * exp τ)
      ≤ 2 * L * L / (π * exp τ) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 / π * (L * L / exp τ) := by field_simp
    _ ≤ 1 * (L * L / exp τ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one pi_pos]
        linarith [pi_gt_three]
    _ = exp (2 * log L - τ) := by rw [one_mul, hLL, exp_sub]
    _ ≤ exp (-6) := exp_le_exp.2 (by linarith)

/-- The term of Lemma 4.1 with the integral over the segment, for `κ* ≥ log 17/(2D)`. -/
lemma tail_fourth {L x σ T τ D Q I₀ B κ : ℝ} (hxσ : x ^ σ = exp (σ * L)) (hT : T = exp τ)
    (hD : 2 ≤ D) (hκ : log 17 / (2 * D) ≤ κ)
    (hI : I₀ ≤ 4 * exp Q * T ^ κ / κ)
    (hE : D + σ * L + Q + κ * τ ≤ B) :
    x ^ σ / π * I₀ ≤ exp B := by
  have hD0 : 0 < D := by linarith
  have hl17 := QRHTail.log_17_bounds
  have hκ0 : 0 < κ := lt_of_lt_of_le (by have := hl17.1; positivity) hκ
  have hxσ0 : 0 ≤ x ^ σ / π := by rw [hxσ]; positivity
  have hTκ : T ^ κ = exp (κ * τ) := by rw [hT, ← exp_mul, mul_comm]
  have hc : 4 / (π * κ) ≤ exp D := by
    have h1 : 4 / (π * κ) ≤ 2 * D := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : log 17 / (2 * D) * (2 * D) = log 17 := by field_simp
      have h3 : π * (log 17 / (2 * D)) * (2 * D) ≤ π * κ * (2 * D) := by gcongr
      nlinarith [pi_gt_three, hl17.1]
    exact h1.trans (two_mul_le_exp hD0.le)
  calc x ^ σ / π * I₀ ≤ x ^ σ / π * (4 * exp Q * T ^ κ / κ) :=
        mul_le_mul_of_nonneg_left hI hxσ0
    _ = 4 / (π * κ) * (exp (σ * L) * exp Q * exp (κ * τ)) := by
        rw [hxσ, hTκ]
        field_simp
    _ ≤ exp D * (exp (σ * L) * exp Q * exp (κ * τ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = exp (D + σ * L + Q + κ * τ) := by rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
    _ ≤ exp B := exp_le_exp.2 hE

/-- `7.5 ≤ log s` for `s ≥ 1825`. -/
lemma seven_half_le_log {s : ℝ} (hs : 1825 ≤ s) : 7.5 ≤ log s := by
  have hs0 : 0 < s := by linarith
  have h75 : exp (15 / 2) = exp 7 * exp (1 / 2) := by rw [← exp_add]; norm_num
  have hh := QRHTail.exp_half_bounds
  have h7 := QRHTail.exp_seven_lt
  have hup : exp (15 / 2) ≤ 1825 := by
    rw [h75]
    nlinarith only [hh.2, h7, exp_pos (1 / 2 : ℝ), exp_pos (7 : ℝ)]
  rw [show (7.5 : ℝ) = 15 / 2 by norm_num, le_log_iff_exp_le hs0]
  linarith

/-- `κ(N, δ̄)` is tiny: `κ(N, δ + 3/4) ≤ 2 s^{-12}/D` for `N = s^{16}`, `log N = D`. -/
lemma kappa_bar_le {N δ D s : ℝ} (hN : N = s ^ 16) (hs : 2 ≤ s) (hND : log N = D) (hD : 0 < D)
    (hδ : 0 < δ) : kappa N (δ + 3 / 4) ≤ 2 * (s ^ 12)⁻¹ / D := by
  have hs0 : 0 < s := by linarith
  have hN0 : 0 < N := by rw [hN]; positivity
  have hN1 : 1 ≤ N := by rw [hN]; exact one_le_pow₀ (by linarith)
  set q := N ^ (-(δ + 3 / 4)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ (s ^ 12)⁻¹ := by
    have h1 : q ≤ N ^ (-(3 / 4) : ℝ) := rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : N ^ (-(3 / 4) : ℝ) = (s ^ 12)⁻¹ := by
      rw [rpow_neg hN0.le, hN, ← rpow_natCast, ← rpow_mul hs0.le, ← rpow_natCast]
      norm_num
    rwa [h2] at h1
  have hs12 : (s ^ 12)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ s ^ 12 := by
      calc (2 : ℝ) ≤ s := hs
        _ ≤ s ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hqh : q ≤ 1 / 2 := hq1.trans hs12
  unfold kappa
  rw [hND, ← hq]
  apply div_le_div_of_nonneg_right _ hD.le
  have hl : log (1 / (1 - q)) ≤ 1 / (1 - q) - 1 := log_le_sub_one_of_pos (by
    have : 0 < 1 - q := by linarith
    positivity)
  have hne : 1 - q ≠ 0 := by linarith
  have e : 1 / (1 - q) - 1 = q / (1 - q) := by rw [div_sub_one hne]; ring
  have h2 : q / (1 - q) ≤ 2 * q := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Theorem 1.2, the bound for `log x ≥ 10^10`**, from Lemma 4.1 and Proposition 2.6 under
QRH(7/8) and the bound for `∑ a*_n` (with Rosser and Schoenfeld's `ψ(y) < 1.03883 y`). -/
theorem proof_theorem_1_2_tail (h41 : lemma_4_1_qrh) (h26 : QRH.proposition_2_6_pos)
    (hRS : Inputs.PsiBoundRS62) : theorem_1_2_tail := by
  intro hQRH x hx0 hx
  /- The parameters. -/
  obtain ⟨L, hLdef⟩ : ∃ L, L = log x := ⟨_, rfl⟩
  rw [← hLdef] at hx ⊢
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hx
  have hxL : x = exp L := by rw [hLdef, exp_log hx0]
  obtain ⟨⟨s, hs2, hs⟩⟩ := QRHTail.params_exists hx
  have hs0 : 0 < s := by linarith only [hs]
  have hlogs := QRHTail.log_sq_le hs
  have hlogs75 := seven_half_le_log hs
  have hlogs0 : 0 < log s := by linarith only [hlogs75]
  have hlogs200 : log s ≤ s / 200 := by
    by_contra hc
    push Not at hc
    nlinarith only [hc, hlogs, hs]
  have hLs : L = 3000 * s ^ 2 := by linarith only [hs2]
  obtain ⟨D, hDdef⟩ : ∃ D, D = 16 * log s := ⟨_, rfl⟩
  have hD120 : 120 ≤ D := by rw [hDdef]; linarith only [hlogs75]
  have hD0 : 0 < D := by linarith only [hD120]
  have hDs : D ≤ 0.08 * s := by rw [hDdef]; linarith only [hlogs200]
  have hlogL : log L - log 3000 = 2 * log s := by
    rw [← log_div hL0.ne' (by norm_num), ← hs2, log_pow]
    push_cast
    ring
  obtain ⟨N, hNdef⟩ : ∃ N, N = s ^ 16 := ⟨_, rfl⟩
  have hND : log N = D := by rw [hNdef, log_pow, hDdef]; push_cast; ring
  have hN0 : 0 < N := by rw [hNdef]; positivity
  have hN4 : 4 ≤ N := by
    rw [hNdef]
    calc (4 : ℝ) ≤ s := by linarith only [hs]
      _ ≤ s ^ 16 := le_self_pow₀ (by linarith only [hs]) (by norm_num)
  have hN1 : 1 < N := by linarith only [hN4]
  have hl1716 := QRHTail.log_17_16_bounds
  have hl17 := QRHTail.log_17_bounds
  have hV := QRHTail.constV_bounds
  have hlV := QRHTail.log_17_mul_V
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = log (17 / 16) / D := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos (by linarith only [hl1716.1]) hD0
  have hδ16 : δ ≤ 1 / 16 := by
    rw [hδdef, div_le_iff₀ hD0]; linarith only [hl1716.2, hD120]
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = 7 / 8 + δ := ⟨_, rfl⟩
  have hu : N ^ (-δ) = 16 / 17 := rpow_neg_delta_eqQ hD0 hN0 hND hδdef
  -- `κ*`
  have hκ1eq : kappa N δ = log 17 / D := kappa_eq_ofQ hND hu
  have hκbar0 := kappa_nonneg hN1 (show 0 < δ + 3 / 4 by linarith only [hδ0])
  have hκbar := kappa_bar_le hNdef (by linarith only [hs]) hND hD0 hδ0
  have hκlo : log 17 / (2 * D) ≤ kappaQ N δ := by
    unfold kappaQ
    rw [hκ1eq]
    have : log 17 / (2 * D) = log 17 / D / 2 := by field_simp
    rw [this]
    linarith only [hκbar0]
  have hκhi : kappaQ N δ ≤ log 17 / D := by
    unfold kappaQ
    rw [hκ1eq]
    have := kappa_le_of_le hN1 hδ0 (show δ ≤ δ + 3 / 4 by linarith only)
    rw [hκ1eq] at this
    linarith only [this, hκbar0]
  have hκ0 : 0 < kappaQ N δ :=
    lt_of_lt_of_le (div_pos (by linarith only [hl17.1]) (by linarith only [hD0])) hκlo
  have hκs : kappaQ N δ ≤ 0.024 := by
    refine hκhi.trans ?_
    rw [div_le_iff₀ hD0]; linarith only [hl17.2, hD120]
  have hκ_eq : kappaQ N δ = log 17 / (2 * D) + kappa N (δ + 3 / 4) / 2 := by
    unfold kappaQ
    rw [hκ1eq]
    field_simp
  /- `y = L/D²`, `z = L/D`. -/
  obtain ⟨y, hydef⟩ : ∃ y, y = L / D ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z, z = L / D := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hz0 : 0 ≤ z := by rw [hzdef]; positivity
  have hzy : z = y * D := by rw [hzdef, hydef]; field_simp
  have hy290 : 290 * s ≤ y := by
    rw [hydef, le_div_iff₀ (by positivity), hLs, hDdef]
    nlinarith only [hlogs, hs0, hlogs0]
  have hyL : y ≤ L / 14400 := by
    rw [hydef]
    apply div_le_div_of_nonneg_left hL0.le (by norm_num)
    nlinarith only [hD120]
  have hzL : z ≤ L / 120 := by
    rw [hzdef]
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) hD120
  have hzs : 37000 * s ≤ z := by
    rw [hzdef, le_div_iff₀ hD0, hLs]
    nlinarith only [hDs, hs0]
  have hsL : s ≤ L / 5000000 := by
    rw [hLs]
    nlinarith only [hs, hs0]
  have hlogL' := log_le_div hx
  /- `S` and `R*(t₀)`. -/
  obtain ⟨hX42, hsum42⟩ := sum_coeffAQ_le hRS hN4 hδ0 hδ16
  obtain ⟨S, hSdef⟩ : ∃ S, S = 390 + 23.98 * s + 0.2248 * y := ⟨_, rfl⟩
  have hXS : ∀ t, dirichletXQ N δ t ≤ S := fun t ↦ by
    have := sum_rhs_leQ hNdef hs hND hD120 hs2 hu hδ0
    rw [← hydef, ← hSdef] at this
    exact (hX42 t).trans (hsum42.trans this)
  have hexpD : exp (D / 16) = s := by
    rw [hDdef, show 16 * log s / 16 = log s by ring, exp_log hs0]
  have hR : remainderRQ N δ (exp 2) ≤ 2 + 0.000188 * y := by
    have := remainderRQ_le_of hN1 hδ0 hND hD120 (by linarith only [hs]) hexpD hs2 hδdef
    rwa [← hydef] at this
  have hR0 : 0 ≤ remainderRQ N δ (exp 2) := by
    unfold remainderRQ
    have := weightJ_nonneg N hδ0.le (1 / 2)
    have := weightJ_nonneg N (by linarith only [hδ0] : (0 : ℝ) ≤ δ + 3 / 4) (1 / 2)
    have := weightJ_nonneg N hδ0.le 1
    have := weightJ_nonneg N (by linarith only [hδ0] : (0 : ℝ) ≤ δ + 3 / 4) 1
    have := hκ0.le
    positivity
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = remainderRQ N δ (exp 2) + S := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; linarith only [hR0, hS0]
  have hQ : Q ≤ 392 + 23.98 * s + 0.225 * y := by
    rw [hQdef, hSdef]; linarith only [hR, hy0]
  /- `T = 8 x^{1/8} e^{-Vz}`. -/
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = log 8 + L / 8 - constV * z := ⟨_, rfl⟩
  have hl80 : 0 < log 8 := log_pos (by norm_num)
  have hl8 : log 8 = 3 * log 2 := log_eight_eq
  have hl2' := log_two_lt
  have hVz : constV * z ≤ 0.002 * L := by nlinarith only [hV.2, hzL, hz0]
  have hVz0 : 0 ≤ constV * z := mul_nonneg (by linarith only [hV.1]) hz0
  have hτ_lo : 0.12 * L ≤ τ := by rw [hτdef]; linarith only [hl80, hVz, hL0]
  have hτ_hi : τ ≤ 3 + L / 8 := by rw [hτdef]; linarith only [hl8, hl2', hVz0]
  have hτ0 : 0 ≤ τ := by linarith only [hτ_lo, hL0]
  have hκτ : kappaQ N δ * τ ≤ 0.003 * L + 0.1 := by nlinarith only [hκs, hτ_hi, hτ0, hκ0]
  have hκτ0 : 0 ≤ kappaQ N δ * τ := mul_nonneg hκ0.le hτ0
  obtain ⟨T, hTdef⟩ : ∃ T, T = exp τ := ⟨_, rfl⟩
  have hT10 : exp 10 ≤ T := by rw [hTdef]; exact exp_le_exp.2 (by linarith only [hτ_lo, hx])
  have hT100 : 100 ≤ T := by
    have := add_one_le_exp τ
    rw [hTdef]
    linarith only [this, hτ_lo, hx]
  have h4x : 4 * x / (3 * T) = exp (7 * L / 8 + constV * z) / 6 := by
    have e : exp L / exp τ = exp (7 * L / 8 + constV * z) / 8 := by
      rw [← exp_sub, show L - τ = (7 * L / 8 + constV * z) - log 8 by rw [hτdef]; ring, exp_sub,
        exp_log (by norm_num)]
    rw [hxL, hTdef]
    calc 4 * exp L / (3 * exp τ) = 4 / 3 * (exp L / exp τ) := by ring
      _ = exp (7 * L / 8 + constV * z) / 6 := by rw [e]; ring
  have hσL : σ * L = 7 * L / 8 + log (17 / 16) * z := by
    rw [hσdef, hδdef, hzdef]
    field_simp
  have hxσ : x ^ σ = exp (σ * L) := by rw [hxL, ← exp_mul, mul_comm]
  /- Lemma 4.1. -/
  have hxe : exp 1 ≤ x := by rw [hxL]; exact exp_le_exp.2 (by linarith only [hx])
  have hσ1 : 7 / 8 < σ := by rw [hσdef]; linarith only [hδ0]
  have hσ2 : σ < 1 := by rw [hσdef]; linarith only [hδ16]
  have hσδ : σ - 7 / 8 = δ := by rw [hσdef]; ring
  have h := h41 hQRH x σ T N S hxe hσ1 hσ2 hT10 hN1 (by rw [hσδ]; exact hXS)
  dsimp only at h
  rw [← hLdef, hσδ] at h
  /- The pieces. -/
  obtain ⟨hK0, hK1⟩ := tail_K (L := L) (by linarith only [hx]) hσ1 hσ2 hT100
  generalize hKdef : 2 * (1 + 1 / L) * (1 + 1 / L - σ) / (π * √(1 - (1 + 1 / L) ^ 2 / T ^ 2)) =
    K at h hK0 hK1
  have hM := prop43_M (κ := kappaQ N δ) (by linarith only [hκs]) hQ0
  rw [hQdef] at hM
  have hM0 : 0 ≤ max (16.34 : ℝ) ((1 + 1 / (2 * exp 2)) ^ (kappaQ N δ) *
      exp (remainderRQ N δ (exp 2) + S)) := le_max_of_le_left (by norm_num)
  generalize hMdef : max (16.34 : ℝ) ((1 + 1 / (2 * exp 2)) ^ (kappaQ N δ) *
      exp (remainderRQ N δ (exp 2) + S)) = M at h hM hM0
  rw [← hQdef] at hM
  have hη := tail_eta hx hτ_lo hτ_hi
  rw [← hTdef] at hη
  generalize hηdef : (1 + 1 / L) * L * log (2 * T / (1 + 1 / L)) / (π * T) = η at h hη
  have hI := integral_segment_le_Q h26 hQRH hN1 hδ0 hδ16 hT10 hXS hκ0 (by linarith only [hκs])
  rw [← hσdef, ← hQdef] at hI
  generalize hIdef : (∫ t in exp 2..T + σ, ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
      ‖riemannZeta (σ + t * I)‖) = I₀ at h hI
  have hc1 : 1 ≤ 1 + 1 / L := by
    have : 0 ≤ 1 / L := by positivity
    linarith only [this]
  have hc2 : 1 + 1 / L ≤ 2 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith only [hx]
    linarith only [this]
  generalize hc₁ : 1 + 1 / L = c₁ at h hc1 hc2
  generalize hκdef : kappaQ N δ = κ at h hM hM0 hI hκτ hκτ0 hκ0 hκs hκlo hκ_eq
  /- The comparisons of exponents. -/
  have hΔ := prop43_Delta (L := L) (x := x) (σ := σ) (T := T) (τ := τ) (κ := κ)
    (K := K) (M := M) (c₁ := c₁) (Q := Q) (Λ := 7 * L / 8 + constV * z - 8)
    (by linarith only [hx]) hxL hTdef (by linarith only [hT100]) (by linarith only [hσ1])
    hσ2.le hκ0.le hK0 hK1 hM0 hM hc1 hc2 (by linarith only [hx, hVz0])
    (by linarith only [hlogL', hVz, hl80, hx, hτdef])
    (by linarith only [hlogL', hVz, hκτ, hl80, hx, hτdef])
    (by nlinarith only [hσL, hQ, hsL, hyL, hzL, hl1716.2, hl1716.1, hVz, hκτ, hl80, hx, hy0, hz0,
      hτdef])
  rw [show 7 * L / 8 + constV * z - 8 + 2 = 7 * L / 8 + constV * z - 6 by ring] at hΔ
  have hVl : constV * z - log (17 / 16) * z = log 17 / 16 * z := by unfold constV; ring
  have hz11 : 11 ≤ log 17 / 16 * z := by nlinarith only [hzs, hl17.1, hs, hz0]
  have h3 := prop43_third (L := L) (x := x) (σ := σ) (T := T) (B := 7 * L / 8 + constV * z - 6)
    (by linarith only [hσ1]) hσ2.le hT100 hxσ
    (by linarith only [hσL, hVl, hz11])
  -- the integral term
  have hκbar' : kappa N (δ + 3 / 4) / 2 * τ ≤ 1 := by
    have hs12 : s ^ 2 ≤ s ^ 12 := pow_le_pow_right₀ (by linarith only [hs]) (by norm_num)
    have hτs : τ ≤ 3 + 375 * s ^ 2 := by rw [hLs] at hτ_hi; linarith only [hτ_hi]
    have hinv : 0 < (s ^ 12)⁻¹ := by positivity
    have h1 : kappa N (δ + 3 / 4) / 2 * τ ≤ (s ^ 12)⁻¹ / D * (3 + 375 * s ^ 2) := by
      have : kappa N (δ + 3 / 4) / 2 ≤ (s ^ 12)⁻¹ / D := by
        have h' := div_le_div_of_nonneg_right hκbar (by norm_num : (0 : ℝ) ≤ 2)
        rwa [show 2 * (s ^ 12)⁻¹ / D / 2 = (s ^ 12)⁻¹ / D by ring] at h'
      calc kappa N (δ + 3 / 4) / 2 * τ ≤ (s ^ 12)⁻¹ / D * τ :=
            mul_le_mul_of_nonneg_right this hτ0
        _ ≤ (s ^ 12)⁻¹ / D * (3 + 375 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hτs (by positivity)
    have h2 : (s ^ 12)⁻¹ / D * (3 + 375 * s ^ 2) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hD0]
      have hs12' : (s ^ 12)⁻¹ * s ^ 12 = 1 := inv_mul_cancel₀ (by positivity)
      have h10 : (376 : ℝ) ≤ s ^ 10 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 10)
      have hs2' : (3 : ℝ) ≤ s ^ 2 := by nlinarith only [hs]
      have hs3 : 3 + 375 * s ^ 2 ≤ s ^ 12 := by
        have e : s ^ 12 = s ^ 10 * s ^ 2 := by ring
        rw [e]
        nlinarith only [h10, hs2']
      calc (s ^ 12)⁻¹ * (3 + 375 * s ^ 2) ≤ (s ^ 12)⁻¹ * s ^ 12 :=
            mul_le_mul_of_nonneg_left hs3 hinv.le
        _ = 1 := hs12'
        _ ≤ D := by linarith only [hD120]
    linarith only [h1, h2]
  have hκτ' : κ * τ ≤ log 17 * log 8 / (2 * D) + log 17 / 16 * z - log 17 * constV / 2 * y + 1 := by
    rw [hκ_eq]
    have e : log 17 / (2 * D) * τ = log 17 * log 8 / (2 * D) + log 17 / 16 * z -
        log 17 * constV / 2 * y := by
      have hLy : L = y * D ^ 2 := by rw [hydef]; field_simp
      rw [hτdef, hzy, hLy]
      field_simp
      ring
    nlinarith only [e, hκbar']
  have h38 : log 17 * log 8 / (2 * D) ≤ 0.03 := by
    rw [div_le_iff₀ (by positivity)]
    have : log 17 * log 8 ≤ 2.84 * 2.08 :=
      mul_le_mul (by linarith only [hl17.2]) (by linarith only [hl8, hl2']) hl80.le (by norm_num)
    linarith only [this, hD120]
  have hkey : D + 400 + 23.98 * s ≤ (0.33672 - 0.225) * y := by
    nlinarith only [hy290, hDs, hs]
  have h4 := tail_fourth (L := L) (x := x) (σ := σ) (T := T) (τ := τ) (D := D) (Q := Q)
    (I₀ := I₀) (B := 7 * L / 8 + constV * z - 6) (κ := κ) hxσ hTdef (by linarith only [hD120])
    hκlo hI
    (by
      have hlVy : 0.33672 * y ≤ log 17 * constV / 2 * y := mul_le_mul_of_nonneg_right hlV hy0
      linarith only [hσL, hκτ', h38, hQ, hkey, hlVy, hVl])
  /- The conclusion. -/
  have hsx : x ^ (7 / 8 : ℝ) = exp (7 * L / 8) := by
    rw [hxL, ← exp_mul]; ring_nf
  have hexp : constV / 8 * (L / (log L - log 3000)) = constV * z := by
    rw [hlogL, hzdef, hDdef]
    field_simp
    ring
  rw [hsx, hexp, div_mul_eq_mul_div, ← exp_add]
  set E := exp (7 * L / 8 + constV * z) with hE
  have hE0 : 0 < E := exp_pos _
  have hE6 : exp (7 * L / 8 + constV * z - 6) = E * exp (-6) := by rw [hE, ← exp_add]; ring_nf
  have he6 : exp (-6) ≤ 1 / 400 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 6) (by norm_num)]
    linarith only [exp_six_gt]
  have hEe : E * exp (-6) ≤ E / 400 := by
    calc E * exp (-6) ≤ E * (1 / 400) := mul_le_mul_of_nonneg_left he6 hE0.le
      _ = E / 400 := by ring
  rw [hE6] at hΔ h3 h4
  rw [h4x, mul_add (x ^ σ / π)] at h
  have hη' : E / 6 * (1 + η) ≤ E / 6 * (1 + exp (-6)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hη]) (by positivity)
  have hη'' : E / 6 * (1 + exp (-6)) = E / 6 + E * exp (-6) / 6 := by ring
  linarith only [h, hη', hη'', hΔ, h3, h4, hEe, hE0]

/-- Theorem 1.2, the bound for `log x ≥ 10^10`, from E1 (Rosser–Schoenfeld), E2 and E3. -/
theorem theorem_1_2_tail_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_2_tail :=
  proof_theorem_1_2_tail (QRH.lemma_4_1_qrh_of hE2 hE3) (QRH.proof_proposition_2_6_pos hE2 hE3) hE1

/-- `boundQ c x` increases with `c` when `x > 0` and `log log x ≥ 0`. -/
lemma boundQ_mono {c c' x : ℝ} (hcc : c ≤ c') (hx0 : 0 < x) (hx : 0 ≤ log x)
    (hxx : 0 ≤ log (log x)) : boundQ c x ≤ boundQ c' x := by
  unfold boundQ
  have : 0 ≤ log x / log (log x) := div_nonneg hx hxx
  have : 0 ≤ x ^ (7 / 8 : ℝ) := Real.rpow_nonneg hx0.le _
  gcongr

/-- The bound of Theorem 1.2 with `c = 0.05` for `log x ≥ 10^10`, from the last assertion. -/
theorem boundQ_of_tail (htail : theorem_1_2_tail) (hQ : QuasiRH (7 / 8)) {x : ℝ} (hx0 : 0 < x)
    (hx : 10 ^ 10 ≤ log x) : |mertens x| ≤ boundQ 0.05 x := by
  refine (htail hQ x hx0 hx).trans ?_
  unfold boundQ
  set L := log x with hL
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hx
  have hl10 : 23 ≤ log L := by
    rw [le_log_iff_exp_le hL0]
    have h : exp 23 = exp 1 ^ 23 := by rw [← exp_nat_mul]; norm_num
    rw [h]
    have := exp_one_lt_d9
    have h0 := exp_pos 1
    calc exp 1 ^ 23 ≤ 2.7182818286 ^ 23 := pow_le_pow_left₀ h0.le this.le 23
      _ ≤ 10 ^ 10 := by norm_num
      _ ≤ L := hx
  have hl3000 : log 3000 < 8.01 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have h : exp 8.01 = exp 8 * exp 0.01 := by rw [← exp_add]; norm_num
    have h8 : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
    have := exp_one_gt_d9
    have h1 := add_one_le_exp (0.01 : ℝ)
    have h88 : (2.7182818283 : ℝ) ^ 8 ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) this.le 8
    rw [h, h8]
    nlinarith [exp_pos (0.01 : ℝ)]
  have hV := QRHTail.constV_bounds
  have hd : 0 < log L - log 3000 := by linarith
  have hexp : constV / 8 * (L / (log L - log 3000)) ≤ 0.05 * (L / log L) := by
    rw [div_mul_div_comm, show (0.05 : ℝ) * (L / log L) = 0.05 * L / log L by ring,
      div_le_div_iff₀ (by positivity) (by linarith)]
    have key : constV * log L ≤ 0.4 * (log L - log 3000) := by
      nlinarith only [hV.2, hl10, hl3000, mul_nonneg (by linarith : (0 : ℝ) ≤ 0.2378 - constV)
        (by linarith : (0 : ℝ) ≤ log L)]
    have := mul_le_mul_of_nonneg_left key hL0.le
    nlinarith only [this]
  have hs : 0 ≤ x ^ (7 / 8 : ℝ) := Real.rpow_nonneg hx0.le _
  calc x ^ (7 / 8 : ℝ) / 5 * exp (constV / 8 * (L / (log L - log 3000)))
      ≤ x ^ (7 / 8 : ℝ) * exp (0.05 * (L / log L)) := by
        have := exp_le_exp.2 hexp
        have := exp_pos (constV / 8 * (L / (log L - log 3000)))
        nlinarith

end MertensNote
