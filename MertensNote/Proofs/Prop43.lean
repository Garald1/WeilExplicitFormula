/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.WeightJ
import MertensNote.Proofs.Lemma44

/-!
# Proposition 4.3: the bound (1.5) for `log x ≥ 10^40`

The proof is the note's. Let `L = log x`, `N = (L/24)²`, `D = log N = 2(log L - log 24)`,
`δ = log(3/2)/D`, `σ = 1/2 + δ`, `β = (1/2) log(27/4)` and `T = 8√x e^{-βL/D}`. Then
`u = N^{-δ} = 2/3`, `κ = log 3/D`, and, since `coth v = 5` at `v = (1/2) log(3/2)`, `J₀ = 8/D` and
`J₁ = 4 log(27/4)/D²`. Lemma 4.1 is applied with this `N`, with Proposition 2.2 for `1/|ζ|` on the
segment and Lemma 4.2 for `S`.

The numerical part uses cruder constants than the note. The first term of Lemma 4.1 is
`4x/(3T) = √x e^{βL/D}/6`, and every other term is shown to be at most `e^{-6} √x e^{βL/D}`, by
comparing exponents. The comparisons use `r = L^{1/8} ≥ 10^5`, `log L ≤ 8r` and `D ≤ 16r`, so that
`L/D² ≥ r⁶/256`. The constants matter in one place only: the exponent of the term coming from the
integral over the segment contains `(A c - β log 3) L/D²`, with `A = log(27/4)` and
`c = 1/(12e⁴) + (4/9)·1.03883 < 0.4634` (from `R(t₀)` and Lemma 4.2). Since `β log 3 = (A/2) log 3`,
`log 3 > 1` and `A > 1`, the coefficient is below `-0.035`; the note, with `log 3 = 1.0986…`, has
`-0.164`.
-/

open Real MeasureTheory Set Filter
open Complex (I)

namespace MertensNote

/-! ## Constants -/

lemma one_lt_log_three : 1 < log 3 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have := exp_one_lt_d9
  linarith

lemma exp_two_eq : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num

lemma exp_four_eq : exp 4 = exp 2 * exp 2 := by rw [← exp_add]; norm_num

lemma exp_two_lt : exp 2 < 7.39 := by
  rw [exp_two_eq]
  have h1 := exp_one_lt_d9
  have h0 := exp_pos 1
  nlinarith

lemma exp_two_gt : 7.38 < exp 2 := by
  rw [exp_two_eq]
  have h1 := exp_one_gt_d9
  nlinarith

lemma exp_four_gt : 54 < exp 4 := by
  rw [exp_four_eq]
  have := exp_two_gt
  nlinarith

lemma log_three_lt_two : log 3 < 2 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have := exp_two_gt
  linarith

lemma log_two_lt : log 2 < 0.6932 := by
  have := log_two_lt_d9
  linarith

lemma log_two_gt : 0.6931 < log 2 := by
  have := log_two_gt_d9
  linarith

lemma log_24_lt_four : log 24 < 4 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have := exp_four_gt
  linarith

lemma log_eight_eq : log 8 = 3 * log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
  norm_num

lemma log_three_halves_eq : log (3 / 2) = log 3 - log 2 := log_div (by norm_num) (by norm_num)

lemma log_27_4_eq : log (27 / 4) = 3 * log 3 - 2 * log 2 := by
  rw [log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, log_pow]
  norm_num

lemma one_lt_log_27_4 : 1 < log (27 / 4) := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have := exp_one_lt_d9
  linarith

lemma log_27_4_lt_two : log (27 / 4) < 2 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have := exp_two_gt
  linarith

lemma exp_three_gt : 20 < exp 3 := by
  have h : exp 3 = exp 2 * exp 1 := by rw [← exp_add]; norm_num
  rw [h]
  have := exp_two_gt
  have := exp_one_gt_d9
  nlinarith

lemma exp_five_gt : 147 < exp 5 := by
  have h : exp 5 = exp 3 * exp 2 := by rw [← exp_add]; norm_num
  rw [h]
  have := exp_three_gt
  have := exp_two_gt
  nlinarith

lemma exp_six_gt : 400 < exp 6 := by
  have h : exp 6 = exp 3 * exp 3 := by rw [← exp_add]; norm_num
  rw [h]
  have := exp_three_gt
  nlinarith

/-! ## `L ≥ 10^40` -/

/-- An eighth root of `L`, with the facts used in the comparisons. -/
lemma root8_facts {L : ℝ} (hL : 10 ^ 40 ≤ L) :
    ∃ r : ℝ, 10 ^ 5 ≤ r ∧ r ^ 8 = L ∧ r ^ 4 = √L ∧ log L ≤ 8 * r := by
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  refine ⟨√√√L, ?_, ?_, ?_, ?_⟩
  · by_contra h'
    have h := not_le.1 h'
    have h0 : 0 ≤ √√√L := sqrt_nonneg _
    have h8 : (√√√L) ^ 8 = L := by
      have e1 := sq_sqrt (sqrt_nonneg (√L))
      have e2 := sq_sqrt (sqrt_nonneg L)
      have e3 := sq_sqrt hL0
      calc (√√√L) ^ 8 = (((√√√L) ^ 2) ^ 2) ^ 2 := by ring
        _ = L := by rw [e1, e2, e3]
    have : (√√√L) ^ 8 < (10 ^ 5) ^ 8 := pow_lt_pow_left₀ h h0 (by norm_num)
    rw [h8] at this
    norm_num at this
    linarith
  · have e1 := sq_sqrt (sqrt_nonneg (√L))
    have e2 := sq_sqrt (sqrt_nonneg L)
    have e3 := sq_sqrt hL0
    calc (√√√L) ^ 8 = (((√√√L) ^ 2) ^ 2) ^ 2 := by ring
      _ = L := by rw [e1, e2, e3]
  · have e1 := sq_sqrt (sqrt_nonneg (√L))
    have e2 := sq_sqrt (sqrt_nonneg L)
    calc (√√√L) ^ 4 = ((√√√L) ^ 2) ^ 2 := by ring
      _ = √L := by rw [e1, e2]
  · have hr0 : 0 < √√√L := sqrt_pos.2 (sqrt_pos.2 (sqrt_pos.2 (by linarith)))
    have e1 := sq_sqrt (sqrt_nonneg (√L))
    have e2 := sq_sqrt (sqrt_nonneg L)
    have e3 := sq_sqrt hL0
    have h8 : L = (√√√L) ^ 8 := by
      calc L = (((√√√L) ^ 2) ^ 2) ^ 2 := by rw [e1, e2, e3]
        _ = (√√√L) ^ 8 := by ring
    have hlog := log_le_sub_one_of_pos hr0
    calc log L = log ((√√√L) ^ 8) := by rw [← h8]
      _ = 8 * log (√√√L) := by rw [log_pow]; norm_num
      _ ≤ 8 * √√√L := by linarith

lemma eighty_lt_log {L : ℝ} (hL : 10 ^ 40 ≤ L) : 80 < log L := by
  rw [lt_log_iff_exp_lt (by linarith)]
  have h : exp 80 = exp 1 ^ 80 := by rw [← exp_nat_mul]; norm_num
  have h1 := exp_one_lt_d9
  have h0 := exp_pos 1
  have : exp 1 ^ 80 < 3 ^ 80 := pow_lt_pow_left₀ (by linarith) h0.le (by norm_num)
  have h3 : (3 : ℝ) ^ 80 < 10 ^ 40 := by norm_num
  linarith

/-! ## The parameters -/

lemma log_N_eq {L D N : ℝ} (hL : 0 < L) (hD : D = 2 * (log L - log 24))
    (hN : N = (L / 24) ^ 2) : log N = D := by
  rw [hN, hD, log_pow, log_div hL.ne' (by norm_num)]
  push_cast
  ring

lemma rpow_neg_delta_eq {D N δ : ℝ} (hD : 0 < D) (hN0 : 0 < N) (hND : log N = D)
    (hδ : δ = log (3 / 2) / D) : N ^ (-δ) = 2 / 3 := by
  rw [rpow_def_of_pos hN0, hND, hδ, show D * -(log (3 / 2) / D) = -log (3 / 2) by field_simp,
    exp_neg, exp_log (by norm_num)]
  norm_num

lemma kappa_eq_of {D N δ : ℝ} (hND : log N = D) (hu : N ^ (-δ) = 2 / 3) :
    kappa N δ = log 3 / D := by
  unfold kappa
  rw [hu, hND]
  norm_num

/-- `coth v = 5` and `v coth v - log(2 sinh v) = log(27/4)` at `v = (1/2) log(3/2)`. -/
lemma coth_values :
    cosh (log (3 / 2) / 2) / sinh (log (3 / 2) / 2) = 5 ∧
      log (3 / 2) / 2 * (cosh (log (3 / 2) / 2) / sinh (log (3 / 2) / 2)) -
        log (2 * sinh (log (3 / 2) / 2)) = log (27 / 4) := by
  set v := log (3 / 2) / 2 with hv
  have he0 : 0 < exp v := exp_pos v
  have hee : exp v * exp v = 3 / 2 := by
    rw [← exp_add, show v + v = log (3 / 2) by rw [hv]; ring, exp_log (by norm_num)]
  have hsinh : sinh v = (exp v * exp v - 1) / (2 * exp v) := by
    rw [sinh_eq, exp_neg]
    field_simp
  have hcosh : cosh v = (exp v * exp v + 1) / (2 * exp v) := by
    rw [cosh_eq, exp_neg]
    field_simp
  have hcoth : cosh v / sinh v = 5 := by
    rw [hcosh, hsinh, hee]
    field_simp
    norm_num
  refine ⟨hcoth, ?_⟩
  have h2s : 2 * sinh v = (2 * exp v)⁻¹ := by
    rw [hsinh, hee]
    field_simp
    norm_num
  rw [hcoth, h2s, log_inv, log_mul two_ne_zero he0.ne', log_exp, log_27_4_eq, hv,
    log_three_halves_eq]
  ring

/-- `J₀ = 8/D`, `J₁ = 4 log(27/4)/D²` and `J_{1/2} ≤ (J₀ + J₁)/2` for `δ = log(3/2)/D`. -/
lemma weightJ_values {N δ D : ℝ} (hN : 1 < N) (hND : log N = D) (hD : 0 < D)
    (hδ : δ = log (3 / 2) / D) :
    weightJ N δ 0 = 8 / D ∧ weightJ N δ 1 = 4 * log (27 / 4) / D ^ 2 ∧
      weightJ N δ (1 / 2) ≤ (8 / D + 4 * log (27 / 4) / D ^ 2) / 2 := by
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (log_pos (by norm_num)) hD
  obtain ⟨h0, h1, hh⟩ := proof_weightJ_closed N δ hN hδ0
  have hv : δ * D / 2 = log (3 / 2) / 2 := by rw [hδ]; field_simp
  obtain ⟨hc, hc1⟩ := coth_values
  simp only [hND] at h0 h1
  rw [hv] at h0 h1
  rw [hc] at h0
  rw [hc1] at h1
  have e0 : weightJ N δ 0 = 8 / D := by rw [h0]; ring
  have e1 : weightJ N δ 1 = 4 * log (27 / 4) / D ^ 2 := by rw [h1]; ring
  refine ⟨e0, e1, hh.trans ?_⟩
  rw [e0, e1]
  have ha : 0 ≤ 8 / D := by positivity
  have hb : 0 ≤ 4 * log (27 / 4) / D ^ 2 := by
    have := one_lt_log_27_4
    positivity
  calc √(8 / D * (4 * log (27 / 4) / D ^ 2))
      ≤ √(((8 / D + 4 * log (27 / 4) / D ^ 2) / 2) ^ 2) :=
        sqrt_le_sqrt (by nlinarith [sq_nonneg (8 / D - 4 * log (27 / 4) / D ^ 2)])
    _ = (8 / D + 4 * log (27 / 4) / D ^ 2) / 2 := sqrt_sq (by positivity)

/-! ## `R(t₀)` and the bound of Lemma 4.2 -/

/-- `2 cosh²(D/4) ≤ L/48 + 3/2` when `e^{D/2} = L/24`. -/
lemma two_cosh_sq_le {D L : ℝ} (hD : 0 ≤ D) (he : exp (D / 2) = L / 24) :
    2 * cosh (D / 4) ^ 2 ≤ L / 48 + 3 / 2 := by
  rw [cosh_eq]
  have h1 : exp (D / 4) * exp (D / 4) = L / 24 := by rw [← exp_add, ← he]; ring_nf
  have h2 : exp (D / 4) * exp (-(D / 4)) = 1 := by rw [← exp_add]; simp
  have h3 : exp (-(D / 4)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h4 : 0 < exp (-(D / 4)) := exp_pos _
  nlinarith [mul_le_mul h3 h3 h4.le zero_le_one]

/-- `R(t₀) ≤ 2 + A (L/D²)/(12 e⁴)` for the parameters of Proposition 4.3. -/
lemma remainderR_le_of {N δ D L A : ℝ} (hδ : 0 < δ) (hND : log N = D) (hD : 152 ≤ D)
    (hA1 : 1 ≤ A) (hA2 : A ≤ 2) (he : exp (D / 2) = L / 24)
    (hJ1 : weightJ N δ 1 = 4 * A / D ^ 2)
    (hJh : weightJ N δ (1 / 2) ≤ (8 / D + 4 * A / D ^ 2) / 2) :
    remainderR N δ (exp 2) ≤ 2 + A * (L / D ^ 2) / (12 * exp 4) := by
  unfold remainderR
  rw [hND, hJ1]
  have hD0 : 0 < D := by linarith
  have hsq : 1 ≤ √(2 * exp 2 + 1) := by
    rw [le_sqrt' one_pos]
    have := exp_pos 2
    linarith
  have hJh0 : 0 ≤ weightJ N δ (1 / 2) := weightJ_nonneg N hδ.le _
  have t1 : weightJ N δ (1 / 2) / √(2 * exp 2 + 1) ≤ 1 := by
    have h1 : 8 / D ≤ 8 / 152 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
    have h2 : 4 * A / D ^ 2 ≤ 8 / 152 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc weightJ N δ (1 / 2) / √(2 * exp 2 + 1) ≤ weightJ N δ (1 / 2) := div_le_self hJh0 hsq
      _ ≤ (8 / D + 4 * A / D ^ 2) / 2 := hJh
      _ ≤ 1 := by linarith
  have hc := two_cosh_sq_le hD0.le he
  have hexp2 : exp 2 ^ 2 = exp 4 := by rw [← exp_nat_mul]; norm_num
  have h4 := exp_four_gt
  have hcd : 0 ≤ 4 * A / D ^ 2 := by positivity
  have t2 : 2 * cosh (D / 4) ^ 2 * (4 * A / D ^ 2) / exp 2 ^ 2 ≤
      1 + A * (L / D ^ 2) / (12 * exp 4) := by
    rw [hexp2]
    have e1 : 2 * cosh (D / 4) ^ 2 * (4 * A / D ^ 2) / exp 4 ≤
        (L / 48 + 3 / 2) * (4 * A / D ^ 2) / exp 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hcd) (exp_pos 4).le
    have e2 : (L / 48 + 3 / 2) * (4 * A / D ^ 2) / exp 4 =
        A * (L / D ^ 2) / (12 * exp 4) + 6 * A / (D ^ 2 * exp 4) := by
      field_simp
      ring
    have e3 : 6 * A / (D ^ 2 * exp 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  linarith

/-- The right side of Lemma 4.2 for the parameters of Proposition 4.3. -/
lemma lemma42_rhs_le {N δ D L r A : ℝ} (hL : 10 ^ 40 ≤ L) (hN : N = (L / 24) ^ 2)
    (hND : log N = D) (hu : N ^ (-δ) = 2 / 3) (hr4 : r ^ 4 = √L) (hA : A = log (27 / 4)) :
    1.03883 * (√2 / ((1 - N ^ (-δ)) ^ 2 * log 2) +
        32 / 3 * (N ^ (-δ) / (1 - N ^ (-δ)) * log (1 / N ^ (-δ)) +
          log (1 / (1 - N ^ (-δ)))) * √N / log N ^ 2 +
        4 / log 2 * (N ^ (1 / 4 : ℝ) / (1 - N ^ (-(1 / 4) : ℝ)) ^ 2)) ≤
      20 + 1.03883 * 4 / 9 * A * (L / D ^ 2) + 11 * r ^ 4 := by
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by rw [hN]; positivity
  have hsqN : √N = L / 24 := by rw [hN]; exact sqrt_sq (by positivity)
  have hN14 : N ^ (1 / 4 : ℝ) = √(L / 24) := by
    rw [hN, ← rpow_natCast, ← rpow_mul (by positivity), sqrt_eq_rpow]
    norm_num
  have hN14' : N ^ (-(1 / 4) : ℝ) = (√(L / 24))⁻¹ := by
    rw [rpow_neg hN0.le, hN14]
  have hs4 : 4 ≤ √(L / 24) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith
  have hsL : √(L / 24) ≤ r ^ 4 := by
    rw [hr4]
    exact sqrt_le_sqrt (by linarith)
  have hα : (2 / 3 : ℝ) / (1 - 2 / 3) * log (1 / (2 / 3)) + log (1 / (1 - 2 / 3)) = A := by
    rw [hA, show (27 : ℝ) / 4 = (3 / 2) ^ 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow]
    norm_num
  rw [hu, hα, hsqN, hND, hN14, hN14']
  have hl2 := log_two_gt
  have hs2 : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h1 : √2 / ((1 - 2 / 3) ^ 2 * log 2) ≤ 20 / 1.03883 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : 32 / 3 * A * (L / 24) / D ^ 2 = 4 / 9 * A * (L / D ^ 2) := by ring
  set s := √(L / 24) with hs
  have hw0 : 0 < s⁻¹ := inv_pos.2 (by linarith)
  have hw : s⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hw2 : 9 / 16 ≤ (1 - s⁻¹) ^ 2 := by nlinarith
  have h3 : 4 / log 2 * (s / (1 - s⁻¹) ^ 2) ≤ 11 / 1.03883 * r ^ 4 := by
    have e1 : s / (1 - s⁻¹) ^ 2 ≤ 16 / 9 * r ^ 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc 4 / log 2 * (s / (1 - s⁻¹) ^ 2) ≤ 4 / log 2 * (16 / 9 * r ^ 4) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 11 / 1.03883 * r ^ 4 := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
  rw [h2]
  nlinarith

/-! ## The integral over the segment -/

/-- The integral of Lemma 4.1, bounded by Proposition 2.2:
`∫_{t₀}^{T+σ} ((T+σ)² - t²)/(T²t) |ζ(σ+it)|^{-1} dt ≤ 4 e^{R(t₀)+S} T^κ/κ`. -/
lemma integral_segment_le (h22 : proposition_2_2) (hRH : RiemannHypothesis) {N δ T S : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : exp 10 ≤ T)
    (hS : ∀ t, dirichletX N δ t ≤ S) (hκ0 : 0 < kappa N δ) (hκ1 : kappa N δ ≤ 1) :
    ∫ t in exp 2..T + (1 / 2 + δ), ((T + (1 / 2 + δ)) ^ 2 - t ^ 2) / (T ^ 2 * t) /
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + t * I)‖ ≤
      4 * exp (remainderR N δ (exp 2) + S) * T ^ kappa N δ / kappa N δ := by
  set σ := 1 / 2 + δ with hσ
  set κ := kappa N δ with hκ
  set C := exp (remainderR N δ (exp 2) + S) with hC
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
  have hσ1 : σ ≤ 3 / 4 := by linarith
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
      have hz := inv_norm_zeta_le h22 hRH hN hδ ht0
      have hcast : ((σ : ℝ) : ℂ) + t * I = 1 / 2 + δ + t * I := by rw [hσ]; push_cast; ring
      rw [← hcast] at hz
      have hpow : ((t + 1 / 2) / (2 * π)) ^ κ ≤ t ^ κ := by
        refine rpow_le_rpow (by positivity) ?_ hκ0.le
        rw [div_le_iff₀ (by positivity)]
        nlinarith [pi_gt_three]
      have hR : exp (remainderR N δ t) ≤ exp (remainderR N δ (exp 2)) :=
        exp_le_exp.2 (remainderR_antitoneOn N hδ.le (mem_Ioi.2 ht₀pos) (mem_Ioi.2 ht0) ht1)
      have hX : exp (dirichletX N δ t) ≤ exp S := exp_le_exp.2 (hS t)
      have hz' : 1 / ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ t ^ κ * C := by
        rw [hC, exp_add]
        calc 1 / ‖riemannZeta ((σ : ℂ) + t * I)‖
            ≤ ((t + 1 / 2) / (2 * π)) ^ κ * exp (remainderR N δ t) *
                exp (dirichletX N δ t) := hz
          _ ≤ t ^ κ * exp (remainderR N δ (exp 2)) * exp S := by gcongr
          _ = t ^ κ * (exp (remainderR N δ (exp 2)) * exp S) := by ring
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

/-! ## The comparisons -/

lemma arsinh_le_self {y : ℝ} (hy : 0 ≤ y) : arsinh y ≤ y :=
  calc arsinh y ≤ arsinh (sinh y) := arsinh_le_arsinh.2 (self_le_sinh_iff.2 hy)
    _ = y := arsinh_sinh y

lemma two_mul_le_exp {D : ℝ} (hD : 0 ≤ D) : 2 * D ≤ exp D := by
  have := quadratic_le_exp_of_nonneg hD
  nlinarith [sq_nonneg (D - 1)]

/-- The sizes used in the comparisons, for `L ≥ 10^40`, `r = L^{1/8}` and
`D = 2(log L - log 24)`. -/
lemma prop43_numbers {L r D : ℝ} (hL : 10 ^ 40 ≤ L) (hr : 10 ^ 5 ≤ r) (hr8 : r ^ 8 = L)
    (hlogL : log L ≤ 8 * r) (hD : D = 2 * (log L - log 24)) :
    152 ≤ D ∧ D ≤ 16 * r ∧ 10 ^ 35 * r ≤ L ∧ 10 ^ 20 * r ^ 4 ≤ L ∧ r ≤ r ^ 4 ∧
      3 * 10 ^ 7 * r ^ 4 ≤ L / D ^ 2 ∧ L / D ≤ L / 152 ∧ L / D ^ 2 ≤ L / 23104 ∧
      22 ≤ L / D := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hll := eighty_lt_log hL
  have h24 := log_24_lt_four
  have h24' : 0 < log 24 := log_pos (by norm_num)
  have hD152 : 152 ≤ D := by rw [hD]; linarith
  have hD16 : D ≤ 16 * r := by rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hr7 : 10 ^ 35 * r ≤ L := by
    have h7 : (10 : ℝ) ^ 35 ≤ r ^ 7 :=
      calc (10 : ℝ) ^ 35 = (10 ^ 5) ^ 7 := by norm_num
        _ ≤ r ^ 7 := pow_le_pow_left₀ (by norm_num) hr 7
    calc 10 ^ 35 * r ≤ r ^ 7 * r := mul_le_mul_of_nonneg_right h7 (by linarith)
      _ = r ^ 8 := by ring
      _ = L := hr8
  have hr44 : 10 ^ 20 * r ^ 4 ≤ L := by
    have h4 : (10 : ℝ) ^ 20 ≤ r ^ 4 :=
      calc (10 : ℝ) ^ 20 = (10 ^ 5) ^ 4 := by norm_num
        _ ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr 4
    calc 10 ^ 20 * r ^ 4 ≤ r ^ 4 * r ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = r ^ 8 := by ring
      _ = L := hr8
  have hrr4 : r ≤ r ^ 4 := by
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1) (by linarith)
      _ = r ^ 4 := by ring
  have hy_r4 : 3 * 10 ^ 7 * r ^ 4 ≤ L / D ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hD2 : D ^ 2 ≤ 256 * r ^ 2 :=
      calc D ^ 2 ≤ (16 * r) ^ 2 := pow_le_pow_left₀ hD0.le hD16 2
        _ = 256 * r ^ 2 := by ring
    have hr2 : (10 : ℝ) ^ 10 ≤ r ^ 2 :=
      calc (10 : ℝ) ^ 10 = (10 ^ 5) ^ 2 := by norm_num
        _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
    have hr6 : 0 ≤ r ^ 6 := by positivity
    calc 3 * 10 ^ 7 * r ^ 4 * D ^ 2 ≤ 3 * 10 ^ 7 * r ^ 4 * (256 * r ^ 2) :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = 7.68e9 * r ^ 6 := by ring
      _ ≤ r ^ 6 * r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hr2 hr6]
      _ = L := by rw [← hr8]; ring
  refine ⟨hD152, hD16, hr7, hr44, hrr4, hy_r4,
    div_le_div_of_nonneg_left hL0.le (by norm_num) hD152,
    div_le_div_of_nonneg_left hL0.le (by norm_num) (by nlinarith), ?_⟩
  rw [le_div_iff₀ hD0]
  nlinarith

/-- The factor `η` of Lemma 4.1 is at most `e^{-6}`. -/
lemma prop43_eta {L r τ : ℝ} (hL : 10 ^ 40 ≤ L) (hr7 : 10 ^ 35 * r ≤ L)
    (hlogL : log L ≤ 8 * r) (hτ_lo : 0.49 * L ≤ τ) (hτ_hi : τ ≤ 3 + L / 2) :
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
  calc (1 + 1 / L) * L * log (2 * exp τ / (1 + 1 / L)) / (π * exp τ)
      ≤ 2 * L * L / (π * exp τ) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 / π * (L * L / exp τ) := by field_simp
    _ ≤ 1 * (L * L / exp τ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one pi_pos]
        linarith [pi_gt_three]
    _ = exp (2 * log L - τ) := by rw [one_mul, hLL, exp_sub]
    _ ≤ exp (-6) := exp_le_exp.2 (by linarith)

/-- The factor `K'` of Lemma 4.1 lies in `[0, 1]`. -/
lemma prop43_K {L σ T : ℝ} (hL : 100 ≤ L) (hσ : 1 / 2 < σ) (hσ' : σ ≤ 3 / 4) (hT : 100 ≤ T) :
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

/-- `M_σ ≤ e^{3 + R(t₀) + S}`. -/
lemma prop43_M {κ Q : ℝ} (hκ1 : κ ≤ 1) (hQ : 0 ≤ Q) :
    max (16.34 : ℝ) ((1 + 1 / (2 * exp 2)) ^ κ * exp Q) ≤ exp (3 + Q) := by
  have h3 := exp_three_gt
  have hQ1 : 1 ≤ exp Q := one_le_exp hQ
  rw [exp_add]
  refine max_le (by nlinarith) ?_
  have hb1 : 1 ≤ 1 + 1 / (2 * exp 2) := by
    have : 0 ≤ 1 / (2 * exp 2) := by positivity
    linarith
  have hb2 : 1 + 1 / (2 * exp 2) ≤ 2 := by
    have : 1 / (2 * exp 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := add_one_le_exp (2 : ℝ)
      linarith
    linarith
  have : (1 + 1 / (2 * exp 2)) ^ κ ≤ 2 :=
    calc (1 + 1 / (2 * exp 2)) ^ κ ≤ (1 + 1 / (2 * exp 2)) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hb1 hκ1
      _ ≤ 2 := by rw [rpow_one]; exact hb2
  have : 0 ≤ (1 + 1 / (2 * exp 2)) ^ κ := by positivity
  nlinarith

/-- `Δ ≤ e^{-6} √x e^{βL/D}`, given the comparisons of exponents. -/
lemma prop43_Delta {L x σ T τ κ K M c₁ Q Λ : ℝ} (hL : 1 ≤ L) (hx : x = exp L) (hT : T = exp τ)
    (hT2 : 2 ≤ T) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hκ0 : 0 ≤ κ) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hM0 : 0 ≤ M) (hM : M ≤ exp (3 + Q)) (hc₁ : 1 ≤ c₁) (hc₁' : c₁ ≤ 2) (hΛ : 4 ≤ Λ)
    (hEb : 3 + log L + L - 2 * τ ≤ Λ) (hEc : 2 + log L + L ≤ Λ + 2 * τ - κ * τ)
    (hEd : 3 + Q + σ * L ≤ Λ + 2 * τ - κ * τ) :
    32 / (3 * π) + exp 1 * (σ ^ 2 + K) * ((1 + L) * x / T ^ 2) +
        K / T ^ 2 * ((T + 2 * π) / (2 * π)) ^ κ * max (M * x ^ σ) (exp 1 * c₁ * L * x) ≤
      exp (Λ + 2) := by
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have he1 := exp_one_lt_d9
  have he1' := exp_one_gt_d9
  have hT2' : T ^ 2 = exp (2 * τ) := by rw [hT, ← exp_nat_mul]; norm_num
  have hxσ : x ^ σ = exp (σ * L) := by rw [hx, ← exp_mul, mul_comm]
  have hLe : L = exp (log L) := (exp_log hL0).symm
  -- (a)
  have ha : 32 / (3 * π) ≤ exp Λ := by
    have : 32 / (3 * π) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_gt_three]
    have := add_one_le_exp Λ
    linarith
  -- (b)
  have hb : exp 1 * (σ ^ 2 + K) * ((1 + L) * x / T ^ 2) ≤ exp Λ := by
    have h1 : exp 1 * (σ ^ 2 + K) ≤ exp 2 := by
      have : σ ^ 2 + K ≤ 2 := by nlinarith
      have := exp_two_gt
      nlinarith
    have h2 : (1 + L) * x / T ^ 2 ≤ exp (1 + log L) * exp (L - 2 * τ) := by
      rw [hT2', hx, mul_div_assoc, ← exp_sub, exp_add, ← hLe]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      nlinarith
    calc exp 1 * (σ ^ 2 + K) * ((1 + L) * x / T ^ 2)
        ≤ exp 2 * (exp (1 + log L) * exp (L - 2 * τ)) :=
          mul_le_mul h1 h2 (by rw [hx]; positivity) (exp_pos _).le
      _ = exp (3 + log L + L - 2 * τ) := by rw [← exp_add, ← exp_add]; ring_nf
      _ ≤ exp Λ := exp_le_exp.2 hEb
  -- (c)
  have hc : K / T ^ 2 * ((T + 2 * π) / (2 * π)) ^ κ * max (M * x ^ σ) (exp 1 * c₁ * L * x) ≤
      exp Λ := by
    have hbase : (T + 2 * π) / (2 * π) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_gt_three]
    have hp : ((T + 2 * π) / (2 * π)) ^ κ ≤ exp (κ * τ) := by
      calc ((T + 2 * π) / (2 * π)) ^ κ ≤ T ^ κ := rpow_le_rpow (by positivity) hbase hκ0
        _ = exp (κ * τ) := by rw [hT, ← exp_mul, mul_comm]
    have hk : K / T ^ 2 ≤ exp (-(2 * τ)) := by
      rw [hT2', exp_neg, ← one_div]
      exact div_le_div_of_nonneg_right hK1 (exp_pos _).le
    have hmax : max (M * x ^ σ) (exp 1 * c₁ * L * x) ≤ exp (Λ + 2 * τ - κ * τ) := by
      refine max_le ?_ ?_
      · calc M * x ^ σ ≤ exp (3 + Q) * exp (σ * L) :=
              mul_le_mul hM hxσ.le (by rw [hx]; positivity) (exp_pos _).le
          _ = exp (3 + Q + σ * L) := by rw [← exp_add]
          _ ≤ _ := exp_le_exp.2 hEd
      · have hc : exp 1 * c₁ ≤ exp 2 := by
          have := exp_two_gt
          nlinarith
        calc exp 1 * c₁ * L * x ≤ exp 2 * exp (log L) * exp L := by
              rw [hx, ← hLe]
              have := exp_pos L
              have := exp_pos 1
              gcongr
          _ = exp (2 + log L + L) := by rw [← exp_add, ← exp_add]
          _ ≤ _ := exp_le_exp.2 hEc
    have h0 : 0 ≤ max (M * x ^ σ) (exp 1 * c₁ * L * x) := by
      have : 0 ≤ M * x ^ σ := by rw [hx]; positivity
      exact le_max_of_le_left this
    calc K / T ^ 2 * ((T + 2 * π) / (2 * π)) ^ κ * max (M * x ^ σ) (exp 1 * c₁ * L * x)
        ≤ exp (-(2 * τ)) * exp (κ * τ) * exp (Λ + 2 * τ - κ * τ) := by
          gcongr
      _ = exp Λ := by rw [← exp_add, ← exp_add]; ring_nf
  calc 32 / (3 * π) + exp 1 * (σ ^ 2 + K) * ((1 + L) * x / T ^ 2) +
        K / T ^ 2 * ((T + 2 * π) / (2 * π)) ^ κ * max (M * x ^ σ) (exp 1 * c₁ * L * x)
      ≤ 3 * exp Λ := by linarith
    _ ≤ exp 2 * exp Λ := by
        have := exp_two_gt
        have := exp_pos Λ
        nlinarith
    _ = exp (Λ + 2) := by rw [← exp_add]; ring_nf

/-- The terms `Z₀ arsinh(t₀/σ) + Z₀ t₀ √(σ² + t₀²)/T²` of Lemma 4.1. -/
lemma prop43_third {L x σ T B : ℝ} (hσ : 1 / 2 < σ) (hσ' : σ ≤ 1) (hT : 100 ≤ T)
    (hxσ : x ^ σ = exp (σ * L)) (hE : σ * L + 5 ≤ B) :
    x ^ σ / π * (16.34 * arsinh (exp 2 / σ) + 16.34 * exp 2 * √(σ ^ 2 + exp 2 ^ 2) / T ^ 2) ≤
      exp B := by
  have he2 := exp_two_lt
  have he2' : 0 < exp 2 := exp_pos 2
  have hσ0 : 0 < σ := by linarith
  have h1 : arsinh (exp 2 / σ) ≤ 14.78 := by
    refine (arsinh_le_self (by positivity)).trans ?_
    rw [div_le_iff₀ hσ0]
    nlinarith
  have h2 : 16.34 * exp 2 * √(σ ^ 2 + exp 2 ^ 2) / T ^ 2 ≤ 1 := by
    have hs : √(σ ^ 2 + exp 2 ^ 2) ≤ σ + exp 2 := by
      rw [sqrt_le_left (by positivity)]
      nlinarith
    rw [div_le_one (by positivity)]
    have : 16.34 * exp 2 * √(σ ^ 2 + exp 2 ^ 2) ≤ 16.34 * 7.39 * 8.39 := by
      have := sqrt_nonneg (σ ^ 2 + exp 2 ^ 2)
      have : σ + exp 2 ≤ 8.39 := by linarith
      calc 16.34 * exp 2 * √(σ ^ 2 + exp 2 ^ 2) ≤ 16.34 * 7.39 * √(σ ^ 2 + exp 2 ^ 2) := by
            gcongr
        _ ≤ 16.34 * 7.39 * 8.39 := by
            gcongr
            linarith
    nlinarith
  have hsum : 16.34 * arsinh (exp 2 / σ) + 16.34 * exp 2 * √(σ ^ 2 + exp 2 ^ 2) / T ^ 2 ≤ 243 := by
    nlinarith
  have hxσ0 : 0 ≤ x ^ σ / π := by rw [hxσ]; positivity
  calc x ^ σ / π * (16.34 * arsinh (exp 2 / σ) + 16.34 * exp 2 * √(σ ^ 2 + exp 2 ^ 2) / T ^ 2)
      ≤ x ^ σ / π * 243 := mul_le_mul_of_nonneg_left hsum hxσ0
    _ ≤ exp (σ * L) * exp 5 := by
        rw [hxσ, div_mul_eq_mul_div, div_le_iff₀ pi_pos]
        have h5 : 243 ≤ exp 5 * π := by nlinarith [exp_five_gt, pi_gt_three]
        calc exp (σ * L) * 243 ≤ exp (σ * L) * (exp 5 * π) :=
              mul_le_mul_of_nonneg_left h5 (exp_pos _).le
          _ = exp (σ * L) * exp 5 * π := by ring
    _ = exp (σ * L + 5) := by rw [← exp_add]
    _ ≤ exp B := exp_le_exp.2 (by linarith)

/-- The term of Lemma 4.1 with the integral over the segment. -/
lemma prop43_fourth {L x σ T τ D Q I₀ B : ℝ} (hxσ : x ^ σ = exp (σ * L)) (hT : T = exp τ)
    (hD : 2 ≤ D) (hl3 : 1 ≤ log 3)
    (hI : I₀ ≤ 4 * exp Q * T ^ (log 3 / D) / (log 3 / D))
    (hE : D + σ * L + Q + log 3 / D * τ ≤ B) :
    x ^ σ / π * I₀ ≤ exp B := by
  have hD0 : 0 < D := by linarith
  have hxσ0 : 0 ≤ x ^ σ / π := by rw [hxσ]; positivity
  have hTκ : T ^ (log 3 / D) = exp (log 3 / D * τ) := by rw [hT, ← exp_mul, mul_comm]
  have hc : 4 / (π * (log 3 / D)) ≤ exp D := by
    have h1 : 4 / (π * (log 3 / D)) ≤ 2 * D := by
      rw [div_le_iff₀ (by positivity)]
      have : π * (log 3 / D) * D = π * log 3 := by field_simp
      nlinarith [pi_gt_three]
    exact h1.trans (two_mul_le_exp hD0.le)
  calc x ^ σ / π * I₀ ≤ x ^ σ / π * (4 * exp Q * T ^ (log 3 / D) / (log 3 / D)) :=
        mul_le_mul_of_nonneg_left hI hxσ0
    _ = 4 / (π * (log 3 / D)) * (exp (σ * L) * exp Q * exp (log 3 / D * τ)) := by
        rw [hxσ, hTκ]
        field_simp
    _ ≤ exp D * (exp (σ * L) * exp Q * exp (log 3 / D * τ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = exp (D + σ * L + Q + log 3 / D * τ) := by rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
    _ ≤ exp B := exp_le_exp.2 hE

/-- The coefficient of `L/D²` in the exponent of the last term is negative. -/
lemma prop43_coeff {A l3 c : ℝ} (hA : 1 ≤ A) (hl3 : 1 ≤ l3) (hc : c ≤ 0.4634) :
    A * c - A / 2 * l3 ≤ -0.035 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ 0.4634 - c),
    mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ l3 - 1)]

/-! ## Proposition 4.3 -/

/-- **Proposition 4.3**, from Lemma 4.1, Proposition 2.2 and Lemma 4.2. -/
theorem proof_proposition_4_3 (h41 : lemma_4_1) (h22 : proposition_2_2) (h42 : lemma_4_2) :
    proposition_4_3 := by
  intro hRH x hx
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [mertens_of_nonpos hx0, abs_zero]
    positivity
  /- The parameters. -/
  obtain ⟨L, hLdef⟩ : ∃ L, L = log x := ⟨_, rfl⟩
  rw [← hLdef] at hx ⊢
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hx
  have hxL : x = exp L := by rw [hLdef, exp_log hx0]
  obtain ⟨r, hr, hr8, hr4, hlogL⟩ := root8_facts hx
  obtain ⟨D, hDdef⟩ : ∃ D, D = 2 * (log L - log 24) := ⟨_, rfl⟩
  obtain ⟨hD152, hD16, hr7, hr44, hrr4, hy_r4, hz_le, hy_le, hz22⟩ :=
    prop43_numbers hx hr hr8 hlogL hDdef
  have hD0 : 0 < D := by linarith only [hD152]
  obtain ⟨N, hNdef⟩ : ∃ N, N = (L / 24) ^ 2 := ⟨_, rfl⟩
  have hND : log N = D := log_N_eq hL0 hDdef hNdef
  have hN4 : 4 ≤ N := by
    rw [hNdef]
    have : 2 ≤ L / 24 := by rw [le_div_iff₀ (by norm_num)]; linarith only [hx]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (L / 24) ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
  have hN1 : 1 < N := by linarith only [hN4]
  have hN0 : 0 < N := by linarith only [hN4]
  obtain ⟨A, hAdef⟩ : ∃ A, A = log (27 / 4) := ⟨_, rfl⟩
  rw [← hAdef]
  have hA1 : 1 < A := hAdef ▸ one_lt_log_27_4
  have hA2 : A < 2 := hAdef ▸ log_27_4_lt_two
  have hA_eq : A = 3 * log 3 - 2 * log 2 := hAdef ▸ log_27_4_eq
  obtain ⟨β, hβdef⟩ : ∃ β, β = A / 2 := ⟨_, rfl⟩
  have hl3 := one_lt_log_three
  have hl3' := log_three_lt_two
  have hl2 := log_two_gt
  have hl2' := log_two_lt
  have hl32 : log (3 / 2) = log 3 - log 2 := log_three_halves_eq
  have hl32p : 0 < log (3 / 2) := log_pos (by norm_num)
  have hl8 : log 8 = 3 * log 2 := log_eight_eq
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = log (3 / 2) / D := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos hl32p hD0
  have hδ4 : δ ≤ 1 / 4 := by
    rw [hδdef, div_le_iff₀ hD0]; linarith only [hl32, hl3', hl2, hD152]
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = 1 / 2 + δ := ⟨_, rfl⟩
  have hu : N ^ (-δ) = 2 / 3 := rpow_neg_delta_eq hD0 hN0 hND hδdef
  have hκ : kappa N δ = log 3 / D := kappa_eq_of hND hu
  have hκ0 : 0 < log 3 / D := div_pos (by linarith only [hl3]) hD0
  have hκ76 : log 3 / D ≤ 1 / 76 := by rw [div_le_iff₀ hD0]; linarith only [hl3', hD152]
  obtain ⟨hJ0, hJ1, hJh⟩ := weightJ_values hN1 hND hD0 hδdef
  rw [← hAdef] at hJ1 hJh
  have hexpD : exp (D / 2) = L / 24 := by
    rw [hDdef, show 2 * (log L - log 24) / 2 = log L - log 24 by ring, exp_sub, exp_log hL0,
      exp_log (by norm_num)]
  /- `S`, `R(t₀)` and `Q = R(t₀) + S`. -/
  obtain ⟨y, hydef⟩ : ∃ y, y = L / D ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z, z = L / D := ⟨_, rfl⟩
  rw [← hydef] at hy_r4 hy_le
  rw [← hzdef] at hz_le hz22
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hz0 : 0 ≤ z := by rw [hzdef]; positivity
  obtain ⟨S, hSdef⟩ : ∃ S, S = 20 + 1.03883 * 4 / 9 * A * y + 11 * r ^ 4 := ⟨_, rfl⟩
  obtain ⟨hX42, hsum42⟩ := h42 N δ hN4 hδ0 hδ4
  have hXS : ∀ t, dirichletX N δ t ≤ S := fun t ↦ by
    have := lemma42_rhs_le hx hNdef hND hu hr4 hAdef
    rw [← hydef, ← hSdef] at this
    exact (hX42 t).trans (hsum42.trans this)
  have hR : remainderR N δ (exp 2) ≤ 2 + A * y / (12 * exp 4) := by
    have := remainderR_le_of hδ0 hND hD152 hA1.le hA2.le hexpD hJ1 hJh
    rwa [← hydef] at this
  have hR0 : 0 ≤ remainderR N δ (exp 2) := by
    unfold remainderR
    have := weightJ_nonneg N hδ0.le (1 / 2)
    have := weightJ_nonneg N hδ0.le 1
    positivity
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    have : 0 ≤ A := by linarith only [hA1]
    positivity
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = remainderR N δ (exp 2) + S := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; linarith only [hR0, hS0]
  obtain ⟨cQ, hcQdef⟩ : ∃ c, c = 1 / (12 * exp 4) + 1.03883 * 4 / 9 := ⟨_, rfl⟩
  have hcQ : cQ ≤ 0.4634 := by
    have : 1 / (12 * exp 4) ≤ 0.0016 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [exp_four_gt]
    rw [hcQdef]
    linarith only [this]
  have hQ : Q ≤ 22 + 11 * r ^ 4 + A * cQ * y := by
    have e : A * cQ * y = A * y / (12 * exp 4) + 1.03883 * 4 / 9 * A * y := by
      rw [hcQdef]
      ring
    rw [hQdef, e]
    linarith only [hR, hSdef]
  have hAcy : A * cQ * y ≤ y := by
    have hcQ0 : 0 ≤ cQ := by rw [hcQdef]; positivity
    have : A * cQ ≤ 2 * 0.4634 := mul_le_mul hA2.le hcQ hcQ0 (by norm_num)
    calc A * cQ * y ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith only [this]) hy0
      _ = y := one_mul y
  /- `T = 8√x e^{-βL/D}`. -/
  have hβ1 : β ≤ 1 := by rw [hβdef]; linarith only [hA2]
  have hβ0 : 0 ≤ β := by rw [hβdef]; linarith only [hA1]
  have hβz : β * z ≤ L / 152 := (mul_le_of_le_one_left hz0 hβ1).trans hz_le
  have hβz0 : 0 ≤ β * z := mul_nonneg hβ0 hz0
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = log 8 + L / 2 - β * z := ⟨_, rfl⟩
  have hl80 : 0 < log 8 := log_pos (by norm_num)
  have hτ_lo : 0.49 * L ≤ τ := by rw [hτdef]; linarith only [hl80, hβz, hx]
  have hτ_hi : τ ≤ 3 + L / 2 := by rw [hτdef]; linarith only [hl8, hl2', hβz0]
  have hτ0 : 0 ≤ τ := by linarith only [hτ_lo, hx]
  have hκτ : log 3 / D * τ ≤ L / 152 + 1 := by
    calc log 3 / D * τ ≤ 1 / 76 * τ := mul_le_mul_of_nonneg_right hκ76 hτ0
      _ ≤ L / 152 + 1 := by linarith only [hτ_hi]
  have hκτ0 : 0 ≤ log 3 / D * τ := mul_nonneg hκ0.le hτ0
  obtain ⟨T, hTdef⟩ : ∃ T, T = exp τ := ⟨_, rfl⟩
  have hT10 : exp 10 ≤ T := by rw [hTdef]; exact exp_le_exp.2 (by linarith only [hτ_lo, hx])
  have hT100 : 100 ≤ T := by
    have := add_one_le_exp τ
    rw [hTdef]
    linarith only [this, hτ_lo, hx]
  have h4x : 4 * x / (3 * T) = exp (L / 2 + β * z) / 6 := by
    have e : exp L / exp τ = exp (L / 2 + β * z) / 8 := by
      rw [← exp_sub, show L - τ = (L / 2 + β * z) - log 8 by rw [hτdef]; ring, exp_sub,
        exp_log (by norm_num)]
    rw [hxL, hTdef]
    calc 4 * exp L / (3 * exp τ) = 4 / 3 * (exp L / exp τ) := by ring
      _ = exp (L / 2 + β * z) / 6 := by rw [e]; ring
  have hσL : σ * L = L / 2 + log (3 / 2) * z := by
    rw [hσdef, hδdef, hzdef]
    field_simp
  have hxσ : x ^ σ = exp (σ * L) := by rw [hxL, ← exp_mul, mul_comm]
  have hF11 : σ * L + log 3 / D * τ =
      L / 2 + β * z + log 3 * log 8 / D - β * log 3 * y := by
    rw [hσL, hτdef, hydef, hzdef, hβdef, hA_eq, hl32]
    field_simp
    ring
  /- Lemma 4.1. -/
  have hxe : exp 1 ≤ x := by rw [hxL]; exact exp_le_exp.2 (by linarith only [hx])
  have hσ1 : 1 / 2 < σ := by rw [hσdef]; linarith only [hδ0]
  have hσ2 : σ ≤ 3 / 4 := by rw [hσdef]; linarith only [hδ4]
  have hσδ : σ - 1 / 2 = δ := by rw [hσdef]; ring
  have h := h41 hRH x σ T N S hxe hσ1 hσ2 hT10 hN1 (by rw [hσδ]; exact hXS)
  dsimp only at h
  rw [← hLdef, hσδ, hκ] at h
  /- The pieces. -/
  obtain ⟨hK0, hK1⟩ := prop43_K (L := L) (by linarith only [hx]) hσ1 hσ2 hT100
  generalize hKdef : 2 * (1 + 1 / L) * (1 + 1 / L - σ) / (π * √(1 - (1 + 1 / L) ^ 2 / T ^ 2)) =
    K at h hK0 hK1
  have hM := prop43_M (κ := log 3 / D) (by linarith only [hκ76]) hQ0
  rw [hQdef] at hM
  have hM0 : 0 ≤ max (16.34 : ℝ) ((1 + 1 / (2 * exp 2)) ^ (log 3 / D) *
      exp (remainderR N δ (exp 2) + S)) := le_max_of_le_left (by norm_num)
  generalize hMdef : max (16.34 : ℝ) ((1 + 1 / (2 * exp 2)) ^ (log 3 / D) *
      exp (remainderR N δ (exp 2) + S)) = M at h hM hM0
  rw [← hQdef] at hM
  have hη := prop43_eta hx hr7 hlogL hτ_lo hτ_hi
  rw [← hTdef] at hη
  generalize hηdef : (1 + 1 / L) * L * log (2 * T / (1 + 1 / L)) / (π * T) = η at h hη
  have hI := integral_segment_le h22 hRH hN1 hδ0 hδ4 hT10 hXS (by rw [hκ]; exact hκ0)
    (by rw [hκ]; linarith only [hκ76])
  rw [hκ, ← hσdef, ← hQdef] at hI
  generalize hIdef : (∫ t in exp 2..T + σ, ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
      ‖riemannZeta (σ + t * I)‖) = I₀ at h hI
  have hc1 : 1 ≤ 1 + 1 / L := by
    have : 0 ≤ 1 / L := by positivity
    linarith only [this]
  have hc2 : 1 + 1 / L ≤ 2 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith only [hx]
    linarith only [this]
  generalize hc₁ : 1 + 1 / L = c₁ at h hc1 hc2
  /- The comparisons of exponents. -/
  have hl32z : log (3 / 2) * z ≤ z / 2 := by
    have : log (3 / 2) ≤ 1 / 2 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith only [this]
    have := mul_le_mul_of_nonneg_right this hz0
    linarith only [this]
  have hΔ := prop43_Delta (L := L) (x := x) (σ := σ) (T := T) (τ := τ) (κ := log 3 / D)
    (K := K) (M := M) (c₁ := c₁) (Q := Q) (Λ := L / 2 + β * z - 8) (by linarith only [hx]) hxL
    hTdef (by linarith only [hT100]) (by linarith only [hσ1]) (by linarith only [hσ2]) hκ0.le hK0
    hK1 hM0 hM hc1 hc2 (by linarith only [hx, hβz0])
    (by linarith only [hτdef, hlogL, hr7, hr, hβz, hl80, hx])
    (by linarith only [hτdef, hlogL, hr7, hr, hβz, hκτ, hl80, hx])
    (by linarith only [hτdef, hσL, hl32z, hz_le, hQ, hAcy, hy_le, hr44, hβz, hκτ, hl80, hx])
  rw [show L / 2 + β * z - 8 + 2 = L / 2 + β * z - 6 by ring] at hΔ
  have hβl : β * z - log (3 / 2) * z = log 3 / 2 * z := by
    rw [← sub_mul, hβdef, hA_eq, hl32]
    ring
  have hl3z : z ≤ log 3 * z := le_mul_of_one_le_left hz0 hl3.le
  have h3 := prop43_third (L := L) (x := x) (σ := σ) (T := T) (B := L / 2 + β * z - 6) hσ1
    (by linarith only [hσ2]) hT100 hxσ (by linarith only [hσL, hβl, hl3z, hz22])
  have h38 : log 3 * log 8 / D ≤ 0.03 := by
    rw [div_le_iff₀ hD0]
    have : log 3 * log 8 ≤ 2 * 2.08 :=
      mul_le_mul hl3'.le (by linarith only [hl8, hl2']) hl80.le (by norm_num)
    linarith only [this, hD152]
  have hk : (A * cQ - A / 2 * log 3) * y ≤ -0.035 * y :=
    mul_le_mul_of_nonneg_right (prop43_coeff hA1.le hl3.le hcQ) hy0
  have hβy : β * log 3 * y = A / 2 * log 3 * y := by rw [hβdef]
  have h4 := prop43_fourth (L := L) (x := x) (σ := σ) (T := T) (τ := τ) (D := D) (Q := Q)
    (I₀ := I₀) (B := L / 2 + β * z - 6) hxσ hTdef (by linarith only [hD152]) hl3.le hI
    (by linarith only [hF11, h38, hQ, hk, hβy, hy_r4, hD16, hrr4, hr])
  /- The conclusion. -/
  have hsx : √x = exp (L / 2) := by rw [hxL]; exact (exp_half L).symm
  have hexp : A / 4 * (L / (log L - log 24)) = β * z := by
    have : log L - log 24 ≠ 0 := by
      linarith only [eighty_lt_log hx, log_24_lt_four]
    rw [hβdef, hzdef, hDdef]
    field_simp
    ring
  rw [hsx, hexp, div_mul_eq_mul_div, ← exp_add]
  set E := exp (L / 2 + β * z) with hE
  have hE0 : 0 < E := exp_pos _
  have hE6 : exp (L / 2 + β * z - 6) = E * exp (-6) := by rw [hE, ← exp_add]; ring_nf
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

/-! ## Consequences for (1.4) -/

/-- `bound c x` increases with `c` when `log log x ≥ 0`. -/
lemma bound_mono {c c' x : ℝ} (hcc : c ≤ c') (hx : 0 ≤ log x) (hxx : 0 ≤ log (log x)) :
    bound c x ≤ bound c' x := by
  unfold bound
  have : 0 ≤ log x / log (log x) := div_nonneg hx hxx
  gcongr

lemma log_24_lt : log 24 < 3.2 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h : exp 3.2 = exp 3 * exp 0.2 := by rw [← exp_add]; norm_num
  rw [h]
  have h3 := exp_three_gt
  have h2 := add_one_le_exp (0.2 : ℝ)
  nlinarith

lemma log_27_4_lt : log (27 / 4) < 1.92 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h : exp 1.92 = exp 2 * exp (-0.08) := by rw [← exp_add]; norm_num
  rw [h]
  have h2 := exp_two_gt
  have h1 := add_one_le_exp (-0.08 : ℝ)
  nlinarith

/-- (1.4) with `c = 1/2` for `log x ≥ 10^40`, from Proposition 4.3 (the note: "In particular, (1.4)
holds with `c = (β/2)(1 - log 24/log log x)^{-1} ≤ 0.4945` for `log x ≥ 10^40`"). -/
theorem bound_half_of_proposition_4_3 (h43 : proposition_4_3) :
    RiemannHypothesis → ∀ x : ℝ, 10 ^ 40 ≤ log x → |mertens x| ≤ bound 0.5 x := by
  intro hRH x hx
  refine (h43 hRH x hx).trans ?_
  unfold bound
  have hL0 : 0 < log x := lt_of_lt_of_le (by norm_num) hx
  have hll := eighty_lt_log hx
  have h24 := log_24_lt
  have hA := log_27_4_lt
  have hA0 : 0 < log (27 / 4) := log_pos (by norm_num)
  have hd : 0 < log (log x) - log 24 := by linarith
  have hk : 6.4 ≤ log (log x) * (2 - log (27 / 4)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ log (log x) - 80)
      (by linarith : (0 : ℝ) ≤ 2 - log (27 / 4) - 0.08)]
  have hexp : log (27 / 4) / 4 * (log x / (log (log x) - log 24)) ≤
      0.5 * (log x / log (log x)) := by
    rw [div_mul_div_comm,
      show (0.5 : ℝ) * (log x / log (log x)) = log x / (2 * log (log x)) by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring,
      div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hs : 0 ≤ √x := sqrt_nonneg x
  calc √x / 5 * exp (log (27 / 4) / 4 * (log x / (log (log x) - log 24)))
      ≤ √x * exp (0.5 * (log x / log (log x))) := by
        gcongr
        linarith

end MertensNote
