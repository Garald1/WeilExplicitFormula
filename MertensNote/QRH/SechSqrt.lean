/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Explicit

/-!
# `√2 ∫ S_η(y) √|y| dy ≤ 0.675`

The constant `0.675` of the first term of `R*` in Proposition 2.6; the note gives
`√2 ∫ S_η(y) √|y| dy = (4/π) √η β(3/2) = 0.6740…`. Here, for `u ≥ 0` and odd `K`,
`1/cosh u ≤ 2 ∑_{k<K} (-1)^k e^{-(2k+1)u} - e^{-(2K+1)u}` (the mean of two consecutive partial sums
of `2e^{-u}/(1 + e^{-2u})`, `inv_cosh_le_alt`), and `∫_0^∞ √u e^{-ru} du = (√π/2) r^{-3/2}`
(Mathlib's `Γ`-integral). With `K = 11` this gives
`√2 ∫ S_η √|·| ≤ √(3/2) (2 ∑_{k<11} (-1)^k (2k+1)^{-3/2} - 23^{-3/2})/π ≤ 0.6743`, with rational
bounds for `√(1/(2k+1))` (`sqb`).
-/

open Real MeasureTheory Set

noncomputable section

namespace MertensNote

namespace QRH

/-- For `u ≥ 0` and odd `K`, `1/cosh u ≤ 2 ∑_{k<K} (-1)^k e^{-(2k+1)u} - e^{-(2K+1)u}`. -/
lemma inv_cosh_le_alt {u : ℝ} (hu : 0 ≤ u) {K : ℕ} (hK : Odd K) :
    1 / Real.cosh u ≤ 2 * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * Real.exp (-((2 * k + 1) * u)) -
      Real.exp (-((2 * K + 1) * u)) := by
  set E := Real.exp (-u) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by rw [hE, Real.exp_le_one_iff]; linarith
  have hexp : ∀ n : ℕ, Real.exp (-((2 * n + 1) * u)) = E ^ (2 * n + 1) := by
    intro n
    rw [hE, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hexp]
  have hsum : ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * E ^ (2 * k + 1) =
      E * (1 + (E ^ 2) ^ K) / (1 + E ^ 2) := by
    have h : ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * E ^ (2 * k + 1) =
        E * ∑ k ∈ Finset.range K, (-E ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_pow, pow_succ, pow_mul]
      ring
    have hgeom := geom_sum_eq (x := -E ^ 2) (by nlinarith) K
    rw [h, hgeom, hK.neg_pow]
    have h1 : (1 : ℝ) + E ^ 2 ≠ 0 := by positivity
    have h2 : -E ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have hcosh : 1 / Real.cosh u = 2 * E / (1 + E ^ 2) := by
    rw [Real.cosh_eq, hE, Real.exp_neg]
    have := Real.exp_pos u
    field_simp
  rw [hcosh, hsum, show E ^ (2 * K + 1) = E * (E ^ 2) ^ K by rw [pow_succ, pow_mul]; ring]
  have hq : 0 ≤ (E ^ 2) ^ K := by positivity
  have hd : 0 ≤ E * (E ^ 2) ^ K * (1 - E ^ 2) / (1 + E ^ 2) := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (mul_nonneg hE0.le hq) (by nlinarith)
  have e : 2 * (E * (1 + (E ^ 2) ^ K) / (1 + E ^ 2)) - E * (E ^ 2) ^ K - 2 * E / (1 + E ^ 2) =
      E * (E ^ 2) ^ K * (1 - E ^ 2) / (1 + E ^ 2) := by
    field_simp
    ring
  linarith

/-- `J(r) = (√π/2)(1/r)√(1/r)`, the value of `∫_0^∞ √u e^{-ru} du`. -/
def Jr (r : ℝ) : ℝ := Real.sqrt π / 2 * (1 / r * Real.sqrt (1 / r))

/-- `∫_0^∞ √u e^{-ru} du = (√π/2) r^{-3/2}`. -/
lemma integral_sqrt_mul_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u ↦ Real.sqrt u * Real.exp (-(r * u))) (Ioi 0) ∧
      ∫ u in Ioi 0, Real.sqrt u * Real.exp (-(r * u)) = Jr r := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hr
  have e1 : EqOn (fun u : ℝ ↦ u ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(r * u)))
      (fun u ↦ Real.sqrt u * Real.exp (-(r * u))) (Ioi 0) := by
    intro u _
    show u ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(r * u)) = Real.sqrt u * Real.exp (-(r * u))
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [setIntegral_congr_fun measurableSet_Ioi e1] at h
  have hG : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hr' : (1 / r) ^ (3 / 2 : ℝ) = 1 / r * Real.sqrt (1 / r) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hG, hr'] at h
  refine ⟨?_, by rw [h, Jr]; ring⟩
  by_contra hni
  rw [integral_undef hni] at h
  have : 0 < 1 / r * Real.sqrt (1 / r) * (Real.sqrt π / 2) := by
    have := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 / r)
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  linarith

/-- `∫_0^∞ √u/cosh(cu) du ≤ 2 ∑_{k<K} (-1)^k J((2k+1)c) - J((2K+1)c)` for odd `K`. -/
lemma integral_sqrt_div_cosh_le {c : ℝ} (hc : 0 < c) {K : ℕ} (hK : Odd K) :
    IntegrableOn (fun u ↦ Real.sqrt u / Real.cosh (c * u)) (Ioi 0) ∧
      ∫ u in Ioi 0, Real.sqrt u / Real.cosh (c * u) ≤
        2 * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * Jr ((2 * k + 1) * c) - Jr ((2 * K + 1) * c) := by
  have hJ : ∀ n : ℕ,
      IntegrableOn (fun u ↦ Real.sqrt u * Real.exp (-((2 * n + 1) * c * u))) (Ioi 0) ∧
        ∫ u in Ioi 0, Real.sqrt u * Real.exp (-((2 * n + 1) * c * u)) = Jr ((2 * n + 1) * c) :=
    fun n ↦ integral_sqrt_mul_exp (by positivity)
  set g : ℝ → ℝ := fun u ↦ 2 * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
      (Real.sqrt u * Real.exp (-((2 * k + 1) * c * u))) -
      Real.sqrt u * Real.exp (-((2 * K + 1) * c * u)) with hg
  have hsi : IntegrableOn (fun u ↦ ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
      (Real.sqrt u * Real.exp (-((2 * k + 1) * c * u)))) (Ioi 0) :=
    integrable_finsetSum _ fun k _ ↦ (hJ k).1.const_mul ((-1 : ℝ) ^ k)
  have hgi : IntegrableOn g (Ioi 0) := (hsi.const_mul 2).sub (hJ K).1
  have hgint : ∫ u in Ioi 0, g u =
      2 * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * Jr ((2 * k + 1) * c) - Jr ((2 * K + 1) * c) := by
    simp only [hg]
    rw [integral_sub (hsi.const_mul 2) (hJ K).1, integral_const_mul,
      integral_finsetSum _ fun k _ ↦ (hJ k).1.const_mul _, (hJ K).2]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, (hJ k).2]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), Real.sqrt u / Real.cosh (c * u) ≤ g u := by
    intro u hu
    have hu0 : (0 : ℝ) ≤ c * u := mul_nonneg hc.le (le_of_lt hu)
    have h := inv_cosh_le_alt hu0 hK
    have e : ∀ n : ℕ, Real.exp (-((2 * n + 1) * (c * u))) = Real.exp (-((2 * n + 1) * c * u)) :=
      fun n ↦ by rw [← mul_assoc]
    simp_rw [e] at h
    have hs := Real.sqrt_nonneg u
    have hsum : Real.sqrt u * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
        Real.exp (-((2 * k + 1) * c * u)) = ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
          (Real.sqrt u * Real.exp (-((2 * k + 1) * c * u))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc Real.sqrt u / Real.cosh (c * u) = Real.sqrt u * (1 / Real.cosh (c * u)) := by ring
      _ ≤ Real.sqrt u * (2 * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
            Real.exp (-((2 * k + 1) * c * u)) - Real.exp (-((2 * K + 1) * c * u))) :=
          mul_le_mul_of_nonneg_left h hs
      _ = g u := by
          simp only [hg]
          rw [← hsum]
          ring
  have hfm : Measurable fun u : ℝ ↦ Real.sqrt u / Real.cosh (c * u) := by fun_prop
  have hfi : IntegrableOn (fun u ↦ Real.sqrt u / Real.cosh (c * u)) (Ioi 0) := by
    refine hgi.mono' hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg u) (Real.cosh_pos _).le)]
    exact hpt u hu
  refine ⟨hfi, ?_⟩
  rw [← hgint]
  exact setIntegral_mono_on hfi hgi measurableSet_Ioi hpt

/-- An even function integrable on `(0, ∞)` is integrable on `ℝ`. -/
lemma integrable_comp_abs' {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable fun x ↦ f |x| := by
  have hf' : IntegrableOn (fun x ↦ f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx ↦ by rw [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf'
  have := int_Iic.union hf'
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma Jr_mul {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    Jr (m * c) = Jr c * (1 / m * Real.sqrt (1 / m)) := by
  unfold Jr
  rw [show 1 / (m * c) = 1 / m * (1 / c) by field_simp,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / m)]
  ring

lemma Jr_c : Jr (4 * π / 3) = 3 / (8 * π) * Real.sqrt (3 / 4) := by
  have hπ := Real.pi_pos
  have h : Real.sqrt π * Real.sqrt (1 / (4 * π / 3)) = Real.sqrt (3 / 4) := by
    rw [← Real.sqrt_mul hπ.le]
    congr 1
    field_simp
  unfold Jr
  rw [show Real.sqrt π / 2 * (1 / (4 * π / 3) * Real.sqrt (1 / (4 * π / 3))) =
    1 / 2 * (1 / (4 * π / 3)) * (Real.sqrt π * Real.sqrt (1 / (4 * π / 3))) by ring, h]
  field_simp
  ring

lemma kerR_abs (x : ℝ) : kerR |x| = kerR x := by
  unfold kerR
  rw [← Real.cosh_abs (4 * π / 3 * x), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * π / 3)]

/-- Rational bounds for `√(1/(2k+1))`: from above for even `k`, from below for odd `k`. -/
def sqb : ℕ → ℝ
  | 0 => 1
  | 1 => 0.5773502
  | 2 => 0.4472136
  | 3 => 0.3779644
  | 4 => 0.3333334
  | 5 => 0.3015113
  | 6 => 0.2773501
  | 7 => 0.2581988
  | 8 => 0.2425357
  | 9 => 0.2294157
  | 10 => 0.2182179
  | 11 => 0.2085144
  | _ => 0

lemma sqrt_le_of_le_sq {a u : ℝ} (hu : 0 ≤ u) (h : a ≤ u ^ 2) : Real.sqrt a ≤ u :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hu).le

lemma le_sqrt_of_sq_le {a l : ℝ} (hl : 0 ≤ l) (h : l ^ 2 ≤ a) : l ≤ Real.sqrt a :=
  (Real.sqrt_sq hl).symm.le.trans (Real.sqrt_le_sqrt h)

lemma term_le (k : ℕ) (hk : k < 12) :
    (-1 : ℝ) ^ k * (1 / (2 * k + 1) * Real.sqrt (1 / (2 * k + 1))) ≤
      (-1 : ℝ) ^ k * (1 / (2 * k + 1) * sqb k) := by
  have hm : (0 : ℝ) < 1 / (2 * k + 1) := by positivity
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, one_mul, one_mul]
    refine mul_le_mul_of_nonneg_left (sqrt_le_of_le_sq ?_ ?_) hm.le
    · interval_cases k <;> norm_num [sqb]
    · interval_cases k <;> first | (exfalso; revert he; decide) | norm_num [sqb]
  · rw [ho.neg_one_pow, neg_one_mul, neg_one_mul, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_ ?_) hm.le
    · interval_cases k <;> norm_num [sqb]
    · interval_cases k <;> first | (exfalso; revert ho; decide) | norm_num [sqb]

/-- `√u/cosh(4πu/3)`. -/
def sechSqrt (u : ℝ) : ℝ := Real.sqrt u / Real.cosh (4 * π / 3 * u)

/-- **`√2 ∫ S_η(y) √|y| dy ≤ 0.675`.** -/
theorem kerR_sqrt_bound :
    Integrable (fun y ↦ kerR y * Real.sqrt |y|) ∧
      Real.sqrt 2 * ∫ y, kerR y * Real.sqrt |y| ≤ 0.675 := by
  have hπ := Real.pi_pos
  have hc : (0 : ℝ) < 4 * π / 3 := by positivity
  obtain ⟨hi, hle⟩ := integral_sqrt_div_cosh_le hc (K := 11) (by decide)
  have hi' : IntegrableOn sechSqrt (Ioi 0) := hi
  set S := ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * (1 / (2 * k + 1) * Real.sqrt (1 / (2 * k + 1)))
    with hSdef
  set b11 := 1 / (2 * ((11 : ℕ) : ℝ) + 1) * Real.sqrt (1 / (2 * ((11 : ℕ) : ℝ) + 1)) with hb11def
  have hsumJ : ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * Jr ((2 * k + 1) * (4 * π / 3)) =
      Jr (4 * π / 3) * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Jr_mul (by positivity) hc]
    ring
  have hJ11 : Jr ((2 * ((11 : ℕ) : ℝ) + 1) * (4 * π / 3)) = Jr (4 * π / 3) * b11 :=
    Jr_mul (by positivity) hc
  have hle' : ∫ u in Ioi 0, sechSqrt u ≤
      2 * (3 / (8 * π) * Real.sqrt (3 / 4) * S) - 3 / (8 * π) * Real.sqrt (3 / 4) * b11 := by
    have h : ∫ u in Ioi 0, sechSqrt u ≤
        2 * ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * Jr ((2 * k + 1) * (4 * π / 3)) -
          Jr ((2 * ((11 : ℕ) : ℝ) + 1) * (4 * π / 3)) := hle
    rw [hsumJ, hJ11, Jr_c] at h
    exact h
  have e : (fun y ↦ kerR y * Real.sqrt |y|) = fun y ↦ 4 / 3 * sechSqrt |y| := by
    funext y
    rw [← kerR_abs y]
    unfold kerR sechSqrt
    ring
  rw [e]
  refine ⟨(integrable_comp_abs' hi').const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_abs (f := sechSqrt)]
  -- the numerical bounds
  have hS : S ≤ ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * (1 / (2 * k + 1) * sqb k) :=
    Finset.sum_le_sum fun k hk ↦ term_le k (by have := Finset.mem_range.1 hk; omega)
  have hR : ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * (1 / (2 * k + 1) * sqb k) ≤ 0.8693297 := by
    norm_num [Finset.sum_range_succ, sqb]
  have hsq11 : (0.2085144 : ℝ) ≤ Real.sqrt (1 / (2 * ((11 : ℕ) : ℝ) + 1)) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb11' : 1 / 23 * 0.2085144 ≤ b11 := by
    rw [hb11def]
    have h23 : (1 : ℝ) / (2 * ((11 : ℕ) : ℝ) + 1) = 1 / 23 := by norm_num
    rw [h23] at hsq11 ⊢
    exact mul_le_mul_of_nonneg_left hsq11 (by norm_num)
  have hB : 2 * S - b11 ≤ 1.7295936 := by
    have hS' := hS.trans hR
    norm_num at hS' hb11' ⊢
    linarith
  have hA : Real.sqrt 2 * Real.sqrt (3 / 4) ≤ 1.224745 := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact sqrt_le_of_le_sq (by norm_num) (by norm_num)
  have hA0 : 0 ≤ Real.sqrt 2 * Real.sqrt (3 / 4) := by positivity
  have hπ6 : 3.141592 ≤ π := Real.pi_gt_d6.le
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set I0 := ∫ x in Ioi (0 : ℝ), sechSqrt x with hI0
  have h1 : Real.sqrt 2 * (4 / 3 * (2 * I0)) ≤
      Real.sqrt 2 * Real.sqrt (3 / 4) * (2 * S - b11) / π := by
    have h2 : Real.sqrt 2 * (4 / 3 * (2 * I0)) ≤ Real.sqrt 2 * (4 / 3 * (2 *
        (2 * (3 / (8 * π) * Real.sqrt (3 / 4) * S) - 3 / (8 * π) * Real.sqrt (3 / 4) * b11))) := by
      gcongr
    refine h2.trans (le_of_eq ?_)
    field_simp
    ring
  have h3 : Real.sqrt 2 * Real.sqrt (3 / 4) * (2 * S - b11) ≤ 1.224745 * 1.7295936 := by
    nlinarith [mul_nonneg hA0 (sub_nonneg.2 hB),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.7295936) (sub_nonneg.2 hA)]
  calc Real.sqrt 2 * (4 / 3 * (2 * I0))
      ≤ Real.sqrt 2 * Real.sqrt (3 / 4) * (2 * S - b11) / π := h1
    _ ≤ 1.224745 * 1.7295936 / π := by gcongr
    _ ≤ 1.224745 * 1.7295936 / 3.141592 := by gcongr
    _ ≤ 0.675 := by norm_num

end QRH

end MertensNote
