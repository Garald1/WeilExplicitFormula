/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Elementary
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounds for `G` in the proof of Lemma 4.1

`G(s) = ∑_{n ≤ x} μ(n) n^{-s}` and `H = 1/ζ - G`. With `χ(n) = 1` if neither `4` nor `9` divides
`n` (so `|μ| ≤ χ`), the note's bounds, for `u = Re s`:
* `|x^s G(s)| ≤ 2x/(3(1 + |u|)) + 8/3` for `u ≤ 0`;
* `|x^s H(s)| ≤ 2x/(3(u - 1)) + 8/3` for `u > 1`;
* `|x^s G(s)| ≤ e x (1 + log x)` for `0 ≤ u ≤ c₁ = 1 + 1/log x`.

The first two come from the layer-cake formula for finite sums (`sum_mul_le_integral`) and the
counting fact `chi_count`: an interval of length `ℓ` contains at most `2ℓ/3 + 8/3` integers with
`χ(n) = 1`.
-/

open Real MeasureTheory

namespace MertensNote

/-- `χ(n) = 1` if neither `4` nor `9` divides `n`, and `0` otherwise. -/
noncomputable def chi49 (n : ℕ) : ℝ := if ¬ 4 ∣ n ∧ ¬ 9 ∣ n then 1 else 0

lemma chi49_nonneg (n : ℕ) : 0 ≤ chi49 n := by
  unfold chi49
  split_ifs <;> norm_num

lemma abs_moebius_le_chi49 (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ chi49 n := by
  unfold chi49
  split_ifs with h
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · have hsq : ¬ Squarefree n := by
      intro hn
      rcases not_and_or.1 h with h4 | h9
      · obtain ⟨k, rfl⟩ := not_not.1 h4
        have := hn 2 ⟨k, by ring⟩
        simp at this
      · obtain ⟨k, rfl⟩ := not_not.1 h9
        have := hn 3 ⟨k, by ring⟩
        simp at this
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- **Counting.** A finite set of naturals in `[a, b]` has at most `2(b - a)/3 + 8/3` elements with
`χ(n) = 1`. -/
lemma sum_chi49_le (hcount : chi_count) (S : Finset ℕ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ n ∈ S, a ≤ n ∧ (n : ℝ) ≤ b) :
    ∑ n ∈ S, chi49 n ≤ 2 / 3 * (b - a) + 8 / 3 := by
  rcases lt_or_ge b 0 with hb | hb
  · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun n hn ↦ by
      have := (hS n hn).2
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    subst this
    simp
    linarith
  set A := ⌈a⌉₊
  set B := ⌊b⌋₊
  have hsub : S ⊆ Finset.Ico A (B + 1) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    simp only [Finset.mem_Ico]
    exact ⟨Nat.ceil_le.2 h1, Nat.lt_succ_of_le (Nat.le_floor h2)⟩
  have hle : ∑ n ∈ S, chi49 n ≤ ∑ n ∈ Finset.Ico A (B + 1), chi49 n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ chi49_nonneg n
  refine hle.trans ?_
  rcases lt_or_ge (B + 1) A with hBA | hBA
  · rw [Finset.Ico_eq_empty_of_le hBA.le]
    simp
    linarith
  obtain ⟨m, hm⟩ : ∃ m, B + 1 = A + m := ⟨B + 1 - A, by omega⟩
  have hsum : ∑ n ∈ Finset.Ico A (B + 1), chi49 n =
      (((Finset.Ico A (A + m)).filter (fun n ↦ ¬ 4 ∣ n ∧ ¬ 9 ∣ n)).card : ℝ) := by
    rw [hm, Finset.card_filter]
    push_cast
    rfl
  rw [hsum]
  refine (hcount A m).trans ?_
  have hA : a ≤ (A : ℝ) := Nat.le_ceil a
  have hB : (B : ℝ) ≤ b := Nat.floor_le hb
  have hmA : (m : ℝ) = B + 1 - A := by
    have : ((B + 1 : ℕ) : ℝ) = ((A + m : ℕ) : ℝ) := by rw [hm]
    push_cast at this
    linarith
  rw [hmA]
  linarith

/-- `∫_0^1 1_{y ≤ c} dy = c` for `0 ≤ c ≤ 1`. -/
lemma integral_ite_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ y in (0 : ℝ)..1, (if y ≤ c then (1 : ℝ) else 0) = c := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ ↦ if y ≤ c then (1 : ℝ) else 0) volume a b :=
    fun a b ↦ by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ ?_
      · exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      · refine ae_of_all _ fun y ↦ ?_
        dsimp only
        split_ifs <;> simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c 1)]
  have h1 : ∫ y in (0 : ℝ)..c, (if y ≤ c then (1 : ℝ) else 0) = ∫ y in (0 : ℝ)..c, (1 : ℝ) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ by
      rw [Set.uIoc_of_le hc0] at hy
      simp [hy.2])
  have h2 : ∫ y in c..1, (if y ≤ c then (1 : ℝ) else 0) = ∫ y in c..1, (0 : ℝ) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ by
      rw [Set.uIoc_of_le hc1] at hy
      simp [not_le.2 hy.1])
  rw [h1, h2]
  simp

/-- **The layer-cake formula for finite sums.** If `0 ≤ c_i ≤ 1` and, for `0 < y < 1`,
the sum of `w_i` over `c_i ≥ y` is at most `B(y)`, then `∑ w_i c_i ≤ ∫_0^1 B`. -/
lemma sum_mul_le_integral {ι : Type*} (S : Finset ι) (w c : ι → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i ∧ c i ≤ 1) (B : ℝ → ℝ) (hB : IntervalIntegrable B volume 0 1)
    (hcount : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∑ i ∈ S.filter (fun i ↦ y ≤ c i), w i ≤ B y) :
    ∑ i ∈ S, w i * c i ≤ ∫ y in (0 : ℝ)..1, B y := by
  classical
  have hint : ∀ i, IntervalIntegrable (fun y : ℝ ↦ if y ≤ c i then (1 : ℝ) else 0) volume 0 1 :=
    fun i ↦ by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ ?_
      · exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      · refine ae_of_all _ fun y ↦ ?_
        dsimp only
        split_ifs <;> simp
  have hsumint : IntervalIntegrable
      (fun y : ℝ ↦ ∑ i ∈ S, w i * (if y ≤ c i then (1 : ℝ) else 0)) volume 0 1 := by
    have := IntervalIntegrable.sum S fun i _ ↦ (hint i).const_mul (w i)
    have heq : (fun y : ℝ ↦ ∑ i ∈ S, w i * (if y ≤ c i then (1 : ℝ) else 0)) =
        ∑ i ∈ S, fun y : ℝ ↦ w i * (if y ≤ c i then (1 : ℝ) else 0) := by
      funext y
      simp [Finset.sum_apply]
    rw [heq]
    exact this
  have h1 : ∑ i ∈ S, w i * c i =
      ∫ y in (0 : ℝ)..1, ∑ i ∈ S, w i * (if y ≤ c i then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hint i).const_mul _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_ite_le (hc i hi).1 (hc i hi).2]
  rw [h1]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one hsumint hB ?_
  have hnull : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : (volume : Measure ℝ) {(0 : ℝ), 1} = 0 :=
      (Set.toFinite _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hy'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    exact ⟨lt_of_le_of_ne hy'.1 (Ne.symm hy.1), lt_of_le_of_ne hy'.2 hy.2⟩
  filter_upwards [hnull] with y hy
  refine Eq.trans_le ?_ (hcount y hy)
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- `|x^s G(s)| ≤ 2x/(3(1 + v)) + 8/3` for `u = -v ≤ 0`: the real inequality. -/
lemma sum_chi_rpow_le (hcount : chi_count) {x v : ℝ} (hx : 1 ≤ x) (hv : 0 ≤ v) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, chi49 n * ((n : ℝ) / x) ^ v ≤ 2 / 3 * x / (1 + v) + 8 / 3 := by
  have hx0 : 0 < x := by linarith
  have hmem : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ x := fun n hn ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact ⟨by exact_mod_cast h1, (Nat.le_floor_iff hx0.le).1 h2⟩
  rcases hv.eq_or_lt with rfl | hv
  · simp only [Real.rpow_zero, mul_one, add_zero, div_one]
    have := sum_chi49_le hcount (Finset.Icc 1 ⌊x⌋₊) (a := 0) (b := x) hx0.le fun n hn ↦
      ⟨n.cast_nonneg, (hmem n hn).2⟩
    linarith
  have hc : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, 0 ≤ ((n : ℝ) / x) ^ v ∧ ((n : ℝ) / x) ^ v ≤ 1 := fun n hn ↦
    ⟨by positivity, Real.rpow_le_one (by positivity) ((div_le_one hx0).2 (hmem n hn).2) hv.le⟩
  have hr : -1 < 1 / v := by
    have : 0 < 1 / v := by positivity
    linarith
  have hB : IntervalIntegrable (fun y : ℝ ↦ 2 / 3 * (x - x * y ^ (1 / v)) + 8 / 3) volume 0 1 :=
    ((intervalIntegrable_const.sub
      ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul x)).const_mul _).add
      intervalIntegrable_const
  have key := sum_mul_le_integral (Finset.Icc 1 ⌊x⌋₊) chi49 (fun n ↦ ((n : ℝ) / x) ^ v) hc _ hB
    (fun y hy ↦ ?_)
  · refine key.trans (le_of_eq ?_)
    have hint : ∫ y in (0 : ℝ)..1, y ^ (1 / v) = 1 / (1 / v + 1) := by
      rw [integral_rpow (Or.inl hr), Real.one_rpow,
        Real.zero_rpow (by positivity : (1 / v + 1) ≠ 0)]
      ring
    rw [intervalIntegral.integral_add (((intervalIntegrable_const.sub
      ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul x)).const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul x),
      intervalIntegral.integral_const_mul, hint]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    field_simp
    ring
  · have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    refine sum_chi49_le hcount _ (a := x * y ^ (1 / v)) (b := x) ?_ fun n hn ↦ ?_
    · have : y ^ (1 / v) ≤ 1 := Real.rpow_le_one hy0.le hy1.le (by positivity)
      nlinarith
    · obtain ⟨hn, hyn⟩ := Finset.mem_filter.1 hn
      refine ⟨?_, (hmem n hn).2⟩
      have h1 : y ^ (1 / v) ≤ (((n : ℝ) / x) ^ v) ^ (1 / v) :=
        Real.rpow_le_rpow hy0.le hyn (by positivity)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hv.ne', Real.rpow_one] at h1
      rw [le_div_iff₀ hx0] at h1
      linarith

/-- `|x^s H(s)| ≤ 2x/(3(u - 1)) + 8/3` for `u > 1`: the real inequality, for every partial sum. -/
lemma sum_chi_rpow_tail_le (hcount : chi_count) {x u : ℝ} (hx : 1 ≤ x) (hu : 1 < u) (M : ℕ) :
    ∑ n ∈ Finset.Ico (⌊x⌋₊ + 1) M, chi49 n * (x / n) ^ u ≤ 2 / 3 * x / (u - 1) + 8 / 3 := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hmem : ∀ n ∈ Finset.Ico (⌊x⌋₊ + 1) M, x < n := fun n hn ↦ by
    have h1 := (Finset.mem_Ico.1 hn).1
    have h2 := Nat.lt_floor_add_one x
    have h3 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hc : ∀ n ∈ Finset.Ico (⌊x⌋₊ + 1) M, 0 ≤ (x / (n : ℝ)) ^ u ∧ (x / (n : ℝ)) ^ u ≤ 1 := fun n hn ↦ by
    have hn0 : (0 : ℝ) < n := lt_trans hx0 (hmem n hn)
    exact ⟨by positivity, Real.rpow_le_one (by positivity)
      ((div_le_one hn0).2 (hmem n hn).le) hu0.le⟩
  have hr : -1 < -(1 / u) := by
    have : 1 / u < 1 := by rw [div_lt_one hu0]; exact hu
    linarith
  have hB : IntervalIntegrable (fun y : ℝ ↦ 2 / 3 * (x * y ^ (-(1 / u)) - x) + 8 / 3) volume 0 1 :=
    ((((intervalIntegral.intervalIntegrable_rpow' hr).const_mul x).sub
      intervalIntegrable_const).const_mul _).add intervalIntegrable_const
  have key := sum_mul_le_integral (Finset.Ico (⌊x⌋₊ + 1) M) chi49 (fun n ↦ (x / (n : ℝ)) ^ u) hc _ hB
    (fun y hy ↦ ?_)
  · refine key.trans (le_of_eq ?_)
    have hint : ∫ y in (0 : ℝ)..1, y ^ (-(1 / u)) = 1 / (-(1 / u) + 1) := by
      rw [integral_rpow (Or.inl hr), Real.one_rpow,
        Real.zero_rpow (by linarith : (-(1 / u) + 1) ≠ 0)]
      ring
    have h3 : 1 / (-(1 / u) + 1) = u / (u - 1) := by
      rw [show -(1 / u) + 1 = (u - 1) / u by field_simp; ring, one_div_div]
    rw [intervalIntegral.integral_add ((((intervalIntegral.intervalIntegrable_rpow' hr).const_mul
      x).sub intervalIntegrable_const).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul x)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hint, h3]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hu1 : u - 1 ≠ 0 := by linarith
    field_simp
    ring
  · have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    have hy' : 1 ≤ y ^ (-(1 / u)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1.le (by
        have : 0 ≤ 1 / u := by positivity
        linarith)
    refine sum_chi49_le hcount _ (a := x) (b := x * y ^ (-(1 / u))) (by nlinarith) fun n hn ↦ ?_
    obtain ⟨hn, hyn⟩ := Finset.mem_filter.1 hn
    have hn0 : (0 : ℝ) < n := lt_trans hx0 (hmem n hn)
    refine ⟨(hmem n hn).le, ?_⟩
    have h1 : y ^ (1 / u) ≤ ((x / (n : ℝ)) ^ u) ^ (1 / u) :=
      Real.rpow_le_rpow hy0.le hyn (by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hu0.ne', Real.rpow_one] at h1
    rw [le_div_iff₀ hn0] at h1
    rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith

/-- `|x^s G(s)| ≤ e x (1 + log x)` for `0 ≤ u ≤ 1 + 1/log x`: the real inequality. -/
lemma sum_rpow_le_exp {x u : ℝ} (hx : 1 < x) (hu : u ≤ 1 + 1 / Real.log x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x / n) ^ u ≤ Real.exp 1 * x * (1 + Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hmem : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ x := fun n hn ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact ⟨by exact_mod_cast h1, (Nat.le_floor_iff hx0.le).1 h2⟩
  have hxc : x ^ (1 + 1 / Real.log x) = Real.exp 1 * x := by
    rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0,
      mul_one_div_cancel hL.ne']
    ring
  have h1x : (1 : ℝ) ≤ 1 + 1 / Real.log x := by
    have : 0 ≤ 1 / Real.log x := by positivity
    linarith
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (x / n) ^ u ≤ Real.exp 1 * x * (1 / (n : ℝ)) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hmem n hn
    have hn0 : (0 : ℝ) < n := by linarith
    calc (x / n) ^ u ≤ (x / n) ^ (1 + 1 / Real.log x) :=
          Real.rpow_le_rpow_of_exponent_le ((one_le_div hn0).2 h2) hu
      _ = x ^ (1 + 1 / Real.log x) / (n : ℝ) ^ (1 + 1 / Real.log x) :=
          Real.div_rpow hx0.le hn0.le _
      _ ≤ x ^ (1 + 1 / Real.log x) / n := by
          gcongr
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ (1 + 1 / Real.log x) := Real.rpow_le_rpow_of_exponent_le h1 h1x
      _ = Real.exp 1 * x * (1 / (n : ℝ)) := by rw [hxc]; ring
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x / n) ^ u
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.exp 1 * x * (1 / (n : ℝ)) := Finset.sum_le_sum hterm
    _ = Real.exp 1 * x * harmonic ⌊x⌋₊ := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        simp
    _ ≤ Real.exp 1 * x * (1 + Real.log x) := by
        gcongr
        refine (harmonic_le_one_add_log _).trans ?_
        gcongr
        · exact_mod_cast Nat.floor_pos.2 hx.le
        · exact Nat.floor_le hx0.le

/-! ## The complex bounds -/

/-- `x^s G(s) = ∑_{n ≤ x} μ(n) (x/n)^s`. -/
noncomputable def xG (x : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * ((x / n : ℝ) : ℂ) ^ s

lemma norm_xG_le {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖xG x s‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, chi49 n * (x / n) ^ s.re := by
  unfold xG
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn0 : (0 : ℝ) < n := by
    have := (Finset.mem_Icc.1 hn).1
    exact_mod_cast this
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_moebius_le_chi49 n) (by positivity)

/-- `|x^s G(s)| ≤ 2x/(3(1 + |u|)) + 8/3` for `u = Re s ≤ 0`. -/
lemma norm_xG_le_of_re_nonpos (hcount : chi_count) {x : ℝ} (hx : 1 ≤ x) {s : ℂ}
    (hs : s.re ≤ 0) : ‖xG x s‖ ≤ 2 / 3 * x / (1 + |s.re|) + 8 / 3 := by
  have hx0 : 0 < x := by linarith
  refine (norm_xG_le hx0 s).trans (Eq.trans_le ?_ (sum_chi_rpow_le hcount hx (abs_nonneg s.re)))
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : (0 : ℝ) < n := by
    have := (Finset.mem_Icc.1 hn).1
    exact_mod_cast this
  rw [abs_of_nonpos hs, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-- `|x^s G(s)| ≤ e x (1 + log x)` for `Re s ≤ 1 + 1/log x`. -/
lemma norm_xG_le_of_re_le {x : ℝ} (hx : 1 < x) {s : ℂ} (hs : s.re ≤ 1 + 1 / Real.log x) :
    ‖xG x s‖ ≤ Real.exp 1 * x * (1 + Real.log x) := by
  have hx0 : 0 < x := by linarith
  refine (norm_xG_le hx0 s).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_rpow_le_exp hx hs))
  have h1 : chi49 n ≤ 1 := by
    unfold chi49
    split_ifs <;> norm_num
  exact mul_le_of_le_one_left (Real.rpow_nonneg (div_nonneg hx0.le n.cast_nonneg) _) h1

lemma inv_riemannZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s := by
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  exact (eq_inv_of_mul_eq_one_right h).symm

lemma ofReal_div_cpow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (s : ℂ) :
    ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hx (inv_nonneg.2 n.cast_nonneg), Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact
      Real.pi_ne_zero.symm), div_eq_mul_inv]

/-- `|x^s H(s)| ≤ 2x/(3(u - 1)) + 8/3` for `u = Re s > 1`, where `H = 1/ζ - G`. -/
lemma norm_xH_le (hcount : chi_count) {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : 1 < s.re) :
    ‖(x : ℂ) ^ s * (riemannZeta s)⁻¹ - xG x s‖ ≤ 2 / 3 * x / (s.re - 1) + 8 / 3 := by
  have hx0 : 0 < x := by linarith
  set f : ℕ → ℂ := fun n ↦
    (x : ℂ) ^ s * LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s n with hf
  have hsum : Summable f :=
    (ArithmeticFunction.LSeriesSummable_moebius_iff.2 hs).mul_left _
  have hfn : ∀ n, n ≠ 0 →
      f n = (ArithmeticFunction.moebius n : ℂ) * ((x / n : ℝ) : ℂ) ^ s := by
    intro n hn
    simp only [f, LSeries.term_def, hn, ↓reduceIte]
    rw [ofReal_div_cpow hx0.le]
    ring
  have hfirst : ∑ i ∈ Finset.range (⌊x⌋₊ + 1), f i = xG x s := by
    rw [Finset.sum_range_succ']
    have h0 : f 0 = 0 := by simp [f, LSeries.term_def]
    rw [h0, add_zero]
    unfold xG
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfn _ (by omega), add_comm i 1]
  have heq : (x : ℂ) ^ s * (riemannZeta s)⁻¹ - xG x s = ∑' i, f (i + (⌊x⌋₊ + 1)) := by
    rw [inv_riemannZeta_eq_LSeries hs, LSeries, ← tsum_mul_left,
      ← hsum.sum_add_tsum_nat_add (⌊x⌋₊ + 1), hfirst]
    ring
  rw [heq]
  have htail : Summable fun i ↦ ‖f (i + (⌊x⌋₊ + 1))‖ :=
    summable_norm_iff.2 ((summable_nat_add_iff _).2 hsum)
  refine (norm_tsum_le_tsum_norm htail).trans
    (Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun M ↦ ?_)
  calc ∑ i ∈ Finset.range M, ‖f (i + (⌊x⌋₊ + 1))‖
      ≤ ∑ i ∈ Finset.range M, chi49 (⌊x⌋₊ + 1 + i) * (x / (⌊x⌋₊ + 1 + i : ℕ)) ^ s.re := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hfn _ (by omega), add_comm i, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_moebius_le_chi49 _)
          (by positivity)
    _ = ∑ n ∈ Finset.Ico (⌊x⌋₊ + 1) (⌊x⌋₊ + 1 + M), chi49 n * (x / n) ^ s.re := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp
    _ ≤ _ := sum_chi_rpow_tail_le hcount hx hs _

end MertensNote
