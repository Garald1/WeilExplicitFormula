/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proofs of the elementary results of the Mertens note

Lemma 3.1 (a polynomial majorant of `e^x`), the counting fact in the proof of Lemma 4.1 (integers
divisible neither by 4 nor by 9), and Lemma 3.4 (ii) (a bound for `I_n`). None of them uses any
input.
-/

open Finset Real MeasureTheory

namespace MertensNote

/-! ## Lemma 3.1 -/

/-- `cosh y - P_k(y) = ∑_{i ≥ 0} y^{2(i+k+1)}/(2(i+k+1))!`. -/
lemma hasSum_cosh_sub_evenTaylor (k : ℕ) (y : ℝ) :
    HasSum (fun i : ℕ ↦ y ^ (2 * (i + (k + 1))) / ((2 * (i + (k + 1))).factorial : ℝ))
      (Real.cosh y - evenTaylor k y) := by
  have h := (hasSum_nat_add_iff' (k + 1)).2 (Real.hasSum_cosh y)
  simpa [evenTaylor] using h

lemma one_le_evenTaylor (k : ℕ) (z : ℝ) : 1 ≤ evenTaylor k z := by
  unfold evenTaylor
  rw [Finset.sum_range_succ']
  have h : 0 ≤ ∑ i ∈ range k, z ^ (2 * (i + 1)) / ((2 * (i + 1)).factorial : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

/-- The key comparison: for `0 ≤ y ≤ V` and `λ > 0`,
`(cosh y - P_k(y)) P_k(λV) ≤ (cosh V - P_k(V)) P_k(λy)`, term by term. -/
lemma tail_mul_le (k : ℕ) {y V lam : ℝ} (hy : 0 ≤ y) (hyV : y ≤ V) :
    (Real.cosh y - evenTaylor k y) * evenTaylor k (lam * V) ≤
      (Real.cosh V - evenTaylor k V) * evenTaylor k (lam * y) := by
  have h1 := (hasSum_cosh_sub_evenTaylor k y).mul_right (evenTaylor k (lam * V))
  have h2 := (hasSum_cosh_sub_evenTaylor k V).mul_right (evenTaylor k (lam * y))
  refine hasSum_le (fun i ↦ ?_) h1 h2
  unfold evenTaylor
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hV : 0 ≤ V := hy.trans hyV
  have key : y ^ (2 * (i + (k + 1))) * V ^ (2 * j) ≤ V ^ (2 * (i + (k + 1))) * y ^ (2 * j) := by
    have e1 : y ^ (2 * (i + (k + 1))) = y ^ (2 * j) * y ^ (2 * (i + (k + 1) - j)) := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : V ^ (2 * (i + (k + 1))) = V ^ (2 * j) * V ^ (2 * (i + (k + 1) - j)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, e2]
    have h3 := pow_le_pow_left₀ hy hyV (2 * (i + (k + 1) - j))
    have h4 : 0 ≤ y ^ (2 * j) * V ^ (2 * j) := by positivity
    nlinarith
  have hC : 0 ≤ lam ^ (2 * j) / (((2 * (i + (k + 1))).factorial : ℝ) * ((2 * j).factorial : ℝ)) := by
    rw [pow_mul]
    positivity
  calc y ^ (2 * (i + (k + 1))) / ((2 * (i + (k + 1))).factorial : ℝ) *
        ((lam * V) ^ (2 * j) / ((2 * j).factorial : ℝ))
      = lam ^ (2 * j) / (((2 * (i + (k + 1))).factorial : ℝ) * ((2 * j).factorial : ℝ)) *
          (y ^ (2 * (i + (k + 1))) * V ^ (2 * j)) := by
        rw [mul_pow]
        ring
    _ ≤ lam ^ (2 * j) / (((2 * (i + (k + 1))).factorial : ℝ) * ((2 * j).factorial : ℝ)) *
          (V ^ (2 * (i + (k + 1))) * y ^ (2 * j)) := mul_le_mul_of_nonneg_left key hC
    _ = V ^ (2 * (i + (k + 1))) / ((2 * (i + (k + 1))).factorial : ℝ) *
        ((lam * y) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
        rw [mul_pow]
        ring

/-- **Lemma 3.1.** -/
theorem proof_lemma_3_1 : lemma_3_1 := by
  intro k S c lam hS hc hlam x hx
  have hPpos : ∀ z, 0 < evenTaylor k z := fun z ↦ lt_of_lt_of_le one_pos (one_le_evenTaylor k z)
  have hT0 : 0 ≤ Real.cosh (S + c) - evenTaylor k (S + c) :=
    (hasSum_cosh_sub_evenTaylor k (S + c)).nonneg fun i ↦
      div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  have hrho : 0 ≤ (Real.cosh (S + c) - evenTaylor k (S + c)) / evenTaylor k (lam * (S + c)) :=
    div_nonneg hT0 (hPpos _).le
  have hexp : Real.exp x = Real.exp (-c) * Real.exp (x + c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hec := Real.exp_pos (-c)
  rw [hexp]
  rcases le_or_gt (x + c) 0 with hy | hy
  · have h1 : Real.exp (x + c) ≤ 1 := Real.exp_le_one_iff.2 hy
    have h2 := one_le_evenTaylor k (x + c)
    have h3 : 0 ≤ (Real.cosh (S + c) - evenTaylor k (S + c)) / evenTaylor k (lam * (S + c)) *
        evenTaylor k (lam * (x + c)) := mul_nonneg hrho (hPpos _).le
    nlinarith
  · have hyV : x + c ≤ S + c := by linarith
    have hA := tail_mul_le k (lam := lam) hy.le hyV
    have hT : Real.cosh (x + c) - evenTaylor k (x + c) ≤
        (Real.cosh (S + c) - evenTaylor k (S + c)) / evenTaylor k (lam * (S + c)) *
          evenTaylor k (lam * (x + c)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hPpos _)]
      exact hA
    have hcosh : Real.exp (x + c) ≤ 2 * Real.cosh (x + c) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(x + c))]
    calc Real.exp (-c) * Real.exp (x + c) ≤ Real.exp (-c) * (2 * Real.cosh (x + c)) :=
          mul_le_mul_of_nonneg_left hcosh hec.le
      _ = 2 * Real.exp (-c) * (evenTaylor k (x + c) +
            (Real.cosh (x + c) - evenTaylor k (x + c))) := by ring
      _ ≤ _ := by gcongr

/-! ## The counting fact in the proof of Lemma 4.1 -/

/-- The number of integers in `[a, a + m)` divisible neither by 4 nor by 9. -/
private def chiCount (a m : ℕ) : ℕ :=
  ((Finset.Ico a (a + m)).filter (fun n ↦ ¬ 4 ∣ n ∧ ¬ 9 ∣ n)).card

private lemma chiCount_add36 (a m : ℕ) : chiCount (a + 36) m = chiCount a m := by
  unfold chiCount
  have h : Finset.Ico (a + 36) (a + 36 + m) = (Finset.Ico a (a + m)).map (addRightEmbedding 36) := by
    rw [Finset.map_add_right_Ico]
    congr 1
    ring
  rw [h, Finset.filter_map, Finset.card_map]
  congr 1
  refine Finset.filter_congr fun n _ ↦ ?_
  simp only [Function.comp_apply, addRightEmbedding_apply]
  omega

private lemma chiCount_mod (a m : ℕ) : chiCount a m = chiCount (a % 36) m := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases lt_or_ge a 36 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 36 := ⟨a - 36, by omega⟩
      rw [chiCount_add36, ih b (by omega), Nat.add_mod_right]

private lemma chiCount_split (a m₁ m₂ : ℕ) :
    chiCount a (m₁ + m₂) = chiCount a m₁ + chiCount (a + m₁) m₂ := by
  unfold chiCount
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), add_assoc]
  · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private lemma chiCount_small : ∀ a < 36, ∀ m < 36, 3 * chiCount a m ≤ 2 * m + 6 := by
  decide +kernel

private lemma chiCount_period : ∀ a < 36, chiCount a 36 = 24 := by
  decide +kernel

/-- The counting fact in the proof of Lemma 4.1. -/
theorem proof_chi_count : chi_count := by
  intro a m
  have key : 3 * chiCount a m ≤ 2 * m + 6 := by
    induction m using Nat.strong_induction_on generalizing a with
    | _ m ih =>
      rcases lt_or_ge m 36 with hm | hm
      · rw [chiCount_mod]
        exact chiCount_small (a % 36) (Nat.mod_lt _ (by norm_num)) m hm
      · obtain ⟨m', rfl⟩ : ∃ m', m = 36 + m' := ⟨m - 36, by omega⟩
        rw [chiCount_split, chiCount_mod a 36, chiCount_period _ (Nat.mod_lt _ (by norm_num))]
        have := ih m' (by omega) (a + 36)
        omega
  have h : ((3 * chiCount a m : ℕ) : ℝ) ≤ ((2 * m + 6 : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at h
  change (chiCount a m : ℝ) ≤ 2 / 3 * m + 2
  linarith

/-! ## Lemma 3.4 (ii) -/

/-- `I(y)` with the powers written as exponentials. -/
private lemma weightI_eq (N δ y : ℝ) (hN : 0 < N) (hy : 0 < y) :
    weightI N δ y = ∫ a in Set.Ioi δ,
      (Real.exp (-Real.log y * a) - Real.exp ((Real.log y - 2 * Real.log N) * a)) /
        (1 - Real.exp (-Real.log N * a)) ^ 2 := by
  unfold weightI
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  simp only [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hN]
  rw [← Real.exp_add]
  ring_nf

/-- **Lemma 3.4 (ii).** -/
theorem proof_lemma_3_4_ii : lemma_3_4_ii := by
  intro N δ hN hδ
  have hN0 : 0 < N := by linarith
  have hB0 : 0 < Real.log N := Real.log_pos hN
  have hE1 : Real.exp (-Real.log N * δ) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hE : 0 < 1 - Real.exp (-Real.log N * δ) := by linarith
  have hden : ∀ a, δ ≤ a →
      (1 - Real.exp (-Real.log N * δ)) ^ 2 ≤ (1 - Real.exp (-Real.log N * a)) ^ 2 := by
    intro a ha
    have h1 : Real.exp (-Real.log N * a) ≤ Real.exp (-Real.log N * δ) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : 0 ≤ 1 - Real.exp (-Real.log N * δ) := hE.le
    nlinarith
  -- the integrand, for `A = log y`
  have hg0 : ∀ A, A ≤ Real.log N → ∀ a, 0 ≤ a →
      0 ≤ (Real.exp (-A * a) - Real.exp ((A - 2 * Real.log N) * a)) /
        (1 - Real.exp (-Real.log N * a)) ^ 2 := by
    intro A hA a ha
    apply div_nonneg _ (sq_nonneg _)
    have : Real.exp ((A - 2 * Real.log N) * a) ≤ Real.exp (-A * a) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hgle : ∀ A, ∀ a, δ ≤ a →
      (Real.exp (-A * a) - Real.exp ((A - 2 * Real.log N) * a)) /
        (1 - Real.exp (-Real.log N * a)) ^ 2 ≤
      Real.exp (-A * a) / (1 - Real.exp (-Real.log N * δ)) ^ 2 := by
    intro A a ha
    have hpos : 0 < (1 - Real.exp (-Real.log N * δ)) ^ 2 := by positivity
    calc (Real.exp (-A * a) - Real.exp ((A - 2 * Real.log N) * a)) /
          (1 - Real.exp (-Real.log N * a)) ^ 2
        ≤ Real.exp (-A * a) / (1 - Real.exp (-Real.log N * a)) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (le_trans hpos.le (hden a ha))
          linarith [Real.exp_pos ((A - 2 * Real.log N) * a)]
      _ ≤ Real.exp (-A * a) / (1 - Real.exp (-Real.log N * δ)) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hpos (hden a ha)
  have hint_bound : ∀ A, 0 < A →
      IntegrableOn (fun a ↦ Real.exp (-A * a) / (1 - Real.exp (-Real.log N * δ)) ^ 2)
        (Set.Ioi δ) := fun A hA ↦ (exp_neg_integrableOn_Ioi δ hA).div_const _
  have hint_g : ∀ A, 0 < A → A ≤ Real.log N → IntegrableOn (fun a ↦
      (Real.exp (-A * a) - Real.exp ((A - 2 * Real.log N) * a)) /
        (1 - Real.exp (-Real.log N * a)) ^ 2) (Set.Ioi δ) := by
    intro A hA hAB
    refine Integrable.mono' (hint_bound A hA) ?_ ?_
    · exact (by fun_prop : Measurable fun a : ℝ ↦
        (Real.exp (-A * a) - Real.exp ((A - 2 * Real.log N) * a)) /
          (1 - Real.exp (-Real.log N * a)) ^ 2).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 A hAB a (hδ.le.trans (le_of_lt ha)))]
      exact hgle A a (le_of_lt ha)
  constructor
  · intro n hn2 hnN
    have hn0 : 0 < n := by linarith
    have hA : 0 < Real.log n := Real.log_pos (by linarith)
    have hAB : Real.log n ≤ Real.log N := Real.log_le_log hn0 hnN.le
    rw [weightI_eq N δ n hN0 hn0]
    calc ∫ a in Set.Ioi δ, (Real.exp (-Real.log n * a) -
            Real.exp ((Real.log n - 2 * Real.log N) * a)) / (1 - Real.exp (-Real.log N * a)) ^ 2
        ≤ ∫ a in Set.Ioi δ,
            Real.exp (-Real.log n * a) / (1 - Real.exp (-Real.log N * δ)) ^ 2 := by
          refine integral_mono_of_nonneg ?_ (hint_bound _ hA) ?_
          · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦
              hg0 _ hAB a (hδ.le.trans (le_of_lt ha))
          · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ hgle _ a (le_of_lt ha)
      _ = n ^ (-δ) / ((1 - N ^ (-δ)) ^ 2 * Real.log n) := by
          rw [integral_div, integral_exp_mul_Ioi (by linarith) δ, Real.rpow_def_of_pos hn0,
            Real.rpow_def_of_pos hN0]
          field_simp
  · intro y₁ hy₁ y₂ hy₂ h12
    have h1 : 0 < y₁ := by linarith [hy₁.1]
    have h2 : 0 < y₂ := by linarith [hy₂.1]
    have hA₁ : 0 < Real.log y₁ := Real.log_pos (by linarith [hy₁.1])
    have hA₁B : Real.log y₁ ≤ Real.log N := Real.log_le_log h1 hy₁.2.le
    have hA₂B : Real.log y₂ ≤ Real.log N := Real.log_le_log h2 hy₂.2.le
    have hA12 : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log h1 h12
    rw [weightI_eq N δ y₁ hN0 h1, weightI_eq N δ y₂ hN0 h2]
    refine integral_mono_of_nonneg ?_ (hint_g _ hA₁ hA₁B) ?_
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦
        hg0 _ hA₂B a (hδ.le.trans (le_of_lt ha))
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ ?_
      have ha0 : 0 ≤ a := hδ.le.trans (le_of_lt ha)
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have e1 : Real.exp (-Real.log y₂ * a) ≤ Real.exp (-Real.log y₁ * a) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e2 : Real.exp ((Real.log y₁ - 2 * Real.log N) * a) ≤
          Real.exp ((Real.log y₂ - 2 * Real.log N) * a) := Real.exp_le_exp.2 (by nlinarith)
      linarith

end MertensNote
