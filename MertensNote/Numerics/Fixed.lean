/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Fixed-point bounds for kernel computation

A natural number `n` stands for the real `fx P n = n/2^P`. Products and quotients are rounded
down (`mulLo`, `divLo`) or up (`mulHi`, `divHi`), with lemmas saying that the results bound the
corresponding real products and quotients from below or above. Everything is computed with
`Nat` multiplication and division, which the kernel does with GMP; no `ℚ` normalisation is
involved, which is what makes these bounds fast under `decide +kernel`.

`expNeg P n K` encloses `e^{-t}`, `t = n/2^P ∈ [0, 1]`, by the Taylor polynomial of degree `K - 1`
with outward rounding and the remainder of `Real.exp_bound` (`expNeg_spec`).
-/

namespace MertensNote.Fixed

open Finset

/-- The real number `n / 2^P`. -/
noncomputable def fx (P n : ℕ) : ℝ := (n : ℝ) / 2 ^ P

lemma fx_nonneg (P n : ℕ) : 0 ≤ fx P n := by unfold fx; positivity

lemma fx_add (P a b : ℕ) : fx P (a + b) = fx P a + fx P b := by unfold fx; push_cast; ring

lemma fx_mul_nat (P k a : ℕ) : fx P (k * a) = k * fx P a := by unfold fx; push_cast; ring

lemma fx_mono {P a b : ℕ} (h : a ≤ b) : fx P a ≤ fx P b := by
  unfold fx; gcongr

lemma fx_two_pow (P : ℕ) : fx P (2 ^ P) = 1 := by unfold fx; push_cast; field_simp

lemma fx_pos {P n : ℕ} (h : 0 < n) : 0 < fx P n := by unfold fx; positivity

/-- `a·b/2^P`, rounded down. -/
def mulLo (P a b : ℕ) : ℕ := a * b / 2 ^ P

/-- `a·b/2^P`, rounded up. -/
def mulHi (P a b : ℕ) : ℕ := (a * b + (2 ^ P - 1)) / 2 ^ P

/-- `a·2^P/b`, rounded down. -/
def divLo (P a b : ℕ) : ℕ := a * 2 ^ P / b

/-- `a·2^P/b`, rounded up. -/
def divHi (P a b : ℕ) : ℕ := (a * 2 ^ P + (b - 1)) / b

lemma div_le_ceilDiv (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ (((n + (d - 1)) / d : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have h := Nat.lt_div_mul_add (a := n + (d - 1)) hd
  have : n ≤ (n + (d - 1)) / d * d := by
    generalize (n + (d - 1)) / d * d = X at h
    omega
  exact_mod_cast this

lemma mulLo_le {P a b : ℕ} {x y : ℝ} (ha : fx P a ≤ x) (hb : fx P b ≤ y) :
    fx P (mulLo P a b) ≤ x * y := by
  have h1 : fx P (mulLo P a b) ≤ fx P a * fx P b := by
    unfold fx mulLo
    calc ((a * b / 2 ^ P : ℕ) : ℝ) / 2 ^ P ≤ ((a * b : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) / 2 ^ P := by
          gcongr; exact Nat.cast_div_le
      _ = (a : ℝ) / 2 ^ P * ((b : ℝ) / 2 ^ P) := by push_cast; field_simp
  exact h1.trans (mul_le_mul ha hb (fx_nonneg _ _) ((fx_nonneg _ _).trans ha))

lemma le_mulHi {P a b : ℕ} {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x ≤ fx P a)
    (hb : y ≤ fx P b) : x * y ≤ fx P (mulHi P a b) := by
  calc x * y ≤ fx P a * fx P b := mul_le_mul ha hb hy (fx_nonneg _ _)
    _ = ((a * b : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) / 2 ^ P := by unfold fx; push_cast; field_simp
    _ ≤ fx P (mulHi P a b) := by
        unfold fx mulHi
        gcongr
        exact div_le_ceilDiv _ _ (by positivity)

lemma divLo_le {P a b : ℕ} {x y : ℝ} (ha : fx P a ≤ x) (hby : y ≤ fx P b) (hy : 0 < y) :
    fx P (divLo P a b) ≤ x / y := by
  have hfb : 0 < fx P b := hy.trans_le hby
  have hb : (0 : ℝ) < b := by unfold fx at hfb; exact (div_pos_iff_of_pos_right (by positivity)).mp hfb
  calc fx P (divLo P a b) ≤ fx P a / fx P b := by
        unfold fx divLo
        calc ((a * 2 ^ P / b : ℕ) : ℝ) / 2 ^ P ≤ ((a * 2 ^ P : ℕ) : ℝ) / b / 2 ^ P := by
              gcongr; exact Nat.cast_div_le
          _ = _ := by push_cast; field_simp
    _ ≤ x / fx P b := div_le_div_of_nonneg_right ha hfb.le
    _ ≤ x / y := div_le_div_of_nonneg_left ((fx_nonneg _ _).trans ha) hy hby

lemma le_divHi {P a b : ℕ} {x y : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (ha : x ≤ fx P a)
    (hby : fx P b ≤ y) : x / y ≤ fx P (divHi P a b) := by
  have hfb : 0 < fx P b := fx_pos hb
  calc x / y ≤ x / fx P b := div_le_div_of_nonneg_left hx hfb hby
    _ ≤ fx P a / fx P b := div_le_div_of_nonneg_right ha hfb.le
    _ = ((a * 2 ^ P : ℕ) : ℝ) / b / 2 ^ P := by unfold fx; push_cast; field_simp
    _ ≤ fx P (divHi P a b) := by
        unfold fx divHi
        gcongr
        exact div_le_ceilDiv _ _ hb

/-! ### `e^{-t}` -/

/-- One Taylor step for `e^{-t}`, `t = n/2^P`: the state `(TL, TH, Slo, Shi)` holds bounds for
`t^m/m!` and for `2^P ∑_{i<m} (-t)^i/i!`. -/
def expStep (P n m : ℕ) (st : ℕ × ℕ × ℤ × ℤ) : ℕ × ℕ × ℤ × ℤ :=
  ((st.1 * n) / ((m + 1) * 2 ^ P), (st.2.1 * n + ((m + 1) * 2 ^ P - 1)) / ((m + 1) * 2 ^ P),
    if m % 2 = 0 then st.2.2.1 + st.1 else st.2.2.1 - st.2.1,
    if m % 2 = 0 then st.2.2.2 + st.2.1 else st.2.2.2 - st.1)

def expLoop (P n : ℕ) : ℕ → ℕ → ℕ × ℕ × ℤ × ℤ → ℕ × ℕ × ℤ × ℤ
  | 0, _, st => st
  | k + 1, m, st => expLoop P n k (m + 1) (expStep P n m st)

/-- The loop invariant. -/
def ExpInv (P n m : ℕ) (st : ℕ × ℕ × ℤ × ℤ) : Prop :=
  fx P st.1 ≤ fx P n ^ m / m.factorial ∧ fx P n ^ m / m.factorial ≤ fx P st.2.1 ∧
  (st.2.2.1 : ℝ) / 2 ^ P ≤ ∑ i ∈ range m, (-fx P n) ^ i / i.factorial ∧
  ∑ i ∈ range m, (-fx P n) ^ i / i.factorial ≤ (st.2.2.2 : ℝ) / 2 ^ P

lemma expInv_step {P n m : ℕ} {st : ℕ × ℕ × ℤ × ℤ} (h : ExpInv P n m st) :
    ExpInv P n (m + 1) (expStep P n m st) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hfac : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : fx P n ^ (m + 1) / (m + 1).factorial = fx P n ^ m / m.factorial * (fx P n / (m + 1)) := by
    rw [hfac, pow_succ]; field_simp
  have hd : 0 < (m + 1) * 2 ^ P := by positivity
  have hfd : ∀ a : ℕ, fx P a * (fx P n / (m + 1)) = (((a * n : ℕ) : ℝ) / (((m + 1) * 2 ^ P : ℕ) : ℝ)) / 2 ^ P := by
    intro a; unfold fx; push_cast; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [expStep]
    rw [hpow]
    calc fx P (st.1 * n / ((m + 1) * 2 ^ P)) ≤ fx P st.1 * (fx P n / (m + 1)) := by
          rw [hfd]; unfold fx; gcongr; exact Nat.cast_div_le
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by have := fx_nonneg P n; positivity)
  · simp only [expStep]
    rw [hpow]
    calc fx P n ^ m / m.factorial * (fx P n / (m + 1)) ≤ fx P st.2.1 * (fx P n / (m + 1)) :=
          mul_le_mul_of_nonneg_right h2 (by have := fx_nonneg P n; positivity)
      _ ≤ _ := by
          rw [hfd]; unfold fx; gcongr; exact div_le_ceilDiv _ _ hd
  · simp only [expStep]
    rw [Finset.sum_range_succ]
    split_ifs with hm2
    · have : (-fx P n) ^ m = fx P n ^ m := Even.neg_pow (Nat.even_iff.mpr hm2) _
      rw [this]; push_cast; rw [add_div]
      have : (st.1 : ℝ) / 2 ^ P = fx P st.1 := rfl
      linarith
    · have : (-fx P n) ^ m = -fx P n ^ m :=
        Odd.neg_pow (Nat.odd_iff.mpr (by omega)) _
      rw [this]; push_cast; rw [sub_div]
      have : (st.2.1 : ℝ) / 2 ^ P = fx P st.2.1 := rfl
      have e : -fx P n ^ m / m.factorial = -(fx P n ^ m / m.factorial) := by ring
      rw [e]
      linarith
  · simp only [expStep]
    rw [Finset.sum_range_succ]
    split_ifs with hm2
    · have : (-fx P n) ^ m = fx P n ^ m := Even.neg_pow (Nat.even_iff.mpr hm2) _
      rw [this]; push_cast; rw [add_div]
      have : (st.2.1 : ℝ) / 2 ^ P = fx P st.2.1 := rfl
      linarith
    · have : (-fx P n) ^ m = -fx P n ^ m :=
        Odd.neg_pow (Nat.odd_iff.mpr (by omega)) _
      rw [this]; push_cast; rw [sub_div]
      have : (st.1 : ℝ) / 2 ^ P = fx P st.1 := rfl
      have e : -fx P n ^ m / m.factorial = -(fx P n ^ m / m.factorial) := by ring
      rw [e]
      linarith

lemma expInv_loop {P n : ℕ} : ∀ (k m : ℕ) (st : ℕ × ℕ × ℤ × ℤ), ExpInv P n m st →
    ExpInv P n (m + k) (expLoop P n k m st)
  | 0, m, st, h => by simpa [expLoop] using h
  | k + 1, m, st, h => by
    have := expInv_loop k (m + 1) _ (expInv_step h)
    rw [show m + (k + 1) = m + 1 + k by ring]
    simpa [expLoop] using this

/-- Bounds `(lo, hi)` with `lo/2^P ≤ e^{-n/2^P} ≤ hi/2^P` (`expNeg_spec`). -/
def expNeg (P n K : ℕ) : ℤ × ℤ :=
  let st := expLoop P n K 0 (2 ^ P, 2 ^ P, 0, 0)
  let R : ℤ := (((st.2.1 * (K + 1) + (K - 1)) / K : ℕ) : ℤ)
  (st.2.2.1 - R, st.2.2.2 + R)

theorem expNeg_spec (P n K : ℕ) (hn : n ≤ 2 ^ P) (hK : 0 < K) :
    ((expNeg P n K).1 : ℝ) / 2 ^ P ≤ Real.exp (-fx P n) ∧
      Real.exp (-fx P n) ≤ ((expNeg P n K).2 : ℝ) / 2 ^ P := by
  have h0 : ExpInv P n 0 (2 ^ P, 2 ^ P, 0, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fx_two_pow]
  have hinv := expInv_loop K 0 _ h0
  rw [zero_add] at hinv
  set st := expLoop P n K 0 (2 ^ P, 2 ^ P, 0, 0) with hst
  obtain ⟨_, h2, h3, h4⟩ := hinv
  have ht0 := fx_nonneg P n
  have ht1 : fx P n ≤ 1 := by
    rw [← fx_two_pow P]; exact fx_mono hn
  have hx : |(-fx P n)| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; exact ht1
  have hb := Real.exp_bound hx hK
  rw [abs_neg, abs_of_nonneg ht0] at hb
  -- the remainder
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set R : ℕ := (st.2.1 * (K + 1) + (K - 1)) / K with hR
  have hrem : fx P n ^ K * ((K.succ : ℝ) / (K.factorial * K)) ≤ (R : ℝ) / 2 ^ P := by
    have e1 : fx P n ^ K * ((K.succ : ℝ) / (K.factorial * K)) =
        fx P n ^ K / K.factorial * ((K + 1 : ℝ) / K) := by
      push_cast; field_simp
    rw [e1]
    calc fx P n ^ K / K.factorial * ((K + 1 : ℝ) / K) ≤ fx P st.2.1 * ((K + 1 : ℝ) / K) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((st.2.1 * (K + 1) : ℕ) : ℝ) / (K : ℝ) / 2 ^ P := by unfold fx; push_cast; field_simp
      _ ≤ _ := by
          rw [hR]
          gcongr
          exact div_le_ceilDiv _ _ hK
  have hb' := abs_sub_le_iff.mp hb
  have e : expNeg P n K = (st.2.2.1 - (R : ℤ), st.2.2.2 + (R : ℤ)) := rfl
  rw [e]
  have hRc : ((R : ℤ) : ℝ) = (R : ℝ) := Int.cast_natCast R
  refine ⟨?_, ?_⟩
  · simp only
    rw [Int.cast_sub, sub_div, hRc]
    linarith [hb'.2]
  · simp only
    rw [Int.cast_add, add_div, hRc]
    linarith [hb'.1]

/-- Fixed-point lower bound for `e^{-t}`. -/
def expNegLo (P n K : ℕ) : ℕ := (expNeg P n K).1.toNat

/-- Fixed-point upper bound for `e^{-t}`. -/
def expNegHi (P n K : ℕ) : ℕ := (expNeg P n K).2.toNat

theorem fx_expNegLo_le {P n K : ℕ} (hn : n ≤ 2 ^ P) (hK : 0 < K) :
    fx P (expNegLo P n K) ≤ Real.exp (-fx P n) := by
  have h := (expNeg_spec P n K hn hK).1
  unfold expNegLo fx
  rcases le_or_gt 0 (expNeg P n K).1 with h0 | h0
  · have : (((expNeg P n K).1.toNat : ℕ) : ℝ) = ((expNeg P n K).1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [this]; exact h
  · rw [Int.toNat_of_nonpos h0.le]; simp only [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le

theorem le_fx_expNegHi {P n K : ℕ} (hn : n ≤ 2 ^ P) (hK : 0 < K) :
    Real.exp (-fx P n) ≤ fx P (expNegHi P n K) := by
  have h := (expNeg_spec P n K hn hK).2
  unfold expNegHi fx
  refine h.trans ?_
  gcongr
  exact_mod_cast Int.self_le_toNat _

end MertensNote.Fixed
