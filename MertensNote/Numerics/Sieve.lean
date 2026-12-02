/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# A sieve on bit sets that the kernel can run

Natural numbers are used as bit sets. `rep d k` has its bits at `0, d, 2d, …, (2^k - 1)d`, built by
`k` doublings (`x ||| x <<< s`); `multMask d M` has its bits at the multiples `2d, 3d, …` of `d`
below `M`; `compMask M D` is their union over `2 ≤ d ≤ D`; and `primeMask M D` has its bits at the
primes below `M` when `D² ≥ M - 1` (`testBit_primeMask`). Every operation is one the kernel performs
on binary numerals (`|||`, `&&&`, `^^^`, `<<<`, `2 ^ M`), so `decide +kernel` can evaluate the sieve:
below `2.1·10^5` it takes about a tenth of a second.
-/

namespace MertensNote.Sieve

/-- Bits at `0, d, 2d, …, (2^k - 1)d`. -/
def rep (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => rep d k ||| (rep d k <<< (d * 2 ^ k))

theorem testBit_rep {d : ℕ} (hd : 0 < d) :
    ∀ k n, (rep d k).testBit n = true ↔ d ∣ n ∧ n < d * 2 ^ k
  | 0, n => by
    simp only [rep, pow_zero, mul_one]
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨dvd_zero d, hd⟩
    · rintro ⟨⟨q, rfl⟩, h⟩
      have : q = 0 := by
        by_contra hq
        have : d * 1 ≤ d * q := Nat.mul_le_mul_left d (Nat.one_le_iff_ne_zero.mpr hq)
        omega
      simp [this]
  | k + 1, n => by
    simp only [rep, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, testBit_rep hd k]
    have h2 : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by rw [pow_succ]; ring
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by rw [h2]; omega⟩
      · refine ⟨?_, by rw [h2]; omega⟩
        have : n = (n - d * 2 ^ k) + d * 2 ^ k := by omega
        rw [this]
        exact Nat.dvd_add h3 (Nat.dvd_mul_right d _)
    · rintro ⟨h1, h3⟩
      by_cases hn : n < d * 2 ^ k
      · exact Or.inl ⟨h1, hn⟩
      · exact Or.inr ⟨by omega, Nat.dvd_sub h1 (Nat.dvd_mul_right d _),
          by rw [h2] at h3; omega⟩

/-- The number of doublings used for `d` below `M`: `d · 2^(kOf d M) ≥ M`. -/
def kOf (d M : ℕ) : ℕ := Nat.log2 (M / d) + 1

theorem le_mul_two_pow_kOf {d M : ℕ} (hd : 0 < d) : M ≤ d * 2 ^ kOf d M := by
  unfold kOf
  have h1 : M / d < 2 ^ (Nat.log2 (M / d) + 1) := Nat.lt_log2_self
  have h2 : M < M / d * d + d := Nat.lt_div_mul_add hd
  have h3 : (M / d + 1) * d ≤ 2 ^ (Nat.log2 (M / d) + 1) * d := Nat.mul_le_mul_right d h1
  nlinarith

/-- Bits at the multiples `m ≥ 2d` of `d` below `M`. -/
def multMask (d M : ℕ) : ℕ := (rep d (kOf d M) <<< (2 * d)) &&& (2 ^ M - 1)

theorem testBit_multMask {d M : ℕ} (hd : 0 < d) (n : ℕ) :
    (multMask d M).testBit n = true ↔ 2 * d ≤ n ∧ d ∣ n ∧ n < M := by
  have hK := le_mul_two_pow_kOf (M := M) hd
  simp only [multMask, Nat.testBit_land, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, testBit_rep hd]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h4⟩
    refine ⟨h1, ?_, h4⟩
    have : n = (n - 2 * d) + d * 2 := by omega
    rw [this]
    exact Nat.dvd_add h2 (Nat.dvd_mul_right d 2)
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, Nat.dvd_sub h2 (Dvd.intro_left 2 rfl), by omega⟩, h4⟩

/-- Bits at the `n < M` with a divisor `d`, `2 ≤ d ≤ D`, `2d ≤ n`. -/
def compMask (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | D + 2 => multMask (D + 2) M ||| compMask M (D + 1)

theorem testBit_compMask (M : ℕ) :
    ∀ D n, (compMask M D).testBit n = true ↔ ∃ d, 2 ≤ d ∧ d ≤ D ∧ 2 * d ≤ n ∧ d ∣ n ∧ n < M
  | 0, n => by simp [compMask]
  | 1, n => by simp [compMask]; omega
  | D + 2, n => by
    simp only [compMask, Nat.testBit_lor, Bool.or_eq_true, testBit_multMask (by omega : 0 < D + 2),
      testBit_compMask M (D + 1)]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨d, hd1, hd2, hd3, hd4, hd5⟩)
      · exact ⟨D + 2, by omega, le_rfl, h1, h2, h3⟩
      · exact ⟨d, hd1, by omega, hd3, hd4, hd5⟩
    · rintro ⟨d, hd1, hd2, hd3, hd4, hd5⟩
      rcases Nat.lt_or_ge d (D + 2) with h | h
      · exact Or.inr ⟨d, hd1, by omega, hd3, hd4, hd5⟩
      · have : d = D + 2 := by omega
        subst this
        exact Or.inl ⟨hd3, hd4, hd5⟩

/-- Bits at the primes below `M`, if `M - 1 < (D + 1)²`. -/
def primeMask (M D : ℕ) : ℕ := (2 ^ M - 1) ^^^ (compMask M D ||| 3)

theorem testBit_primeMask {M D : ℕ} (hM : 2 ≤ M) (hD : M ≤ (D + 1) * (D + 1)) (n : ℕ) :
    (primeMask M D).testBit n = true ↔ n < M ∧ Nat.Prime n := by
  have h3 : (3 : ℕ).testBit n = true ↔ n < 2 := by
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  simp only [primeMask, Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
  by_cases hnM : n < M
  · have hc := testBit_compMask M D n
    simp only [hnM, decide_true, Bool.true_xor, Bool.not_eq_true', Bool.or_eq_false_iff,
      true_and]
    rw [← Bool.not_eq_true, ← Bool.not_eq_true, hc, h3]
    constructor
    · rintro ⟨hcomp, h2⟩
      rw [Nat.prime_def_minFac]
      refine ⟨by omega, ?_⟩
      by_contra hne
      have hn1 : n ≠ 1 := by omega
      have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
      have hsq : n.minFac * n.minFac ≤ n := by
        have := Nat.minFac_sq_le_self (by omega) (fun hp => hne (hp.minFac_eq))
        simpa [sq] using this
      apply hcomp
      refine ⟨n.minFac, hm2, ?_, by nlinarith, Nat.minFac_dvd n, hnM⟩
      by_contra hgt
      have hgt' : D + 1 ≤ n.minFac := by omega
      have : (D + 1) * (D + 1) ≤ n.minFac * n.minFac := Nat.mul_le_mul hgt' hgt'
      omega
    · intro hp
      refine ⟨?_, by have := hp.two_le; omega⟩
      rintro ⟨d, hd1, -, hd3, hd4, -⟩
      have := (Nat.dvd_prime hp).mp hd4
      omega
  · simp only [hnM, decide_false, Bool.false_xor, Bool.or_eq_true, false_and, iff_false]
    rintro (h | h)
    · rw [testBit_compMask] at h
      obtain ⟨d, -, -, -, -, h5⟩ := h
      exact hnM h5
    · rw [h3] at h
      omega

/-! ### Counting and summing the set bits of a range -/

/-- The bits of `P` at `A + 1, …, A + k`, as the low bits of a small number: bit `i` of
`chunk P A k` is bit `A + 1 + i` of `P`, for `i < k`. -/
def chunk (P A k : ℕ) : ℕ := (P >>> (A + 1)) &&& (2 ^ k - 1)

theorem testBit_chunk {P A k i : ℕ} (hi : i < k) :
    (chunk P A k).testBit i = P.testBit (A + 1 + i) := by
  simp [chunk, Nat.testBit_shiftRight, hi]

/-- `(number, sum)` of the `A + 1 + i`, `i < k`, at which bit `i` of `Q` is set. -/
def binData (Q A : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let r := binData Q A k
    if Q.testBit k then (r.1 + 1, r.2 + (A + 1 + k)) else r

theorem binData_eq (P A : ℕ) :
    ∀ k (Q : ℕ), (∀ i < k, Q.testBit i = P.testBit (A + 1 + i)) →
      binData Q A k = (((Finset.Ioc A (A + k)).filter (fun n ↦ P.testBit n = true)).card,
        ∑ n ∈ (Finset.Ioc A (A + k)).filter (fun n ↦ P.testBit n = true), n)
  | 0, Q, _ => by simp [binData]
  | k + 1, Q, hQ => by
    have ih := binData_eq P A k Q (fun i hi => hQ i (by omega))
    have hI : Finset.Ioc A (A + (k + 1)) = insert (A + 1 + k) (Finset.Ioc A (A + k)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : A + 1 + k ∉ Finset.Ioc A (A + k) := by simp
    simp only [binData, ih]
    rw [hI, Finset.filter_insert, hQ k (by omega)]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1),
        Finset.sum_insert (fun hm => hnot (Finset.mem_filter.mp hm).1)]
      simp only [Prod.mk.injEq, true_and]
      ring
    · rfl

end MertensNote.Sieve
