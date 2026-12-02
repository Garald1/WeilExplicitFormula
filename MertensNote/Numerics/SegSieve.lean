/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.Sieve

/-!
# A segmented sieve

`segPrime A W ds` has bit `i` set, for `i < W`, iff `A + 1 + i` is prime, when `ds` is an increasing
list of primes containing every prime `p` with `p² ≤ A + W` (`testBit_segPrime`). It marks the
multiples `m ≥ 2d` of each `d ∈ ds` in the range, and stops at the first `d` with `d² > A + W`. For a
range of width `W` the kernel builds a few numbers of `W` bits per `d`; `Sieve.primeMask M` builds
`√M` numbers of `M` bits, and the kernel keeps them all (several GB below `2.5·10^6`).
`smallPrimes D` lists the primes up to `D` (by `Sieve.primeMask`, cheap for `D` in the thousands).
The primes of the range are then counted and summed by `Swar.binCS`.
-/

namespace MertensNote.Sieve

/-- Bits at the `i < W` with `d ∣ A + 1 + i` and `2d ≤ A + 1 + i`: from the least multiple
`s₀ = d max(⌈(A + 1)/d⌉, 2)` of `d` that is at least `A + 1` and `2d`. -/
def segMult (d A W : ℕ) : ℕ :=
  (rep d (kOf d W) <<< (d * max ((A + d) / d) 2 - (A + 1))) &&& (2 ^ W - 1)

lemma le_s0 {d A m : ℕ} (hd : 0 < d) (hdm : d ∣ m) (hA : A + 1 ≤ m) (h2 : 2 * d ≤ m) :
    d * max ((A + d) / d) 2 ≤ m := by
  obtain ⟨q, rfl⟩ := hdm
  apply Nat.mul_le_mul_left
  refine max_le ?_ (by nlinarith)
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

lemma s0_ge {d A : ℕ} (hd : 0 < d) : A + 1 ≤ d * max ((A + d) / d) 2 ∧ 2 * d ≤ d * max ((A + d) / d) 2 := by
  constructor
  · have h1 : (A + d) / d ≤ max ((A + d) / d) 2 := le_max_left _ _
    have h2 := Nat.lt_div_mul_add (a := A + d) hd
    have h3 : (A + d) / d * d ≤ max ((A + d) / d) 2 * d := Nat.mul_le_mul_right d h1
    nlinarith
  · have := le_max_right ((A + d) / d) 2
    nlinarith

theorem testBit_segMult {d A W : ℕ} (hd : 0 < d) (i : ℕ) :
    (segMult d A W).testBit i = true ↔ i < W ∧ d ∣ A + 1 + i ∧ 2 * d ≤ A + 1 + i := by
  have hK := le_mul_two_pow_kOf (M := W) hd
  obtain ⟨hs1, hs2⟩ := s0_ge (A := A) hd
  have hle : ∀ m, d ∣ m → A + 1 ≤ m → 2 * d ≤ m → d * max ((A + d) / d) 2 ≤ m :=
    fun m h1 h2 h3 ↦ le_s0 hd h1 h2 h3
  have hds0 : d ∣ d * max ((A + d) / d) 2 := Dvd.intro _ rfl
  simp only [segMult, Nat.testBit_land, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, testBit_rep hd]
  generalize d * max ((A + d) / d) 2 = s0 at hs1 hs2 hle hds0 ⊢
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    refine ⟨h4, ?_, by omega⟩
    have : A + 1 + i = (i - (s0 - (A + 1))) + s0 := by omega
    rw [this]
    exact Nat.dvd_add h2 hds0
  · rintro ⟨h4, h2, h3⟩
    have hle' := hle _ h2 (by omega) h3
    refine ⟨⟨by omega, ?_, by omega⟩, h4⟩
    have : i - (s0 - (A + 1)) = (A + 1 + i) - s0 := by omega
    rw [this]
    exact Nat.dvd_sub h2 hds0

/-- The union of the `segMult d A W`, `d ∈ ds`, up to the first `d` with `d² > A + W`. -/
def segComp (A W : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => if A + W < d * d then 0 else segMult d A W ||| segComp A W ds

theorem testBit_segComp_imp (A W : ℕ) : ∀ (ds : List ℕ), (∀ d ∈ ds, 0 < d) → ∀ i,
    (segComp A W ds).testBit i = true → ∃ d ∈ ds, i < W ∧ d ∣ A + 1 + i ∧ 2 * d ≤ A + 1 + i
  | [], _, i, h => by simp [segComp] at h
  | d :: ds, hpos, i, h => by
    simp only [segComp] at h
    split_ifs at h with hd
    · simp at h
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨d, List.mem_cons_self, (testBit_segMult (hpos d List.mem_cons_self) i).mp h⟩
      · obtain ⟨d', hd', h'⟩ := testBit_segComp_imp A W ds
          (fun d' hd' ↦ hpos d' (List.mem_cons_of_mem _ hd')) i h
        exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩

theorem testBit_segComp_of (A W : ℕ) : ∀ (ds : List ℕ), (∀ d ∈ ds, 0 < d) →
    ds.Pairwise (· < ·) → ∀ i d, d ∈ ds → d * d ≤ A + W → i < W → d ∣ A + 1 + i →
      2 * d ≤ A + 1 + i → (segComp A W ds).testBit i = true
  | [], _, _, _, _, hd, _, _, _, _ => by simp at hd
  | d' :: ds, hpos, hsort, i, d, hd, hdd, hi, hdvd, h2 => by
    rw [List.pairwise_cons] at hsort
    simp only [segComp]
    have hd' : ¬ A + W < d' * d' := by
      intro hlt
      rcases List.mem_cons.mp hd with rfl | hmem
      · omega
      · have h1 := hsort.1 d hmem
        have : d' * d' ≤ d * d := Nat.mul_le_mul h1.le h1.le
        omega
    rw [ite_eq_right hd', Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact Or.inl ((testBit_segMult (hpos _ List.mem_cons_self) i).mpr ⟨hi, hdvd, h2⟩)
    · exact Or.inr (testBit_segComp_of A W ds (fun d'' h'' ↦ hpos d'' (List.mem_cons_of_mem _ h''))
        hsort.2 i d hmem hdd hi hdvd h2)

/-- Bits at the `i < W` with `A + 1 + i` prime (`testBit_segPrime`). -/
def segPrime (A W : ℕ) (ds : List ℕ) : ℕ := (2 ^ W - 1) ^^^ segComp A W ds

theorem testBit_segPrime {A W : ℕ} {ds : List ℕ} (hA : 1 ≤ A) (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p ≤ A + W → p ∈ ds) (i : ℕ) :
    (segPrime A W ds).testBit i = true ↔ i < W ∧ Nat.Prime (A + 1 + i) := by
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd ↦ (hds d hd).pos
  simp only [segPrime, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < W
  · simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true', true_and]
    constructor
    · intro hcomp
      rw [Nat.prime_def_minFac]
      refine ⟨by omega, ?_⟩
      by_contra hne
      have hn1 : A + 1 + i ≠ 1 := by omega
      have hp := Nat.minFac_prime hn1
      have hsq : (A + 1 + i).minFac * (A + 1 + i).minFac ≤ A + 1 + i := by
        have := Nat.minFac_sq_le_self (by omega) (fun hp' ↦ hne hp'.minFac_eq)
        simpa [sq] using this
      have h2m : 2 * (A + 1 + i).minFac ≤ A + 1 + i :=
        le_trans (Nat.mul_le_mul_right _ hp.two_le) hsq
      have := testBit_segComp_of A W ds hpos hsort i _ (hall _ hp (by omega)) (by omega) hi
        (Nat.minFac_dvd _) h2m
      rw [this] at hcomp
      exact Bool.noConfusion hcomp
    · intro hp
      rw [← Bool.not_eq_true]
      intro h
      obtain ⟨d, hd, -, hdvd, h2⟩ := testBit_segComp_imp A W ds hpos i h
      have := (Nat.dvd_prime hp).mp hdvd
      have hd1 := (hds d hd).two_le
      omega
  · simp only [hi, decide_false, Bool.false_xor, false_and, iff_false]
    intro h
    obtain ⟨d, -, h', -⟩ := testBit_segComp_imp A W ds hpos i h
    exact hi h'

/-- The primes up to `D`. -/
def smallPrimes (D : ℕ) : List ℕ :=
  (List.range (D + 1)).filter fun n ↦ (primeMask (D + 1) (Nat.sqrt (D + 1))).testBit n

theorem mem_smallPrimes {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    n ∈ smallPrimes D ↔ n ≤ D ∧ Nat.Prime n := by
  rw [smallPrimes, List.mem_filter, List.mem_range,
    testBit_primeMask (by omega) (Nat.lt_succ_sqrt (D + 1)).le n]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩

lemma smallPrimes_nodup (D : ℕ) : (smallPrimes D).Nodup := List.nodup_range.filter _

lemma smallPrimes_sorted (D : ℕ) : (smallPrimes D).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

end MertensNote.Sieve
