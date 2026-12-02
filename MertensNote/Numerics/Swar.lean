/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The number of set bits of a number, and the sum of their positions, in `O(log)` operations

`swar K Q`, for `Q < 2^{2^K}`, is the pair `(∑_{i < 2^K} b_i, ∑_{i < 2^K} i b_i)`, `b_i` the bits of
`Q` (`swar_eq`). It takes `K` rounds of operations on whole numbers (`&&&`, `>>>`, `<<<`, `+`, and a
division for the masks), each of which the kernel performs with GMP: round `k` takes fields of
width `2^k` to fields of width `2^{k+1}`, adding the counts of adjacent fields, and their sums of
positions with a shift (the population count by "SIMD within a register"). Testing the bits one at a
time costs the kernel many reductions, and much memory, per bit.

`binCS Q A W` is the number and the sum of the `A + 1 + i`, `i < W`, at which `Q` has a set bit
(`binCS_eq`).
-/

namespace MertensNote.Swar

open Finset

/-! ### Fields -/

/-- `ofFun G a n = a 0 + 2^G a 1 + ⋯ + 2^{(n-1)G} a (n - 1)`: `n` fields of width `G`. -/
def ofFun (G : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => a 0 + 2 ^ G * ofFun G (fun j ↦ a (j + 1)) n

theorem ofFun_add (G : ℕ) : ∀ n (a b : ℕ → ℕ),
    ofFun G a n + ofFun G b n = ofFun G (fun j ↦ a j + b j) n
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [ofFun]
    rw [← ofFun_add G n (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1))]
    ring

theorem ofFun_mul (G c : ℕ) : ∀ n (a : ℕ → ℕ), ofFun G a n * c = ofFun G (fun j ↦ a j * c) n
  | 0, _ => by simp [ofFun]
  | n + 1, a => by
    simp only [ofFun]
    rw [← ofFun_mul G c n (fun j ↦ a (j + 1))]
    ring

theorem ofFun_congr (G : ℕ) : ∀ n (a b : ℕ → ℕ), (∀ j < n, a j = b j) →
    ofFun G a n = ofFun G b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    simp only [ofFun]
    rw [h 0 (by omega), ofFun_congr G n _ _ (fun j hj ↦ h (j + 1) (by omega))]

theorem ofFun_zero (G : ℕ) : ∀ n, ofFun G (fun _ ↦ 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [ofFun]; rw [ofFun_zero G n]; ring

/-- Grouping the fields in pairs. -/
theorem ofFun_pair (F : ℕ) : ∀ n (a : ℕ → ℕ),
    ofFun F a (2 * n) = ofFun (F + F) (fun i ↦ a (2 * i) + 2 ^ F * a (2 * i + 1)) n
  | 0, _ => rfl
  | n + 1, a => by
    have ih := ofFun_pair F n (fun j ↦ a (j + 2))
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [ofFun]
    have e : (fun j ↦ a (2 * (j + 1)) + 2 ^ F * a (2 * (j + 1) + 1)) =
        (fun i ↦ a (2 * i + 2) + 2 ^ F * a (2 * i + 1 + 2)) := by
      funext j; ring_nf
    rw [e, ← ih, pow_add]
    ring

theorem and_split {u v u' v' G : ℕ} (hu : u < 2 ^ G) (hu' : u' < 2 ^ G) :
    (u + 2 ^ G * v) &&& (u' + 2 ^ G * v') = (u &&& u') + 2 ^ G * (v &&& v') := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, add_comm u, add_comm u', add_comm (u &&& u'),
    Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hu',
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hu')]
  split_ifs <;> simp [Nat.testBit_and]

theorem ofFun_and (G : ℕ) : ∀ n (a b : ℕ → ℕ), (∀ j < n, a j < 2 ^ G) → (∀ j < n, b j < 2 ^ G) →
    ofFun G a n &&& ofFun G b n = ofFun G (fun j ↦ a j &&& b j) n
  | 0, _, _, _, _ => by simp [ofFun]
  | n + 1, a, b, ha, hb => by
    simp only [ofFun]
    rw [and_split (ha 0 (by omega)) (hb 0 (by omega)),
      ofFun_and G n _ _ (fun j hj ↦ ha (j + 1) (by omega)) (fun j hj ↦ hb (j + 1) (by omega))]

theorem ofFun_one_mul (G : ℕ) : ∀ n, ofFun G (fun _ ↦ 1) n * (2 ^ G - 1) + 1 = 2 ^ (G * n)
  | 0 => by simp [ofFun]
  | n + 1 => by
    have ih := ofFun_one_mul G n
    simp only [ofFun]
    rw [show G * (n + 1) = G + G * n by ring, pow_add, ← ih]
    generalize ofFun G (fun _ ↦ 1) n = X
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ G = q + 1 := ⟨2 ^ G - 1, by have := Nat.one_le_two_pow (n := G); omega⟩
    rw [hq, Nat.add_sub_cancel]
    ring

/-- The masks, by one division: `c` in each of `n` fields of width `G`. -/
theorem mask_eq {G : ℕ} (hG : 0 < G) (c n : ℕ) :
    c * ((2 ^ (G * n) - 1) / (2 ^ G - 1)) = ofFun G (fun _ ↦ c) n := by
  have hpos : 0 < 2 ^ G - 1 := by have := Nat.one_lt_two_pow hG.ne'; omega
  have h : (2 ^ (G * n) - 1) / (2 ^ G - 1) = ofFun G (fun _ ↦ 1) n := by
    rw [← ofFun_one_mul G n, Nat.add_sub_cancel, Nat.mul_div_cancel _ hpos]
  rw [h, mul_comm, ofFun_mul]
  simp

/-! ### Bits, and the fields of each round -/

/-- Bit `i` of `Q`, as `0` or `1`. -/
def bit (Q i : ℕ) : ℕ := if Q.testBit i then 1 else 0

lemma bit_le (Q i : ℕ) : bit Q i ≤ 1 := by unfold bit; split_ifs <;> simp

theorem ofFun_bit : ∀ (n Q : ℕ), Q < 2 ^ n → ofFun 1 (bit Q) n = Q
  | 0, Q, h => by simp only [pow_zero, Nat.lt_one_iff] at h; simp [ofFun, h]
  | n + 1, Q, h => by
    simp only [ofFun]
    have e : (fun j ↦ bit Q (j + 1)) = bit (Q / 2) := by
      funext j; simp only [bit, Nat.testBit_div_two]
    rw [e, ofFun_bit n (Q / 2) (by rw [pow_succ] at h; omega)]
    simp only [bit, Nat.testBit_zero, pow_one]
    split_ifs with h0 <;> simp at h0 <;> omega

/-- The number of set bits of `Q` in the block `[i 2^k, (i + 1) 2^k)`. -/
def lv (Q k i : ℕ) : ℕ := ∑ r ∈ range (2 ^ k), bit Q (i * 2 ^ k + r)

/-- The sum of their positions in the block. -/
def tv (Q k i : ℕ) : ℕ := ∑ r ∈ range (2 ^ k), r * bit Q (i * 2 ^ k + r)

theorem lv_succ (Q k i : ℕ) : lv Q (k + 1) i = lv Q k (2 * i) + lv Q k (2 * i + 1) := by
  unfold lv
  rw [pow_succ, mul_two, sum_range_add]
  congr 1
  · exact sum_congr rfl fun r _ ↦ by congr 1; ring
  · exact sum_congr rfl fun r _ ↦ by congr 1; ring

theorem tv_succ (Q k i : ℕ) :
    tv Q (k + 1) i = tv Q k (2 * i) + tv Q k (2 * i + 1) + 2 ^ k * lv Q k (2 * i + 1) := by
  unfold tv lv
  have e1 : ∀ x, x * bit Q (i * (2 ^ k + 2 ^ k) + x) = x * bit Q (2 * i * 2 ^ k + x) := fun x ↦ by
    rw [show i * (2 ^ k + 2 ^ k) + x = 2 * i * 2 ^ k + x by ring]
  have e2 : ∀ x, (2 ^ k + x) * bit Q (i * (2 ^ k + 2 ^ k) + (2 ^ k + x)) =
      x * bit Q ((2 * i + 1) * 2 ^ k + x) + 2 ^ k * bit Q ((2 * i + 1) * 2 ^ k + x) := fun x ↦ by
    rw [show i * (2 ^ k + 2 ^ k) + (2 ^ k + x) = (2 * i + 1) * 2 ^ k + x by ring]
    ring
  rw [pow_succ, mul_two, sum_range_add, mul_sum, sum_congr rfl (fun x _ ↦ e1 x),
    sum_congr rfl (fun x _ ↦ e2 x), sum_add_distrib]
  ring

lemma sum_range_id_lt : ∀ n, ∑ r ∈ range n, r < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, pow_succ]
    have := sum_range_id_lt n
    have := Nat.lt_two_pow_self (n := n)
    omega

theorem lv_lt (Q k i : ℕ) : lv Q k i < 2 ^ 2 ^ k :=
  calc lv Q k i ≤ ∑ r ∈ range (2 ^ k), 1 := sum_le_sum fun r _ ↦ bit_le _ _
    _ = 2 ^ k := by simp
    _ < 2 ^ 2 ^ k := Nat.lt_two_pow_self

theorem tv_lt (Q k i : ℕ) : tv Q k i < 2 ^ 2 ^ k :=
  calc tv Q k i ≤ ∑ r ∈ range (2 ^ k), r :=
        sum_le_sum fun r _ ↦ by have := bit_le Q (i * 2 ^ k + r); nlinarith
    _ < 2 ^ 2 ^ k := sum_range_id_lt _

/-! ### The rounds -/

/-- The mask with `2^F - 1` in each of `n` fields of width `2F`. -/
def lowMask (F n : ℕ) : ℕ := (2 ^ F - 1) * ((2 ^ ((F + F) * n) - 1) / (2 ^ (F + F) - 1))

/-- One round: from fields of width `F = 2^k` (numbers `C`, sums `S`) to `n` fields of width `2F`. -/
def step (k n C S : ℕ) : ℕ × ℕ :=
  let m := lowMask (2 ^ k) n
  let h := m <<< 2 ^ k
  let c1 := (C &&& h) >>> 2 ^ k
  ((C &&& m) + c1, (S &&& m) + ((S &&& h) >>> 2 ^ k) + (c1 <<< k))

theorem step_spec (k n : ℕ) (l t : ℕ → ℕ) (hl : ∀ j, l j < 2 ^ 2 ^ k)
    (ht : ∀ j, t j < 2 ^ 2 ^ k) :
    step k n (ofFun (2 ^ k) l (2 * n)) (ofFun (2 ^ k) t (2 * n)) =
      (ofFun (2 ^ k + 2 ^ k) (fun i ↦ l (2 * i) + l (2 * i + 1)) n,
        ofFun (2 ^ k + 2 ^ k) (fun i ↦ t (2 * i) + t (2 * i + 1) + 2 ^ k * l (2 * i + 1)) n) := by
  set F := 2 ^ k with hF
  have hF0 : 0 < F + F := by positivity
  have hm : lowMask F n = ofFun (F + F) (fun _ ↦ 2 ^ F - 1) n := by
    unfold lowMask; rw [mask_eq hF0]
  have hh : lowMask F n <<< F = ofFun (F + F) (fun _ ↦ 0 + 2 ^ F * (2 ^ F - 1)) n := by
    rw [Nat.shiftLeft_eq, hm, ofFun_mul]
    exact ofFun_congr _ _ _ _ fun j _ ↦ by ring
  have hlow : 2 ^ F - 1 < 2 ^ (F + F) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : F ≤ F + F)
    have := Nat.one_le_two_pow (n := F)
    omega
  have hhigh : 0 + 2 ^ F * (2 ^ F - 1) < 2 ^ (F + F) := by
    rw [pow_add, zero_add]
    have := Nat.one_le_two_pow (n := F)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have key : ∀ a : ℕ → ℕ, (∀ j, a j < 2 ^ F) →
      ofFun F a (2 * n) &&& lowMask F n = ofFun (F + F) (fun i ↦ a (2 * i)) n ∧
      (ofFun F a (2 * n) &&& (lowMask F n <<< F)) >>> F =
        ofFun (F + F) (fun i ↦ a (2 * i + 1)) n := by
    intro a ha
    have hX : ∀ i, a (2 * i) + 2 ^ F * a (2 * i + 1) < 2 ^ (F + F) := fun i ↦ by
      have h1 := ha (2 * i)
      have h2 := ha (2 * i + 1)
      rw [pow_add]
      calc a (2 * i) + 2 ^ F * a (2 * i + 1) < 2 ^ F + 2 ^ F * a (2 * i + 1) := by omega
        _ = 2 ^ F * (a (2 * i + 1) + 1) := by ring
        _ ≤ 2 ^ F * 2 ^ F := Nat.mul_le_mul_left _ h2
    constructor
    · rw [ofFun_pair, hm, ofFun_and _ _ _ _ (fun j _ ↦ hX j) (fun j _ ↦ hlow)]
      refine ofFun_congr _ _ _ _ fun j _ ↦ ?_
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha _)]
    · rw [ofFun_pair, hh, ofFun_and _ _ _ _ (fun j _ ↦ hX j) (fun j _ ↦ hhigh)]
      have e : ∀ j, (a (2 * j) + 2 ^ F * a (2 * j + 1)) &&& (0 + 2 ^ F * (2 ^ F - 1)) =
          a (2 * j + 1) * 2 ^ F := by
        intro j
        rw [and_split (ha _) (by positivity : 0 < 2 ^ F), Nat.and_zero,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (ha _)]
        ring
      rw [ofFun_congr _ _ _ _ (fun j _ ↦ e j), ← ofFun_mul, Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel _ (by positivity)]
  obtain ⟨hl1, hl2⟩ := key l hl
  obtain ⟨ht1, ht2⟩ := key t ht
  simp only [step]
  rw [hl1, hl2, ht1, ht2, Nat.shiftLeft_eq, ofFun_mul, ofFun_add, ofFun_add, ofFun_add]
  refine Prod.ext rfl (ofFun_congr _ _ _ _ fun j _ ↦ ?_)
  ring

/-- Rounds `k, k + 1, …, k + r - 1`. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, C, S => (C, S)
  | r + 1, k, C, S =>
    let p := step k (2 ^ r) C S
    go r (k + 1) p.1 p.2

/-- The number of set bits of `Q < 2^{2^K}`, and the sum of their positions. -/
def swar (K Q : ℕ) : ℕ × ℕ := go K 0 Q 0

theorem go_spec (Q : ℕ) : ∀ r k,
    go r k (ofFun (2 ^ k) (lv Q k) (2 ^ r)) (ofFun (2 ^ k) (tv Q k) (2 ^ r)) =
      (lv Q (k + r) 0, tv Q (k + r) 0)
  | 0, k => by simp [go, ofFun]
  | r + 1, k => by
    simp only [go]
    rw [pow_succ, mul_comm (2 ^ r) 2, step_spec k (2 ^ r) (lv Q k) (tv Q k) (lv_lt Q k) (tv_lt Q k)]
    have e1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    have e2 : (fun i ↦ lv Q k (2 * i) + lv Q k (2 * i + 1)) = lv Q (k + 1) := by
      funext i; rw [lv_succ]
    have e3 : (fun i ↦ tv Q k (2 * i) + tv Q k (2 * i + 1) + 2 ^ k * lv Q k (2 * i + 1)) =
        tv Q (k + 1) := by
      funext i; rw [tv_succ]
    rw [e1, e2, e3, go_spec Q r (k + 1), show k + 1 + r = k + (r + 1) by ring]

theorem swar_eq {K Q : ℕ} (hQ : Q < 2 ^ 2 ^ K) :
    swar K Q = (∑ i ∈ range (2 ^ K), bit Q i, ∑ i ∈ range (2 ^ K), i * bit Q i) := by
  have h0 : ofFun (2 ^ 0) (lv Q 0) (2 ^ K) = Q := by
    have e : lv Q 0 = bit Q := by funext i; simp [lv]
    rw [e, pow_zero, ofFun_bit _ _ hQ]
  have h1 : ofFun (2 ^ 0) (tv Q 0) (2 ^ K) = 0 := by
    have e : tv Q 0 = fun _ ↦ 0 := by funext i; simp [tv]
    rw [e, ofFun_zero]
  have h := go_spec Q K 0
  rw [h0, h1] at h
  rw [swar, h]
  simp [lv, tv]

/-! ### Counting and summing over a range -/

/-- The number and the sum of the `A + 1 + i`, `i < W`, at which `Q` has a set bit. -/
def binCS (Q A W : ℕ) : ℕ × ℕ :=
  let p := swar (Nat.log2 W + 1) Q
  (p.1, (A + 1) * p.1 + p.2)

lemma sum_Ioc_eq_sum_range (g : ℕ → ℕ) (A : ℕ) :
    ∀ W, ∑ m ∈ Ioc A (A + W), g m = ∑ r ∈ range W, g (A + 1 + r)
  | 0 => by simp
  | W + 1 => by
    have hI : Ioc A (A + (W + 1)) = insert (A + 1 + W) (Ioc A (A + W)) := by
      ext n; simp only [mem_Ioc, mem_insert]; omega
    have hnot : A + 1 + W ∉ Ioc A (A + W) := by simp
    rw [hI, sum_insert hnot, sum_range_succ, sum_Ioc_eq_sum_range g A W, add_comm]

theorem binCS_eq (p : ℕ → Prop) [DecidablePred p] {Q A W : ℕ}
    (hQ : ∀ i, Q.testBit i = true ↔ i < W ∧ p (A + 1 + i)) :
    binCS Q A W = (((Ioc A (A + W)).filter p).card, ∑ m ∈ (Ioc A (A + W)).filter p, m) := by
  set K := Nat.log2 W + 1
  have hWK : W < 2 ^ K := Nat.lt_log2_self
  have hQW : Q < 2 ^ W := Nat.lt_pow_two_of_testBit Q fun i hi ↦ by
    by_contra h
    have := (hQ i).mp (by simpa using h)
    omega
  have hQK : Q < 2 ^ 2 ^ K :=
    hQW.trans_le (Nat.pow_le_pow_right (by norm_num) hWK.le)
  have hbit : ∀ i, bit Q i = if i < W ∧ p (A + 1 + i) then 1 else 0 := fun i ↦ by
    unfold bit
    by_cases h : i < W ∧ p (A + 1 + i)
    · rw [ite_eq_left ((hQ i).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h ((hQ i).mp h')), ite_eq_right h]
  have hsub : range W ⊆ range (2 ^ K) := range_subset_range.mpr hWK.le
  have hz : ∀ (f : ℕ → ℕ), (∀ i, W ≤ i → f i = 0) →
      ∑ i ∈ range (2 ^ K), f i = ∑ i ∈ range W, f i := fun f hf ↦
    (sum_subset hsub fun i _ hi ↦ hf i (by simpa using hi)).symm
  have hc : ∑ i ∈ range (2 ^ K), bit Q i = ∑ r ∈ range W, if p (A + 1 + r) then 1 else 0 := by
    rw [hz _ fun i hi ↦ by rw [hbit]; simp; omega]
    exact sum_congr rfl fun r hr ↦ by rw [hbit]; simp [mem_range.mp hr]
  have hs : ∑ i ∈ range (2 ^ K), i * bit Q i =
      ∑ r ∈ range W, r * if p (A + 1 + r) then 1 else 0 := by
    rw [hz _ fun i hi ↦ by rw [hbit]; simp; omega]
    exact sum_congr rfl fun r hr ↦ by rw [hbit]; simp [mem_range.mp hr]
  have hcard : ((Ioc A (A + W)).filter p).card = ∑ r ∈ range W, if p (A + 1 + r) then 1 else 0 := by
    rw [card_filter, sum_Ioc_eq_sum_range (fun m ↦ if p m then 1 else 0)]
  have hsum : ∑ m ∈ (Ioc A (A + W)).filter p, m =
      (A + 1) * (∑ r ∈ range W, if p (A + 1 + r) then 1 else 0) +
        ∑ r ∈ range W, r * if p (A + 1 + r) then 1 else 0 := by
    rw [sum_filter, sum_Ioc_eq_sum_range (fun m ↦ if p m then m else 0), mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  simp only [binCS]
  rw [swar_eq hQK, hc, hs, hcard, hsum]

end MertensNote.Swar
