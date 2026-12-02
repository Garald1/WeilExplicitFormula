/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SegSieve
import MertensNote.Numerics.Swar

/-!
# Bins of primes up to `2·10^7`

A bin `(A, B]` with the number `cnt` and the sum `sum` of its primes. `PBin.ok` checks the claim by
the segmented sieve `Sieve.segPrime` (with the primes up to `4472 = ⌊√(2·10^7)⌋`) and `Swar.binCS`;
`PBin.spec` turns a successful check into the statement about `(Ioc A B).filter Nat.Prime`.
The table itself is in `PrimeTable/Table.lean`.
-/

namespace MertensNote.PrimeTable

open Finset

/-- A bin `(A, B]`, with the number `cnt` and the sum `sum` of its primes. -/
structure PBin where
  A : ℕ
  B : ℕ
  cnt : ℕ
  sum : ℕ
  deriving Repr, DecidableEq

/-- The primes up to `⌊√(2·10^7)⌋ = 4472`, for the segmented sieve. -/
def tableDs : List ℕ := Sieve.smallPrimes 4472

/-- The check of a bin, as in `TBin.ok` (`GTail.lean`): the primes of `(A, B]` from the segmented
sieve `Sieve.segPrime`, counted and summed by `Swar.binCS`. -/
def PBin.ok (b : PBin) : Bool :=
  1 ≤ b.A && b.A < b.B && b.B ≤ 20000000 &&
    Swar.binCS (Sieve.segPrime b.A (b.B - b.A) tableDs) b.A (b.B - b.A) == (b.cnt, b.sum)

lemma mem_tableDs_of {p : ℕ} (hp : Nat.Prime p) (hpp : p * p ≤ 20000000) : p ∈ tableDs := by
  rw [tableDs, Sieve.mem_smallPrimes (by norm_num)]
  refine ⟨?_, hp⟩
  by_contra h
  have : 4473 * 4473 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **One bin.** -/
theorem PBin.spec {b : PBin} (h : b.ok = true) :
    ((Ioc b.A b.B).filter Nat.Prime).card = b.cnt ∧
      ∑ p ∈ (Ioc b.A b.B).filter Nat.Prime, p = b.sum := by
  simp only [PBin.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hA, hAB⟩, hB⟩, hbd⟩ := h
  have hds : ∀ d ∈ tableDs, Nat.Prime d := fun d hd ↦
    ((Sieve.mem_smallPrimes (by norm_num) d).mp hd).2
  have hbd' := Swar.binCS_eq Nat.Prime (Q := Sieve.segPrime b.A (b.B - b.A) tableDs) (A := b.A)
    (W := b.B - b.A) (Sieve.testBit_segPrime hA hds (Sieve.smallPrimes_sorted 4472)
      (fun p hp hpp ↦ mem_tableDs_of hp (by omega)))
  rw [show b.A + (b.B - b.A) = b.B by omega, hbd] at hbd'
  simp only [Prod.mk.injEq] at hbd'
  exact ⟨hbd'.1.symm, hbd'.2.symm⟩

/-- Consecutive bins share their ends. -/
def chained : List PBin → Bool
  | b :: c :: rest => b.B == c.A && chained (c :: rest)
  | _ => true

end MertensNote.PrimeTable
