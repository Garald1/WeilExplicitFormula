/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.PrimeTable.Table
import MertensNote.Numerics.SMid
import MertensNote.Numerics.SigBound
import MertensNote.Numerics.GTail

/-!
# The bins of `CertM`, `SigCert` and `TailCert` from the table of primes

The certificates of `SMid.lean` (`S`), `SigBound.lean` (`σ̃`) and `GTail.lean` (the primes
`p ≥ 1000` in `G(λ)`) find the primes of each bin `(A, B]` with the segmented sieve. For `N` in the
millions that is most of their kernel time. Here the number and the sum of the primes of a bin may
come instead from the table `PrimeTable.primeTable` (502 bins up to `2·10^7`, checked once):
`tabHas` looks the bin up, and the sieve runs only for a bin that is not in the table (the last one,
which ends at `⌈N⌉ - 1`).

The table gives the value of the sieve's expression (`binCS_of_tabHas`), so each new check (`okST`,
`okGT`, `okT`, `checkT`) implies the original one (`check_of_checkT`), and the soundness theorems
`CertM.sound`, `SigCert.sound` and `GCert.G_fin` apply as they are.
-/

namespace MertensNote.PrimeTable

open Finset

/-- The bin `(A, B]`, with `cnt` primes of sum `sum`, is in the table. -/
def tabHas (A B cnt sum : ℕ) : Bool :=
  primeTable.any fun b ↦ b.A == A && b.B == B && b.cnt == cnt && b.sum == sum

/-- For a bin of the table, the segmented sieve gives its number and its sum of primes. -/
theorem binCS_of_tabHas {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d) (hsort : ds.Pairwise (· < ·))
    {A B cnt sum : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hall : ∀ p, Nat.Prime p → p * p ≤ B → p ∈ ds)
    (h : tabHas A B cnt sum = true) :
    Swar.binCS (Sieve.segPrime A (B - A) ds) A (B - A) = (cnt, sum) := by
  have hbd := Swar.binCS_eq Nat.Prime (Q := Sieve.segPrime A (B - A) ds) (A := A) (W := B - A)
    (Sieve.testBit_segPrime hA hds hsort (fun p hp hpp ↦ hall p hp (by omega)))
  rw [show A + (B - A) = B by omega] at hbd
  rw [hbd]
  simp only [tabHas, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b, hb, ⟨⟨⟨hbA, hbB⟩, hbc⟩, hbs⟩⟩ := h
  obtain ⟨h1, h2⟩ := PBin.spec (List.all_eq_true.mp primeTable_ok b hb)
  subst hbA hbB hbc hbs
  rw [h1, h2]

/-- The number and the sum of the primes of `(A, B]` are `(cnt, sum)`: from the table, or else by
the segmented sieve with the primes `ds`. -/
def binOk (ds : List ℕ) (A B cnt sum : ℕ) : Bool :=
  tabHas A B cnt sum || Swar.binCS (Sieve.segPrime A (B - A) ds) A (B - A) == (cnt, sum)

theorem binCS_of_binOk {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d) (hsort : ds.Pairwise (· < ·))
    {A B cnt sum : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hall : ∀ p, Nat.Prime p → p * p ≤ B → p ∈ ds)
    (h : binOk ds A B cnt sum = true) :
    Swar.binCS (Sieve.segPrime A (B - A) ds) A (B - A) = (cnt, sum) := by
  simp only [binOk, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact binCS_of_tabHas hds hsort hA hAB hall h
  · exact h

/-- The facts on `Sieve.smallPrimes (Nat.sqrt M)` that the sieve of a bin below `M` needs. -/
lemma smallPrimes_sqrt_facts {M : ℕ} (hM : 1 ≤ M) :
    (∀ d ∈ Sieve.smallPrimes (Nat.sqrt M), Nat.Prime d) ∧
      (Sieve.smallPrimes (Nat.sqrt M)).Pairwise (· < ·) ∧
      ∀ p, Nat.Prime p → p * p < M → p ∈ Sieve.smallPrimes (Nat.sqrt M) := by
  have hD1 : 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
  exact ⟨fun d hd ↦ ((Sieve.mem_smallPrimes hD1 d).mp hd).2, Sieve.smallPrimes_sorted _,
    fun p hp hpp ↦ (Sieve.mem_smallPrimes hD1 p).mpr ⟨Nat.le_sqrt.mpr hpp.le, hp⟩⟩

end MertensNote.PrimeTable

namespace MertensNote.SBound

open MertensNote.Fixed MertensNote.PrimeTable

/-- A point checked by `Pt.ok` lies below `M`. -/
lemma Pt.lt_M {pr : Pair} {pt : Pt} (h : pt.ok pr = true) : pt.y + 1 ≤ pr.M := by
  simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

namespace BinCert

/-- `okS` (`SMid.lean`), with the primes of the bin from the table when it has the bin. -/
def okST (pr : Pair) (ds : List ℕ) (bc : BinCert) : Bool :=
  21 ≤ bc.A && bc.A < bc.pt.y && bc.pt.ok pr && bc.pt.fH pr ≤ bc.fB &&
    binOk ds bc.A bc.pt.y bc.cnt bc.sum &&
    chordHi bc.cnt bc.sum bc.A bc.pt.y bc.fA bc.fB ≤ bc.ch

lemma okS_of_okST {pr : Pair} {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds)
    {bc : BinCert} (h : bc.okST pr ds = true) : bc.okS pr ds = true := by
  simp only [okST, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hfH⟩, hbin⟩, hch⟩ := h
  have hBM := Pt.lt_M hpt
  have hcs := binCS_of_binOk hds hsort (by omega) hAB.le
    (fun p hp hpp ↦ hall p hp (by omega)) hbin
  simp only [okS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hfH⟩, hcs⟩, hch⟩

/-- `okG` (`SigBound.lean`), with the primes of the bin from the table when it has the bin. -/
def okGT (pr : Pair) (ds : List ℕ) (bc : BinCert) : Bool :=
  149 ≤ bc.A && bc.A < bc.pt.y && bc.pt.ok pr && bc.pt.gH pr ≤ bc.fB &&
    binOk ds bc.A bc.pt.y bc.cnt bc.sum &&
    chordHi bc.cnt bc.sum bc.A bc.pt.y bc.fA bc.fB ≤ bc.ch

lemma okG_of_okGT {pr : Pair} {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds)
    {bc : BinCert} (h : bc.okGT pr ds = true) : bc.okG pr ds = true := by
  simp only [okGT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hgH⟩, hbin⟩, hch⟩ := h
  have hBM := Pt.lt_M hpt
  have hcs := binCS_of_binOk hds hsort (by omega) hAB.le
    (fun p hp hpp ↦ hall p hp (by omega)) hbin
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hgH⟩, hcs⟩, hch⟩

end BinCert

namespace CertM

/-- `CertM.check` with the bins checked by `okST`. -/
def checkT (c : CertM) : Bool :=
  c.pr.ok && c.checkList && c.smalls.all (·.okB c.pr) && c.bins.all (·.okST c.pr c.ds) &&
    c.checkRest

theorem check_of_checkT {c : CertM} (h : c.checkT = true) : c.check = true := by
  simp only [checkT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hpr, hl⟩, hs⟩, hb⟩, hr⟩ := h
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ c.pr.M := hpr'.2
  obtain ⟨hds, hsort, hall⟩ := smallPrimes_sqrt_facts (M := c.pr.M) (by omega)
  have hb' : c.bins.all (·.okS c.pr c.ds) = true :=
    List.all_eq_true.mpr fun bc hbc ↦
      BinCert.okS_of_okST hds hsort hall (List.all_eq_true.mp hb bc hbc)
  simp only [check, hpr, hl, hs, hb', hr, Bool.and_self]

end CertM

namespace SigCert

/-- `SigCert.check` with the bins checked by `okGT`. -/
def checkT (c : SigCert) : Bool :=
  c.pr.ok && c.smalls.all (·.sigOk c.pr) && (c.pr.M ≤ P0 || c.bins.all (·.okGT c.pr c.ds)) &&
    c.checkRest

theorem check_of_checkT {c : SigCert} (h : c.checkT = true) : c.check = true := by
  simp only [checkT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hpr, hs⟩, hb⟩, hr⟩ := h
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ c.pr.M := hpr'.2
  obtain ⟨hds, hsort, hall⟩ := smallPrimes_sqrt_facts (M := c.pr.M) (by omega)
  have hb' : (decide (c.pr.M ≤ P0) || c.bins.all (·.okG c.pr c.ds)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl hb
    · exact Or.inr (List.all_eq_true.mpr fun bc hbc ↦
        BinCert.okG_of_okGT hds hsort hall (List.all_eq_true.mp hb bc hbc))
  simp only [check, hpr, hs, hb', hr, Bool.and_self]

end SigCert

end MertensNote.SBound

namespace MertensNote.MGF

open MertensNote.Fixed MertensNote.SBound MertensNote.PrimeTable

namespace TBin

/-- `TBin.ok` (`GTail.lean`), with the primes of the bin from the table when it has the bin. -/
def okT (pr : Pair) (ds : List ℕ) (bc : TBin) : Bool :=
  21 ≤ bc.A && bc.A < bc.pt.y && bc.pt.ok pr && mulHi P (bc.pt.fH pr) (bc.pt.fH pr) ≤ bc.fB &&
    binOk ds bc.A bc.pt.y bc.cnt bc.sum &&
    chordHi bc.cnt bc.sum bc.A bc.pt.y bc.fA bc.fB ≤ bc.ch

lemma ok_of_okT {pr : Pair} {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds)
    {bc : TBin} (h : bc.okT pr ds = true) : bc.ok pr ds = true := by
  simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hfH⟩, hbin⟩, hch⟩ := h
  have hBM := Pt.lt_M hpt
  have hcs := binCS_of_binOk hds hsort (by omega) hAB.le
    (fun p hp hpp ↦ hall p hp (by omega)) hbin
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hfH⟩, hcs⟩, hch⟩

end TBin

namespace TailCert

/-- `binsOk` with the bins checked by `okT`. -/
def binsOkT (pr : Pair) (c : TailCert) : Bool := pr.M ≤ P0 || c.bins.all (·.okT pr (ds pr))

/-- `TailCert.check` with the bins checked by `okT`. -/
def checkT (pr : Pair) (c : TailCert) : Bool := c.checkRest pr && c.binsOkT pr

theorem check_of_checkT {pr : Pair} {c : TailCert} (h : c.checkT pr = true) : c.check pr = true := by
  simp only [checkT, Bool.and_eq_true] at h
  obtain ⟨hr, hb⟩ := h
  have hpr : pr.ok = true := by
    simp only [checkRest, Bool.and_eq_true] at hr
    exact hr.1.1.1.1
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ pr.M := hpr'.2
  obtain ⟨hds, hsort, hall⟩ := smallPrimes_sqrt_facts (M := pr.M) (by omega)
  have hb' : c.binsOk pr = true := by
    simp only [binsOkT, binsOk, Bool.or_eq_true, decide_eq_true_eq] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl hb
    · exact Or.inr (List.all_eq_true.mpr fun bc hbc ↦
        TBin.ok_of_okT hds hsort hall (List.all_eq_true.mp hb bc hbc))
  simp only [check, hr, hb', Bool.and_self]

end TailCert

end MertensNote.MGF
