/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SBound
import MertensNote.Numerics.SegSieve
import MertensNote.Numerics.Swar

/-!
# `S ≥ max X` for `N ≤ 10^9`

`CertM` is `SBound.Cert` for larger `N` (the pairs of sets 0–5 of the small certificate have
`N ≤ e^{14.75}`):
- the primes of each bin come from the segmented sieve (`Sieve.segPrime`, `Swar.binCS`):
  `Sieve.primeMask M` needs several GB of memory for `M` in the millions;
- the primes `1000 ≤ p < √N` have two harmonics, with `a_p ≥ 4a_{p²}`, so that
  `max Y_p = a_p - a_{p²}` (`TrigMax.trigY_le_sub`). Their `a_{p²} = f(p²)/2` are subtracted from
  the chord bounds of the bins, bounded below prime by prime (`Pt.fL`).

`CertM.sound` turns a checked certificate into `∀ θ, modelX N δ θ ≤ S`.
-/

namespace MertensNote.SBound

open MertensNote.Fixed Finset

/-! ### Lower bounds for `f` at a point -/

namespace Pt

/-- A lower bound for `f(y) = (log y) y^{-1/2} I(y)`. -/
def fL (pr : Pair) (pt : Pt) : ℕ := mulLo P (mulLo P pt.ll pt.rl) (pr.Ilo pt.lh)

theorem le_f {pr : Pair} (hpr : pr.ok = true) {pt : Pt} (h : pt.ok pr = true) :
    fx P (pt.fL pr) ≤ Real.log pt.y / Real.sqrt pt.y * weightI pr.N pr.δ pt.y := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h21, hM⟩, hlog⟩, hsq⟩, hpt⟩ := h
  have hl := log_mem (by omega) hlog
  have hr := invSqrt_mem (by omega) hsq
  have hMb := Pair.M_bounds hpr
  have hy1 : (1 : ℝ) < pt.y := by exact_mod_cast (by omega : 1 < pt.y)
  have hyN : (pt.y : ℝ) < pr.N := by
    have : (pt.y : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : pt.y ≤ pr.M - 1)
    linarith [hMb.1]
  have hI := Pair.I_mem hpr hy1 hyN hl hpt
  rw [div_eq_mul_one_div]
  exact mulLo_le (mulLo_le hl.1 hr.1) hI.1

end Pt

/-! ### Bins with the segmented sieve -/

/-- The chord bound on a bin `(A, B]`, from the number and the sum of its primes. -/
theorem chord_le {pr : Pair} (hpr : pr.ok = true) {A B fA fB cnt sum ch : ℕ} (hA : 21 ≤ A)
    (hAB : A < B) (hBM : B + 1 ≤ pr.M) (hcnt : cnt = ((Ioc A B).filter Nat.Prime).card)
    (hsum : sum = ∑ p ∈ (Ioc A B).filter Nat.Prime, p)
    (hfA : Real.log A / Real.sqrt A * weightI pr.N pr.δ A ≤ fx P fA)
    (hfB : Real.log B / Real.sqrt B * weightI pr.N pr.δ B ≤ fx P fB)
    (hch : chordHi cnt sum A B fA fB ≤ ch) :
    ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p / Real.sqrt p * weightI pr.N pr.δ p ≤
      fx P ch := by
  set s := (Ioc A B).filter Nat.Prime with hs
  have hAr : (21 : ℝ) ≤ A := by exact_mod_cast hA
  have hABr : (A : ℝ) < B := by exact_mod_cast hAB
  have hMb := Pair.M_bounds hpr
  have hBN : (B : ℝ) < pr.N := by
    have : (B : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ pr.M - 1)
    linarith [hMb.1]
  have hconv := Convexity.convexOn_fI (Pair.one_lt_N hpr) (Pair.δ_pos hpr) (by linarith)
    (log_ge_of_21 hAr) hBN
  have hmem : ∀ p ∈ s, (p : ℝ) ∈ Set.Icc (A : ℝ) B := by
    intro p hp
    rw [hs, mem_filter, mem_Ioc] at hp
    exact ⟨by exact_mod_cast hp.1.1.le, by exact_mod_cast hp.1.2⟩
  refine (Convexity.sum_le_chord hconv hABr s hmem).trans ?_
  have hsumB : ∑ p ∈ s, p ≤ s.card * B := by
    have := sum_le_card_nsmul s (fun p ↦ p) B fun p hp ↦ by
      rw [hs, mem_filter, mem_Ioc] at hp; exact hp.1.2
    simpa using this
  have hsumA : s.card * A ≤ ∑ p ∈ s, p := by
    have := card_nsmul_le_sum s (fun p ↦ p) A fun p hp ↦ by
      rw [hs, mem_filter, mem_Ioc] at hp; exact hp.1.1.le
    simpa using this
  have hw1 : ((s.card : ℝ) * B - ∑ p ∈ s, (p : ℝ)) = ((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsumB]; push_cast; ring
  have hw2 : (∑ p ∈ s, (p : ℝ) - s.card * A) = ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsumA]; push_cast; ring
  rw [hw1, hw2]
  have hBA : (0 : ℝ) < (B : ℝ) - A := by linarith
  calc (((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) * (Real.log A / Real.sqrt A * weightI pr.N pr.δ A) +
          ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) * (Real.log B / Real.sqrt B * weightI pr.N pr.δ B)) /
        ((B : ℝ) - A)
      ≤ (((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) * fx P fA +
          ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) * fx P fB) / ((B : ℝ) - A) := by
        gcongr
    _ = ((((s.card * B - ∑ p ∈ s, p) * fA + (∑ p ∈ s, p - s.card * A) * fB : ℕ) : ℝ) /
          ((B - A : ℕ) : ℝ)) / 2 ^ P := by
        unfold fx; rw [Nat.cast_sub hAB.le]; push_cast; field_simp
    _ ≤ fx P (chordHi s.card (∑ p ∈ s, p) A B fA fB) := by
        unfold fx chordHi
        gcongr
        exact div_le_ceilDiv _ _ (by omega)
    _ ≤ fx P ch := by rw [← hcnt, ← hsum]; exact fx_mono hch

namespace BinCert

/-- The checks for one bin, with the segmented sieve: `ds` lists the primes up to `√M`. -/
def okS (pr : Pair) (ds : List ℕ) (bc : BinCert) : Bool :=
  21 ≤ bc.A && bc.A < bc.pt.y && bc.pt.ok pr && bc.pt.fH pr ≤ bc.fB &&
    Swar.binCS (Sieve.segPrime bc.A (bc.pt.y - bc.A) ds) bc.A (bc.pt.y - bc.A) ==
      (bc.cnt, bc.sum) &&
    chordHi bc.cnt bc.sum bc.A bc.pt.y bc.fA bc.fB ≤ bc.ch

/-- **One bin**: the primes of `(A, B]` contribute at most `ch`. -/
theorem sum_leS {pr : Pair} (hpr : pr.ok = true) {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds)
    {bc : BinCert} (h : bc.okS pr ds = true)
    (hfA : Real.log bc.A / Real.sqrt bc.A * weightI pr.N pr.δ bc.A ≤ fx P bc.fA) :
    ∑ p ∈ (Ioc bc.A bc.pt.y).filter Nat.Prime,
        Real.log p / Real.sqrt p * weightI pr.N pr.δ p ≤ fx P bc.ch ∧
      Real.log bc.pt.y / Real.sqrt bc.pt.y * weightI pr.N pr.δ bc.pt.y ≤ fx P bc.fB := by
  simp only [okS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hfH⟩, hbd⟩, hch⟩ := h
  have hfB := (Pt.f_le hpr hpt).trans (fx_mono hfH)
  refine ⟨?_, hfB⟩
  have hpt' := hpt
  simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at hpt'
  have hBM : bc.pt.y + 1 ≤ pr.M := hpt'.1.1.1.2
  have hbd' := Swar.binCS_eq Nat.Prime (Q := Sieve.segPrime bc.A (bc.pt.y - bc.A) ds) (A := bc.A)
    (W := bc.pt.y - bc.A)
    (Sieve.testBit_segPrime (by omega) hds hsort (fun p hp hpp ↦ hall p hp (by omega)))
  rw [show bc.A + (bc.pt.y - bc.A) = bc.pt.y by omega, hbd, Prod.mk.injEq] at hbd'
  exact chord_le hpr hA hAB hBM hbd'.1 hbd'.2 hfA hfB hch

end BinCert

theorem chainS_spec {pr : Pair} (hpr : pr.ok = true) {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds) :
    ∀ (bins : List BinCert) (A fA : ℕ), chainOk A fA bins = true →
      bins.all (·.okS pr ds) = true →
      Real.log A / Real.sqrt A * weightI pr.N pr.δ A ≤ fx P fA →
      A ≤ lastY A bins ∧
      ∑ p ∈ (Ioc A (lastY A bins)).filter Nat.Prime,
        Real.log p / Real.sqrt p * weightI pr.N pr.δ p ≤ fx P (chSum bins)
  | [], A, fA, _, _, _ => by simp [lastY, chSum, fx]
  | bc :: rest, A, fA, hc, hall', hfA => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hA, hfA'⟩, hrest⟩ := hc
    simp only [List.all_cons, Bool.and_eq_true] at hall'
    obtain ⟨hbc, hall''⟩ := hall'
    subst hA hfA'
    obtain ⟨hbin, hfB⟩ := BinCert.sum_leS hpr hds hsort hall hbc hfA
    have hbc' := hbc
    simp only [BinCert.okS, Bool.and_eq_true, decide_eq_true_eq] at hbc'
    have hAB : bc.A < bc.pt.y := hbc'.1.1.1.1.2
    obtain ⟨hlast, ih⟩ := chainS_spec hpr hds hsort hall rest bc.pt.y bc.fB hrest hall'' hfB
    have hlast' : lastY bc.A (bc :: rest) = lastY bc.pt.y rest := rfl
    refine ⟨by rw [hlast']; omega, ?_⟩
    rw [hlast']
    rw [show (Ioc bc.A (lastY bc.pt.y rest)).filter Nat.Prime =
      (Ioc bc.A bc.pt.y).filter Nat.Prime ∪ (Ioc bc.pt.y (lastY bc.pt.y rest)).filter Nat.Prime by
        rw [← filter_union, Ioc_union_Ioc_eq_Ioc hAB.le hlast]]
    rw [sum_union (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl))]
    have e : chSum (bc :: rest) = bc.ch + chSum rest := by simp [chSum]
    rw [e, fx_add]
    exact add_le_add hbin ih

/-! ### The primes `p ≥ 1000` -/

lemma coeffA_prime_eq {N δ : ℝ} {p : ℕ} (hp : p.Prime) :
    coeffA N δ p = Real.log p / Real.sqrt p * weightI N δ p := by
  rw [coeffA, ArithmeticFunction.vonMangoldt_apply_prime hp]

lemma coeffA_prime_sq_eq {N δ : ℝ} {p : ℕ} (hp : p.Prime) :
    coeffA N δ (p ^ 2) =
      Real.log (p * p : ℕ) / Real.sqrt (p * p : ℕ) * weightI N δ (p * p : ℕ) / 2 := by
  rw [coeffA, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [← pow_two, Real.log_pow]
  push_cast
  ring

/-- A prime `p` with `p < M ≤ p²` has one harmonic: `max Y_p = a_p = f(p)`. -/
lemma modelY_le_one {pr : Pair} (h : pr.ok = true) {p : ℕ} (hp : p.Prime) (hpM : p < pr.M)
    (hp2 : pr.M ≤ p * p) (x : ℝ) :
    modelY pr.N pr.δ p x ≤ Real.log p / Real.sqrt p * weightI pr.N pr.δ p := by
  have hpow := Pair.powersBelow_eq h (hh := 1) (p := p) hp.two_le (by rw [pow_one]; omega)
    (by rw [show 1 + 1 = 2 by rfl, pow_two]; exact hp2)
  rw [modelY, hpow]
  refine (TrigMax.trigY_le_sum_abs (Icc 1 1) (fun j ↦ coeffA pr.N pr.δ (p ^ j)) x).trans ?_
  rw [Icc_self, sum_singleton, pow_one, coeffA_prime_eq hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hMb := Pair.M_bounds h
  have hpN : (p : ℝ) < pr.N := by
    have : (p : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ pr.M - 1)
    linarith [hMb.1]
  have hI := Convexity.weightI_nonneg (Pair.one_lt_N h) (Pair.δ_pos h) (by linarith) hpN
  have : 0 ≤ Real.log p / Real.sqrt p * weightI pr.N pr.δ p := by
    have := Real.log_pos hp1
    positivity
  rw [abs_of_nonneg this]

/-- A prime `p ≥ 16` with `p² < M ≤ p³` has two harmonics, with `a_p ≥ 4a_{p²}`:
`max Y_p = a_p - a_{p²} = f(p) - f(p²)/2`. -/
lemma modelY_le_two {pr : Pair} (h : pr.ok = true) {p : ℕ} (hp : p.Prime) (hp16 : 16 ≤ p)
    (hp2 : p * p < pr.M) (hp3 : pr.M ≤ p ^ 3) (x : ℝ) :
    modelY pr.N pr.δ p x ≤ Real.log p / Real.sqrt p * weightI pr.N pr.δ p -
      Real.log (p * p : ℕ) / Real.sqrt (p * p : ℕ) * weightI pr.N pr.δ (p * p : ℕ) / 2 := by
  have hpow := Pair.powersBelow_eq h (hh := 2) (p := p) hp.two_le (by rw [pow_two]; omega) hp3
  have hY : modelY pr.N pr.δ p x =
      TrigMax.trigY (Icc 1 2) (fun j ↦ coeffA pr.N pr.δ (p ^ j)) x := by
    rw [modelY, hpow]; rfl
  have hMb := Pair.M_bounds h
  have hN := Pair.one_lt_N h
  have hδ := Pair.δ_pos h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpp : ((p * p : ℕ) : ℝ) < pr.N := by
    have : ((p * p : ℕ) : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p * p ≤ pr.M - 1)
    linarith [hMb.1]
  have hpN : (p : ℝ) < pr.N := by
    have : (p : ℝ) ≤ ((p * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right p hp.pos
    linarith
  have hI1 := Convexity.weightI_nonneg hN hδ (by linarith) hpN
  have hI2 := Convexity.weightI_nonneg hN hδ (by push_cast; nlinarith) hpp
  have hanti := (proof_lemma_3_4_ii pr.N pr.δ hN hδ).2
  have hI21 : weightI pr.N pr.δ (p * p : ℕ) ≤ weightI pr.N pr.δ p := by
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h2pp : (2 : ℝ) ≤ ((p * p : ℕ) : ℝ) := by
      exact_mod_cast (le_trans hp.two_le (Nat.le_mul_self p))
    refine hanti ⟨h2p, hpN⟩ ⟨h2pp, hpp⟩ ?_
    exact_mod_cast Nat.le_mul_of_pos_right p hp.pos
  have hlog : Real.log (p * p : ℕ) = 2 * Real.log p := by
    push_cast; rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hsqrt : Real.sqrt (p * p : ℕ) = p := by
    push_cast; exact Real.sqrt_mul_self (by positivity)
  have hL := (Real.log_pos hp1).le
  have hs4 : 4 ≤ Real.sqrt p := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hp16)
  have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by positivity)
  have hb2 : 0 ≤ coeffA pr.N pr.δ (p ^ 2) := by
    rw [coeffA_prime_sq_eq hp, hlog, hsqrt]; positivity
  have h4 : 4 * coeffA pr.N pr.δ (p ^ 2) ≤ coeffA pr.N pr.δ (p ^ 1) := by
    rw [coeffA_prime_sq_eq hp, pow_one, coeffA_prime_eq hp, hlog, hsqrt]
    have hs0 : 0 < Real.sqrt p := by linarith
    have hsne : Real.sqrt p ≠ 0 := hs0.ne'
    have hp0 : (0 : ℝ) < p := by linarith
    have key : 4 * Real.log p * weightI pr.N pr.δ (p * p : ℕ) ≤
        Real.log p * weightI pr.N pr.δ p * Real.sqrt p := by
      nlinarith [mul_le_mul_of_nonneg_left hI21 hL,
        mul_le_mul_of_nonneg_left hs4 (mul_nonneg hL hI1)]
    calc 4 * (2 * Real.log p / p * weightI pr.N pr.δ (p * p : ℕ) / 2)
        = 4 * Real.log p * weightI pr.N pr.δ (p * p : ℕ) / p := by ring
      _ ≤ Real.log p * weightI pr.N pr.δ p * Real.sqrt p / p := by gcongr
      _ = Real.log p * weightI pr.N pr.δ p * Real.sqrt p / (Real.sqrt p * Real.sqrt p) := by
          rw [hsp]
      _ = Real.log p / Real.sqrt p * weightI pr.N pr.δ p := by field_simp
  have := TrigMax.trigY_le_sub (fun j ↦ coeffA pr.N pr.δ (p ^ j)) (le_refl 2) hb2 h4 x
  rw [hY]
  refine this.trans (le_of_eq ?_)
  rw [show Icc 3 2 = (∅ : Finset ℕ) by rfl, sum_empty, add_zero, pow_one, coeffA_prime_eq hp,
    coeffA_prime_sq_eq hp]

/-! ### The certificate for a pair -/

/-- A certificate for `N ≤ 10^9`: the pair, the primes below `min(P₀, M)` in order, the point
`P₀ - 1` with a bound `fA0` for `f` there, the bins (if `M > P₀`), the points `p²` of the primes
`P₀ ≤ p` with `p² < M`, and the bound `S` (fixed point). -/
structure CertM where
  pr : Pair
  smalls : List PrimeCert
  a0 : Pt
  fA0 : ℕ
  bins : List BinCert
  sq : List Pt
  S : ℕ
  deriving Repr

namespace CertM

/-- The primes up to `√M`, for the segmented sieve. -/
def ds (c : CertM) : List ℕ := Sieve.smallPrimes (Nat.sqrt c.pr.M)

/-- The `p²`, `P₀ ≤ p` prime, `p² < M`. -/
def squares (c : CertM) : List ℕ :=
  (c.ds.filter fun n ↦ P0 ≤ n && n * n < c.pr.M).map fun n ↦ n * n

def smallTotal (c : CertM) : ℕ := (c.smalls.map (·.B)).sum

/-- The sum of the lower bounds for the `f(p²)`. -/
def sqLow (c : CertM) : ℕ := (c.sq.map (·.fL c.pr)).sum

/-- The primes of the certificate are the primes below `min(P₀, M)`. -/
def checkList (c : CertM) : Bool :=
  c.smalls.map (·.p) == (Sieve.smallPrimes (P0 - 1)).filter (fun n ↦ n < c.pr.M)

/-- The checks that do not evaluate the bins and the small primes. -/
def checkRest (c : CertM) : Bool :=
  if c.pr.M ≤ P0 then decide (c.smallTotal ≤ c.S)
  else decide (c.pr.M ≤ 10 ^ 9) && c.a0.y == P0 - 1 && c.a0.ok c.pr &&
    decide (c.a0.fH c.pr ≤ c.fA0) && chainOk (P0 - 1) c.fA0 c.bins &&
    lastY (P0 - 1) c.bins == c.pr.M - 1 && c.sq.map (·.y) == c.squares &&
    c.sq.all (·.ok c.pr) && decide (2 * (c.smallTotal + chSum c.bins) ≤ 2 * c.S + c.sqLow)

/-- The check, in parts that can be given to separate kernel calls. -/
def check (c : CertM) : Bool :=
  c.pr.ok && c.checkList && c.smalls.all (·.okB c.pr) && c.bins.all (·.okS c.pr c.ds) &&
    c.checkRest

/-- **Soundness**: a checked certificate gives `max X ≤ S`. -/
theorem sound (c : CertM) (hc : c.check = true) (θ : primesBelow c.pr.N → ℝ) :
    modelX c.pr.N c.pr.δ θ ≤ fx P c.S := by
  simp only [check, checkList, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hpr, hlist⟩, hall⟩, hbins⟩, hrest⟩ := hc
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ c.pr.M := hpr'.2
  have hceil := Pair.ceil_N hpr
  rw [List.all_eq_true] at hall
  -- `θ`, extended to `ℕ`
  set Yθ : ℕ → ℝ := fun p ↦ if h : p ∈ primesBelow c.pr.N then
    modelY c.pr.N c.pr.δ p (θ ⟨p, h⟩) else 0 with hYθ
  have hX : modelX c.pr.N c.pr.δ θ = ∑ x ∈ primesBelow c.pr.N, Yθ x := by
    rw [modelX, ← sum_attach (primesBelow c.pr.N) Yθ, ← univ_eq_attach]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [hYθ, dite_eq_left x.2]
  rw [hX]
  set L := min P0 c.pr.M with hL
  have hLM : L ≤ c.pr.M := min_le_right _ _
  have hprimes : primesBelow c.pr.N =
      (range L).filter Nat.Prime ∪ (Ico L c.pr.M).filter Nat.Prime := by
    rw [primesBelow, hceil, ← filter_union, range_eq_Ico, range_eq_Ico,
      Ico_union_Ico_eq_Ico (Nat.zero_le _) hLM]
  have hdisj : Disjoint ((range L).filter Nat.Prime) ((Ico L c.pr.M).filter Nat.Prime) := by
    refine disjoint_filter_filter ?_
    rw [range_eq_Ico]
    exact Ico_disjoint_Ico_consecutive 0 L c.pr.M
  rw [hprimes, sum_union hdisj]
  -- the primes below `L`
  have hsp : ∀ n, n ∈ (Sieve.smallPrimes (P0 - 1)).filter (fun n ↦ n < c.pr.M) ↔
      n < L ∧ Nat.Prime n := by
    intro n
    have h1000 : P0 = 1000 := rfl
    rw [List.mem_filter, Sieve.mem_smallPrimes (by norm_num), decide_eq_true_iff, hL, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  have hnodup : (c.smalls.map (·.p)).Nodup := by
    rw [hlist]; exact (Sieve.smallPrimes_nodup _).filter _
  have hsmallset : (range L).filter Nat.Prime = (c.smalls.map (·.p)).toFinset := by
    ext n
    rw [mem_filter, mem_range, List.mem_toFinset, hlist, hsp]
  have hmemp : ∀ pc ∈ c.smalls, Nat.Prime pc.p ∧ pc.p < L := by
    intro pc hpc
    have : pc.p ∈ (c.smalls.map (·.p)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hpc)
    rw [← hsmallset, mem_filter, mem_range] at this
    exact ⟨this.2, this.1⟩
  have hsmall : ∑ x ∈ (range L).filter Nat.Prime, Yθ x ≤ fx P c.smallTotal := by
    rw [hsmallset, List.sum_toFinset _ hnodup, List.map_map, smallTotal, fx_list_sum,
      List.map_map]
    refine List.sum_le_sum fun pc hpc ↦ ?_
    obtain ⟨hp, hpL⟩ := hmemp pc hpc
    have hmem : pc.p ∈ primesBelow c.pr.N := by
      rw [primesBelow, hceil, mem_filter, mem_range]; exact ⟨by omega, hp⟩
    simp only [Function.comp, hYθ, dite_eq_left hmem]
    exact PrimeCert.modelY_le_B hpr (hall pc hpc) hp _
  simp only [checkRest] at hrest
  split_ifs at hrest with hMP0
  · -- no bins
    have hLe : L = c.pr.M := by rw [hL]; exact min_eq_right hMP0
    rw [hLe, Ico_self, filter_empty, sum_empty, add_zero]
    simp only [decide_eq_true_eq] at hrest
    rw [hLe] at hsmall
    exact hsmall.trans (fx_mono hrest)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hM9, ha0y⟩, ha0⟩, hfA0⟩, hchain⟩, hlast⟩, hsq⟩, hsqok⟩, hS⟩ := hrest
    have hMP0' : ¬c.pr.M ≤ 1000 := hMP0
    have hLe : L = P0 := by rw [hL]; exact min_eq_left (Nat.le_of_lt (not_le.mp hMP0'))
    -- the bins
    have hD1 : 1 ≤ Nat.sqrt c.pr.M := Nat.le_sqrt.mpr (by omega)
    have hds : ∀ d ∈ c.ds, Nat.Prime d := fun d hd ↦ ((Sieve.mem_smallPrimes hD1 d).mp hd).2
    have hsort : c.ds.Pairwise (· < ·) := Sieve.smallPrimes_sorted _
    have hallp : ∀ p, Nat.Prime p → p * p < c.pr.M → p ∈ c.ds := fun p hp hpp ↦
      (Sieve.mem_smallPrimes hD1 p).mpr ⟨Nat.le_sqrt.mpr hpp.le, hp⟩
    have hfA := (Pt.f_le hpr ha0).trans (fx_mono hfA0)
    rw [ha0y] at hfA
    obtain ⟨-, hbin⟩ := chainS_spec hpr hds hsort hallp c.bins (P0 - 1) c.fA0 hchain hbins hfA
    rw [hlast] at hbin
    have hIoc : Ioc (P0 - 1) (c.pr.M - 1) = Ico P0 c.pr.M := by
      ext n; simp only [mem_Ioc, mem_Ico, P0]; omega
    rw [hIoc] at hbin
    -- the primes `p ≥ P₀` with `p² < M`
    set f : ℝ → ℝ := fun y ↦ Real.log y / Real.sqrt y * weightI c.pr.N c.pr.δ y with hf
    set Lsq := c.ds.filter fun n ↦ P0 ≤ n && n * n < c.pr.M with hLsq
    have hLnd : Lsq.Nodup := (Sieve.smallPrimes_nodup _).filter _
    have hLmem : ∀ n, n ∈ Lsq ↔ P0 ≤ n ∧ Nat.Prime n ∧ n * n < c.pr.M := by
      intro n
      rw [hLsq, List.mem_filter]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hn, h1, h3⟩
        exact ⟨h1, hds n hn, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨hallp n h2 h3, h1, h3⟩
    have hlow : fx P c.sqLow ≤ (Lsq.map fun n ↦ f (n * n : ℕ)).sum := by
      have e1 : (Lsq.map fun n ↦ f (n * n : ℕ)) = (c.sq.map fun pt ↦ f pt.y) := by
        have h1 : (Lsq.map fun n ↦ f (n * n : ℕ)) =
            ((Lsq.map fun n ↦ n * n).map fun y : ℕ ↦ f y) := by
          rw [List.map_map]; rfl
        have h2 : (c.sq.map fun pt ↦ f pt.y) = ((c.sq.map (·.y)).map fun y : ℕ ↦ f y) := by
          rw [List.map_map]; rfl
        rw [h1, h2, hsq]
        rfl
      rw [e1, sqLow, fx_list_sum, List.map_map]
      exact List.sum_le_sum fun pt hpt ↦ Pt.le_f hpr (List.all_eq_true.mp hsqok pt hpt)
    -- one prime at a time
    have hper : ∀ p ∈ (Ico P0 c.pr.M).filter Nat.Prime,
        Yθ p ≤ f p - if p * p < c.pr.M then f (p * p : ℕ) / 2 else 0 := by
      intro p hp
      rw [mem_filter, mem_Ico] at hp
      have hmem : p ∈ primesBelow c.pr.N := by
        rw [primesBelow, hceil, mem_filter, mem_range]; exact ⟨hp.1.2, hp.2⟩
      simp only [hYθ, dite_eq_left hmem]
      split_ifs with hpp
      · have hp3 : c.pr.M ≤ p ^ 3 := by
          have h1 : 1000 ≤ p := hp.1.1
          have : 10 ^ 9 ≤ p ^ 3 := by
            calc (10 : ℕ) ^ 9 = 1000 ^ 3 := by norm_num
              _ ≤ p ^ 3 := Nat.pow_le_pow_left h1 3
          omega
        exact modelY_le_two hpr hp.2 (by simp only [P0] at hp; omega) hpp hp3 _
      · rw [sub_zero]
        exact modelY_le_one hpr hp.2 hp.1.2 (not_lt.mp hpp) _
    have hsq_eq : ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime,
        (if p * p < c.pr.M then f (p * p : ℕ) / 2 else 0) =
          (Lsq.map fun n ↦ f (n * n : ℕ)).sum / 2 := by
      rw [← sum_filter]
      have hset : ((Ico P0 c.pr.M).filter Nat.Prime).filter (fun p ↦ p * p < c.pr.M) =
          Lsq.toFinset := by
        ext n
        rw [mem_filter, mem_filter, mem_Ico, List.mem_toFinset, hLmem]
        constructor
        · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
        · rintro ⟨h1, h3, h4⟩; exact ⟨⟨⟨h1, lt_of_le_of_lt (Nat.le_mul_self n) h4⟩, h3⟩, h4⟩
      rw [hset, ← sum_div, List.sum_toFinset _ hLnd]
    have hbig : ∑ x ∈ (Ico L c.pr.M).filter Nat.Prime, Yθ x ≤
        ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime, f p - (Lsq.map fun n ↦ f (n * n : ℕ)).sum / 2 := by
      rw [hLe, ← hsq_eq, ← sum_sub_distrib]
      exact sum_le_sum hper
    have hS' : 2 * fx P c.smallTotal + 2 * fx P (chSum c.bins) ≤ 2 * fx P c.S + fx P c.sqLow := by
      have := fx_mono (P := P) hS
      simp only [fx_add, fx_mul_nat] at this
      push_cast at this
      linarith
    have hbin' : ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime, f p ≤ fx P (chSum c.bins) := hbin
    linarith

end CertM

end MertensNote.SBound
