/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SMid
import MertensNote.Proofs.ConvexitySig

/-!
# Upper bounds for `σ̃`

`σ̃ = ∑_{j ≥ 1} √(T_j/2)`, `T_j = ∑_{p^j < N} a_{p^j}² p^{j/2}` (`modelSigma`). `SigCert.sound` turns a
checked certificate into `σ̃ ≤ ∑_j t_j`, from bounds `V_j ≥ T_j/2` and `t_j ≥ √V_j`:
- the primes `p < 1000` one at a time: `a_{p^j}² p^{j/2} = (log p)² I(p^j)² p^{-j/2}`, bounded from the
  data of `PrimeCert` (`PrimeCert.uH`);
- the primes `1000 ≤ p < N`, for `j = 1`: `a_p² p^{1/2} = g(p)` with `g(y) = (log y)² y^{-1/2} I(y)²`,
  convex (`Convexity.convexOn_gI`), by chord bounds on bins, whose primes the segmented sieve finds;
- the primes `1000 ≤ p < √N`, for `j = 2`: `a_{p²}² p = g(p²)/4`, prime by prime;
- for `N ≤ 10^9` no prime `p ≥ 1000` has `p³ < N`.
-/

namespace MertensNote.SBound

open MertensNote.Fixed Finset

/-- `g(y) = (log y)² y^{-1/2} I(y)²`. -/
noncomputable def gfun (pr : Pair) (y : ℝ) : ℝ :=
  Real.log y ^ 2 / Real.sqrt y * weightI pr.N pr.δ y ^ 2

namespace Pt

/-- An upper bound for `g(y)`. -/
def gH (pr : Pair) (pt : Pt) : ℕ :=
  mulHi P (mulHi P (mulHi P pt.lh (pr.Ihi pt.ll)) (mulHi P pt.lh (pr.Ihi pt.ll))) pt.rh

theorem g_le {pr : Pair} (hpr : pr.ok = true) {pt : Pt} (h : pt.ok pr = true) :
    gfun pr pt.y ≤ fx P (pt.gH pr) := by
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
  have hlog0 : 0 ≤ Real.log pt.y := (Real.log_pos hy1).le
  have hI0 : 0 ≤ weightI pr.N pr.δ pt.y := (fx_nonneg _ _).trans hI.1
  have hr0 : 0 ≤ 1 / Real.sqrt pt.y := by positivity
  have h1 := le_mulHi hlog0 hI0 hl.2 hI.2
  have h2 := le_mulHi (mul_nonneg hlog0 hI0) (mul_nonneg hlog0 hI0) h1 h1
  have h3 := le_mulHi (mul_nonneg (mul_nonneg hlog0 hI0) (mul_nonneg hlog0 hI0)) hr0 h2 hr.2
  refine le_trans (le_of_eq ?_) h3
  unfold gfun
  ring

end Pt

/-- The chord bound on a bin `(A, B]` for a convex function `F`, from the number and the sum of its
primes. -/
theorem chord_le_gen {F : ℝ → ℝ} {A B fA fB cnt sum ch : ℕ}
    (hconv : ConvexOn ℝ (Set.Icc (A : ℝ) B) F) (hAB : A < B)
    (hcnt : cnt = ((Ioc A B).filter Nat.Prime).card)
    (hsum : sum = ∑ p ∈ (Ioc A B).filter Nat.Prime, p)
    (hfA : F A ≤ fx P fA) (hfB : F B ≤ fx P fB) (hch : chordHi cnt sum A B fA fB ≤ ch) :
    ∑ p ∈ (Ioc A B).filter Nat.Prime, F p ≤ fx P ch := by
  set s := (Ioc A B).filter Nat.Prime with hs
  have hABr : (A : ℝ) < B := by exact_mod_cast hAB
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
  calc (((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) * F A + ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) * F B) /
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

lemma exp_five_lt : Real.exp 5 < 149 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 := (Real.exp_pos 1).le
  calc Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ h0 h.le 5
    _ < 149 := by norm_num

lemma log_ge_of_149 {A : ℝ} (hA : 149 ≤ A) : 24 / 5 ≤ Real.log A := by
  have : (5 : ℝ) ≤ Real.log A := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [exp_five_lt]
  linarith

namespace BinCert

/-- The checks for one bin of `g` (the fields `fA`, `fB` bound `g`), with the segmented sieve. -/
def okG (pr : Pair) (ds : List ℕ) (bc : BinCert) : Bool :=
  149 ≤ bc.A && bc.A < bc.pt.y && bc.pt.ok pr && bc.pt.gH pr ≤ bc.fB &&
    Swar.binCS (Sieve.segPrime bc.A (bc.pt.y - bc.A) ds) bc.A (bc.pt.y - bc.A) ==
      (bc.cnt, bc.sum) &&
    chordHi bc.cnt bc.sum bc.A bc.pt.y bc.fA bc.fB ≤ bc.ch

theorem sumG_le {pr : Pair} (hpr : pr.ok = true) {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds)
    {bc : BinCert} (h : bc.okG pr ds = true) (hfA : gfun pr bc.A ≤ fx P bc.fA) :
    ∑ p ∈ (Ioc bc.A bc.pt.y).filter Nat.Prime, gfun pr p ≤ fx P bc.ch ∧
      gfun pr bc.pt.y ≤ fx P bc.fB := by
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hgH⟩, hbd⟩, hch⟩ := h
  have hfB := (Pt.g_le hpr hpt).trans (fx_mono hgH)
  refine ⟨?_, hfB⟩
  have hpt' := hpt
  simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at hpt'
  have hBM : bc.pt.y + 1 ≤ pr.M := hpt'.1.1.1.2
  have hbd' := Swar.binCS_eq Nat.Prime (Q := Sieve.segPrime bc.A (bc.pt.y - bc.A) ds) (A := bc.A)
    (W := bc.pt.y - bc.A)
    (Sieve.testBit_segPrime (by omega) hds hsort (fun p hp hpp ↦ hall p hp (by omega)))
  rw [show bc.A + (bc.pt.y - bc.A) = bc.pt.y by omega, hbd, Prod.mk.injEq] at hbd'
  have hAr : (149 : ℝ) ≤ bc.A := by exact_mod_cast hA
  have hMb := Pair.M_bounds hpr
  have hBN : (bc.pt.y : ℝ) < pr.N := by
    have : (bc.pt.y : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : bc.pt.y ≤ pr.M - 1)
    linarith [hMb.1]
  have hconv := Convexity.convexOn_gI (Pair.one_lt_N hpr) (Pair.δ_pos hpr) (by linarith)
    (log_ge_of_149 hAr) hBN
  exact chord_le_gen hconv hAB hbd'.1 hbd'.2 hfA hfB hch

end BinCert

theorem chainG_spec {pr : Pair} (hpr : pr.ok = true) {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds) :
    ∀ (bins : List BinCert) (A fA : ℕ), chainOk A fA bins = true →
      bins.all (·.okG pr ds) = true → gfun pr A ≤ fx P fA →
      A ≤ lastY A bins ∧
      ∑ p ∈ (Ioc A (lastY A bins)).filter Nat.Prime, gfun pr p ≤ fx P (chSum bins)
  | [], A, fA, _, _, _ => by simp [lastY, chSum, fx]
  | bc :: rest, A, fA, hc, hall', hfA => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hA, hfA'⟩, hrest⟩ := hc
    simp only [List.all_cons, Bool.and_eq_true] at hall'
    obtain ⟨hbc, hall''⟩ := hall'
    subst hA hfA'
    obtain ⟨hbin, hfB⟩ := BinCert.sumG_le hpr hds hsort hall hbc hfA
    have hbc' := hbc
    simp only [BinCert.okG, Bool.and_eq_true, decide_eq_true_eq] at hbc'
    have hAB : bc.A < bc.pt.y := hbc'.1.1.1.1.2
    obtain ⟨hlast, ih⟩ := chainG_spec hpr hds hsort hall rest bc.pt.y bc.fB hrest hall'' hfB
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

/-! ### The primes below `1000` -/

namespace PrimeCert

/-- An upper bound for `a_{p^j}² p^{j/2} = (log p)² I(p^j)² p^{-j/2}`. -/
def uH (pr : Pair) (pc : PrimeCert) (j : ℕ) : ℕ :=
  mulHi P (mulHi P (mulHi P pc.lh (pr.Ihi (j * pc.ll))) (mulHi P pc.lh (pr.Ihi (j * pc.ll))))
    (pc.rh j)

/-- The checks for `σ̃`: the number of harmonics, `log p` and the data for each `j ≤ h`. -/
def sigOk (pr : Pair) (pc : PrimeCert) : Bool :=
  2 ≤ pc.p && 1 ≤ pc.h && pc.p ^ pc.h ≤ pr.M - 1 && pr.M ≤ pc.p ^ (pc.h + 1) &&
    logOk pc.p pc.ll pc.lh && pc.coeffOk pr pc.h

theorem sigTerm_le {pr : Pair} (hpr : pr.ok = true) {pc : PrimeCert} (hp : pc.p.Prime)
    (hl : fx P pc.ll ≤ Real.log pc.p ∧ Real.log pc.p ≤ fx P pc.lh) {j : ℕ} (hj : 1 ≤ j)
    (hjN : (pc.p : ℝ) ^ j < pr.N) (hpt : pr.pointOk (j * pc.ll) (j * pc.lh) = true)
    (hsq : sqrtOk (pc.p ^ j) (pc.rl j) (pc.rh j) = true) :
    coeffA pr.N pr.δ (pc.p ^ j) ^ 2 * ((pc.p : ℝ) ^ j) ^ (1 / 2 : ℝ) ≤ fx P (pc.uH pr j) := by
  have hp2 := hp.two_le
  have hpj : 0 < pc.p ^ j := by positivity
  have hy0 : (0 : ℝ) < ((pc.p ^ j : ℕ) : ℝ) := by exact_mod_cast hpj
  have hy1 : (1 : ℝ) < ((pc.p ^ j : ℕ) : ℝ) := by
    have : 1 < pc.p ^ j := Nat.one_lt_pow (by omega) (by omega)
    exact_mod_cast this
  have hyN : ((pc.p ^ j : ℕ) : ℝ) < pr.N := by push_cast; exact hjN
  have hlog : fx P (j * pc.ll) ≤ Real.log ((pc.p ^ j : ℕ) : ℝ) ∧
      Real.log ((pc.p ^ j : ℕ) : ℝ) ≤ fx P (j * pc.lh) := by
    rw [Nat.cast_pow, Real.log_pow, fx_mul_nat, fx_mul_nat]
    exact ⟨mul_le_mul_of_nonneg_left hl.1 (by positivity),
      mul_le_mul_of_nonneg_left hl.2 (by positivity)⟩
  have hI := Pair.I_mem hpr hy1 hyN hlog hpt
  have hr := invSqrt_mem hpj hsq
  have hΛ : ArithmeticFunction.vonMangoldt (pc.p ^ j) = Real.log pc.p := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hs : ((pc.p : ℝ) ^ j) ^ (1 / 2 : ℝ) = Real.sqrt ((pc.p ^ j : ℕ) : ℝ) := by
    rw [Real.sqrt_eq_rpow]; push_cast; rfl
  have hsy : 0 < Real.sqrt ((pc.p ^ j : ℕ) : ℝ) := Real.sqrt_pos.mpr hy0
  have e : coeffA pr.N pr.δ (pc.p ^ j) ^ 2 * ((pc.p : ℝ) ^ j) ^ (1 / 2 : ℝ) =
      (Real.log pc.p * weightI pr.N pr.δ ((pc.p ^ j : ℕ) : ℝ)) *
        (Real.log pc.p * weightI pr.N pr.δ ((pc.p ^ j : ℕ) : ℝ)) *
          (1 / Real.sqrt ((pc.p ^ j : ℕ) : ℝ)) := by
    rw [coeffA, hΛ, hs]
    field_simp
  rw [e]
  have hlog0 : 0 ≤ Real.log pc.p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hI0 : 0 ≤ weightI pr.N pr.δ ((pc.p ^ j : ℕ) : ℝ) := (fx_nonneg _ _).trans hI.1
  have h1 := le_mulHi hlog0 hI0 hl.2 hI.2
  have h2 := le_mulHi (mul_nonneg hlog0 hI0) (mul_nonneg hlog0 hI0) h1 h1
  exact le_mulHi (mul_nonneg (mul_nonneg hlog0 hI0) (mul_nonneg hlog0 hI0)) (by positivity) h2 hr.2

end PrimeCert

/-! ### The certificate -/

/-- A certificate for `σ̃`: the pair, the primes below `min(1000, M)`, the point `999` with a bound
`gA0` for `g` there, the bins of `g` (if `M > 1000`), the points `p²` of the primes `1000 ≤ p` with
`p² < M`, bounds `V_j ≥ T_j/2` and `t_j ≥ √V_j` for `j = 1, …, n` (fixed point). -/
structure SigCert where
  pr : Pair
  smalls : List PrimeCert
  a0 : Pt
  gA0 : ℕ
  bins : List BinCert
  sq : List Pt
  V : List ℕ
  t : List ℕ
  deriving Repr

namespace SigCert

/-- The primes up to `√M`, for the segmented sieve. -/
def ds (c : SigCert) : List ℕ := Sieve.smallPrimes (Nat.sqrt c.pr.M)

/-- The `p²`, `1000 ≤ p` prime, `p² < M`. -/
def squares (c : SigCert) : List ℕ :=
  (c.ds.filter fun n ↦ P0 ≤ n && n * n < c.pr.M).map fun n ↦ n * n

/-- The bounds of the primes below `1000` for `j`. -/
def smallSum (c : SigCert) (j : ℕ) : ℕ :=
  (c.smalls.map fun pc ↦ if j ≤ pc.h then pc.uH c.pr j else 0).sum

/-- The bound of `∑ g(p²)` over the points `p²`. -/
def sqSum (c : SigCert) : ℕ := (c.sq.map (·.gH c.pr)).sum

/-- The bound for `T_j`, times `4`. -/
def T4 (c : SigCert) (j : ℕ) : ℕ :=
  4 * (c.smallSum j + if j = 1 then chSum c.bins else 0) + if j = 2 then c.sqSum else 0

/-- The checks on `V` and `t`. -/
def checkV (c : SigCert) : Bool :=
  c.V.length == c.t.length && c.pr.M ≤ 2 ^ (c.V.length + 1) &&
    (List.range c.V.length).all fun i ↦
      c.T4 (i + 1) ≤ 8 * c.V.getD i 0 && c.V.getD i 0 * 2 ^ P ≤ c.t.getD i 0 * c.t.getD i 0

/-- The checks that do not evaluate the bins and the small primes. -/
def checkRest (c : SigCert) : Bool :=
  c.pr.M ≤ 10 ^ 9 &&
    c.smalls.map (·.p) == (Sieve.smallPrimes (P0 - 1)).filter (fun n ↦ n < c.pr.M) &&
    (c.pr.M ≤ P0 ||
      (c.a0.y == P0 - 1 && c.a0.ok c.pr && decide (c.a0.gH c.pr ≤ c.gA0) &&
        chainOk (P0 - 1) c.gA0 c.bins && lastY (P0 - 1) c.bins == c.pr.M - 1 &&
        c.sq.map (·.y) == c.squares && c.sq.all (·.ok c.pr))) &&
    c.checkV

/-- The check, in parts that can be given to separate kernel calls. -/
def check (c : SigCert) : Bool :=
  c.pr.ok && c.smalls.all (·.sigOk c.pr) && (c.pr.M ≤ P0 || c.bins.all (·.okG c.pr c.ds)) &&
    c.checkRest

end SigCert

lemma fx_sum_getD : ∀ l : List ℕ, ∑ i ∈ range l.length, fx P (l.getD i 0) = fx P l.sum
  | [] => by simp [fx]
  | a :: l => by
    rw [List.length_cons, sum_range_succ', List.sum_cons, fx_add, ← fx_sum_getD l]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `a_p² p^{1/2} = g(p)` for a prime `p`. -/
lemma term_one {N δ : ℝ} {p : ℕ} (hp : p.Prime) :
    coeffA N δ (p ^ 1) ^ 2 * ((p : ℝ) ^ 1) ^ (1 / 2 : ℝ) =
      Real.log p ^ 2 / Real.sqrt p * weightI N δ p ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  rw [pow_one, pow_one, coeffA, ArithmeticFunction.vonMangoldt_apply_prime hp, ← Real.sqrt_eq_rpow]
  field_simp

/-- `a_{p²}² p = g(p²)/4` for a prime `p`. -/
lemma term_two {N δ : ℝ} {p : ℕ} (hp : p.Prime) :
    coeffA N δ (p ^ 2) ^ 2 * ((p : ℝ) ^ 2) ^ (1 / 2 : ℝ) =
      Real.log (p * p : ℕ) ^ 2 / Real.sqrt (p * p : ℕ) * weightI N δ (p * p : ℕ) ^ 2 / 4 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [coeffA_prime_sq_eq hp, ← Real.sqrt_eq_rpow, Real.sqrt_sq hp0.le]
  have hlog : Real.log (p * p : ℕ) = 2 * Real.log p := by
    push_cast; rw [Real.log_mul hp0.ne' hp0.ne']; ring
  have hsqrt : Real.sqrt (p * p : ℕ) = p := by
    push_cast; exact Real.sqrt_mul_self hp0.le
  rw [hlog, hsqrt]
  field_simp
  ring

lemma sqrt_fx_le {V t : ℕ} (h : V * 2 ^ P ≤ t * t) : Real.sqrt (fx P V) ≤ fx P t := by
  rw [Real.sqrt_le_left (fx_nonneg _ _)]
  have : ((V * 2 ^ P : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) := by exact_mod_cast h
  unfold fx
  push_cast at this
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : (V : ℝ) / 2 ^ P * (2 ^ P) ^ 2 = V * 2 ^ P := by field_simp
  rw [e]; nlinarith

namespace SigCert

/-- **Soundness**: a checked certificate gives `σ̃ ≤ ∑_j t_j`. -/
theorem sound (c : SigCert) (hc : c.check = true) : modelSigma c.pr.N c.pr.δ ≤ fx P c.t.sum := by
  simp only [check, checkRest, checkV, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨hpr, hsm⟩, hbins⟩, ⟨⟨⟨hM9, hlist⟩, hbig⟩, ⟨⟨hlen, hM2V⟩, hV⟩⟩⟩ := hc
  rw [List.all_eq_true] at hsm hV
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ c.pr.M := hpr'.2
  have hceil := Pair.ceil_N hpr
  have hMb := Pair.M_bounds hpr
  -- the terms, as functions on `ℕ`
  set F : ℕ → ℕ → ℝ := fun j p ↦ coeffA c.pr.N c.pr.δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ)
    with hF
  have hF0 : ∀ j p, 0 ≤ F j p := fun j p ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  set T : ℕ → ℝ := fun j ↦
    ∑ p ∈ primesBelow c.pr.N, if j ∈ powersBelow c.pr.N p then F j p else 0 with hT
  have hsig : modelSigma c.pr.N c.pr.δ = ∑ j ∈ range c.pr.M, Real.sqrt (1 / 2 * T j) := by
    rw [modelSigma, hceil]
    refine sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [sum_filter]
    exact sum_coe_sort (primesBelow c.pr.N) (fun p ↦ if j ∈ powersBelow c.pr.N p then F j p else 0)
  have hmemP : ∀ p, p ∈ primesBelow c.pr.N ↔ p < c.pr.M ∧ p.Prime := fun p ↦ by
    rw [primesBelow, hceil, mem_filter, mem_range]
  have hpow : ∀ j p, 2 ≤ p → (j ∈ powersBelow c.pr.N p ↔ 1 ≤ j ∧ p ^ j < c.pr.M) := by
    intro j p hp2
    simp only [powersBelow, mem_filter, mem_range, hceil]
    have hjp : j < p ^ j := Nat.lt_pow_self (n := j) (by omega : 1 < p)
    constructor
    · rintro ⟨-, hj, hjN⟩
      refine ⟨hj, ?_⟩
      have : ((p ^ j : ℕ) : ℝ) < c.pr.M := by push_cast; linarith [hMb.2]
      exact_mod_cast this
    · rintro ⟨hj, hjM⟩
      refine ⟨by omega, hj, ?_⟩
      have : ((p ^ j : ℕ) : ℝ) ≤ ((c.pr.M - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p ^ j ≤ c.pr.M - 1)
      push_cast at this
      linarith [hMb.1]
  -- `T_j = 0` for `j = 0` and `j > n`
  have hTz : ∀ j, (j = 0 ∨ c.V.length < j) → T j = 0 := by
    intro j hj
    refine sum_eq_zero fun p hp ↦ ?_
    rw [hmemP] at hp
    rw [ite_eq_right_iff]
    intro hjp
    rw [hpow j p hp.2.two_le] at hjp
    exfalso
    rcases hj with rfl | hj
    · omega
    · have h1 : 2 ^ (c.V.length + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.2.two_le j
      omega
  -- the primes below `L = min(1000, M)`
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
  have hsmall : ∀ j, ∑ p ∈ (range L).filter Nat.Prime,
      (if j ∈ powersBelow c.pr.N p then F j p else 0) ≤ fx P (c.smallSum j) := by
    intro j
    rw [hsmallset, List.sum_toFinset _ hnodup, List.map_map, smallSum, fx_list_sum, List.map_map]
    refine List.sum_le_sum fun pc hpc ↦ ?_
    have hok := hsm pc hpc
    simp only [PrimeCert.sigOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨hp2, hh1⟩, hph⟩, hMh⟩, hlog⟩, hco⟩ := hok
    have hpL : pc.p ∈ (c.smalls.map (·.p)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hpc)
    rw [← hsmallset, mem_filter] at hpL
    have hp := hpL.2
    simp only [Function.comp]
    split_ifs with hj hjh
    · rw [hpow j pc.p hp2] at hj
      have hl := log_mem (by omega) hlog
      obtain ⟨hpt, hsq⟩ := PrimeCert.coeffOk_le pc.h hco j hj.1 hjh
      have hjN : (pc.p : ℝ) ^ j < c.pr.N := by
        have : ((pc.p ^ j : ℕ) : ℝ) ≤ ((c.pr.M - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : pc.p ^ j ≤ c.pr.M - 1)
        push_cast at this
        linarith [hMb.1]
      exact PrimeCert.sigTerm_le hpr hp hl hj.1 hjN hpt hsq
    · exfalso
      rw [hpow j pc.p hp2] at hj
      have : pc.p ^ (pc.h + 1) ≤ pc.p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact fx_nonneg _ _
    · exact fx_nonneg _ _
  -- the primes `p ≥ 1000`
  have hbigS : ∀ j, 1 ≤ j → ∑ p ∈ (Ico L c.pr.M).filter Nat.Prime,
      (if j ∈ powersBelow c.pr.N p then F j p else 0) ≤
        (if j = 1 then fx P (chSum c.bins) else 0) + (if j = 2 then fx P c.sqSum / 4 else 0) := by
    intro j hj1
    by_cases hMP0 : c.pr.M ≤ P0
    · have hLe : L = c.pr.M := by rw [hL]; exact min_eq_right hMP0
      rw [hLe, Ico_self, filter_empty, sum_empty]
      have h1 := fx_nonneg P (chSum c.bins)
      have h2 := fx_nonneg P c.sqSum
      split_ifs <;> linarith
    have hMP0' : ¬c.pr.M ≤ 1000 := hMP0
    have hLe : L = P0 := by rw [hL]; exact min_eq_left (Nat.le_of_lt (not_le.mp hMP0'))
    rw [hLe]
    obtain ⟨⟨⟨⟨⟨⟨ha0y, ha0⟩, hgA0⟩, hchain⟩, hlast⟩, hsq⟩, hsqok⟩ := hbig.resolve_left hMP0
    have hbins' := hbins.resolve_left hMP0
    rw [List.all_eq_true] at hsqok
    have hD1 : 1 ≤ Nat.sqrt c.pr.M := Nat.le_sqrt.mpr (by omega)
    have hds : ∀ d ∈ c.ds, Nat.Prime d := fun d hd ↦ ((Sieve.mem_smallPrimes hD1 d).mp hd).2
    have hsort : c.ds.Pairwise (· < ·) := Sieve.smallPrimes_sorted _
    have hallp : ∀ p, Nat.Prime p → p * p < c.pr.M → p ∈ c.ds := fun p hp hpp ↦
      (Sieve.mem_smallPrimes hD1 p).mpr ⟨Nat.le_sqrt.mpr hpp.le, hp⟩
    have hP0 : ∀ p ∈ (Ico P0 c.pr.M).filter Nat.Prime, 1000 ≤ p ∧ p < c.pr.M ∧ p.Prime := by
      intro p hp
      rw [mem_filter, mem_Ico] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · -- `j = 1`: the bins
        rw [ite_eq_left rfl, ite_eq_right (by norm_num : ¬ (1 : ℕ) = 2), add_zero]
        have hfA := (Pt.g_le hpr ha0).trans (fx_mono hgA0)
        rw [ha0y] at hfA
        obtain ⟨-, hbin⟩ := chainG_spec hpr hds hsort hallp c.bins (P0 - 1) c.gA0 hchain hbins' hfA
        rw [hlast] at hbin
        have hIoc : Ioc (P0 - 1) (c.pr.M - 1) = Ico P0 c.pr.M := by
          ext n; simp only [mem_Ioc, mem_Ico, P0]; omega
        rw [hIoc] at hbin
        refine le_trans (le_of_eq (sum_congr rfl fun p hp ↦ ?_)) hbin
        obtain ⟨-, hpM, hp⟩ := hP0 p hp
        rw [ite_eq_left ((hpow 1 p hp.two_le).mpr ⟨le_rfl, by rw [pow_one]; exact hpM⟩)]
        exact term_one hp
      · -- `j = 2`: the points `p²`
        rw [ite_eq_right (by norm_num : ¬ (2 : ℕ) = 1), ite_eq_left rfl, zero_add]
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
        have hset : ((Ico P0 c.pr.M).filter Nat.Prime).filter (fun p ↦ p * p < c.pr.M) =
            Lsq.toFinset := by
          ext n
          rw [mem_filter, mem_filter, mem_Ico, List.mem_toFinset, hLmem]
          constructor
          · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
          · rintro ⟨h1, h3, h4⟩; exact ⟨⟨⟨h1, lt_of_le_of_lt (Nat.le_mul_self n) h4⟩, h3⟩, h4⟩
        have e1 : ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime,
            (if 2 ∈ powersBelow c.pr.N p then F 2 p else 0) =
              ∑ p ∈ Lsq.toFinset, gfun c.pr (p * p : ℕ) / 4 := by
          rw [← hset, sum_filter (fun p ↦ p * p < c.pr.M)]
          refine sum_congr rfl fun p hp ↦ ?_
          obtain ⟨-, -, hp'⟩ := hP0 p hp
          by_cases hpp : p * p < c.pr.M
          · have hin : 2 ∈ powersBelow c.pr.N p :=
              (hpow 2 p hp'.two_le).mpr ⟨by norm_num, by rw [pow_two]; exact hpp⟩
            rw [ite_eq_left hin, ite_eq_left hpp]
            simp only [hF]
            rw [term_two hp']
            rfl
          · have hin : 2 ∉ powersBelow c.pr.N p := fun h ↦ hpp (by
              have := ((hpow 2 p hp'.two_le).mp h).2
              rwa [pow_two] at this)
            rw [ite_eq_right hin, ite_eq_right hpp]
        rw [e1, ← sum_div, List.sum_toFinset _ hLnd]
        have e2 : (Lsq.map fun p ↦ gfun c.pr (p * p : ℕ)) = (c.sq.map fun pt ↦ gfun c.pr pt.y) := by
          have h1 : (Lsq.map fun p ↦ gfun c.pr (p * p : ℕ)) =
              ((Lsq.map fun n ↦ n * n).map fun y : ℕ ↦ gfun c.pr y) := by
            rw [List.map_map]; rfl
          have h2 : (c.sq.map fun pt ↦ gfun c.pr pt.y) =
              ((c.sq.map (·.y)).map fun y : ℕ ↦ gfun c.pr y) := by
            rw [List.map_map]; rfl
          rw [h1, h2, hsq]
          rfl
        rw [e2]
        gcongr
        rw [sqSum, fx_list_sum, List.map_map]
        exact List.sum_le_sum fun pt hpt ↦ Pt.g_le hpr (hsqok pt hpt)
    · -- `j ≥ 3`: no terms
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
      refine le_of_eq (sum_eq_zero fun p hp ↦ ?_)
      obtain ⟨h1000, hpM, hp⟩ := hP0 p hp
      rw [ite_eq_right_iff]
      intro hjp
      rw [hpow j p hp.two_le] at hjp
      exfalso
      have : 10 ^ 9 ≤ p ^ j := by
        calc (10 : ℕ) ^ 9 = 1000 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left h1000 3
          _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj3
      omega
  -- `T_j/2 ≤ V_j`, and `√(T_j/2) ≤ t_j`
  have hTj : ∀ j, 1 ≤ j → j ≤ c.V.length →
      Real.sqrt (1 / 2 * T j) ≤ fx P (c.t.getD (j - 1) 0) := by
    intro j hj1 hjn
    have hVj := hV (j - 1) (mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hVj
    rw [show j - 1 + 1 = j by omega] at hVj
    obtain ⟨hT4, htV⟩ := hVj
    have hsplit : T j ≤ fx P (c.smallSum j) + ((if j = 1 then fx P (chSum c.bins) else 0) +
        (if j = 2 then fx P c.sqSum / 4 else 0)) := by
      simp only [hT]
      rw [hprimes, sum_union hdisj]
      exact add_le_add (hsmall j) (hbigS j hj1)
    have hT4' : fx P (c.T4 j) = 4 * (fx P (c.smallSum j) +
        ((if j = 1 then fx P (chSum c.bins) else 0) + (if j = 2 then fx P c.sqSum / 4 else 0))) := by
      simp only [T4]
      split_ifs <;> simp [fx] <;> ring
    have h8 := fx_mono (P := P) hT4
    rw [fx_mul_nat] at h8
    push_cast at h8
    have hle : 1 / 2 * T j ≤ fx P (c.V.getD (j - 1) 0) := by linarith
    exact (Real.sqrt_le_sqrt hle).trans (sqrt_fx_le htV)
  -- the sum over `j`
  rw [hsig]
  set g : ℕ → ℝ := fun j ↦ if 1 ≤ j ∧ j ≤ c.V.length then fx P (c.t.getD (j - 1) 0) else 0
    with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ by simp only [hg]; split_ifs <;> simp [fx_nonneg]
  have h1 : ∑ j ∈ range c.pr.M, Real.sqrt (1 / 2 * T j) ≤ ∑ j ∈ range c.pr.M, g j := by
    refine sum_le_sum fun j _ ↦ ?_
    simp only [hg]
    split_ifs with h
    · exact hTj j h.1 h.2
    · rw [hTz j (by omega), mul_zero, Real.sqrt_zero]
  have h2 : ∑ j ∈ range c.pr.M, g j ≤ ∑ j ∈ range (c.V.length + 1 + c.pr.M), g j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun j _ _ ↦ hg0 j
  have h3 : ∑ j ∈ range (c.V.length + 1 + c.pr.M), g j = ∑ i ∈ range c.V.length,
      fx P (c.t.getD i 0) := by
    rw [sum_range_add, sum_range_succ']
    have hz : ∑ k ∈ range c.pr.M, g (c.V.length + 1 + k) = 0 :=
      sum_eq_zero fun k _ ↦ by simp only [hg]; rw [ite_eq_right_iff]; intro h; omega
    rw [hz, add_zero]
    simp only [hg]
    rw [ite_eq_right (by omega), add_zero]
    exact sum_congr rfl fun i hi ↦ by
      rw [mem_range] at hi
      rw [ite_eq_left ⟨by omega, by omega⟩, show i + 1 - 1 = i by omega]
  rw [hlen, fx_sum_getD] at h3
  rw [← hlen] at h3
  linarith

end SigCert

end MertensNote.SBound
