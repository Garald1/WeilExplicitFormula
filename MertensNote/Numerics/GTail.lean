/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.GModel
import MertensNote.Numerics.SegSieve
import MertensNote.Numerics.Swar

/-!
# The primes `p ≥ 1000` in `G(λ)`

`GCert.G_le` leaves the factor `exp((λ²/2)(∑_j √v_j)²)` of the primes `p ≥ 1000`, where
`v_j = (1/2) ∑_{1000 ≤ p, p^j < N} a_{p^j}²`. Here `N ≤ 10^9`, so only `j = 1, 2` occur:

* `v_1 = (1/2) ∑_{1000 ≤ p < N} f(p)²`, `f(y) = (log y) y^{-1/2} I(y)`. As `f` is convex and
  nonnegative, so is `f²`, and the sum over the primes of a bin `(A, B]` is at most the chord bound
  `((cB - Σ) f(A)² + (Σ - cA) f(B)²)/(B - A)`, `c` the number and `Σ` the sum of these primes (from
  the sieve), as for the bins of `SBound`.
* `v_2 = (1/2) ∑_{1000 ≤ p, p² < N} a_{p²}²`, and `a_{p²} = f(p²)/2`: bounded prime by prime.

`TailCert.tail_le` gives `∑_j √v_j ≤ τ`, and `TailCert.G_le` the bound for `G(λ)`.
-/

namespace MertensNote.MGF

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq
open Real

/-- A bin `(A, B]`, `B = pt.y`, for `f²`: claimed bounds `fA ≥ f(A)²`, `fB ≥ f(B)²`, the number `cnt`
and the sum `sum` of its primes, and `ch` at least the chord bound. -/
structure TBin where
  A : ℕ
  fA : ℕ
  pt : Pt
  fB : ℕ
  cnt : ℕ
  sum : ℕ
  ch : ℕ
  deriving Repr

namespace TBin

/-- The checks for one bin, `ds` a list of primes (`TailCert.ds`): the primes of the bin are found
by the segmented sieve `Sieve.segPrime`, and counted and summed by `Swar.binCS`. -/
def ok (pr : Pair) (ds : List ℕ) (bc : TBin) : Bool :=
  21 ≤ bc.A && bc.A < bc.pt.y && bc.pt.ok pr && mulHi P (bc.pt.fH pr) (bc.pt.fH pr) ≤ bc.fB &&
    Swar.binCS (Sieve.segPrime bc.A (bc.pt.y - bc.A) ds) bc.A (bc.pt.y - bc.A) ==
      (bc.cnt, bc.sum) &&
    chordHi bc.cnt bc.sum bc.A bc.pt.y bc.fA bc.fB ≤ bc.ch

/-- `f(y) = (log y) y^{-1/2} I(y)`. -/
noncomputable def f (pr : Pair) (y : ℝ) : ℝ := Real.log y / Real.sqrt y * weightI pr.N pr.δ y

lemma f_nonneg {pr : Pair} (hpr : pr.ok = true) {y : ℝ} (hy : 1 < y) (hyN : y < pr.N) :
    0 ≤ f pr y := by
  unfold f
  have := Convexity.weightI_nonneg (Pair.one_lt_N hpr) (Pair.δ_pos hpr) (by linarith) hyN
  have h1 : 0 ≤ Real.log y := (Real.log_pos hy).le
  positivity

lemma sq_le {pr : Pair} (hpr : pr.ok = true) {pt : Pt} (h : pt.ok pr = true) :
    f pr pt.y ^ 2 ≤ fx P (mulHi P (pt.fH pr) (pt.fH pr)) := by
  have hf := Pt.f_le hpr h
  have h' := h
  simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hMb := Pair.M_bounds hpr
  have hy1 : (1 : ℝ) < pt.y := by exact_mod_cast (by omega : 1 < pt.y)
  have hyN : (pt.y : ℝ) < pr.N := by
    have : (pt.y : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : pt.y ≤ pr.M - 1)
    linarith [hMb.1]
  have h0 := f_nonneg hpr hy1 hyN
  rw [sq]
  exact le_mulHi h0 h0 hf hf

/-- **One bin**: the primes of `(A, B]` contribute at most `ch` to `∑ f(p)²`. -/
theorem sum_le {pr : Pair} (hpr : pr.ok = true) {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds) {bc : TBin}
    (h : bc.ok pr ds = true) (hfA : f pr bc.A ^ 2 ≤ fx P bc.fA) :
    ∑ p ∈ (Finset.Ioc bc.A bc.pt.y).filter Nat.Prime, f pr p ^ 2 ≤ fx P bc.ch ∧
      f pr bc.pt.y ^ 2 ≤ fx P bc.fB := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hfH⟩, hbd⟩, hch⟩ := h
  have hfB : f pr bc.pt.y ^ 2 ≤ fx P bc.fB := (sq_le hpr hpt).trans (fx_mono hfH)
  refine ⟨?_, hfB⟩
  have hpt' := hpt
  simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at hpt'
  have hBM : bc.pt.y + 1 ≤ pr.M := hpt'.1.1.1.2
  set A := bc.A
  set B := bc.pt.y
  set s := (Finset.Ioc A B).filter Nat.Prime with hs
  have hbd' := Swar.binCS_eq Nat.Prime (Q := Sieve.segPrime A (B - A) ds) (A := A) (W := B - A)
    (Sieve.testBit_segPrime (by omega) hds hsort (fun p hp hpp ↦ hall p hp (by omega)))
  rw [show A + (B - A) = B by omega, ← hs, hbd] at hbd'
  simp only [Prod.mk.injEq] at hbd'
  obtain ⟨hcnt, hsum⟩ := hbd'
  have hAr : (21 : ℝ) ≤ A := by exact_mod_cast hA
  have hABr : (A : ℝ) < B := by exact_mod_cast hAB
  have hMb := Pair.M_bounds hpr
  have hBN : (B : ℝ) < pr.N := by
    have : (B : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ pr.M - 1)
    linarith [hMb.1]
  have hconv1 := Convexity.convexOn_fI (Pair.one_lt_N hpr) (Pair.δ_pos hpr) (by linarith)
    (log_ge_of_21 hAr) hBN
  have hconv : ConvexOn ℝ (Set.Icc (A : ℝ) B) (fun y ↦ f pr y ^ 2) := by
    have := hconv1.pow (fun y hy ↦ f_nonneg hpr (by linarith [hy.1]) (by linarith [hy.2])) 2
    exact this
  have hmem : ∀ p ∈ s, (p : ℝ) ∈ Set.Icc (A : ℝ) B := by
    intro p hp
    rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨by exact_mod_cast hp.1.1.le, by exact_mod_cast hp.1.2⟩
  have hch' := Convexity.sum_le_chord hconv hABr s hmem
  refine hch'.trans ?_
  have hsumB : ∑ p ∈ s, p ≤ s.card * B := by
    have := Finset.sum_le_card_nsmul s (fun p ↦ p) B fun p hp ↦ by
      rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.2
    simpa using this
  have hsumA : s.card * A ≤ ∑ p ∈ s, p := by
    have := Finset.card_nsmul_le_sum s (fun p ↦ p) A fun p hp ↦ by
      rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.1.le
    simpa using this
  have hw1 : ((s.card : ℝ) * B - ∑ p ∈ s, (p : ℝ)) = ((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsumB]; push_cast; ring
  have hw2 : (∑ p ∈ s, (p : ℝ) - s.card * A) = ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsumA]; push_cast; ring
  rw [hw1, hw2]
  have hBA : (0 : ℝ) < (B : ℝ) - A := by linarith
  calc (((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) * f pr A ^ 2 +
          ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) * f pr B ^ 2) / ((B : ℝ) - A)
      ≤ (((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) * fx P bc.fA +
          ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) * fx P bc.fB) / ((B : ℝ) - A) := by
        gcongr
    _ = ((((s.card * B - ∑ p ∈ s, p) * bc.fA + (∑ p ∈ s, p - s.card * A) * bc.fB : ℕ) : ℝ) /
          ((B - A : ℕ) : ℝ)) / 2 ^ P := by
        unfold fx; rw [Nat.cast_sub hAB.le]; push_cast; field_simp
    _ ≤ fx P (chordHi s.card (∑ p ∈ s, p) A B bc.fA bc.fB) := by
        unfold fx chordHi
        gcongr
        exact div_le_ceilDiv _ _ (by omega)
    _ ≤ fx P bc.ch := by rw [← hcnt, ← hsum]; exact fx_mono hch

end TBin

/-- Consecutive bins. -/
def tChainOk : ℕ → ℕ → List TBin → Bool
  | _, _, [] => true
  | A, fA, bc :: rest => bc.A == A && bc.fA == fA && tChainOk bc.pt.y bc.fB rest

/-- The last endpoint. -/
def tLastY : ℕ → List TBin → ℕ
  | A, [] => A
  | _, bc :: rest => tLastY bc.pt.y rest

/-- The sum of the bin bounds. -/
def tSum (bins : List TBin) : ℕ := (bins.map (·.ch)).sum

theorem tChain_spec {pr : Pair} (hpr : pr.ok = true) {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds) :
    ∀ (bins : List TBin) (A fA : ℕ), tChainOk A fA bins = true →
      bins.all (·.ok pr ds) = true → TBin.f pr A ^ 2 ≤ fx P fA →
      A ≤ tLastY A bins ∧
      ∑ p ∈ (Finset.Ioc A (tLastY A bins)).filter Nat.Prime, TBin.f pr p ^ 2 ≤ fx P (tSum bins)
  | [], A, fA, _, _, _ => by simp [tLastY, tSum, fx]
  | bc :: rest, A, fA, hc, hall, hfA => by
    simp only [tChainOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hA, hfA'⟩, hrest⟩ := hc
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hbc, hall'⟩ := hall
    subst hA hfA'
    obtain ⟨hbin, hfB⟩ := TBin.sum_le hpr hds hsort hall hbc hfA
    have hbc' := hbc
    simp only [TBin.ok, Bool.and_eq_true, decide_eq_true_eq] at hbc'
    have hAB : bc.A < bc.pt.y := hbc'.1.1.1.1.2
    obtain ⟨hlast, ih⟩ := tChain_spec hpr hds hsort hall rest bc.pt.y bc.fB hrest hall' hfB
    have hlast' : tLastY bc.A (bc :: rest) = tLastY bc.pt.y rest := rfl
    refine ⟨by rw [hlast']; omega, ?_⟩
    rw [hlast']
    rw [show Finset.filter Nat.Prime (Finset.Ioc bc.A (tLastY bc.pt.y rest)) =
      Finset.filter Nat.Prime (Finset.Ioc bc.A bc.pt.y) ∪
        Finset.filter Nat.Prime (Finset.Ioc bc.pt.y (tLastY bc.pt.y rest)) by
        rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc hAB.le hlast]]
    rw [Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl))]
    have e : tSum (bc :: rest) = bc.ch + tSum rest := by simp [tSum]
    rw [e, fx_add]
    exact add_le_add hbin ih

/-! ### The certificate for the primes `p ≥ 1000` -/

/-- The certificate: the bins `(A, B]` from `A = 999` to `B = M - 1` for `v_1`, the points `p²`,
`1000 ≤ p < √N` prime, for `v_2`, bounds `V1 ≥ v_1`, `V2 ≥ v_2`, and `t1 ≥ √V1`, `t2 ≥ √V2`. -/
structure TailCert where
  a0 : Pt
  fA0 : ℕ
  bins : List TBin
  sq : List Pt
  V1 : ℕ
  V2 : ℕ
  t1 : ℕ
  t2 : ℕ
  deriving Repr

namespace TailCert

/-- The primes up to `√M`, for the segmented sieve of the bins. -/
def ds (pr : Pair) : List ℕ := Sieve.smallPrimes (Nat.sqrt pr.M)

/-- The `p²`, `1000 ≤ p` prime, `p² < M`. -/
def squares (pr : Pair) : List ℕ :=
  ((ds pr).filter fun n ↦ P0 ≤ n && n * n < pr.M).map fun n ↦ n * n

/-- The checks that do not evaluate the bins (the bins are checked by `binsOk`, in parts). -/
def checkRest (pr : Pair) (c : TailCert) : Bool :=
  pr.ok && pr.M ≤ 10 ^ 9 && c.V1 * one ≤ c.t1 * c.t1 && c.V2 * one ≤ c.t2 * c.t2 &&
    (pr.M ≤ P0 ||
      (c.a0.y == P0 - 1 && c.a0.ok pr && mulHi P (c.a0.fH pr) (c.a0.fH pr) ≤ c.fA0 &&
        tChainOk (P0 - 1) c.fA0 c.bins && tLastY (P0 - 1) c.bins == pr.M - 1 &&
        tSum c.bins ≤ 2 * c.V1 && c.sq.map (·.y) == squares pr && c.sq.all (·.ok pr) &&
        (c.sq.map fun pt ↦ mulHi P (pt.fH pr) (pt.fH pr)).sum ≤ 8 * c.V2))

/-- The checks on the bins. -/
def binsOk (pr : Pair) (c : TailCert) : Bool := pr.M ≤ P0 || c.bins.all (·.ok pr (ds pr))

/-- The check. -/
def check (pr : Pair) (c : TailCert) : Bool := c.checkRest pr && c.binsOk pr

end TailCert

lemma coeffA_prime {N δ : ℝ} {p : ℕ} (hp : p.Prime) :
    coeffA N δ p = Real.log p / Real.sqrt p * weightI N δ p := by
  rw [coeffA, ArithmeticFunction.vonMangoldt_apply_prime hp]

lemma coeffA_prime_sq {N δ : ℝ} {p : ℕ} (hp : p.Prime) :
    coeffA N δ (p ^ 2) = Real.log (p ^ 2 : ℕ) / Real.sqrt (p ^ 2 : ℕ) * weightI N δ (p ^ 2 : ℕ) / 2 := by
  rw [coeffA, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

lemma sqrt_le_of_mul {V t : ℕ} (h : V * one ≤ t * t) : Real.sqrt (fx P V) ≤ fx P t := by
  rw [Real.sqrt_le_left (fx_nonneg _ _)]
  have : ((V * one : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) := by exact_mod_cast h
  unfold fx
  push_cast at this
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : (V : ℝ) / 2 ^ P * (2 ^ P) ^ 2 = V * 2 ^ P := by field_simp
  rw [e]; nlinarith

namespace TailCert

/-- **The primes `p ≥ 1000`**: `∑_j √v_j ≤ t1 + t2`. -/
theorem tail_le (pr : Pair) (c : TailCert) (hc : c.check pr = true) :
    ∑ j ∈ Finset.range ⌈pr.N⌉₊, Real.sqrt (modelV pr.N pr.δ (GCert.bigPrimes pr.N) j) ≤
      fx P (c.t1 + c.t2) := by
  simp only [check, checkRest, binsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hpr, hM9⟩, ht1⟩, ht2⟩, hbig⟩, hbins⟩ := hc
  set N := pr.N
  set δ := pr.δ
  set Q := GCert.bigPrimes N with hQ
  have hceil := Pair.ceil_N hpr
  have hMb := Pair.M_bounds hpr
  have hN9 : N ≤ 10 ^ 9 := by
    have : (pr.M : ℝ) ≤ 10 ^ 9 := by exact_mod_cast hM9
    linarith [hMb.2]
  have hQmem : ∀ p ∈ Q, P0 ≤ p.1 ∧ p.1 < pr.M ∧ Nat.Prime p.1 := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (GCert.mem_primesBelow_iff hpr).mp p.2
    exact ⟨h1, h2⟩
  -- the terms `j ∉ {1, 2}` vanish
  have hv0 : ∀ j, j ≠ 1 → j ≠ 2 → modelV N δ Q j = 0 := by
    intro j h1 h2
    unfold modelV
    rw [Finset.sum_eq_zero, mul_zero]
    intro p hp
    exfalso
    obtain ⟨hpQ, hj⟩ := Finset.mem_filter.mp hp
    unfold powersBelow at hj
    obtain ⟨-, hj1, hjN⟩ := Finset.mem_filter.mp hj
    obtain ⟨hp1000, -, -⟩ := hQmem p hpQ
    have hj3 : 3 ≤ j := by omega
    have hp1 : (1000 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1000
    have : (10 ^ 9 : ℝ) ≤ (p.1 : ℝ) ^ j :=
      calc (10 ^ 9 : ℝ) = (1000 : ℝ) ^ 3 := by norm_num
        _ ≤ (p.1 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp1 3
        _ ≤ (p.1 : ℝ) ^ j := pow_le_pow_right₀ (by linarith) hj3
    linarith
  have hsum : ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j) ≤
      Real.sqrt (modelV N δ Q 1) + Real.sqrt (modelV N δ Q 2) := by
    rw [← Finset.sum_filter_of_ne (p := fun j ↦ j = 1 ∨ j = 2) (fun j _ hne ↦ by
      by_contra h
      push Not at h
      exact hne (by rw [hv0 j h.1 h.2, Real.sqrt_zero]))]
    calc ∑ j ∈ (Finset.range ⌈N⌉₊).filter (fun j ↦ j = 1 ∨ j = 2), Real.sqrt (modelV N δ Q j)
        ≤ ∑ j ∈ ({1, 2} : Finset ℕ), Real.sqrt (modelV N δ Q j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ Real.sqrt_nonneg _
          rw [Finset.mem_filter] at hj
          rcases hj.2 with rfl | rfl <;> simp
      _ = Real.sqrt (modelV N δ Q 1) + Real.sqrt (modelV N δ Q 2) := Finset.sum_pair (by norm_num)
  -- `v_1` and `v_2`
  have hQe : pr.M ≤ P0 → Q = ∅ := by
    intro hMP
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨h1, h2, -⟩ := hQmem p hp
    omega
  have hM2 : 2 ≤ pr.M := by
    have := hpr; simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
  have hD1 : 1 ≤ Nat.sqrt pr.M := Nat.le_sqrt.mpr (by omega)
  have hds : ∀ d ∈ ds pr, Nat.Prime d := fun d hd ↦ ((Sieve.mem_smallPrimes hD1 d).mp hd).2
  have hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds pr := fun p hp hpp ↦
    (Sieve.mem_smallPrimes hD1 p).mpr ⟨Nat.le_sqrt.mpr hpp.le, hp⟩
  have hsort : (ds pr).Pairwise (· < ·) := Sieve.smallPrimes_sorted _
  have hfdef : ∀ y : ℝ, TBin.f pr y = Real.log y / Real.sqrt y * weightI N δ y := fun y ↦ rfl
  have hv1 : modelV N δ Q 1 ≤ fx P c.V1 := by
    by_cases hMP : pr.M ≤ P0
    · simp [modelV, hQe hMP, fx_nonneg]
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha0y, ha0⟩, hfA0⟩, hchain⟩, hlast⟩, hV1⟩, -⟩, -⟩, -⟩ := hbig.resolve_left hMP
    have hbins' : c.bins.all (·.ok pr (ds pr)) = true := hbins.resolve_left hMP
    -- the filter is all of `Q`
    have hfilt : Q.filter (fun p : primesBelow N ↦ 1 ∈ powersBelow N p) = Q := by
      refine Finset.filter_true_of_mem fun p hp ↦ ?_
      obtain ⟨-, hpM, -⟩ := hQmem p hp
      unfold powersBelow
      rw [Finset.mem_filter, Finset.mem_range, hceil, pow_one]
      refine ⟨by omega, le_rfl, ?_⟩
      have : (p.1 : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p.1 ≤ pr.M - 1)
      linarith [hMb.1]
    have hset : Q.map (Function.Embedding.subtype _) =
        (Finset.Ioc (P0 - 1) (pr.M - 1)).filter Nat.Prime := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_Ioc, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hQmem p hp
        exact ⟨⟨by simp only [P0] at h1 ⊢; omega, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hmem : n ∈ primesBelow N := (GCert.mem_primesBelow_iff hpr).mpr ⟨by omega, h3⟩
        refine ⟨⟨n, hmem⟩, ?_, rfl⟩
        rw [hQ, GCert.bigPrimes, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp only [P0] at h1 ⊢; omega⟩
    have hsumQ : ∑ p ∈ Q, coeffA N δ (p.1 ^ 1) ^ 2 =
        ∑ n ∈ (Finset.Ioc (P0 - 1) (pr.M - 1)).filter Nat.Prime, TBin.f pr n ^ 2 := by
      rw [← hset, Finset.sum_map]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨-, -, h3⟩ := hQmem p hp
      rw [pow_one, coeffA_prime h3, hfdef]
      rfl
    have hfA : TBin.f pr (P0 - 1 : ℕ) ^ 2 ≤ fx P c.fA0 := by
      have := (TBin.sq_le hpr ha0).trans (fx_mono hfA0)
      rwa [ha0y] at this
    obtain ⟨-, hch⟩ := tChain_spec hpr hds hsort hall c.bins (P0 - 1) c.fA0 hchain hbins' hfA
    rw [hlast] at hch
    unfold modelV
    rw [hfilt, hsumQ]
    have hV : fx P (tSum c.bins) ≤ 2 * fx P c.V1 := by
      have := fx_mono (P := P) hV1
      rwa [fx_mul_nat] at this
    calc 1 / 2 * ∑ n ∈ (Finset.Ioc (P0 - 1) (pr.M - 1)).filter Nat.Prime, TBin.f pr n ^ 2
        ≤ 1 / 2 * fx P (tSum c.bins) := by
          gcongr
      _ ≤ fx P c.V1 := by linarith
  have hv2 : modelV N δ Q 2 ≤ fx P c.V2 := by
    by_cases hMP : pr.M ≤ P0
    · simp [modelV, hQe hMP, fx_nonneg]
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hsq⟩, hsqok⟩, hV2⟩ := hbig.resolve_left hMP
    -- the primes `p ≥ 1000` with `p² < N`, as a list
    set L := (ds pr).filter fun n ↦ P0 ≤ n && n * n < pr.M with hL
    have hLnd : L.Nodup := (Sieve.smallPrimes_nodup _).filter _
    have hLmem : ∀ n, n ∈ L ↔ P0 ≤ n ∧ Nat.Prime n ∧ n * n < pr.M := by
      intro n
      rw [hL, List.mem_filter]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hn, h1, h3⟩
        exact ⟨h1, hds n hn, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨hall n h2 h3, h1, h3⟩
    have hset : (Q.filter fun p : primesBelow N ↦ 2 ∈ powersBelow N p).map
        (Function.Embedding.subtype _) = L.toFinset := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype,
        List.mem_toFinset, hLmem]
      constructor
      · rintro ⟨p, ⟨hpQ, hp2⟩, rfl⟩
        obtain ⟨h1, -, h3⟩ := hQmem p hpQ
        unfold powersBelow at hp2
        rw [Finset.mem_filter] at hp2
        obtain ⟨-, -, hp2N⟩ := hp2
        refine ⟨h1, h3, ?_⟩
        have : ((p.1 * p.1 : ℕ) : ℝ) < pr.M := by push_cast; nlinarith [hMb.2]
        exact_mod_cast this
      · rintro ⟨h1, h2, h3⟩
        have hnM : n < pr.M := by nlinarith
        have hmem : n ∈ primesBelow N := (GCert.mem_primesBelow_iff hpr).mpr ⟨hnM, h2⟩
        refine ⟨⟨n, hmem⟩, ⟨?_, ?_⟩, rfl⟩
        · rw [hQ, GCert.bigPrimes, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1⟩
        · unfold powersBelow
          rw [Finset.mem_filter, Finset.mem_range, hceil]
          refine ⟨by nlinarith, by norm_num, ?_⟩
          have : ((n * n : ℕ) : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n * n ≤ pr.M - 1)
          push_cast at this
          nlinarith [hMb.1]
    have hsumQ : ∑ p ∈ Q.filter (fun p : primesBelow N ↦ 2 ∈ powersBelow N p),
        coeffA N δ (p.1 ^ 2) ^ 2 = (L.map fun n : ℕ ↦ TBin.f pr ((n * n : ℕ) : ℝ) ^ 2).sum / 4 := by
      rw [← List.sum_toFinset _ hLnd, ← hset, Finset.sum_map, Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨-, -, h3⟩ := hQmem p (Finset.mem_filter.mp hp).1
      rw [coeffA_prime_sq h3, hfdef, pow_two (p.1)]
      simp only [Function.Embedding.coe_subtype]
      ring
    have e1 : (L.map fun n : ℕ ↦ n * n) = (c.sq.map fun pt : Pt ↦ pt.y) := by
      rw [hsq]; rfl
    have e2 : (L.map fun n : ℕ ↦ TBin.f pr ((n * n : ℕ) : ℝ) ^ 2) =
        (c.sq.map fun pt : Pt ↦ TBin.f pr (pt.y : ℝ) ^ 2) := by
      have h1 : (L.map fun n : ℕ ↦ TBin.f pr ((n * n : ℕ) : ℝ) ^ 2) =
          ((L.map fun n : ℕ ↦ n * n).map fun y : ℕ ↦ TBin.f pr (y : ℝ) ^ 2) := by
        rw [List.map_map]; rfl
      have h2 : (c.sq.map fun pt : Pt ↦ TBin.f pr (pt.y : ℝ) ^ 2) =
          ((c.sq.map fun pt : Pt ↦ pt.y).map fun y : ℕ ↦ TBin.f pr (y : ℝ) ^ 2) := by
        rw [List.map_map]; rfl
      rw [h1, h2, e1]
    have hsqs : (c.sq.map fun pt : Pt ↦ TBin.f pr (pt.y : ℝ) ^ 2).sum ≤
        fx P (c.sq.map fun pt ↦ mulHi P (pt.fH pr) (pt.fH pr)).sum := by
      rw [fx_list_sum, List.map_map]
      refine List.sum_le_sum fun pt hpt ↦ ?_
      exact TBin.sq_le hpr (List.all_eq_true.mp hsqok pt hpt)
    unfold modelV
    rw [hsumQ, e2]
    have hV : fx P (c.sq.map fun pt ↦ mulHi P (pt.fH pr) (pt.fH pr)).sum ≤ 8 * fx P c.V2 := by
      have := fx_mono (P := P) hV2
      rwa [fx_mul_nat] at this
    linarith
  calc ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j)
      ≤ Real.sqrt (modelV N δ Q 1) + Real.sqrt (modelV N δ Q 2) := hsum
    _ ≤ Real.sqrt (fx P c.V1) + Real.sqrt (fx P c.V2) := by gcongr
    _ ≤ fx P c.t1 + fx P c.t2 := add_le_add (sqrt_le_of_mul ht1) (sqrt_le_of_mul ht2)
    _ = fx P (c.t1 + c.t2) := (fx_add _ _ _).symm

end TailCert

/-! ### `G(λ)` -/

/-- `λ²τ²/2` in fixed point, rounded up, for `λ = lamZ/2^64` and `τ = t/2^64`. -/
def halfSq (lamZ : ℤ) (t : ℕ) : ℕ :=
  (mulHi P (mulHi P lamZ.natAbs lamZ.natAbs) (mulHi P t t) + 1) / 2

/-- The bound for `G(λ_t)`. -/
def GCert.GFin (c : GCert) (tc : TailCert) (t : ℕ) : ℕ :=
  mulHi P (c.Gs.getD t 0) (expHi (halfSq (c.lams.getD t 0) (tc.t1 + tc.t2)))

/-- **`G(λ)` for the pair**: `G(λ_t) ≤ GFin_t/2^64` for each `λ_t` of the certificate. -/
theorem GCert.G_fin (c : GCert) (tc : TailCert) {tab svs : List (ℕ × ℕ)}
    {nodeXs : List (List SN)} {nodeDs : List ℕ} (htab : tabOk tab = true)
    (hhead : tab.headD (0, 0) = (0, 0)) (hN : NodesOk tab svs nodeXs nodeDs)
    (hc : c.check nodeXs nodeDs = true) (htc : tc.check c.pr = true) {t : ℕ}
    (ht : t < c.lams.length)
    (hX : halfSq (c.lams.getD t 0) (tc.t1 + tc.t2) ≤ 2 ^ (P + nsq)) :
    modelG c.pr.N c.pr.δ (fz (c.lams.getD t 0)) ≤ fx P (c.GFin tc t) := by
  set lamZ := c.lams.getD t 0
  set τ := tc.t1 + tc.t2
  have hG := c.G_le htab hhead hN hc ht
  have hT := tc.tail_le c.pr htc
  have h0 : 0 ≤ ∑ j ∈ Finset.range ⌈c.pr.N⌉₊,
      Real.sqrt (modelV c.pr.N c.pr.δ (GCert.bigPrimes c.pr.N) j) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have habs : |fz lamZ| = fx P lamZ.natAbs := by
    unfold fz fx; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
    congr 1; rw [Nat.cast_natAbs, Int.cast_abs]
  -- `λ²τ²/2 ≤ fx (halfSq lamZ τ)`
  have hhalf : fz lamZ ^ 2 / 2 * fx P τ ^ 2 ≤ fx P (halfSq lamZ τ) := by
    have h1 : fz lamZ ^ 2 ≤ fx P (mulHi P lamZ.natAbs lamZ.natAbs) := by
      rw [← sq_abs, habs, sq]
      exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    have h2 : fx P τ ^ 2 ≤ fx P (mulHi P τ τ) := by
      rw [sq]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    have h3 : fz lamZ ^ 2 * fx P τ ^ 2 ≤
        fx P (mulHi P (mulHi P lamZ.natAbs lamZ.natAbs) (mulHi P τ τ)) :=
      le_mulHi (sq_nonneg _) (sq_nonneg _) h1 h2
    have h4 : fx P (mulHi P (mulHi P lamZ.natAbs lamZ.natAbs) (mulHi P τ τ)) / 2 ≤
        fx P (halfSq lamZ τ) := by
      unfold halfSq
      have := fx_ceil_div (mulHi P (mulHi P lamZ.natAbs lamZ.natAbs) (mulHi P τ τ)) 2 (by norm_num)
      simpa using this
    calc fz lamZ ^ 2 / 2 * fx P τ ^ 2 = fz lamZ ^ 2 * fx P τ ^ 2 / 2 := by ring
      _ ≤ _ := by linarith
  have hexp : Real.exp (fz lamZ ^ 2 / 2 * fx P τ ^ 2) ≤ fx P (expHi (halfSq lamZ τ)) := by
    refine (Real.exp_le_exp.mpr hhalf).trans ?_
    rw [← fz_natCast]; exact expHi_spec (by exact_mod_cast hX)
  calc modelG c.pr.N c.pr.δ (fz lamZ)
      ≤ fx P (c.Gs.getD t 0) * Real.exp (fz lamZ ^ 2 / 2 * (∑ j ∈ Finset.range ⌈c.pr.N⌉₊,
          Real.sqrt (modelV c.pr.N c.pr.δ (GCert.bigPrimes c.pr.N) j)) ^ 2) := hG
    _ ≤ fx P (c.Gs.getD t 0) * Real.exp (fz lamZ ^ 2 / 2 * fx P τ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) (fx_nonneg _ _)
    _ ≤ fx P (c.Gs.getD t 0) * fx P (expHi (halfSq lamZ τ)) :=
        mul_le_mul_of_nonneg_left hexp (fx_nonneg _ _)
    _ ≤ fx P (c.GFin tc t) :=
        le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl

end MertensNote.MGF
