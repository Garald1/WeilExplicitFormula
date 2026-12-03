/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.TabChecks
import MertensNote.Numerics.SRS

/-!
# `S ≥ max X` with the table of primes, and Lemma 3.4 (iii) beyond it

`CertT` is `CertM` (`SMid.lean`) for `1000 < M ≤ 10^9`, with
- the bins only up to `min(M - 1, Y)`, `Y = 2·10^7`, checked with the table of primes
  (`TabChecks.lean`): the sieve runs only for the last bin when `M - 1 < Y`;
- the points `p²` (`1000 ≤ p`, `p² < M`, whose `f(p²)/2` are subtracted) checked one at a time, so
  that the checks can be split among kernel calls (`sqOk`);
- if `M - 1 > Y`, the primes `Y < p < N` bounded as in the note beyond `2·10^7`: by Lemma 3.4 (iii)
  with `θ`, from `Y`, `∑_{Y < p < N} log p · fI(p) ≤ c₀ ∫_Y^N fI + (c₀ Y - θ(Y)) fI(Y)`,
  `fI(y) = y^{-1/2} I(y)` (`tail_le`). The integral is at most the integral from `e^{s₀} ≤ Y`,
  bounded by chords of `s ↦ I(e^s)` between nodes from `s₀` to `log N` (`SRS.walk_sound`), in
  segments checked one at a time (`segOk`); `θ(Y)` is bounded from below by the logarithms of the
  primes below `1000` (from their certificates) and, for each bin `(A, B]`, its number of primes
  times a lower bound for `log A` (`binTheta_le`).

`CertM.sound_of_big` is `CertM.sound` with the bins and the points `p²` replaced by bounds for
`∑_{1000 ≤ p < N} f(p)` and `∑_{1000 ≤ p, p² < N} f(p²)`; `CertT.sound` gives `∀ θ, modelX N δ θ ≤ S`.
-/

namespace MertensNote.SBound

open MertensNote.Fixed MertensNote.PrimeTable Finset

/-! ### `CertM.sound` with any bounds for the primes `p ≥ 1000` -/

namespace CertM

/-- **`CertM.sound` with the bins and the points `p²` replaced** by bounds: `B` for
`∑_{1000 ≤ p < M} f(p)` and `SL` (from below) for `∑_{1000 ≤ p, p² < M} f(p²)`. -/
theorem sound_of_big (c : CertM) (hpr : c.pr.ok = true) (hlist : c.checkList = true)
    (hall : c.smalls.all (·.okB c.pr) = true) (hMP0 : P0 < c.pr.M) (hM9 : c.pr.M ≤ 10 ^ 9)
    {B SL : ℕ}
    (hbig : ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime,
      Real.log p / Real.sqrt p * weightI c.pr.N c.pr.δ p ≤ fx P B)
    (hlow : fx P SL ≤ ∑ p ∈ ((Ico P0 c.pr.M).filter Nat.Prime).filter (fun p ↦ p * p < c.pr.M),
      Real.log (p * p : ℕ) / Real.sqrt (p * p : ℕ) * weightI c.pr.N c.pr.δ (p * p : ℕ))
    (hS : 2 * (c.smallTotal + B) ≤ 2 * c.S + SL) (θ : primesBelow c.pr.N → ℝ) :
    modelX c.pr.N c.pr.δ θ ≤ fx P c.S := by
  simp only [checkList, beq_iff_eq] at hlist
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
  have hprimes : primesBelow c.pr.N =
      (range P0).filter Nat.Prime ∪ (Ico P0 c.pr.M).filter Nat.Prime := by
    rw [primesBelow, hceil, ← filter_union, range_eq_Ico, range_eq_Ico,
      Ico_union_Ico_eq_Ico (Nat.zero_le _) hMP0.le]
  have hdisj : Disjoint ((range P0).filter Nat.Prime) ((Ico P0 c.pr.M).filter Nat.Prime) := by
    refine disjoint_filter_filter ?_
    rw [range_eq_Ico]
    exact Ico_disjoint_Ico_consecutive 0 P0 c.pr.M
  rw [hprimes, sum_union hdisj]
  -- the primes below `1000`
  have hsp : ∀ n, n ∈ (Sieve.smallPrimes (P0 - 1)).filter (fun n ↦ n < c.pr.M) ↔
      n < P0 ∧ Nat.Prime n := by
    intro n
    rw [List.mem_filter, Sieve.mem_smallPrimes (by norm_num), decide_eq_true_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨by simp only [P0] at h1 ⊢; omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by simp only [P0] at h1 ⊢; omega, h2⟩, by omega⟩
  have hnodup : (c.smalls.map (·.p)).Nodup := by
    rw [hlist]; exact (Sieve.smallPrimes_nodup _).filter _
  have hsmallset : (range P0).filter Nat.Prime = (c.smalls.map (·.p)).toFinset := by
    ext n
    rw [mem_filter, mem_range, List.mem_toFinset, hlist, hsp]
  have hmemp : ∀ pc ∈ c.smalls, Nat.Prime pc.p ∧ pc.p < P0 := by
    intro pc hpc
    have : pc.p ∈ (c.smalls.map (·.p)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hpc)
    rw [← hsmallset, mem_filter, mem_range] at this
    exact ⟨this.2, this.1⟩
  have hsmall : ∑ x ∈ (range P0).filter Nat.Prime, Yθ x ≤ fx P c.smallTotal := by
    rw [hsmallset, List.sum_toFinset _ hnodup, List.map_map, smallTotal, fx_list_sum,
      List.map_map]
    refine List.sum_le_sum fun pc hpc ↦ ?_
    obtain ⟨hp, hpL⟩ := hmemp pc hpc
    have hmem : pc.p ∈ primesBelow c.pr.N := by
      rw [primesBelow, hceil, mem_filter, mem_range]; exact ⟨by omega, hp⟩
    simp only [Function.comp, hYθ, dite_eq_left hmem]
    exact PrimeCert.modelY_le_B hpr (hall pc hpc) hp _
  -- the primes `p ≥ 1000`, one at a time
  set f : ℝ → ℝ := fun y ↦ Real.log y / Real.sqrt y * weightI c.pr.N c.pr.δ y with hf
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
        (∑ p ∈ ((Ico P0 c.pr.M).filter Nat.Prime).filter (fun p ↦ p * p < c.pr.M),
          f (p * p : ℕ)) / 2 := by
    rw [← sum_filter, sum_div]
  have hbig' : ∑ x ∈ (Ico P0 c.pr.M).filter Nat.Prime, Yθ x ≤
      ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime, f p -
        (∑ p ∈ ((Ico P0 c.pr.M).filter Nat.Prime).filter (fun p ↦ p * p < c.pr.M),
          f (p * p : ℕ)) / 2 := by
    rw [← hsq_eq, ← sum_sub_distrib]
    exact sum_le_sum hper
  have hS' : 2 * fx P c.smallTotal + 2 * fx P B ≤ 2 * fx P c.S + fx P SL := by
    have := fx_mono (P := P) hS
    simp only [fx_add, fx_mul_nat] at this
    push_cast at this
    linarith
  have hB : ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime, f p ≤ fx P B := hbig
  have hL : fx P SL ≤ ∑ p ∈ ((Ico P0 c.pr.M).filter Nat.Prime).filter (fun p ↦ p * p < c.pr.M),
      f (p * p : ℕ) := hlow
  linarith

end CertM

/-! ### `θ(Y)` from below -/

/-- `∑_i cnt_i ll_i` along the bins: the number of primes of each bin times a lower bound for the
logarithm of its left end (the `ll` of the point that ends the bin before). -/
def binTheta : ℕ → List BinCert → ℕ
  | _, [] => 0
  | llA, bc :: rest => bc.cnt * llA + binTheta bc.pt.ll rest

theorem binTheta_le {pr : Pair} {ds : List ℕ} (hds : ∀ d ∈ ds, Nat.Prime d)
    (hsort : ds.Pairwise (· < ·)) (hall : ∀ p, Nat.Prime p → p * p < pr.M → p ∈ ds) :
    ∀ (bins : List BinCert) (A fA llA : ℕ), chainOk A fA bins = true →
      bins.all (·.okS pr ds) = true → fx P llA ≤ Real.log A →
      A ≤ lastY A bins ∧
      fx P (binTheta llA bins) ≤ ∑ p ∈ (Ioc A (lastY A bins)).filter Nat.Prime, Real.log p
  | [], A, fA, llA, _, _, _ => by simp [binTheta, lastY, fx]
  | bc :: rest, A, fA, llA, hc, hall', hll => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hA, -⟩, hrest⟩ := hc
    simp only [List.all_cons, Bool.and_eq_true] at hall'
    obtain ⟨hbc, hall''⟩ := hall'
    subst hA
    have hbc' := hbc
    simp only [BinCert.okS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbc'
    obtain ⟨⟨⟨⟨⟨hA21, hAB⟩, hpt⟩, -⟩, hbd⟩, -⟩ := hbc'
    have hBM := Pt.lt_M hpt
    have hcs := Swar.binCS_eq Nat.Prime (Q := Sieve.segPrime bc.A (bc.pt.y - bc.A) ds)
      (A := bc.A) (W := bc.pt.y - bc.A)
      (Sieve.testBit_segPrime (by omega) hds hsort (fun p hp hpp ↦ hall p hp (by omega)))
    rw [show bc.A + (bc.pt.y - bc.A) = bc.pt.y by omega, hbd, Prod.mk.injEq] at hcs
    have hpt' := hpt
    simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at hpt'
    have hlB := (log_mem (by omega) hpt'.1.1.2).1
    obtain ⟨hle, ih⟩ := binTheta_le hds hsort hall rest bc.pt.y bc.fB bc.pt.ll hrest hall'' hlB
    have hlast : lastY bc.A (bc :: rest) = lastY bc.pt.y rest := rfl
    refine ⟨by rw [hlast]; omega, ?_⟩
    rw [hlast, show (Ioc bc.A (lastY bc.pt.y rest)).filter Nat.Prime =
      (Ioc bc.A bc.pt.y).filter Nat.Prime ∪ (Ioc bc.pt.y (lastY bc.pt.y rest)).filter Nat.Prime by
        rw [← filter_union, Ioc_union_Ioc_eq_Ioc hAB.le hle]]
    rw [sum_union (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl))]
    simp only [binTheta, fx_add, fx_mul_nat]
    have h1 : (bc.cnt : ℝ) * fx P llA ≤
        ∑ p ∈ (Ioc bc.A bc.pt.y).filter Nat.Prime, Real.log p := by
      rw [hcs.1, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun p hp ↦ ?_
      rw [mem_filter, mem_Ioc] at hp
      refine hll.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < bc.A)) ?_)
      exact_mod_cast hp.1.1.le
    exact add_le_add h1 ih

/-! ### The primes beyond `Y` -/

/-- `f(p) = log p · fI(p)`. -/
lemma f_eq_log_mul_fI (N δ : ℝ) (p : ℕ) :
    Real.log p / Real.sqrt p * weightI N δ p = Real.log p * fI N δ p := by
  rw [fI, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg p), div_eq_mul_inv]
  ring

/-- `fI(y) ≤ rh · Ihi(ll)` at a checked point. -/
lemma Pt.fI_le {pr : Pair} (hpr : pr.ok = true) {pt : Pt} (h : pt.ok pr = true) :
    fI pr.N pr.δ pt.y ≤ fx P (mulHi P pt.rh (pr.Ihi pt.ll)) := by
  simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h21, hM⟩, hlog⟩, hsq⟩, hpt⟩ := h
  have hl := log_mem (by omega) hlog
  have hr := invSqrt_mem (by omega) hsq
  have hMb := Pair.M_bounds hpr
  have hy1 : (1 : ℝ) < pt.y := by exact_mod_cast (by omega : 1 < pt.y)
  have hyN : (pt.y : ℝ) < pr.N := by
    have : (pt.y : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : pt.y ≤ pr.M - 1)
    linarith [hMb.1]
  have hI := Pair.I_mem hpr hy1 hyN hl hpt
  have e : fI pr.N pr.δ pt.y = 1 / Real.sqrt pt.y * weightI pr.N pr.δ pt.y := by
    rw [fI, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _)]
    ring
  rw [e]
  exact le_mulHi (by positivity) ((fx_nonneg _ _).trans hI.1) hr.2 hI.2

/-- **The primes `Y < p < N`**, by Lemma 3.4 (iii) with `θ` from `Y`. -/
theorem tail_le (hRS : Inputs.PsiBoundRS62) {pr : Pair} (hpr : pr.ok = true) {Y : ℕ} (hY : 2 ≤ Y)
    (hYM : Y + 1 < pr.M) :
    ∑ p ∈ (Ioc Y (pr.M - 1)).filter Nat.Prime, Real.log p / Real.sqrt p * weightI pr.N pr.δ p ≤
      1.03883 * (∫ y in (Y : ℝ)..pr.N, fI pr.N pr.δ y) +
        (1.03883 * Y - Chebyshev.theta Y) * fI pr.N pr.δ Y := by
  have hN := Pair.one_lt_N hpr
  have hδ := Pair.δ_pos hpr
  have hMb := Pair.M_bounds hpr
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hYN : (Y : ℝ) < pr.N := by
    have : (Y : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Y ≤ pr.M - 1)
    linarith [hMb.1]
  have h3 := (proof_lemma_3_4_iii hRS Y pr.N (fI pr.N pr.δ) hY1.le hYN
    (ConvexityLog.antitoneOn_fI hN hδ hY1)
    (fun y hy ↦ ConvexityLog.fI_nonneg hN hδ (by linarith [hy.1]) hy.2)
    (ConvexityLog.fI_self pr.N pr.δ (by linarith))).2
  rw [Nat.floor_natCast, Pair.ceil_N hpr] at h3
  have hset : (Ioc Y (pr.M - 1)).filter Nat.Prime = (Ioo Y pr.M).filter Nat.Prime := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_Ioo]
    exact and_congr_left fun _ ↦ by omega
  rw [hset]
  simp only [f_eq_log_mul_fI]
  exact h3

/-! ### The certificate -/

/-- A certificate for `1000 < M ≤ 10^9`, with `Y = 2·10^7`: as `CertM`, with
- the bins from `999` to `min(M - 1, Y)`, checked with the table of primes (`okST`);
- the points `p²` (`1000 ≤ p`, `p² < M`) with lower bounds for `f(p²)`, checked one at a time
  (`sqOk`, so that they can be split among kernel calls);
- if `M - 1 > Y`, the point `pY` at `Y` and, for the primes `Y < p < N`, the first node `n0`
  (`e^{s₀} ≤ Y`) and the other nodes in segments, with bounds `sums` for their chord sums. -/
structure CertT where
  pr : Pair
  smalls : List PrimeCert
  a0 : Pt
  fA0 : ℕ
  bins : List BinCert
  sq : List (Pt × ℕ)
  pY : Pt
  n0 : SRS.Node
  segs : List (List SRS.Node)
  sums : List ℕ
  S : ℕ
  deriving Repr

namespace CertT

/-- `Y = 2·10^7`, the end of the table of primes. -/
abbrev Y : ℕ := 20000000

/-- The fields of `CertM` (the points `p²` without their bounds). -/
def base (c : CertT) : CertM := ⟨c.pr, c.smalls, c.a0, c.fA0, c.bins, c.sq.map (·.1), c.S⟩

/-- Whether there are primes beyond `Y`. -/
def hasTail (c : CertT) : Bool := Y + 1 < c.pr.M

/-- The end of the bins. -/
def endY (c : CertT) : ℕ := if c.hasTail then Y else c.pr.M - 1

/-- The sum of the lower bounds for the `f(p²)`. -/
def sqLowT (c : CertT) : ℕ := (c.sq.map (·.2)).sum

/-- A lower bound for `θ(Y)`. -/
def thl (c : CertT) : ℕ := (c.smalls.map (·.ll)).sum + binTheta c.a0.ll c.bins

/-- The bound for the primes `Y < p < N`: `c₀ ∑ sums + (c₀ Y - thl) · fI(Y)`, rounded up (`0` if
there are none). -/
def tailB (c : CertT) : ℕ :=
  if c.hasTail then
    mulHi P SRS.c0h c.sums.sum + mulHi P (Y * SRS.c0h - c.thl) (mulHi P c.pY.rh (c.pr.Ihi c.pY.ll))
  else 0

/-- The check of a point `p²` and of the lower bound for `f(p²)`. -/
def sqOk (pr : Pair) (e : Pt × ℕ) : Bool := e.1.ok pr && e.2 ≤ e.1.fL pr

/-- The node before segment `i`. -/
def start (c : CertT) (i : ℕ) : SRS.Node := SRS.lastNode c.n0 (c.segs.take i).flatten

/-- The check of segment `i`. -/
def segOk (c : CertT) (i : ℕ) : Bool :=
  SRS.walkOk c.pr (c.start i) (c.segs.getD i []) &&
    SRS.chordSum (c.start i) (c.segs.getD i []) ≤ c.sums.getD i 0

/-- The checks of the primes beyond `Y`, other than those of the segments. -/
def tailOk (c : CertT) : Bool :=
  c.pY.y == Y && c.pY.ok c.pr && SRS.lamOk c.pr && SRS.nodeOk c.pr c.n0 &&
    c.n0.eh * c.n0.eh ≤ Y * 2 ^ (2 * P) && (SRS.lastNode c.n0 c.segs.flatten).s == c.pr.lam &&
    c.sums.length == c.segs.length

/-- The checks that do not evaluate the bins, the small primes, the points `p²` and the segments. -/
def checkRest (c : CertT) : Bool :=
  P0 < c.pr.M && c.pr.M ≤ 10 ^ 9 && c.a0.y == P0 - 1 && c.a0.ok c.pr &&
    c.a0.fH c.pr ≤ c.fA0 && chainOk (P0 - 1) c.fA0 c.bins && lastY (P0 - 1) c.bins == c.endY &&
    c.sq.map (·.1.y) == c.base.squares && (!c.hasTail || c.tailOk) &&
    2 * (c.base.smallTotal + (chSum c.bins + c.tailB)) ≤ 2 * c.S + c.sqLowT

/-- The check, in parts that can be given to separate kernel calls (with the segments, `segOk`). -/
def check (c : CertT) : Bool :=
  c.pr.ok && c.base.checkList && c.smalls.all (·.okB c.pr) &&
    c.bins.all (·.okST c.pr c.base.ds) && c.sq.all (sqOk c.pr) && c.checkRest

/-- **Soundness**: a checked certificate gives `max X ≤ S`. -/
theorem sound (hRS : Inputs.PsiBoundRS62) (c : CertT) (hc : c.check = true)
    (hseg : ∀ i < c.segs.length, c.segOk i = true) (θ : primesBelow c.pr.N → ℝ) :
    modelX c.pr.N c.pr.δ θ ≤ fx P c.S := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hpr, hlist⟩, hall⟩, hbins⟩, hsqall⟩, hrest⟩ := hc
  simp only [checkRest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0M, hM9⟩, ha0y⟩, ha0⟩, hfA0⟩, hchain⟩, hlast⟩, hsq⟩, htl⟩, hS⟩ := hrest
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ c.pr.M := hpr'.2
  have hYv : Y = 20000000 := rfl
  have hP0v : P0 = 1000 := rfl
  have hN := Pair.one_lt_N hpr
  have hδ := Pair.δ_pos hpr
  have hN0 : 0 < c.pr.N := by linarith
  have hMb := Pair.M_bounds hpr
  obtain ⟨hds, hsort, hallp⟩ := smallPrimes_sqrt_facts (M := c.pr.M) (by omega)
  set f : ℝ → ℝ := fun y ↦ Real.log y / Real.sqrt y * weightI c.pr.N c.pr.δ y with hf
  -- the bins: the primes of `(999, endY]`
  have hbinsS : c.bins.all (·.okS c.pr c.base.ds) = true :=
    List.all_eq_true.mpr fun bc hbc ↦
      BinCert.okS_of_okST hds hsort hallp (List.all_eq_true.mp hbins bc hbc)
  have hfA := (Pt.f_le hpr ha0).trans (fx_mono hfA0)
  rw [ha0y] at hfA
  obtain ⟨-, hbin⟩ := chainS_spec hpr hds hsort hallp c.bins (P0 - 1) c.fA0 hchain hbinsS hfA
  rw [hlast] at hbin
  -- the points `p²`
  have hlow : fx P c.sqLowT ≤ ∑ p ∈ ((Ico P0 c.pr.M).filter Nat.Prime).filter
      (fun p ↦ p * p < c.pr.M), f (p * p : ℕ) := by
    set Lsq := (Sieve.smallPrimes (Nat.sqrt c.pr.M)).filter fun n ↦ P0 ≤ n && n * n < c.pr.M
      with hLsq
    have hLnd : Lsq.Nodup := (Sieve.smallPrimes_nodup _).filter _
    have hset : ((Ico P0 c.pr.M).filter Nat.Prime).filter (fun p ↦ p * p < c.pr.M) =
        Lsq.toFinset := by
      ext n
      rw [mem_filter, mem_filter, mem_Ico, List.mem_toFinset, hLsq, List.mem_filter]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨hallp n h3 h4, h1, h4⟩
      · rintro ⟨hn, h1, h4⟩
        exact ⟨⟨⟨h1, lt_of_le_of_lt (Nat.le_mul_self n) h4⟩, hds n hn⟩, h4⟩
    have e1 : (Lsq.map fun n ↦ f (n * n : ℕ)) = (c.sq.map fun e ↦ f e.1.y) := by
      have h1 : (Lsq.map fun n ↦ f (n * n : ℕ)) =
          ((Lsq.map fun n ↦ n * n).map fun y : ℕ ↦ f y) := by
        rw [List.map_map]; rfl
      have h2 : (c.sq.map fun e ↦ f e.1.y) = ((c.sq.map (·.1.y)).map fun y : ℕ ↦ f y) := by
        rw [List.map_map]; rfl
      have h3 : (Lsq.map fun n ↦ n * n) = c.sq.map (·.1.y) := by rw [hsq]; rfl
      rw [h1, h2, h3]
    rw [hset, List.sum_toFinset _ hLnd, e1, sqLowT, fx_list_sum, List.map_map]
    refine List.sum_le_sum fun e he ↦ ?_
    have hok := List.all_eq_true.mp hsqall e he
    simp only [sqOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact (fx_mono hok.2).trans (Pt.le_f hpr hok.1)
  -- all the primes `p ≥ 1000`
  have hbig : ∑ p ∈ (Ico P0 c.pr.M).filter Nat.Prime, f p ≤ fx P (chSum c.bins + c.tailB) := by
    cases ht : c.hasTail with
    | false =>
      have hE : c.endY = c.pr.M - 1 := by simp [endY, ht]
      have hT : c.tailB = 0 := by simp [tailB, ht]
      rw [hE] at hbin
      rw [hT, add_zero]
      rw [show (Ico P0 c.pr.M).filter Nat.Prime = (Ioc (P0 - 1) (c.pr.M - 1)).filter Nat.Prime by
        ext n
        simp only [mem_filter, mem_Ico, mem_Ioc]
        exact and_congr_left fun _ ↦ by omega]
      exact hbin
    | true =>
      have hE : c.endY = Y := by simp [endY, ht]
      rw [hE] at hbin
      have hYM : Y + 1 < c.pr.M := by simpa [hasTail] using ht
      have htl' : c.tailOk = true := by
        rcases htl with h | h
        · rw [ht] at h; exact absurd h (by decide)
        · exact h
      simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htl'
      obtain ⟨⟨⟨⟨⟨⟨hpYy, hpY⟩, hlam⟩, hn0⟩, hn0Y⟩, hlastN⟩, hlen⟩ := htl'
      have hprL := Pair.okL_of_ok hpr
      -- `θ(Y)`
      have hθ : fx P c.thl ≤ Chebyshev.theta Y := by
        have ha0' := ha0
        simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at ha0'
        have hl0 := (log_mem (by rw [ha0y]; decide) ha0'.1.1.2).1
        rw [ha0y] at hl0
        obtain ⟨-, hbt⟩ := binTheta_le hds hsort hallp c.bins (P0 - 1) c.fA0 c.a0.ll hchain
          hbinsS hl0
        rw [hlast, hE] at hbt
        have hlist' := hlist
        simp only [CertM.checkList, beq_iff_eq] at hlist'
        have hlist2 : c.smalls.map (·.p) = Sieve.smallPrimes 999 := by
          rw [show c.smalls.map (·.p) = c.base.smalls.map (·.p) from rfl, hlist']
          refine List.filter_eq_self.mpr fun n hn ↦ ?_
          have := ((Sieve.mem_smallPrimes (by decide) n).mp hn).1
          have hbM : c.base.pr.M = c.pr.M := rfl
          simp only [decide_eq_true_eq, hbM]
          omega
        have hnodup : (c.smalls.map (·.p)).Nodup := by
          rw [hlist2]; exact Sieve.smallPrimes_nodup _
        have hset : (Ioc 0 999).filter Nat.Prime = (c.smalls.map (·.p)).toFinset := by
          ext n
          rw [mem_filter, mem_Ioc, List.mem_toFinset, hlist2,
            Sieve.mem_smallPrimes (by norm_num)]
          constructor
          · rintro ⟨⟨-, h⟩, hp⟩; exact ⟨h, hp⟩
          · rintro ⟨h, hp⟩; exact ⟨⟨hp.pos, h⟩, hp⟩
        have hsmall : fx P (c.smalls.map (·.ll)).sum ≤
            ∑ p ∈ (Ioc 0 999).filter Nat.Prime, Real.log p := by
          rw [hset, List.sum_toFinset _ hnodup, List.map_map, fx_list_sum, List.map_map]
          refine List.sum_le_sum fun pc hpc ↦ ?_
          have hok := List.all_eq_true.mp hall pc hpc
          simp only [PrimeCert.okB, PrimeCert.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
          show fx P pc.ll ≤ Real.log pc.p
          exact (log_mem (by have := hok.1.1.1.1.1.1.1; omega) hok.1.1.1.2).1
        rw [Chebyshev.theta, Nat.floor_natCast, show (Ioc 0 Y).filter Nat.Prime =
          (Ioc 0 999).filter Nat.Prime ∪ (Ioc 999 Y).filter Nat.Prime by
            rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by norm_num) (by rw [hYv]; norm_num)],
          sum_union (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl))]
        rw [thl, fx_add]
        exact add_le_add hsmall hbt
      -- the integral
      have hsegs := SRS.segs_spec c.pr c.segs c.sums c.n0 hlen fun i hi ↦ by
        have := hseg i hi
        simp only [segOk, start, Bool.and_eq_true] at this
        exact ⟨this.1, of_decide_eq_true this.2⟩
      obtain ⟨-, -, hint⟩ := SRS.walk_sound hprL hlam _ c.n0 hn0 hsegs.1
      rw [hlastN, Pair.fx_lam, Real.exp_log hN0] at hint
      obtain ⟨hs0, -, -, heh, -⟩ := SRS.nodeOk_spec hprL hlam hn0
      set E := Real.exp (fx P c.n0.s) with hEdef
      have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (fx_pos hs0)
      have hEY : E ≤ Y := by
        have e : E = Real.exp (fx P c.n0.s / 2) ^ 2 := by
          rw [hEdef, ← Real.exp_nat_mul]; ring_nf
        have h2 : fx P c.n0.eh ^ 2 ≤ Y := by
          have hcast : (c.n0.eh : ℝ) * c.n0.eh ≤ (Y : ℝ) * ((2 : ℝ) ^ P) ^ 2 := by
            have : c.n0.eh * c.n0.eh ≤ Y * (2 ^ P) ^ 2 := by
              rw [← pow_mul, mul_comm P 2]; exact hn0Y
            exact_mod_cast this
          unfold fx
          rw [div_pow, div_le_iff₀ (by positivity), pow_two]
          exact hcast
        rw [e]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le heh 2).trans h2
      have hYN : (Y : ℝ) < c.pr.N := by
        have : (Y : ℝ) ≤ ((c.pr.M - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Y ≤ c.pr.M - 1)
        linarith [hMb.1]
      have hanti := ConvexityLog.antitoneOn_fI hN hδ hE1
      have hfI0 : ∀ y ∈ Set.Icc E c.pr.N, 0 ≤ fI c.pr.N c.pr.δ y := fun y hy ↦
        ConvexityLog.fI_nonneg hN hδ (by linarith [hy.1]) hy.2
      have i1 : IntervalIntegrable (fI c.pr.N c.pr.δ) MeasureTheory.volume E Y := by
        refine AntitoneOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hEY]
        exact hanti.mono (Set.Icc_subset_Icc le_rfl hYN.le)
      have i2 : IntervalIntegrable (fI c.pr.N c.pr.δ) MeasureTheory.volume Y c.pr.N := by
        refine AntitoneOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hYN.le]
        exact hanti.mono (Set.Icc_subset_Icc hEY le_rfl)
      have hint0 : 0 ≤ ∫ y in E..(Y : ℝ), fI c.pr.N c.pr.δ y :=
        intervalIntegral.integral_nonneg hEY fun y hy ↦ hfI0 y ⟨hy.1, hy.2.trans hYN.le⟩
      have hintY : 0 ≤ ∫ y in (Y : ℝ)..c.pr.N, fI c.pr.N c.pr.δ y :=
        intervalIntegral.integral_nonneg hYN.le fun y hy ↦ hfI0 y ⟨hEY.trans hy.1, hy.2⟩
      have hintle : ∫ y in (Y : ℝ)..c.pr.N, fI c.pr.N c.pr.δ y ≤ fx P c.sums.sum := by
        rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2] at hint
        have := fx_mono (P := P) hsegs.2
        linarith
      -- the primes beyond `Y`
      have htail := tail_le hRS hpr (Y := Y) (by rw [hYv]; norm_num) hYM
      have hfIY := Pt.fI_le hpr hpY
      rw [hpYy] at hfIY
      have hfIY0 : 0 ≤ fI c.pr.N c.pr.δ Y := hfI0 Y ⟨hEY, hYN.le⟩
      have hc0 := SRS.c0_le
      have hterm1 : 1.03883 * (∫ y in (Y : ℝ)..c.pr.N, fI c.pr.N c.pr.δ y) ≤
          fx P (mulHi P SRS.c0h c.sums.sum) := le_mulHi (by norm_num) hintY hc0 hintle
      have hterm2 : (1.03883 * Y - Chebyshev.theta Y) * fI c.pr.N c.pr.δ Y ≤
          fx P (mulHi P (Y * SRS.c0h - c.thl) (mulHi P c.pY.rh (c.pr.Ihi c.pY.ll))) := by
        rcases le_or_gt (1.03883 * (Y : ℝ) - Chebyshev.theta Y) 0 with hneg | hpos
        · exact (mul_nonpos_of_nonpos_of_nonneg hneg hfIY0).trans (fx_nonneg _ _)
        · refine le_mulHi hpos.le hfIY0 ?_ hfIY
          refine le_trans ?_ (SRS.le_fx_sub _ _)
          rw [fx_mul_nat]
          have : (1.03883 : ℝ) * Y ≤ Y * fx P SRS.c0h := by
            rw [mul_comm (1.03883 : ℝ)]; exact mul_le_mul_of_nonneg_left hc0 (by positivity)
          exact sub_le_sub this hθ
      have hT : c.tailB = mulHi P SRS.c0h c.sums.sum +
          mulHi P (Y * SRS.c0h - c.thl) (mulHi P c.pY.rh (c.pr.Ihi c.pY.ll)) := by
        simp [tailB, ht]
      have htailB : ∑ p ∈ (Ioc Y (c.pr.M - 1)).filter Nat.Prime, f p ≤ fx P c.tailB := by
        rw [hT, fx_add]
        have htail' : ∑ p ∈ (Ioc Y (c.pr.M - 1)).filter Nat.Prime, f p ≤
            1.03883 * (∫ y in (Y : ℝ)..c.pr.N, fI c.pr.N c.pr.δ y) +
              (1.03883 * Y - Chebyshev.theta Y) * fI c.pr.N c.pr.δ Y := htail
        linarith
      rw [show (Ico P0 c.pr.M).filter Nat.Prime =
        (Ioc (P0 - 1) Y).filter Nat.Prime ∪ (Ioc Y (c.pr.M - 1)).filter Nat.Prime by
          rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by rw [hYv, hP0v]; norm_num) (by omega)]
          ext n
          simp only [mem_filter, mem_Ico, mem_Ioc]
          exact and_congr_left fun _ ↦ by omega,
        sum_union (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)), fx_add]
      exact add_le_add hbin htailB
  exact c.base.sound_of_big hpr hlist hall hP0M hM9 hbig hlow hS θ

end CertT

end MertensNote.SBound
