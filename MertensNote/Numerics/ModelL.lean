/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SmallL
import MertensNote.Numerics.BigL
import MertensNote.Proofs.Subgaussian

/-!
# `σ̃` and `G(λ)` for pairs without `⌈N⌉`

For a pair `(N, δ)` (`Pair.okL`), with the certificates of the primes `p < 1000` (`SmallL`) and
the bounds for the primes `p ≥ 1000` (`BigL.BigCert`):

* `σ̃ = ∑_j √W_j`, `W_j = (1/2) ∑_{p^j < N} a_{p^j}² p^{j/2}`, split into the primes below and above
  `1000` (`sum_split`): `SigL.sound` gives `σ̃ ≤ ∑_j t_j` from `W_j ≤ t_j²`.
* `G(λ) = ∏_p g_p(λ)` (independence). For the primes `p < P1`, `g_p(λ) ≤ e^{|λ| ∑_j a_{p^j}}`
  (`|Y_p| ≤ ∑_j a_{p^j}`); for the others, Lemma 3.4 (i) gives `exp((λ²/2)(∑_j √v_j)²)`, with
  `v_j ≤ (1/2) ∑_{P1 ≤ p < 1000} aU_j² + bigV j`. `GItem.sound` gives `G(λ) ≤ e^{lg}`.
-/

namespace MertensNote.ModelL

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.SRS Finset

/-! ### Sums over the primes below `N` -/

/-- A sum over the subtype of the primes below `N`, as a sum over `ℕ`. -/
lemma sum_subtype_filter {N : ℝ} (q : ℕ → Prop) [DecidablePred q] (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (primesBelow N)).filter (fun p ↦ q p.1), f p.1 =
      ∑ n ∈ (primesBelow N).filter q, f n := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort (primesBelow N) (fun n ↦ if q n then f n else 0)

/-- **The split at `1000`**: for `P1 ≤ 1000` and `j ≥ 1`, the primes `P1 ≤ p < N` with `p^j < N` are
those of the list with `j ≤ h`, and those of `bigSet N j`. -/
lemma sum_split {pr : Pair} {l : List SP} (hl : smallsOk pr l = true) {P1 : ℕ}
    (hP1 : P1 ≤ 1000) {j : ℕ} (hj : 1 ≤ j) (F : ℕ → ℝ) :
    ∑ n ∈ (primesBelow pr.N).filter (fun n ↦ P1 ≤ n ∧ j ∈ powersBelow pr.N n), F n =
      ((l.filter (fun sp ↦ P1 ≤ sp.pc.p)).map (fun sp ↦ if j ≤ sp.pc.h then F sp.pc.p else 0)).sum +
        ∑ n ∈ bigSet pr.N j, F n := by
  classical
  obtain ⟨hlp, hok⟩ := smallsOk_spec hl
  set A := (primesBelow pr.N).filter (fun n ↦ P1 ≤ n ∧ j ∈ powersBelow pr.N n)
  rw [← Finset.sum_filter_add_sum_filter_not A (· < 1000)]
  congr 1
  · -- the primes below `1000`
    set L := l.filter (fun sp ↦ P1 ≤ sp.pc.p)
    have hnd : (L.map (·.pc.p)).Nodup :=
      (nodup_smalls hlp).sublist ((List.filter_sublist).map _)
    have hset : A.filter (· < 1000) =
        ((L.map (·.pc.p)).toFinset).filter (fun n ↦ j ∈ powersBelow pr.N n) := by
      ext n
      simp only [A, L, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
        primesBelow, Finset.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨-, hp⟩, hP, hjn⟩, hn⟩
        obtain ⟨sp, hpc, rfl⟩ := List.mem_map.mp ((mem_smalls hlp n).mpr ⟨hn, hp⟩)
        exact ⟨⟨sp, ⟨hpc, hP⟩, rfl⟩, hjn⟩
      · rintro ⟨⟨sp, ⟨hpc, hP⟩, rfl⟩, hjn⟩
        have hp := (mem_smalls hlp sp.pc.p).mp (List.mem_map_of_mem hpc)
        have hlt : (sp.pc.p : ℝ) < pr.N := by
          have := pow_lt_N (hok sp hpc) (j := 1) (okP_spec (hok sp hpc)).2.1
          rwa [pow_one] at this
        exact ⟨⟨⟨Nat.lt_ceil.mpr hlt, hp.2⟩, hP, hjn⟩, hp.1⟩
    rw [hset, Finset.sum_filter, List.sum_toFinset _ hnd, List.map_map]
    congr 1
    refine List.map_congr_left fun sp hpc ↦ ?_
    have hpc' := (List.mem_filter.mp hpc).1
    simp only [Function.comp, powersBelow_eq (hok sp hpc'), Finset.mem_Icc]
    split_ifs <;> first | rfl | omega
  · -- the primes `p ≥ 1000`
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [A, bigSet, Finset.mem_filter, primesBelow, Finset.mem_range, not_lt]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, -, h3⟩, h4⟩
      exact ⟨h1, h2, h4, h3⟩
    · rintro ⟨h1, h2, h4, h3⟩
      exact ⟨⟨⟨h1, h2⟩, by omega, h3⟩, h4⟩

/-- No prime has `p^j < N` for `j = 0`, or for `j > n` when every `h ≤ n` and `vb` has length
at most `n`. -/
lemma powers_none {pr : Pair} {l : List SP} (hl : smallsOk pr l = true) {c : BigCert}
    (htop : c.checkTop = true) (hpr : c.pr = pr) {n j : ℕ} (hn : ∀ sp ∈ l, sp.pc.h ≤ n)
    (hvb : c.vb.length ≤ n) (hj : j = 0 ∨ n < j) :
    (primesBelow pr.N).filter (fun p ↦ j ∈ powersBelow pr.N p) = ∅ := by
  obtain ⟨hlp, hok⟩ := smallsOk_spec hl
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpN, hjp⟩ := hp
  have hpr' : p.Prime := (Finset.mem_filter.mp hpN).2
  have hj1 : 1 ≤ j := by
    unfold powersBelow at hjp
    exact (Finset.mem_filter.mp hjp).2.1
  rcases hj with hj | hj
  · omega
  rcases Nat.lt_or_ge p 1000 with hp1 | hp1
  · obtain ⟨sp, hpc, rfl⟩ := List.mem_map.mp ((mem_smalls hlp p).mpr ⟨hp1, hpr'⟩)
    rw [powersBelow_eq (hok sp hpc), Finset.mem_Icc] at hjp
    have := hn sp hpc
    omega
  · -- `p ≥ 1000`: `bigSet N j` is empty
    obtain ⟨hpr0, hlam, -, -, -, -, -, -, -, -, -, -, hJge, -⟩ := BigCert.checkTop_spec htop
    obtain ⟨hY1, hY2⟩ := BigCert.Y_mem htop
    obtain ⟨hs0, -⟩ := nodeOk_spec hpr0 hlam (BigCert.checkTop_spec htop).2.2.1
    have hN0 : 0 < c.pr.N := Real.exp_pos _
    have hYj : c.pr.N ≤ Real.exp (fx P c.n0.s) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_log hN0, Real.exp_le_exp, ← Pair.fx_lam, ← fx_mul_nat]
      exact fx_mono (hJge.trans (Nat.mul_le_mul_right _ (by omega)))
    have he := BigCert.bigSet_empty hY2 (Real.exp_pos _) hYj
    have hmem : p ∈ bigSet c.pr.N j := by
      rw [hpr]
      simp only [bigSet, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hpN).1, hpr', hp1, hjp⟩
    rw [he] at hmem
    exact absurd hmem (Finset.notMem_empty _)

/-! ### Sums of columns -/

/-- The sum of two lists, entry by entry (the tail of the longer one is kept). -/
def addL : List ℕ → List ℕ → List ℕ
  | a :: l, b :: m => (a + b) :: addL l m
  | [], m => m
  | l, [] => l

lemma addL_getD : ∀ (l m : List ℕ) (i : ℕ), (addL l m).getD i 0 = l.getD i 0 + m.getD i 0
  | a :: l, b :: m, i => by
    rcases i with _ | i
    · simp [addL]
    · rw [addL, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact addL_getD l m i
  | [], m, i => by simp [addL]
  | a :: l, [], i => by simp [addL]

/-- The sums of the columns of a list of lists. -/
def colSum (L : List (List ℕ)) : List ℕ := L.foldr addL []

lemma colSum_getD : ∀ (L : List (List ℕ)) (i : ℕ),
    (colSum L).getD i 0 = (L.map (·.getD i 0)).sum
  | [], i => by simp [colSum]
  | l :: L, i => by
    rw [colSum, List.foldr_cons, addL_getD, ← colSum, colSum_getD L i]
    simp

lemma headD_eq_getD (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

lemma getD_tail (l : List ℕ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by cases l <;> simp

/-! ### `σ̃` -/

/-- `∑_{sp, j ≤ h} u_j`, for `j = 1, 2, …`: the sums of the columns of the bounds. -/
def smallW (pr : Pair) (l : List SP) : List ℕ := colSum (l.map fun sp ↦ (bounds pr sp).map (·.2))

/-- `(halfHi W_j + wb_j) 2^64 ≤ t_j²`, along the lists. -/
def tWalk : List ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | W, wb, t :: ts =>
      (BigCert.halfHi (W.headD 0) + wb.headD 0) * 2 ^ P ≤ t * t && tWalk W.tail wb.tail ts

lemma tWalk_spec : ∀ (W wb ts : List ℕ), tWalk W wb ts = true → ∀ i < ts.length,
    (BigCert.halfHi (W.getD i 0) + wb.getD i 0) * 2 ^ P ≤ ts.getD i 0 * ts.getD i 0
  | _, _, [], _ => fun i hi ↦ by simp at hi
  | W, wb, t :: ts, h => by
    simp only [tWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases i with _ | i
    · rw [headD_eq_getD, headD_eq_getD] at h
      simpa using h.1
    · have := tWalk_spec W.tail wb.tail ts h.2 i (by simpa using hi)
      rw [getD_tail, getD_tail] at this
      simpa using this

/-- A certificate for `σ̃`: the primes below `1000` and the bounds `t_j ≥ √W_j`. -/
structure SigL where
  smalls : List SP
  ts : List ℕ

/-- The checks, with the certificate `c` for the primes `p ≥ 1000` (`smallsOk` and the value of
`thl` are separate hypotheses of `SigL.sound`, checked once for all the certificates of a pair). -/
def SigL.check (c : BigCert) (s : SigL) : Bool :=
  c.vb.length ≤ s.ts.length && c.wb.length ≤ s.ts.length &&
    (s.smalls.all fun sp ↦ sp.pc.h ≤ s.ts.length) && tWalk (smallW c.pr s.smalls) c.wb s.ts

lemma fx_sum_range_getD : ∀ l : List ℕ,
    ∑ i ∈ Finset.range l.length, fx P (l.getD i 0) = fx P l.sum
  | [] => by simp [fx]
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, fx_add, ← fx_sum_range_getD l]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `θ(Y) ≥ thl` from the list of the primes below `1000`. -/
lemma theta_of {c : BigCert} {l : List SP} (hl : smallsOk c.pr l = true)
    (hthl : c.thl = (l.map (·.pc.ll)).sum) :
    ∀ Y : ℝ, 997 ≤ Y → Y < 1009 → fx P c.thl ≤ Chebyshev.theta Y := fun Y h1 h2 ↦ by
  rw [hthl]; exact theta_ge hl h1 h2

/-- **`σ̃ ≤ ∑_j t_j`.** -/
theorem SigL.sound (hRS : Inputs.PsiBoundRS62) (c : BigCert) (htop : c.checkTop = true)
    (hseg : ∀ i < c.segs.length, c.segOk i = true) (s : SigL) (hl : smallsOk c.pr s.smalls = true)
    (hthl : c.thl = (s.smalls.map (·.pc.ll)).sum) (hs : s.check c = true) :
    modelSigma c.pr.N c.pr.δ ≤ fx P s.ts.sum := by
  simp only [SigL.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨hvb, hwb⟩, hh⟩, hsw⟩ := hs
  have hW := tWalk_spec _ _ _ hsw
  have hpr := (BigCert.checkTop_spec htop).1
  have hth := theta_of hl hthl
  set n := s.ts.length
  set N := c.pr.N
  set δ := c.pr.δ
  obtain ⟨hlp, hok⟩ := smallsOk_spec hl
  -- the terms
  set F : ℕ → ℕ → ℝ := fun j p ↦ coeffA N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) with hF
  have hF0 : ∀ j p, 0 ≤ F j p := fun j p ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hsig : modelSigma N δ = ∑ j ∈ Finset.range ⌈N⌉₊,
      Real.sqrt (1 / 2 * ∑ p ∈ (primesBelow N).filter (fun p ↦ j ∈ powersBelow N p), F j p) := by
    unfold modelSigma
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_subtype_filter (fun p ↦ j ∈ powersBelow N p) (F j)]
  -- each term
  have hterm : ∀ j, Real.sqrt (1 / 2 * ∑ p ∈ (primesBelow N).filter
      (fun p ↦ j ∈ powersBelow N p), F j p) ≤ if 1 ≤ j ∧ j ≤ n then fx P (s.ts.getD (j - 1) 0)
        else 0 := by
    intro j
    split_ifs with hjn
    · have hWj := hW (j - 1) (by omega)
      have hsplit := sum_split hl (P1 := 0) (by norm_num) hjn.1 (F j)
      simp only [Nat.zero_le, true_and] at hsplit
      rw [hsplit]
      have hsmall : ((s.smalls.filter fun sp ↦ 0 ≤ sp.pc.p).map
          fun sp ↦ if j ≤ sp.pc.h then F j sp.pc.p else 0).sum ≤
            fx P ((smallW c.pr s.smalls).getD (j - 1) 0) := by
        rw [List.filter_eq_self.mpr (fun sp _ ↦ by simp), smallW, colSum_getD, fx_list_sum,
          List.map_map, List.map_map]
        refine List.sum_le_sum fun sp hpc ↦ ?_
        simp only [Function.comp]
        have hgd : ((bounds c.pr sp).map (·.2)).getD (j - 1) 0 =
            ((bounds c.pr sp).getD (j - 1) (0, 0)).2 :=
          List.getD_map _ ((0 : ℕ), (0 : ℕ)) (fun b : ℕ × ℕ ↦ b.2)
        rw [hgd]
        split_ifs with hjh
        · exact (bounds_le hpr (prime_of_mem hlp hpc) (hok sp hpc) hjn.1 hjh).2
        · exact fx_nonneg _ _
      have hbig := (BigCert.sound hRS c htop hseg hth hjn.1).2
      unfold bigW at hbig
      have h1 : 1 / 2 * (((s.smalls.filter fun sp ↦ 0 ≤ sp.pc.p).map
          fun sp ↦ if j ≤ sp.pc.h then F j sp.pc.p else 0).sum + ∑ n ∈ bigSet N j, F j n) ≤
          fx P (BigCert.halfHi ((smallW c.pr s.smalls).getD (j - 1) 0) + c.wb.getD (j - 1) 0) := by
        have h2 := BigCert.fx_half_le ((smallW c.pr s.smalls).getD (j - 1) 0)
        rw [fx_add]
        linarith
      exact (Real.sqrt_le_sqrt h1).trans (sqrt_fx_le hWj)
    · -- no terms
      have hj' : j = 0 ∨ n < j := by
        by_cases h : 1 ≤ j
        · right
          by_contra h'
          exact hjn ⟨h, by omega⟩
        · left; omega
      have he := powers_none hl htop rfl (n := n) (fun sp hpc ↦ hh sp hpc) hvb hj'
      rw [he, Finset.sum_empty, mul_zero, Real.sqrt_zero]
  rw [hsig]
  calc ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (1 / 2 * ∑ p ∈ (primesBelow N).filter
          (fun p ↦ j ∈ powersBelow N p), F j p)
      ≤ ∑ j ∈ Finset.range ⌈N⌉₊, (if 1 ≤ j ∧ j ≤ n then fx P (s.ts.getD (j - 1) 0) else 0) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ∑ j ∈ Finset.Icc 1 n, fx P (s.ts.getD (j - 1) 0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ fx_nonneg _ _
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Icc.mpr hj.2
    _ = fx P s.ts.sum := by
        rw [← fx_sum_range_getD, ← Finset.Ico_add_one_right_eq_Icc,
          Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel_left]

/-! ### `G(λ)` -/

/-- `∑_{j ≤ h} a_j ≥ ∑_j a_{p^j} ≥ max |Y_p|`. -/
def supH (pr : Pair) (sp : SP) : ℕ := ((bounds pr sp).map (·.1)).sum

/-- `∑_{sp, P1 ≤ p, j ≤ h} a_j²`, for `j = 1, 2, …`. -/
def smallV (pr : Pair) (l : List SP) (P1 : ℕ) : List ℕ :=
  colSum ((l.filter fun sp ↦ P1 ≤ sp.pc.p).map fun sp ↦ (bounds pr sp).map fun b ↦ mulHi P b.1 b.1)

/-- `(halfHi V_j + vb_j) 2^64 ≤ t_j²`, along the lists. -/
def gWalk : List ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | V, vb, t :: ts =>
      (BigCert.halfHi (V.headD 0) + vb.headD 0) * 2 ^ P ≤ t * t && gWalk V.tail vb.tail ts

lemma gWalk_spec : ∀ (V vb ts : List ℕ), gWalk V vb ts = true → ∀ i < ts.length,
    (BigCert.halfHi (V.getD i 0) + vb.getD i 0) * 2 ^ P ≤ ts.getD i 0 * ts.getD i 0
  | _, _, [], _ => fun i hi ↦ by simp at hi
  | V, vb, t :: ts, h => by
    simp only [gWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases i with _ | i
    · rw [headD_eq_getD, headD_eq_getD] at h
      simpa using h.1
    · have := gWalk_spec V.tail vb.tail ts h.2 i (by simpa using hi)
      rw [getD_tail, getD_tail] at this
      simpa using this

/-- A bound `G(λ) ≤ e^{lg}`, `λ = lamZ/2^64`: the primes `p < P1` by `e^{|λ| ∑_j a_{p^j}}`, the others
by Lemma 3.4 (i), with `t_j ≥ √v_j`. -/
structure GItem where
  lamZ : ℤ
  P1 : ℕ
  ts : List ℕ
  lg : ℤ

/-- The checks, with the certificate `c` for the primes `p ≥ 1000` and the list `l` of the
primes below `1000`. -/
def GItem.ok (c : BigCert) (l : List SP) (g : GItem) : Bool :=
  g.P1 ≤ 1000 && c.vb.length ≤ g.ts.length && (l.all fun sp ↦ sp.pc.h ≤ g.ts.length) &&
    gWalk (smallV c.pr l g.P1) c.vb g.ts &&
    (((mulHi P g.lamZ.natAbs ((l.filter fun sp ↦ sp.pc.p < g.P1).map (supH c.pr)).sum +
      BigCert.halfHi (mulHi P (mulHi P g.lamZ.natAbs g.lamZ.natAbs)
        (mulHi P g.ts.sum g.ts.sum)) : ℕ) : ℤ) ≤ g.lg)

/-- `|Y_p(θ)| ≤ ∑_{p^j < N} a_{p^j}`. -/
lemma abs_modelY_le {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (p : ℕ) (θ : ℝ) :
    |modelY N δ p θ| ≤ ∑ j ∈ powersBelow N p, coeffA N δ (p ^ j) := by
  unfold modelY
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjN : ((p ^ j : ℕ) : ℝ) < N := by
    have := (Finset.mem_filter.mp hj).2.2
    push_cast; exact this
  have ha := coeffA_nonneg hN hδ hjN
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (Real.abs_cos_le_one _)

lemma continuous_modelY (N δ : ℝ) (p : ℕ) : Continuous (modelY N δ p) := by
  unfold modelY
  fun_prop

/-- `∫ e^{λ Y_p} ≤ e^{|λ| B}` when `|Y_p| ≤ B`. -/
lemma integral_exp_le {f : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (lam : ℝ) :
    ∫ x, Real.exp (lam * f x) ∂(ProbabilityTheory.cond MeasureTheory.volume
      (Set.Ioc (0 : ℝ) (2 * Real.pi))) ≤ Real.exp (|lam| * B) := by
  have h1 : ∀ x, Real.exp (lam * f x) ≤ Real.exp (|lam| * B) := fun x ↦ by
    refine Real.exp_le_exp.mpr ?_
    calc lam * f x ≤ |lam * f x| := le_abs_self _
      _ = |lam| * |f x| := abs_mul _ _
      _ ≤ |lam| * B := mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  calc ∫ x, Real.exp (lam * f x) ∂(ProbabilityTheory.cond MeasureTheory.volume
          (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      ≤ ∫ _x, Real.exp (|lam| * B) ∂(ProbabilityTheory.cond MeasureTheory.volume
          (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
          (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall h1)
    _ = Real.exp (|lam| * B) := by simp

/-- The primes `p < P1 ≤ 1000` below `N`, as the list. -/
lemma small_set {pr : Pair} {l : List SP} (hl : smallsOk pr l = true) {P1 : ℕ}
    (hP1 : P1 ≤ 1000) :
    (primesBelow pr.N).filter (· < P1) = (((l.filter fun sp ↦ sp.pc.p < P1)).map (·.pc.p)).toFinset := by
  obtain ⟨hlp, hok⟩ := smallsOk_spec hl
  ext n
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, primesBelow,
    Finset.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, hp⟩, hn⟩
    obtain ⟨sp, hpc, rfl⟩ := List.mem_map.mp ((mem_smalls hlp n).mpr ⟨by omega, hp⟩)
    exact ⟨sp, ⟨hpc, hn⟩, rfl⟩
  · rintro ⟨sp, ⟨hpc, hn⟩, rfl⟩
    have hp := (mem_smalls hlp sp.pc.p).mp (List.mem_map_of_mem hpc)
    have hlt : (sp.pc.p : ℝ) < pr.N := by
      have := pow_lt_N (hok sp hpc) (j := 1) (okP_spec (hok sp hpc)).2.1
      rwa [pow_one] at this
    exact ⟨⟨Nat.lt_ceil.mpr hlt, hp.2⟩, hn⟩

lemma list_sum_range (f : ℕ → ℝ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]
    simp

/-- **`G(λ) ≤ e^{lg}`.** -/
theorem GItem.sound (hσ : lemma_3_4_i) (hRS : Inputs.PsiBoundRS62) (c : BigCert)
    (htop : c.checkTop = true) (hseg : ∀ i < c.segs.length, c.segOk i = true)
    {l : List SP} (hl : smallsOk c.pr l = true) (hthl : c.thl = (l.map (·.pc.ll)).sum)
    (g : GItem) (hg : g.ok c l = true) :
    modelG c.pr.N c.pr.δ (fz g.lamZ) ≤ Real.exp (fz g.lg) := by
  classical
  simp only [GItem.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨hP1, hvb⟩, hh⟩, hgw⟩, hlg⟩ := hg
  have hV := gWalk_spec _ _ _ hgw
  have hpr := (BigCert.checkTop_spec htop).1
  have hth := theta_of hl hthl
  set N := c.pr.N with hNdef
  set δ := c.pr.δ
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  obtain ⟨hlp, hok⟩ := smallsOk_spec hl
  set lam := fz g.lamZ with hlam
  have habs : |lam| = fx P g.lamZ.natAbs := by
    rw [hlam, fz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P), fx]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  set n := g.ts.length
  -- independence
  set gp : primesBelow N → ℝ → ℝ := fun p x ↦ Real.exp (lam * modelY N δ p x) with hgp
  set μ := ProbabilityTheory.cond MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hG : modelG N δ lam = ∏ p, ∫ x, gp p x ∂μ := by
    rw [modelG, ← expect_prod]
    congr 1; funext θ
    rw [modelX, Finset.mul_sum, Real.exp_sum]
  set S1 : Finset (primesBelow N) := Finset.univ.filter fun p ↦ p.1 < g.P1
  set Q : Finset (primesBelow N) := Finset.univ.filter fun p ↦ ¬ p.1 < g.P1
  have hsplit : ∏ p, ∫ x, gp p x ∂μ = (∏ p ∈ S1, ∫ x, gp p x ∂μ) * ∏ p ∈ Q, ∫ x, gp p x ∂μ :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hint0 : ∀ p, 0 ≤ ∫ x, gp p x ∂μ := fun p ↦
    MeasureTheory.integral_nonneg fun x ↦ (Real.exp_pos _).le
  -- the primes `p ≥ P1`: Lemma 3.4 (i)
  have hQ : ∏ p ∈ Q, ∫ x, gp p x ∂μ ≤ Real.exp (lam ^ 2 / 2 *
      (∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j)) ^ 2) := by
    rw [← expect_prod]
    refine le_of_eq_of_le ?_ ((hσ N δ hN hδ).1 Q lam)
    congr 1; funext θ
    rw [hgp]; simp only
    rw [Finset.mul_sum, Real.exp_sum]
  -- `∑_j √v_j ≤ ∑ t`
  have hv : ∀ j, Real.sqrt (modelV N δ Q j) ≤
      if 1 ≤ j ∧ j ≤ n then fx P (g.ts.getD (j - 1) 0) else 0 := by
    intro j
    have hmv : modelV N δ Q j = 1 / 2 * ∑ m ∈ (primesBelow N).filter
        (fun m ↦ g.P1 ≤ m ∧ j ∈ powersBelow N m), coeffA N δ (m ^ j) ^ 2 := by
      unfold modelV
      congr 1
      rw [Finset.filter_filter]
      have := sum_subtype_filter (N := N) (fun m ↦ ¬ m < g.P1 ∧ j ∈ powersBelow N m)
        (fun m ↦ coeffA N δ (m ^ j) ^ 2)
      simp only [not_lt] at this ⊢
      exact this
    split_ifs with hjn
    · obtain hVj := hV (j - 1) (by omega)
      rw [hmv, sum_split hl hP1 hjn.1]
      have hsmall : ((l.filter fun sp ↦ g.P1 ≤ sp.pc.p).map
          fun sp ↦ if j ≤ sp.pc.h then coeffA N δ (sp.pc.p ^ j) ^ 2 else 0).sum ≤
          fx P ((smallV c.pr l g.P1).getD (j - 1) 0) := by
        rw [smallV, colSum_getD, fx_list_sum, List.map_map, List.map_map]
        refine List.sum_le_sum fun sp hpc ↦ ?_
        have hpc' := (List.mem_filter.mp hpc).1
        simp only [Function.comp]
        have hgd : ((bounds c.pr sp).map fun b ↦ mulHi P b.1 b.1).getD (j - 1) 0 =
            mulHi P ((bounds c.pr sp).getD (j - 1) (0, 0)).1
              ((bounds c.pr sp).getD (j - 1) (0, 0)).1 :=
          List.getD_map _ ((0 : ℕ), (0 : ℕ)) (fun b : ℕ × ℕ ↦ mulHi P b.1 b.1)
        rw [hgd]
        split_ifs with hjh
        · have h2 := (bounds_le hpr (prime_of_mem hlp hpc') (hok sp hpc') hjn.1 hjh).1
          have h0 : 0 ≤ coeffA N δ (sp.pc.p ^ j) :=
            coeffA_nonneg hN hδ (pow_facts (hok sp hpc') hjn.1 hjh).2.2.1
          rw [sq]; exact le_mulHi h0 h0 h2 h2
        · exact fx_nonneg _ _
      have hbig := (BigCert.sound hRS c htop hseg hth hjn.1).1
      unfold bigV at hbig
      have h1 : 1 / 2 * (((l.filter fun sp ↦ g.P1 ≤ sp.pc.p).map
          fun sp ↦ if j ≤ sp.pc.h then coeffA N δ (sp.pc.p ^ j) ^ 2 else 0).sum +
            ∑ m ∈ bigSet N j, coeffA N δ (m ^ j) ^ 2) ≤
          fx P (BigCert.halfHi ((smallV c.pr l g.P1).getD (j - 1) 0) + c.vb.getD (j - 1) 0) := by
        have h2 := BigCert.fx_half_le ((smallV c.pr l g.P1).getD (j - 1) 0)
        rw [fx_add]
        linarith
      exact (Real.sqrt_le_sqrt h1).trans (sqrt_fx_le hVj)
    · have hj' : j = 0 ∨ n < j := by
        by_cases h : 1 ≤ j
        · right
          by_contra h'
          exact hjn ⟨h, by omega⟩
        · left; omega
      have he := powers_none hl htop rfl (n := n) (fun sp hpc ↦ hh sp hpc) hvb hj'
      rw [hmv]
      have : (primesBelow N).filter (fun m ↦ g.P1 ≤ m ∧ j ∈ powersBelow N m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have : m ∈ (primesBelow N).filter (fun p ↦ j ∈ powersBelow N p) := by
          rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩
        rw [he] at this
        exact Finset.notMem_empty _ this
      rw [this, Finset.sum_empty, mul_zero, Real.sqrt_zero]
  have hτ : ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j) ≤ fx P g.ts.sum := by
    calc ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j)
        ≤ ∑ j ∈ Finset.range ⌈N⌉₊, (if 1 ≤ j ∧ j ≤ n then fx P (g.ts.getD (j - 1) 0) else 0) :=
          Finset.sum_le_sum fun j _ ↦ hv j
      _ ≤ ∑ j ∈ Finset.Icc 1 n, fx P (g.ts.getD (j - 1) 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ fx_nonneg _ _
          rw [Finset.mem_filter] at hj
          exact Finset.mem_Icc.mpr hj.2
      _ = fx P g.ts.sum := by
          rw [← fx_sum_range_getD, ← Finset.Ico_add_one_right_eq_Icc,
            Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.add_sub_cancel_left]
  have hτ0 : 0 ≤ ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  -- the primes `p < P1`
  set B : ℕ → ℝ := fun m ↦ ∑ j ∈ powersBelow N m, coeffA N δ (m ^ j) with hB
  have hS1 : ∏ p ∈ S1, ∫ x, gp p x ∂μ ≤ Real.exp (|lam| * ∑ p ∈ S1, B p.1) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p _ ↦ hint0 p) fun p _ ↦
      integral_exp_le (abs_modelY_le hN hδ p) lam
  have hBsum : ∑ p ∈ S1, B p.1 ≤ fx P ((l.filter fun sp ↦ sp.pc.p < g.P1).map (supH c.pr)).sum := by
    have e1 := sum_subtype_filter (N := N) (· < g.P1) B
    rw [e1, small_set hl hP1, List.sum_toFinset _ ((nodup_smalls hlp).sublist
      ((List.filter_sublist).map _)), List.map_map, fx_list_sum, List.map_map]
    refine List.sum_le_sum fun sp hpc ↦ ?_
    have hpc' := (List.mem_filter.mp hpc).1
    have hpb := powersBelow_eq (hok sp hpc')
    rw [← hNdef] at hpb
    have hlen : ((bounds c.pr sp).map (·.1)).length = sp.pc.h := by
      rw [List.length_map, bounds_length (hok sp hpc')]
    simp only [Function.comp, hB, hpb]
    rw [supH, ← fx_sum_range_getD, hlen, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hgd : ((bounds c.pr sp).map (·.1)).getD i 0 = ((bounds c.pr sp).getD i (0, 0)).1 :=
      List.getD_map _ ((0 : ℕ), (0 : ℕ)) (fun b : ℕ × ℕ ↦ b.1)
    rw [hgd, add_comm]
    have := (bounds_le hpr (prime_of_mem hlp hpc') (hok sp hpc') (j := i + 1) (by omega)
      (by omega)).1
    rwa [Nat.add_sub_cancel] at this
  -- assembly
  rw [hG, hsplit]
  have hS1' : ∏ p ∈ S1, ∫ x, gp p x ∂μ ≤
      Real.exp (|lam| * fx P ((l.filter fun sp ↦ sp.pc.p < g.P1).map (supH c.pr)).sum) :=
    hS1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBsum (abs_nonneg _)))
  have hQ' : ∏ p ∈ Q, ∫ x, gp p x ∂μ ≤ Real.exp (lam ^ 2 / 2 * fx P g.ts.sum ^ 2) :=
    hQ.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hτ0 hτ 2) (by positivity)))
  refine (mul_le_mul hS1' hQ' (Finset.prod_nonneg fun p _ ↦ hint0 p) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  -- fixed point
  set S := ((l.filter fun sp ↦ sp.pc.p < g.P1).map (supH c.pr)).sum
  set L := g.lamZ.natAbs
  set τ := g.ts.sum
  have h1 : |lam| * fx P S ≤ fx P (mulHi P L S) := by
    rw [habs]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have h2 : lam ^ 2 / 2 * fx P τ ^ 2 ≤ fx P (BigCert.halfHi (mulHi P (mulHi P L L) (mulHi P τ τ))) := by
    have hl2 : lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
    rw [hl2, habs]
    have h3 : fx P L ^ 2 ≤ fx P (mulHi P L L) := by
      rw [sq]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    have h4 : fx P τ ^ 2 ≤ fx P (mulHi P τ τ) := by
      rw [sq]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    have h5 : fx P L ^ 2 * fx P τ ^ 2 ≤ fx P (mulHi P (mulHi P L L) (mulHi P τ τ)) :=
      (mul_le_mul h3 h4 (by positivity) (fx_nonneg _ _)).trans
        (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
    have h6 := BigCert.fx_half_le (mulHi P (mulHi P L L) (mulHi P τ τ))
    nlinarith
  have h7 : fx P (mulHi P L S + BigCert.halfHi (mulHi P (mulHi P L L) (mulHi P τ τ))) ≤ fz g.lg := by
    rw [← fz_natCast]; exact fz_mono hlg
  rw [fx_add] at h7
  linarith

/-! ### The model bounds of a pair -/

/-- `GItem.ok` depends on `λ` only through `|λ|`. -/
lemma GItem.ok_neg {c : BigCert} {l : List SP} {lamZ : ℤ} {P1 : ℕ} {ts : List ℕ} {lg : ℤ}
    (h : GItem.ok c l ⟨lamZ, P1, ts, lg⟩ = true) : GItem.ok c l ⟨-lamZ, P1, ts, lg⟩ = true := by
  unfold GItem.ok at h ⊢
  rwa [Int.natAbs_neg]

lemma fz_two_pow' : fz (2 ^ P : ℤ) = 1 := by
  unfold fz; push_cast; exact div_self (by positivity)

/-- **The model bounds of a pair**: `G(±1)`, `G(±λ)`, `λ = lamn/2^64`, and `σ̃`, from the
certificate `c` for the primes `p ≥ 1000`, the list `l` of the primes below `1000`, a certificate
`s` for `σ̃` and two for `G`. -/
theorem pair_sound (hσ : lemma_3_4_i) (hRS : Inputs.PsiBoundRS62) (c : BigCert)
    (htop : c.checkTop = true) (hseg : ∀ i < c.segs.length, c.segOk i = true) {l : List SP}
    (hl : smallsOk c.pr l = true) (hthl : c.thl = (l.map (·.pc.ll)).sum) (s : SigL)
    (hsl : s.smalls = l) (hs : s.check c = true) {P1 P1' lamn : ℕ} {ts ts' : List ℕ} {lg lg' : ℤ}
    (h1 : GItem.ok c l ⟨2 ^ P, P1, ts, lg⟩ = true)
    (h2 : GItem.ok c l ⟨(lamn : ℤ), P1', ts', lg'⟩ = true) :
    modelG c.pr.N c.pr.δ 1 ≤ Real.exp (fz lg) ∧ modelG c.pr.N c.pr.δ (-1) ≤ Real.exp (fz lg) ∧
      modelG c.pr.N c.pr.δ (fx P lamn) ≤ Real.exp (fz lg') ∧
      modelG c.pr.N c.pr.δ (-fx P lamn) ≤ Real.exp (fz lg') ∧
      modelSigma c.pr.N c.pr.δ ≤ fx P s.ts.sum := by
  subst hsl
  have g1 := GItem.sound hσ hRS c htop hseg hl hthl _ h1
  have g2 := GItem.sound hσ hRS c htop hseg hl hthl _ (GItem.ok_neg h1)
  have g3 := GItem.sound hσ hRS c htop hseg hl hthl _ h2
  have g4 := GItem.sound hσ hRS c htop hseg hl hthl _ (GItem.ok_neg h2)
  simp only [fz_neg, fz_two_pow', fz_natCast] at g1 g2 g3 g4
  exact ⟨g1, g2, g3, g4, SigL.sound hRS c htop hseg s hl hthl hs⟩

end MertensNote.ModelL
