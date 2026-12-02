/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.PairL
import MertensNote.Proofs.ConvexityLog
import MertensNote.Proofs.MeanValue

/-!
# `max X ≤ S` from Rosser and Schoenfeld's `ψ(x) < 1.03883 x`

For a pair `(N, δ)` (`Pair.okL`), `X(θ) ≤ ∑_{n<N} a_n` for every `θ`, since `a_n ≥ 0`
(`modelX_le_sum`). With `f(y) = y^{-1/2} I(y)`, so that `a_n = Λ(n) f(n)`, Lemma 3.4 (iii) at a
point `Y ∈ (1, 2)`, where `ψ(Y) = 0`, gives `∑_{n<N} a_n ≤ c₀ (√Y I(Y) + ∫_Y^N f)`, `c₀ = 1.03883`
(`sum_coeffA_le`). This is the bound of the proof of Lemma 4.2 (there `Y = 2`), without the
estimates for `∫ f` that follow it there: the integral is bounded instead by chords of the convex
function `s ↦ I(e^s)` (`ConvexityLog`) between nodes `log Y = s₀ < s₁ < ⋯ < s_m = log N`
(`I(N) = 0`).

A certificate (`Cert`) lists the nodes in fixed point (`P = 64` bits), each with bounds
`e_lo ≤ e^{s/2} ≤ e_hi` and `c ≥ I(e^s)`; `nodeOk` checks them, once per node (`expLo`, `expHi`
of `ExpSq`, and `Pair.Ihi`). `Cert.check` and `Cert.sound` give `max X ≤ S`.
-/

namespace MertensNote.SRS

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq Finset

/-! ### `X ≤ ∑ a_n ≤ c₀ (√Y I(Y) + ∫_Y^N f)` -/

/-- **`X(θ) ≤ ∑_{n<N} a_n`** for every `θ`: the coefficients `a_{p^j}`, `p^j < N`, are `≥ 0`, and
`∑_p ∑_j a_{p^j} = ∑_{n<N} a_n` (`dirichletX_eq_modelX` at `t = 0`). -/
theorem modelX_le_sum {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (θ : primesBelow N → ℝ) :
    modelX N δ θ ≤ ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n := by
  have h0 := dirichletX_eq_modelX N δ 0
  have e1 : dirichletX N δ 0 = -∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n := by
    simp [dirichletX]
  have e2 : modelX N δ (fun p ↦ 0 * Real.log p) =
      -∑ p : primesBelow N, ∑ j ∈ powersBelow N p, coeffA N δ ((p : ℕ) ^ j) := by
    simp [modelX, modelY]
  have hle : modelX N δ θ ≤
      ∑ p : primesBelow N, ∑ j ∈ powersBelow N p, coeffA N δ ((p : ℕ) ^ j) := by
    unfold modelX modelY
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' : ((p : ℕ) : ℝ) ^ j < N := (Finset.mem_filter.1 hj).2.2
    have hp : 0 < (p : ℕ) := (Finset.mem_filter.1 p.2).2.pos
    have ha : 0 ≤ coeffA N δ ((p : ℕ) ^ j) := by
      unfold coeffA
      refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) ?_
      exact Convexity.weightI_nonneg hN hδ (by positivity) (by push_cast; exact hj')
    nlinarith [Real.neg_one_le_cos (j * θ p), Real.cos_le_one (j * θ p)]
  linarith

/-- **`∑_{n<N} a_n ≤ c₀ (∫_Y^N f + √Y I(Y))`** for `1 < Y < 2`, `Y < N`, by Lemma 3.4 (iii)
(`ψ(Y) = 0`). -/
theorem sum_coeffA_le (hRS : Inputs.PsiBoundRS62) {N δ Y : ℝ} (hN : 1 < N) (hδ : 0 < δ)
    (hY1 : 1 < Y) (hY2 : Y < 2) (hYN : Y < N) :
    ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n ≤
      1.03883 * ((∫ y in Y..N, fI N δ y) + Real.sqrt Y * weightI N δ Y) := by
  have hY0 : 0 < Y := by linarith
  have hfl : ⌊Y⌋₊ = 1 := (Nat.floor_eq_iff hY0.le).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hpsi : Chebyshev.psi Y = 0 := by
    rw [Chebyshev.psi, hfl]
    simp
  have h3 := (proof_lemma_3_4_iii hRS Y N (fI N δ) hY1.le hYN
    (ConvexityLog.antitoneOn_fI hN hδ hY1)
    (fun y hy ↦ ConvexityLog.fI_nonneg hN hδ (by linarith [hy.1]) hy.2)
    (ConvexityLog.fI_self N δ (by linarith))).1
  rw [hfl, hpsi, sub_zero] at h3
  have hsum : ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n =
      ∑ n ∈ Finset.Ioo 1 ⌈N⌉₊, ArithmeticFunction.vonMangoldt n * fI N δ n := by
    simp only [coeffA_eq]
    symm
    refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hn' ↦ ?_)
    · rw [Finset.mem_Ioo] at hn
      exact Finset.mem_range.2 hn.2
    · rw [Finset.mem_range] at hn
      rw [Finset.mem_Ioo, not_and, not_lt] at hn'
      have : n ≤ 1 := by by_contra h; exact absurd (hn' (by omega)) (by omega)
      interval_cases n <;> simp
  have hYf : Y * fI N δ Y = Real.sqrt Y * weightI N δ Y := by
    rw [fI, ← mul_assoc, Real.sqrt_eq_rpow]
    congr 1
    rw [show Y * Y ^ (-(1 / 2 : ℝ)) = Y ^ ((1 : ℝ) + -(1 / 2)) by
      rw [Real.rpow_add hY0, Real.rpow_one]]
    norm_num
  rw [hsum]
  have : 1.03883 * Y * fI N δ Y = 1.03883 * (Real.sqrt Y * weightI N δ Y) := by
    rw [mul_assoc, hYf]
  linarith

/-! ### Fixed point -/

/-- `c₀ = 1.03883`, rounded up. -/
def c0h : ℕ := 19163031146091693506

lemma c0_le : (1.03883 : ℝ) ≤ fx P c0h := by
  unfold fx c0h; norm_num

lemma fx_half {s : ℕ} (h : s % 2 = 0) : fx P (s / 2) = fx P s / 2 := by
  unfold fx
  have : ((s / 2 : ℕ) : ℝ) = (s : ℝ) / 2 := by
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by norm_num)]
    norm_num
  rw [this]
  ring

lemma fx_strictMono {a b : ℕ} (h : a < b) : fx P a < fx P b := by
  unfold fx
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

lemma fx_sub_of_le {a b : ℕ} (h : a ≤ b) : fx P (b - a) = fx P b - fx P a := by
  unfold fx
  rw [Nat.cast_sub h]
  ring

/-- Truncated subtraction rounds up. -/
lemma le_fx_sub (x y : ℕ) : fx P x - fx P y ≤ fx P (x - y) := by
  rcases le_total y x with h | h
  · rw [fx_sub_of_le h]
  · rw [Nat.sub_eq_zero_of_le h]
    have := fx_mono (P := P) h
    have h0 : fx P 0 = 0 := by simp [fx]
    linarith

/-- A lower bound for `X - Y` from `x ≤ X`, `Y ≤ y` and `Y ≤ X`. -/
lemma fx_sub_le {x y : ℕ} {X Y : ℝ} (hx : fx P x ≤ X) (hy : Y ≤ fx P y) (hXY : Y ≤ X) :
    fx P (x - y) ≤ X - Y := by
  rcases le_total y x with h | h
  · rw [fx_sub_of_le h]
    linarith
  · rw [Nat.sub_eq_zero_of_le h, show fx P 0 = 0 by simp [fx]]
    linarith

/-- A node: `s` (fixed point, even), `el ≤ e^{s/2} ≤ eh`, and `c ≥ I(e^s)`. -/
structure Node where
  s : ℕ
  el : ℕ
  eh : ℕ
  c : ℕ
  deriving Repr

/-- The checks at a node: `0 < s ≤ log N`, `s` even, the bounds for `e^{s/2}` (`expLo`, `expHi`
at `s/2`), and `c ≥ Ihi(s) ≥ I(e^s)` unless `s = log N`, where `I(N) = 0`. -/
def nodeOk (pr : Pair) (nd : Node) : Bool :=
  nd.s % 2 == 0 && 0 < nd.s && nd.s ≤ pr.lam && nd.el ≤ expLo ((nd.s / 2 : ℕ) : ℤ) &&
    expHi ((nd.s / 2 : ℕ) : ℤ) ≤ nd.eh &&
    (nd.s == pr.lam || (pr.pointOk nd.s nd.s && pr.Ihi nd.s ≤ nd.c))

/-- The chord bound on `[e^{s_u}, e^{s_v}]`: `c_u (4D - 2E_u) + c_v (2E_v - 4D)`. -/
def piece (u v : Node) : ℕ :=
  mulHi P u.c (4 * divHi P (v.eh - u.el) (v.s - u.s) - 2 * u.el) +
    mulHi P v.c (2 * v.eh - 4 * divLo P (v.el - u.eh) (v.s - u.s))

/-- The nodes `l` follow `u`, increase, and are checked. -/
def walkOk (pr : Pair) : Node → List Node → Bool
  | _, [] => true
  | u, v :: rest => u.s < v.s && nodeOk pr v && walkOk pr v rest

/-- The last node of `u :: l`. -/
def lastNode : Node → List Node → Node
  | u, [] => u
  | _, v :: rest => lastNode v rest

/-- The sum of the chord bounds along `u :: l`. -/
def chordSum : Node → List Node → ℕ
  | _, [] => 0
  | u, v :: rest => piece u v + chordSum v rest

lemma lastNode_append (l₁ l₂ : List Node) :
    ∀ u, lastNode u (l₁ ++ l₂) = lastNode (lastNode u l₁) l₂ := by
  induction l₁ with
  | nil => intro u; rfl
  | cons v l ih => intro u; exact ih v

lemma walkOk_append (pr : Pair) (l₁ l₂ : List Node) :
    ∀ u, walkOk pr u (l₁ ++ l₂) = (walkOk pr u l₁ && walkOk pr (lastNode u l₁) l₂) := by
  induction l₁ with
  | nil => intro u; simp [walkOk, lastNode]
  | cons v l ih => intro u; simp only [List.cons_append, walkOk, lastNode, ih, Bool.and_assoc]

lemma chordSum_append (l₁ l₂ : List Node) :
    ∀ u, chordSum u (l₁ ++ l₂) = chordSum u l₁ + chordSum (lastNode u l₁) l₂ := by
  induction l₁ with
  | nil => intro u; simp [chordSum, lastNode]
  | cons v l ih => intro u; simp only [List.cons_append, chordSum, lastNode, ih, add_assoc]

/-- `log N ≤ 4096`, so that `expHi` applies at `s/2 ≤ log N`. -/
def lamOk (pr : Pair) : Bool := pr.lam ≤ 2 ^ (P + nsq)

lemma nodeOk_spec {pr : Pair} (hpr : pr.okL = true) (hlam : lamOk pr = true) {nd : Node}
    (h : nodeOk pr nd = true) :
    0 < nd.s ∧ nd.s ≤ pr.lam ∧ fx P nd.el ≤ Real.exp (fx P nd.s / 2) ∧
      Real.exp (fx P nd.s / 2) ≤ fx P nd.eh ∧
      weightI pr.N pr.δ (Real.exp (fx P nd.s)) ≤ fx P nd.c := by
  simp only [nodeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [lamOk, decide_eq_true_eq] at hlam
  obtain ⟨⟨⟨⟨⟨h2, h0⟩, hle⟩, hel⟩, heh⟩, hc⟩ := h
  have hz : fz ((nd.s / 2 : ℕ) : ℤ) = fx P nd.s / 2 := by rw [fz_natCast, fx_half h2]
  have hN := Pair.one_lt_N_L hpr
  have hN0 : 0 < pr.N := by linarith
  refine ⟨h0, hle, ?_, ?_, ?_⟩
  · rw [← hz]
    exact (fx_mono hel).trans (expLo_spec _)
  · rw [← hz]
    refine (expHi_spec ?_).trans (fx_mono heh)
    have : nd.s / 2 ≤ 2 ^ (P + nsq) := (Nat.div_le_self _ _).trans (hle.trans hlam)
    exact_mod_cast this
  · by_cases hs : nd.s = pr.lam
    · rw [hs, Pair.fx_lam, Real.exp_log hN0, ConvexityLog.weightI_self _ _ hN0]
      exact fx_nonneg _ _
    · have hlt : nd.s < pr.lam := lt_of_le_of_ne hle hs
      obtain ⟨hp, hI⟩ := hc.resolve_left hs
      have hy1 : 1 < Real.exp (fx P nd.s) := Real.one_lt_exp_iff.mpr (fx_pos h0)
      have hyN : Real.exp (fx P nd.s) < pr.N := by
        rw [← Real.exp_log hN0, ← Pair.fx_lam]
        exact Real.exp_lt_exp.mpr (fx_strictMono hlt)
      have hl : fx P nd.s ≤ Real.log (Real.exp (fx P nd.s)) ∧
          Real.log (Real.exp (fx P nd.s)) ≤ fx P nd.s := by
        rw [Real.log_exp]; exact ⟨le_rfl, le_rfl⟩
      exact (Pair.I_mem_L hpr hy1 hyN hl hp).2.trans (fx_mono hI)

/-- **One interval**: `∫_{e^{s_u}}^{e^{s_v}} f ≤ piece u v`. -/
theorem piece_le {pr : Pair} (hpr : pr.okL = true) (hlam : lamOk pr = true) {u v : Node}
    (hu : nodeOk pr u = true) (hv : nodeOk pr v = true) (huv : u.s < v.s) :
    ∫ y in Real.exp (fx P u.s)..Real.exp (fx P v.s), fI pr.N pr.δ y ≤ fx P (piece u v) := by
  obtain ⟨hu0, -, huel, hueh, huc⟩ := nodeOk_spec hpr hlam hu
  obtain ⟨-, hvle, hvel, hveh, hvc⟩ := nodeOk_spec hpr hlam hv
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  set a := fx P u.s with ha
  set b := fx P v.s with hb
  have ha0 : 0 < a := fx_pos hu0
  have hab : a < b := fx_strictMono huv
  have hbN : b ≤ Real.log pr.N := by rw [hb, ← Pair.fx_lam]; exact fx_mono hvle
  have hI := ConvexityLog.integral_fI_le_chord hN hδ ha0 hab hbN huc hvc
  refine hI.trans ?_
  set Ea := Real.exp (a / 2)
  set Eb := Real.exp (b / 2)
  set D := (Eb - Ea) / (b - a) with hD
  have hEab : Ea ≤ Eb := Real.exp_le_exp.mpr (by linarith)
  have hh : fx P (v.s - u.s) = b - a := fx_sub_of_le huv.le
  have hh0 : 0 < v.s - u.s := Nat.sub_pos_of_lt huv
  -- `D ≤ Dh`, `Dl ≤ D`
  have hDh : D ≤ fx P (divHi P (v.eh - u.el) (v.s - u.s)) :=
    le_divHi hh0 (by linarith) ((by linarith : Eb - Ea ≤ fx P v.eh - fx P u.el).trans
      (le_fx_sub _ _)) hh.le
  have hDl : fx P (divLo P (v.el - u.eh) (v.s - u.s)) ≤ D :=
    divLo_le (fx_sub_le hvel hueh hEab) hh.ge (by linarith)
  -- the two coefficients
  have hK1 : 4 * D - 2 * Ea ≤ fx P (4 * divHi P (v.eh - u.el) (v.s - u.s) - 2 * u.el) := by
    refine le_trans ?_ (le_fx_sub _ _)
    rw [fx_mul_nat, fx_mul_nat]
    push_cast
    linarith
  have hK2 : 2 * Eb - 4 * D ≤ fx P (2 * v.eh - 4 * divLo P (v.el - u.eh) (v.s - u.s)) := by
    refine le_trans ?_ (le_fx_sub _ _)
    rw [fx_mul_nat, fx_mul_nat]
    push_cast
    linarith
  have m : ∀ (c k : ℕ) (K : ℝ), K ≤ fx P k → fx P c * K ≤ fx P (mulHi P c k) := fun c k K hK ↦
    (mul_le_mul_of_nonneg_left hK (fx_nonneg _ _)).trans
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
  rw [piece, fx_add]
  exact add_le_add (m _ _ _ hK1) (m _ _ _ hK2)

/-- **A walk**: `∫_{e^{s_u}}^{e^{s_w}} f ≤ chordSum`, `w` the last node. -/
theorem walk_sound {pr : Pair} (hpr : pr.okL = true) (hlam : lamOk pr = true)
    (l : List Node) : ∀ (u : Node), nodeOk pr u = true → walkOk pr u l = true →
      nodeOk pr (lastNode u l) = true ∧ u.s ≤ (lastNode u l).s ∧
      ∫ y in Real.exp (fx P u.s)..Real.exp (fx P (lastNode u l).s), fI pr.N pr.δ y ≤
        fx P (chordSum u l) := by
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  have hN0 : 0 < pr.N := by linarith
  induction l with
  | nil =>
    intro u hu _
    refine ⟨hu, le_rfl, ?_⟩
    simp [lastNode, chordSum, fx]
  | cons v rest ih =>
    intro u hu hc
    simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨huv, hv⟩, hrest⟩ := hc
    obtain ⟨hw, hvw, hint⟩ := ih v hv hrest
    obtain ⟨hu0, -, -, -, -⟩ := nodeOk_spec hpr hlam hu
    obtain ⟨-, hwle, -, -, -⟩ := nodeOk_spec hpr hlam hw
    simp only [lastNode, chordSum]
    refine ⟨hw, huv.le.trans hvw, ?_⟩
    have hea : 1 < Real.exp (fx P u.s) := Real.one_lt_exp_iff.mpr (fx_pos hu0)
    have hab : Real.exp (fx P u.s) ≤ Real.exp (fx P v.s) :=
      Real.exp_le_exp.mpr (fx_strictMono huv).le
    have hbw : Real.exp (fx P v.s) ≤ Real.exp (fx P (lastNode v rest).s) :=
      Real.exp_le_exp.mpr (fx_mono hvw)
    have hwN : Real.exp (fx P (lastNode v rest).s) ≤ pr.N := by
      rw [← Real.exp_log hN0, ← Pair.fx_lam]
      exact Real.exp_le_exp.mpr (fx_mono hwle)
    have hanti := ConvexityLog.antitoneOn_fI hN hδ hea
    have i1 : IntervalIntegrable (fI pr.N pr.δ) MeasureTheory.volume (Real.exp (fx P u.s))
        (Real.exp (fx P v.s)) := by
      refine AntitoneOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact hanti.mono (Set.Icc_subset_Icc le_rfl (hbw.trans hwN))
    have i2 : IntervalIntegrable (fI pr.N pr.δ) MeasureTheory.volume (Real.exp (fx P v.s))
        (Real.exp (fx P (lastNode v rest).s)) := by
      refine AntitoneOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hbw]
      exact hanti.mono (Set.Icc_subset_Icc hab hwN)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, fx_add]
    exact add_le_add (piece_le hpr hlam hu hv huv) hint

/-- Segments checked one at a time give the whole walk. -/
lemma segs_spec (pr : Pair) (segs : List (List Node)) : ∀ (sums : List ℕ) (u : Node),
    sums.length = segs.length →
    (∀ i < segs.length, walkOk pr (lastNode u (segs.take i).flatten) (segs.getD i []) = true ∧
      chordSum (lastNode u (segs.take i).flatten) (segs.getD i []) ≤ sums.getD i 0) →
    walkOk pr u segs.flatten = true ∧ chordSum u segs.flatten ≤ sums.sum := by
  induction segs with
  | nil =>
    intro sums u hlen _
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    simp [walkOk, chordSum]
  | cons l ls ih =>
    intro sums u hlen h
    cases sums with
    | nil => simp at hlen
    | cons σ σs =>
      have h0 := h 0 (by simp)
      simp only [List.take_zero, List.flatten_nil, lastNode, List.getD_cons_zero] at h0
      have ih' := ih σs (lastNode u l) (by simpa using hlen) fun i hi ↦ by
        have := h (i + 1) (by simp; omega)
        simpa [List.take_succ_cons, List.flatten_cons, lastNode_append] using this
      rw [List.flatten_cons, walkOk_append, chordSum_append, List.sum_cons]
      simp only [Bool.and_eq_true]
      exact ⟨⟨h0.1, ih'.1⟩, add_le_add h0.2 ih'.2⟩

/-- A certificate: the pair, the first node (`log Y`, with `1 < Y < 2`), the other nodes in
segments, which are checked one at a time (`segOk`), bounds for the chord sums of the segments,
and `S`. -/
structure Cert where
  pr : Pair
  n0 : Node
  segs : List (List Node)
  sums : List ℕ
  S : ℕ

namespace Cert

/-- The node before segment `i`. -/
def start (c : Cert) (i : ℕ) : Node := lastNode c.n0 (c.segs.take i).flatten

/-- The check of segment `i`. -/
def segOk (c : Cert) (i : ℕ) : Bool :=
  walkOk c.pr (c.start i) (c.segs.getD i []) &&
    chordSum (c.start i) (c.segs.getD i []) ≤ c.sums.getD i 0

/-- `c₀ (√Y I(Y) + ∑ chords)`, rounded up. -/
def bound (c : Cert) : ℕ := mulHi P c0h (mulHi P c.n0.eh c.n0.c + c.sums.sum)

/-- The checks other than those of the segments. `Y < 2` because `e_hi(s₀)² < 2`. -/
def checkTop (c : Cert) : Bool :=
  c.pr.okL && lamOk c.pr && nodeOk c.pr c.n0 && c.n0.s < c.pr.lam &&
    c.n0.eh * c.n0.eh < 2 * 2 ^ (2 * P) && (lastNode c.n0 c.segs.flatten).s == c.pr.lam &&
    c.sums.length == c.segs.length && c.bound ≤ c.S

/-- **Soundness**: a checked certificate gives `max X ≤ S`. -/
theorem sound (hRS : Inputs.PsiBoundRS62) (c : Cert) (htop : c.checkTop = true)
    (hseg : ∀ i < c.segs.length, c.segOk i = true) (θ : primesBelow c.pr.N → ℝ) :
    modelX c.pr.N c.pr.δ θ ≤ fx P c.S := by
  simp only [checkTop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htop
  obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hlam⟩, h0⟩, hlt⟩, hY⟩, hlast⟩, hlen⟩, hS⟩ := htop
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  have hN0 : 0 < c.pr.N := by linarith
  have hsegs := segs_spec c.pr c.segs c.sums c.n0 hlen fun i hi ↦ by
    have := hseg i hi
    simp only [segOk, start, Bool.and_eq_true] at this
    exact ⟨this.1, of_decide_eq_true this.2⟩
  obtain ⟨-, -, hint⟩ := walk_sound hpr hlam _ c.n0 h0 hsegs.1
  rw [hlast, Pair.fx_lam, Real.exp_log hN0] at hint
  obtain ⟨hs0, -, -, heh, hcI⟩ := nodeOk_spec hpr hlam h0
  set Y := Real.exp (fx P c.n0.s) with hYdef
  have hY1 : 1 < Y := Real.one_lt_exp_iff.mpr (fx_pos hs0)
  have hsq : Real.sqrt Y = Real.exp (fx P c.n0.s / 2) := ConvexityLog.sqrt_exp _
  have hY2 : Y < 2 := by
    have e : Y = Real.exp (fx P c.n0.s / 2) ^ 2 := by
      rw [hYdef, ← Real.exp_nat_mul]; ring_nf
    have h2 : fx P c.n0.eh ^ 2 < 2 := by
      have hcast : ((c.n0.eh * c.n0.eh : ℕ) : ℝ) < ((2 * 2 ^ (2 * P) : ℕ) : ℝ) := by
        exact_mod_cast hY
      push_cast at hcast
      have e2 : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [e2] at hcast
      unfold fx
      rw [div_pow, div_lt_iff₀ (by positivity)]
      nlinarith
    rw [e]
    have := pow_le_pow_left₀ (Real.exp_pos _).le heh 2
    linarith
  have hYN : Y < c.pr.N := by
    rw [hYdef, ← Real.exp_log hN0, ← Pair.fx_lam]
    exact Real.exp_lt_exp.mpr (fx_strictMono hlt)
  have hI0 : 0 ≤ weightI c.pr.N c.pr.δ Y :=
    ConvexityLog.weightI_nonneg_le hN hδ (by linarith) hYN.le
  have hb : Real.sqrt Y * weightI c.pr.N c.pr.δ Y ≤ fx P (mulHi P c.n0.eh c.n0.c) := by
    rw [hsq]
    exact le_mulHi (Real.exp_pos _).le hI0 heh hcI
  have hsum := sum_coeffA_le hRS hN hδ hY1 hY2 hYN
  have hin : (∫ y in Y..c.pr.N, fI c.pr.N c.pr.δ y) + Real.sqrt Y * weightI c.pr.N c.pr.δ Y ≤
      fx P (mulHi P c.n0.eh c.n0.c + c.sums.sum) := by
    rw [fx_add]
    have := fx_mono (P := P) hsegs.2
    linarith
  have hin0 : 0 ≤ (∫ y in Y..c.pr.N, fI c.pr.N c.pr.δ y) +
      Real.sqrt Y * weightI c.pr.N c.pr.δ Y := by
    have : 0 ≤ ∫ y in Y..c.pr.N, fI c.pr.N c.pr.δ y :=
      intervalIntegral.integral_nonneg hYN.le fun y hy ↦
        ConvexityLog.fI_nonneg hN hδ (by linarith [hy.1]) hy.2
    have : 0 ≤ Real.sqrt Y * weightI c.pr.N c.pr.δ Y := mul_nonneg (Real.sqrt_nonneg _) hI0
    linarith
  calc modelX c.pr.N c.pr.δ θ ≤ ∑ n ∈ Finset.range ⌈c.pr.N⌉₊, coeffA c.pr.N c.pr.δ n :=
        modelX_le_sum hN hδ θ
    _ ≤ _ := hsum
    _ ≤ fx P (bound c) := le_mulHi (by norm_num) hin0 c0_le hin
    _ ≤ fx P c.S := fx_mono hS

end Cert

end MertensNote.SRS
