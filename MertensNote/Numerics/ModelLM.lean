/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.ModelL
import MertensNote.Numerics.GModel

/-!
# `G(λ)` for pairs without `⌈N⌉`, through the moments of the primes below `1000`

`ModelL.GItem` bounds `g_p(λ) = E e^{λ Y_p}` by `e^{|λ| ∑_j a_{p^j}}` for the primes `p < P1`. Here
(`GItemM`) each prime `p < 1000` has either that bound or a certificate by moments (`GPrimeL`, as
`MGF.GPrime`, with the enclosures `[aL_j, a_j]` of the coefficients from `SmallL`; this needs
`J0 = h`, that is, `I(p^j)` bounded through `Ihi` for every `j ≤ h`). The primes `p ≥ 1000` go
through Lemma 3.4 (i), as in `GItem` (`prodQ_le`). `GItemM.sound` gives `G(λ_t) ≤ e^{lg_t}` for the
`λ_t` of the item.
-/

namespace MertensNote.ModelL

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.SRS MertensNote.MGF Finset
open Real MeasureTheory ProbabilityTheory

/-! ### The primes `p ≥ P1` -/

/-- **The primes `p ≥ P1`**, by Lemma 3.4 (i): `∏_{p ≥ P1} g_p(λ) ≤ e^{λ²τ²/2}`, `τ = ∑ t_j`
(as in `GItem.sound`). -/
theorem prodQ_le (hσ : lemma_3_4_i) (hRS : Inputs.PsiBoundRS62) (c : BigCert)
    (htop : c.checkTop = true) (hseg : ∀ i < c.segs.length, c.segOk i = true)
    {l : List SP} (hl : smallsOk c.pr l = true) (hthl : c.thl = (l.map (·.pc.ll)).sum)
    {P1 : ℕ} (hP1 : P1 ≤ 1000) {ts : List ℕ} (hvb : c.vb.length ≤ ts.length)
    (hh : ∀ sp ∈ l, sp.pc.h ≤ ts.length) (hgw : gWalk (smallV c.pr l P1) c.vb ts = true)
    (lam : ℝ) :
    ∏ p ∈ (Finset.univ.filter fun p : primesBelow c.pr.N ↦ ¬ p.1 < P1),
        ∫ x, Real.exp (lam * modelY c.pr.N c.pr.δ p x) ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) ≤
      Real.exp (lam ^ 2 / 2 * fx P ts.sum ^ 2) := by
  classical
  have hV := gWalk_spec _ _ _ hgw
  have hpr := (BigCert.checkTop_spec htop).1
  have hth := theta_of hl hthl
  set N := c.pr.N with hNdef
  set δ := c.pr.δ
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  obtain ⟨hlp, hok⟩ := smallsOk_spec hl
  set n := ts.length
  set Q : Finset (primesBelow N) := Finset.univ.filter fun p ↦ ¬ p.1 < P1
  have hQ : ∏ p ∈ Q, ∫ x, Real.exp (lam * modelY N δ p x) ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) ≤
      Real.exp (lam ^ 2 / 2 * (∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j)) ^ 2) := by
    rw [← expect_prod N Q (fun p x ↦ Real.exp (lam * modelY N δ p x))]
    refine le_of_eq_of_le ?_ ((hσ N δ hN hδ).1 Q lam)
    congr 1; funext θ
    rw [Finset.mul_sum, Real.exp_sum]
  have hv : ∀ j, Real.sqrt (modelV N δ Q j) ≤
      if 1 ≤ j ∧ j ≤ n then fx P (ts.getD (j - 1) 0) else 0 := by
    intro j
    have hmv : modelV N δ Q j = 1 / 2 * ∑ m ∈ (primesBelow N).filter
        (fun m ↦ P1 ≤ m ∧ j ∈ powersBelow N m), coeffA N δ (m ^ j) ^ 2 := by
      unfold modelV
      congr 1
      rw [Finset.filter_filter]
      have := sum_subtype_filter (N := N) (fun m ↦ ¬ m < P1 ∧ j ∈ powersBelow N m)
        (fun m ↦ coeffA N δ (m ^ j) ^ 2)
      simp only [not_lt] at this ⊢
      exact this
    split_ifs with hjn
    · obtain hVj := hV (j - 1) (by omega)
      rw [hmv, sum_split hl hP1 hjn.1]
      have hsmall : ((l.filter fun sp ↦ P1 ≤ sp.pc.p).map
          fun sp ↦ if j ≤ sp.pc.h then coeffA N δ (sp.pc.p ^ j) ^ 2 else 0).sum ≤
          fx P ((smallV c.pr l P1).getD (j - 1) 0) := by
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
      have h1 : 1 / 2 * (((l.filter fun sp ↦ P1 ≤ sp.pc.p).map
          fun sp ↦ if j ≤ sp.pc.h then coeffA N δ (sp.pc.p ^ j) ^ 2 else 0).sum +
            ∑ m ∈ bigSet N j, coeffA N δ (m ^ j) ^ 2) ≤
          fx P (BigCert.halfHi ((smallV c.pr l P1).getD (j - 1) 0) + c.vb.getD (j - 1) 0) := by
        have h2 := BigCert.fx_half_le ((smallV c.pr l P1).getD (j - 1) 0)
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
      have : (primesBelow N).filter (fun m ↦ P1 ≤ m ∧ j ∈ powersBelow N m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have : m ∈ (primesBelow N).filter (fun p ↦ j ∈ powersBelow N p) := by
          rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩
        rw [he] at this
        exact Finset.notMem_empty _ this
      rw [this, Finset.sum_empty, mul_zero, Real.sqrt_zero]
  have hτ : ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j) ≤ fx P ts.sum := by
    calc ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j)
        ≤ ∑ j ∈ Finset.range ⌈N⌉₊, (if 1 ≤ j ∧ j ≤ n then fx P (ts.getD (j - 1) 0) else 0) :=
          Finset.sum_le_sum fun j _ ↦ hv j
      _ ≤ ∑ j ∈ Finset.Icc 1 n, fx P (ts.getD (j - 1) 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ fx_nonneg _ _
          rw [Finset.mem_filter] at hj
          exact Finset.mem_Icc.mpr hj.2
      _ = fx P ts.sum := by
          rw [← fx_sum_range_getD, ← Finset.Ico_add_one_right_eq_Icc,
            Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.add_sub_cancel_left]
  have hτ0 : 0 ≤ ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelV N δ Q j) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  exact hQ.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hτ0 hτ 2) (by positivity)))

/-! ### One prime, by moments -/

/-- The enclosures `[aL_j, a_j]` of the first `H` coefficients `a_{p^j}`: the lower bounds of
`PrimeCert.aL`, the upper bounds of `bounds`. -/
def encs (pr : Pair) (sp : SP) (H : ℕ) : List (ℕ × ℕ) :=
  (List.range H).map fun i ↦ (sp.pc.aL pr (i + 1), ((bounds pr sp).getD i (0, 0)).1)

lemma encs_length (pr : Pair) (sp : SP) (H : ℕ) : (encs pr sp H).length = H := by
  rw [encs, List.length_map, List.length_range]

lemma encs_mem {pr : Pair} (hpr : pr.okL = true) {sp : SP} (hp : sp.pc.p.Prime)
    (h : okP pr sp = true) {H : ℕ} (hH : H ≤ sp.cs.length) :
    CoeffMem (encs pr sp H) (fun j ↦ coeffA pr.N pr.δ (sp.pc.p ^ j)) := by
  have hJh := (okP_spec h).2.2.2.2.2.1
  intro i hi
  rw [encs_length] at hi
  have hget : (encs pr sp H).getD i (0, 0) =
      (sp.pc.aL pr (i + 1), ((bounds pr sp).getD i (0, 0)).1) := by
    unfold encs
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi),
      List.getElem_map, List.getElem_range]
  rw [hget]
  refine ⟨(coeffA_mem hpr hp h (by omega) (by omega)).1, ?_⟩
  have := (bounds_le hpr hp h (j := i + 1) (by omega) (by omega)).1
  rwa [Nat.add_sub_cancel] at this

/-- `∑_{H ≤ i < h} a_{i+1}`: the harmonics left out of the moments. -/
def tailA (pr : Pair) (sp : SP) (H : ℕ) : ℕ :=
  ((List.range (sp.pc.h - H)).map fun i ↦ ((bounds pr sp).getD (H + i) (0, 0)).1).sum

/-- A certificate for `g_p(λ)`, `λ ∈ lams`, by the moments of the first `H` harmonics (as
`MGF.GPrime`): the degree `K`, the number `2^k` of nodes and the bounds `Bs`. -/
structure GPrimeL where
  H : ℕ
  K : ℕ
  k : ℕ
  Bs : List ℤ
  deriving Repr

/-- The checks for one prime (`okP` is checked by `smallsOk`); `nodeXs[k-2]` are the nodes for `k`
and `nodeDs[k-2]` their widths, as in `MGF.GPrime.ok`. -/
def GPrimeL.ok (pr : Pair) (sp : SP) (lams : List ℤ) (nodeXs : List (List SN)) (nodeDs : List ℕ)
    (g : GPrimeL) : Bool :=
  g.H ≤ sp.cs.length && g.Bs.length == lams.length && 2 ≤ g.k && g.k - 2 < nodeXs.length &&
    gOkS (encs pr sp g.H) g.K g.k (nodeDs.getD (g.k - 2) 0) (nodeXs.getD (g.k - 2) [])
      (lams.zip g.Bs)

/-- **`g_p(λ)` for one prime, by moments**, with the factor `e^{|λ| ∑_{j > H} a_j}` for the
harmonics left out. -/
theorem GPrimeL.g_le {pr : Pair} (hpr : pr.okL = true) {lams : List ℤ} {tab svs : List (ℕ × ℕ)}
    {nodeXs : List (List SN)} {nodeDs : List ℕ} (htab : tabOk tab = true)
    (hhead : tab.headD (0, 0) = (0, 0)) (hN : NodesOk tab svs nodeXs nodeDs) {sp : SP}
    (hsp : okP pr sp = true) (hp : sp.pc.p.Prime) {g : GPrimeL}
    (hg : g.ok pr sp lams nodeXs nodeDs = true) {t : ℕ} (ht : t < lams.length) :
    ∫ x, Real.exp (fz (lams.getD t 0) * modelY pr.N pr.δ sp.pc.p x)
        ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) ≤
      fz (g.Bs.getD t 0) * Real.exp (|fz (lams.getD t 0)| * fx P (tailA pr sp g.H)) := by
  simp only [GPrimeL.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨hH, hlen⟩, hk2⟩, hkl⟩, hgok⟩ := hg
  have hJh := (okP_spec hsp).2.2.2.2.2.1
  have hHh : g.H ≤ sp.pc.h := hH.trans hJh
  have hnode := hN (g.k - 2) hkl
  rw [show g.k - 2 + 2 = g.k by omega] at hnode
  set b : ℕ → ℝ := fun j ↦ coeffA pr.N pr.δ (sp.pc.p ^ j) with hbdef
  have hb := encs_mem hpr hp hsp hH
  set lam := fz (lams.getD t 0) with hlam
  have hN1 := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  have hb0 : ∀ i < sp.pc.h, 0 ≤ b (i + 1) := fun i hi ↦
    coeffA_nonneg hN1 hδ (pow_facts hsp (j := i + 1) (by omega) (by omega)).2.2.1
  -- `Y = Y_H + R`, `|R| ≤ ∑_{j > H} a_j`
  set R : ℝ → ℝ := fun θ ↦ -∑ i ∈ Finset.Ico g.H sp.pc.h, b (i + 1) * Real.cos ((i + 1 : ℕ) * θ)
    with hRdef
  have hY : ∀ θ, modelY pr.N pr.δ sp.pc.p θ = Yb b (encs pr sp g.H).length θ + R θ := by
    intro θ
    rw [modelY, powersBelow_eq hsp, encs_length,
      sum_Icc_eq_sum_range (fun j ↦ coeffA pr.N pr.δ (sp.pc.p ^ j) * Real.cos (j * θ)),
      ← Finset.sum_range_add_sum_Ico _ hHh, Yb, hRdef]
    push_cast
    ring
  have hR : ∀ θ, |R θ| ≤ fx P (tailA pr sp g.H) := by
    intro θ
    rw [hRdef, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [tailA, fx_list_sum, List.map_map, list_sum_range, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [Function.comp]
    rw [abs_mul, abs_of_nonneg (hb0 _ (by omega))]
    refine (mul_le_of_le_one_right (hb0 _ (by omega)) (Real.abs_cos_le_one _)).trans ?_
    have := (bounds_le hpr hp hsp (j := g.H + i + 1) (by omega) (by omega)).1
    rwa [Nat.add_sub_cancel] at this
  -- the integrals
  rw [integral_uniform]
  have hπ := Real.pi_pos
  have hc1 : Continuous fun θ ↦ Real.exp (lam * modelY pr.N pr.δ sp.pc.p θ) := by
    have := continuous_modelY pr.N pr.δ sp.pc.p
    fun_prop
  have hc2 : Continuous fun θ ↦ Real.exp (lam * Yb b (encs pr sp g.H).length θ) := by
    have := Yb_continuous b (encs pr sp g.H).length
    fun_prop
  have hle : ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * modelY pr.N pr.δ sp.pc.p θ) ≤
      ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Yb b (encs pr sp g.H).length θ) *
        Real.exp (|lam| * fx P (tailA pr sp g.H)) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hc1.intervalIntegrable _ _)
      ((hc2.mul continuous_const).intervalIntegrable _ _) fun θ _ ↦ ?_
    rw [hY, mul_add, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    calc lam * R θ ≤ |lam * R θ| := le_abs_self _
      _ = |lam| * |R θ| := abs_mul _ _
      _ ≤ |lam| * fx P (tailA pr sp g.H) := mul_le_mul_of_nonneg_left (hR θ) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const] at hle
  have hmem : (lams.getD t 0, g.Bs.getD t 0) ∈ lams.zip g.Bs := by
    have htz : t < (lams.zip g.Bs).length := by simp [List.length_zip]; omega
    have := List.getElem_mem htz
    rw [List.getElem_zip] at this
    rwa [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ (by omega)]
  have hm := gM_leS htab hhead hnode hgok hb hmem
  have he := Real.exp_pos (|lam| * fx P (tailA pr sp g.H))
  calc 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * modelY pr.N pr.δ sp.pc.p θ)
      ≤ 1 / (2 * π) * ((∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Yb b (encs pr sp g.H).length θ)) *
          Real.exp (|lam| * fx P (tailA pr sp g.H))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Yb b (encs pr sp g.H).length θ)) *
          Real.exp (|lam| * fx P (tailA pr sp g.H)) := by ring
    _ ≤ fz (g.Bs.getD t 0) * Real.exp (|lam| * fx P (tailA pr sp g.H)) :=
        mul_le_mul_of_nonneg_right hm he.le

/-! ### The product over the primes below `1000` -/

/-- `∏ B_t` over the primes with a certificate by moments, rounded up. -/
def prodM (t : ℕ) : List (SP × Option GPrimeL) → ℕ
  | [] => 2 ^ P
  | (_, some g) :: rest => mulHi P (g.Bs.getD t 0).toNat (prodM t rest)
  | (_, none) :: rest => prodM t rest

/-- `∑ supH` over the other primes, and the harmonics left out of the moments. -/
def supM (pr : Pair) : List (SP × Option GPrimeL) → ℕ
  | [] => 0
  | (sp, some g) :: rest => tailA pr sp g.H + supM pr rest
  | (sp, none) :: rest => supH pr sp + supM pr rest

lemma prodM_le {pr : Pair} {t : ℕ} {lam : ℝ} {F : SP → ℝ} :
    ∀ L : List (SP × Option GPrimeL), (∀ q ∈ L, 0 ≤ F q.1 ∧
      (∀ g, q.2 = some g →
        F q.1 ≤ fz (g.Bs.getD t 0) * Real.exp (|lam| * fx P (tailA pr q.1 g.H))) ∧
      (q.2 = none → F q.1 ≤ Real.exp (|lam| * fx P (supH pr q.1)))) →
      (L.map fun q ↦ F q.1).prod ≤ fx P (prodM t L) * Real.exp (|lam| * fx P (supM pr L))
  | [], _ => by simp [prodM, supM, fx]
  | (sp, some g) :: rest, hall => by
    rw [List.map_cons, List.prod_cons, prodM, supM]
    have hq := hall (sp, some g) (List.mem_cons_self ..)
    have ih := prodM_le rest fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)
    have h0 : 0 ≤ (rest.map fun q ↦ F q.1).prod :=
      List.prod_nonneg fun x hx ↦ by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        exact (hall q (List.mem_cons_of_mem _ hq')).1
    rw [fx_add, mul_add, Real.exp_add]
    have het := Real.exp_pos (|lam| * fx P (tailA pr sp g.H))
    have h1 : F sp ≤ fx P (g.Bs.getD t 0).toNat * Real.exp (|lam| * fx P (tailA pr sp g.H)) :=
      (hq.2.1 g rfl).trans (mul_le_mul_of_nonneg_right (fz_le_fx_toNat' _) het.le)
    have he := Real.exp_pos (|lam| * fx P (supM pr rest))
    calc F sp * (rest.map fun q ↦ F q.1).prod
        ≤ (fx P (g.Bs.getD t 0).toNat * Real.exp (|lam| * fx P (tailA pr sp g.H))) *
            (fx P (prodM t rest) * Real.exp (|lam| * fx P (supM pr rest))) :=
          mul_le_mul h1 ih h0 (mul_nonneg (fx_nonneg _ _) het.le)
      _ = fx P (g.Bs.getD t 0).toNat * fx P (prodM t rest) *
            (Real.exp (|lam| * fx P (tailA pr sp g.H)) * Real.exp (|lam| * fx P (supM pr rest))) := by
          ring
      _ ≤ fx P (mulHi P (g.Bs.getD t 0).toNat (prodM t rest)) *
            (Real.exp (|lam| * fx P (tailA pr sp g.H)) * Real.exp (|lam| * fx P (supM pr rest))) :=
          mul_le_mul_of_nonneg_right (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
            (by positivity)
  | (sp, none) :: rest, hall => by
    rw [List.map_cons, List.prod_cons, prodM, supM, fx_add, mul_add, Real.exp_add]
    have hq := hall (sp, none) (List.mem_cons_self ..)
    have ih := prodM_le rest fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)
    have h0 : 0 ≤ (rest.map fun q ↦ F q.1).prod :=
      List.prod_nonneg fun x hx ↦ by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        exact (hall q (List.mem_cons_of_mem _ hq')).1
    have h1 := hq.2.2 rfl
    calc F sp * (rest.map fun q ↦ F q.1).prod
        ≤ Real.exp (|lam| * fx P (supH pr sp)) *
            (fx P (prodM t rest) * Real.exp (|lam| * fx P (supM pr rest))) :=
          mul_le_mul h1 ih h0 (Real.exp_pos _).le
      _ = _ := by ring

lemma prod_subtype_filter {N : ℝ} (q : ℕ → Prop) [DecidablePred q] (f : ℕ → ℝ) :
    ∏ p ∈ (Finset.univ : Finset (primesBelow N)).filter (fun p ↦ q p.1), f p.1 =
      ∏ n ∈ (primesBelow N).filter q, f n := by
  rw [Finset.prod_filter, Finset.prod_filter]
  exact Finset.prod_coe_sort (primesBelow N) (fun n ↦ if q n then f n else 1)

/-! ### The certificate for `G(λ)` -/

/-- A bound `G(λ_t) ≤ e^{lg_t}` for the `λ_t = lams_t/2^64`: for each prime below `1000` (in the
order of the list of `smallsOk`), a certificate by moments or (`none`) the bound `e^{|λ| ∑_j a_j}`;
for the primes `p ≥ 1000`, Lemma 3.4 (i) with `t_j ≥ √v_j`. `lgA_t` bounds the logarithm of the
product of the moments' bounds. -/
structure GItemM where
  lams : List ℤ
  gs : List (Option GPrimeL)
  ts : List ℕ
  lgAs : List ℤ
  lgs : List ℤ

/-- The check of one prime by moments. -/
def primeOk (pr : Pair) (lams : List ℤ) (nodeXs : List (List SN)) (nodeDs : List ℕ)
    (q : SP × Option GPrimeL) : Bool :=
  match q.2 with
  | some gp => gp.ok pr q.1 lams nodeXs nodeDs
  | none => true

/-- The checks of the primes by moments; they can be split among kernel calls. -/
def GItemM.okPrimes (c : BigCert) (l : List SP) (nodeXs : List (List SN)) (nodeDs : List ℕ)
    (g : GItemM) : Bool :=
  (l.zip g.gs).all (primeOk c.pr g.lams nodeXs nodeDs)

/-- The other checks. -/
def GItemM.okTop (c : BigCert) (l : List SP) (g : GItemM) : Bool :=
  g.gs.length == l.length && c.vb.length ≤ g.ts.length && (l.all fun sp ↦ sp.pc.h ≤ g.ts.length) &&
    gWalk (smallV c.pr l 1000) c.vb g.ts && g.lgAs.length == g.lams.length &&
    g.lgs.length == g.lams.length &&
    (List.range g.lams.length).all fun t ↦
      decide (prodM t (l.zip g.gs) ≤ expLo (g.lgAs.getD t 0)) &&
        decide (g.lgAs.getD t 0 + ((mulHi P (g.lams.getD t 0).natAbs (supM c.pr (l.zip g.gs)) +
          BigCert.halfHi (mulHi P (mulHi P (g.lams.getD t 0).natAbs (g.lams.getD t 0).natAbs)
            (mulHi P g.ts.sum g.ts.sum)) : ℕ) : ℤ) ≤ g.lgs.getD t 0)

/-- **`G(λ_t) ≤ e^{lg_t}`.** -/
theorem GItemM.sound (hσ : lemma_3_4_i) (hRS : Inputs.PsiBoundRS62) (c : BigCert)
    (htop : c.checkTop = true) (hseg : ∀ i < c.segs.length, c.segOk i = true)
    {l : List SP} (hl : smallsOk c.pr l = true) (hthl : c.thl = (l.map (·.pc.ll)).sum)
    {tab svs : List (ℕ × ℕ)} {nodeXs : List (List SN)} {nodeDs : List ℕ}
    (htab : tabOk tab = true) (hhead : tab.headD (0, 0) = (0, 0))
    (hN : NodesOk tab svs nodeXs nodeDs) (g : GItemM) (hg : g.okTop c l = true)
    (hgp : g.okPrimes c l nodeXs nodeDs = true) {t : ℕ} (ht : t < g.lams.length) :
    modelG c.pr.N c.pr.δ (fz (g.lams.getD t 0)) ≤ Real.exp (fz (g.lgs.getD t 0)) := by
  classical
  simp only [GItemM.okTop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hg
  obtain ⟨⟨⟨⟨⟨⟨hlen, hvb⟩, hh⟩, hgw⟩, -⟩, -⟩, hall⟩ := hg
  obtain ⟨hprod, hlg⟩ := hall t ht
  simp only [GItemM.okPrimes, List.all_eq_true] at hgp
  have hpr := (BigCert.checkTop_spec htop).1
  set N := c.pr.N with hNdef
  set δ := c.pr.δ
  have hN1 := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  obtain ⟨hlp, hok⟩ := smallsOk_spec hl
  set lam := fz (g.lams.getD t 0) with hlam
  have habs : |lam| = fx P (g.lams.getD t 0).natAbs := by
    rw [hlam, fz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P), fx]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  set μ := volume[|Set.Ioc (0 : ℝ) (2 * π)]
  set H : ℕ → ℝ := fun m ↦ ∫ x, Real.exp (lam * modelY N δ m x) ∂μ with hH
  -- independence
  have hG : modelG N δ lam = ∏ p : primesBelow N, H p.1 := by
    rw [modelG, ← expect_prod N Finset.univ (fun p x ↦ Real.exp (lam * modelY N δ p x))]
    congr 1; funext θ
    rw [modelX, Finset.mul_sum, Real.exp_sum]
  set S1 : Finset (primesBelow N) := Finset.univ.filter fun p ↦ p.1 < 1000
  set Q : Finset (primesBelow N) := Finset.univ.filter fun p ↦ ¬ p.1 < 1000
  have hsplit : ∏ p : primesBelow N, H p.1 = (∏ p ∈ S1, H p.1) * ∏ p ∈ Q, H p.1 :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hH0 : ∀ m, 0 ≤ H m := fun m ↦ integral_nonneg fun x ↦ (Real.exp_pos _).le
  -- the primes `p ≥ 1000`
  have hQ := prodQ_le hσ hRS c htop hseg hl hthl le_rfl hvb hh hgw lam
  -- the primes below `1000`, as a product over the list
  have hS1eq : ∏ p ∈ S1, H p.1 = ((l.zip g.gs).map fun q ↦ H q.1.pc.p).prod := by
    rw [prod_subtype_filter (N := N) (· < 1000) H, small_set hl le_rfl]
    have hf : l.filter (fun sp ↦ sp.pc.p < 1000) = l :=
      List.filter_eq_self.mpr fun sp hsp ↦ by
        simpa using ((mem_smalls hlp sp.pc.p).mp (List.mem_map_of_mem hsp)).1
    rw [hf, List.prod_toFinset _ (nodup_smalls hlp)]
    have hz : (l.zip g.gs).map Prod.fst = l := List.map_fst_zip (by omega)
    conv_lhs => rw [← hz]
    simp only [List.map_map, Function.comp_def]
  have hS1 : ∏ p ∈ S1, H p.1 ≤
      fx P (prodM t (l.zip g.gs)) * Real.exp (|lam| * fx P (supM c.pr (l.zip g.gs))) := by
    rw [hS1eq]
    refine prodM_le (F := fun sp ↦ H sp.pc.p) (l.zip g.gs) fun q hq ↦ ?_
    have hq1 : q.1 ∈ l := (List.of_mem_zip hq).1
    have hp := prime_of_mem hlp hq1
    refine ⟨hH0 _, fun gp hgq ↦ ?_, fun hgq ↦ ?_⟩
    · have hok' := hgp q hq
      simp only [primeOk, hgq] at hok'
      exact GPrimeL.g_le hpr htab hhead hN (hok q.1 hq1) hp hok' ht
    · -- the bound `e^{|λ| ∑_j a}`
      have hB := integral_exp_le (abs_modelY_le hN1 hδ q.1.pc.p) lam
      refine hB.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
      have hpb := powersBelow_eq (hok q.1 hq1)
      rw [← hNdef] at hpb
      have hlen' : ((bounds c.pr q.1).map (·.1)).length = q.1.pc.h := by
        rw [List.length_map, bounds_length (hok q.1 hq1)]
      rw [hpb, supH, ← fx_sum_range_getD, hlen', ← Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hgd : ((bounds c.pr q.1).map (·.1)).getD i 0 = ((bounds c.pr q.1).getD i (0, 0)).1 :=
        List.getD_map _ ((0 : ℕ), (0 : ℕ)) (fun b : ℕ × ℕ ↦ b.1)
      rw [hgd, add_comm]
      have := (bounds_le hpr hp (hok q.1 hq1) (j := i + 1) (by omega) (by omega)).1
      rwa [Nat.add_sub_cancel] at this
  -- assembly
  rw [hG, hsplit]
  have hprod' : fx P (prodM t (l.zip g.gs)) ≤ Real.exp (fz (g.lgAs.getD t 0)) :=
    (fx_mono hprod).trans (expLo_spec _)
  have hS1' : ∏ p ∈ S1, H p.1 ≤ Real.exp (fz (g.lgAs.getD t 0)) *
      Real.exp (|lam| * fx P (supM c.pr (l.zip g.gs))) :=
    hS1.trans (mul_le_mul_of_nonneg_right hprod' (Real.exp_pos _).le)
  refine (mul_le_mul hS1' hQ (Finset.prod_nonneg fun p _ ↦ hH0 _)
    (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  -- fixed point
  set S := supM c.pr (l.zip g.gs)
  set L := (g.lams.getD t 0).natAbs
  set τ := g.ts.sum
  have h1 : |lam| * fx P S ≤ fx P (mulHi P L S) := by
    rw [habs]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have h2 : lam ^ 2 / 2 * fx P τ ^ 2 ≤
      fx P (BigCert.halfHi (mulHi P (mulHi P L L) (mulHi P τ τ))) := by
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
  have h7 : fz (g.lgAs.getD t 0) + fx P (mulHi P L S +
      BigCert.halfHi (mulHi P (mulHi P L L) (mulHi P τ τ))) ≤ fz (g.lgs.getD t 0) := by
    rw [← fz_natCast, ← fz_add]; exact fz_mono hlg
  rw [fx_add] at h7
  linarith

/-! ### The model bounds of a pair -/

/-- **The model bounds of a pair**, with `G` through moments: `G(±1)`, `G(±λ)`, `λ = lamn/2^64`,
and `σ̃`. -/
theorem pair_soundM (hσ : lemma_3_4_i) (hRS : Inputs.PsiBoundRS62) (c : BigCert)
    (htop : c.checkTop = true) (hseg : ∀ i < c.segs.length, c.segOk i = true) {l : List SP}
    (hl : smallsOk c.pr l = true) (hthl : c.thl = (l.map (·.pc.ll)).sum) (s : SigL)
    (hsl : s.smalls = l) (hs : s.check c = true)
    {tab svs : List (ℕ × ℕ)} {nodeXs : List (List SN)} {nodeDs : List ℕ}
    (htab : tabOk tab = true) (hhead : tab.headD (0, 0) = (0, 0))
    (hN : NodesOk tab svs nodeXs nodeDs) {lamn : ℕ} (g1 g2 : GItemM)
    (hl1 : g1.lams = [2 ^ P, -2 ^ P]) (hl2 : g2.lams = [(lamn : ℤ), -(lamn : ℤ)])
    (h1 : g1.okTop c l = true) (h1p : g1.okPrimes c l nodeXs nodeDs = true)
    (h2 : g2.okTop c l = true) (h2p : g2.okPrimes c l nodeXs nodeDs = true) :
    modelG c.pr.N c.pr.δ 1 ≤ Real.exp (fz (g1.lgs.getD 0 0)) ∧
      modelG c.pr.N c.pr.δ (-1) ≤ Real.exp (fz (g1.lgs.getD 1 0)) ∧
      modelG c.pr.N c.pr.δ (fx P lamn) ≤ Real.exp (fz (g2.lgs.getD 0 0)) ∧
      modelG c.pr.N c.pr.δ (-fx P lamn) ≤ Real.exp (fz (g2.lgs.getD 1 0)) ∧
      modelSigma c.pr.N c.pr.δ ≤ fx P s.ts.sum := by
  subst hsl
  have a1 := GItemM.sound hσ hRS c htop hseg hl hthl htab hhead hN g1 h1 h1p (t := 0)
    (by rw [hl1]; simp)
  have a2 := GItemM.sound hσ hRS c htop hseg hl hthl htab hhead hN g1 h1 h1p (t := 1)
    (by rw [hl1]; simp)
  have a3 := GItemM.sound hσ hRS c htop hseg hl hthl htab hhead hN g2 h2 h2p (t := 0)
    (by rw [hl2]; simp)
  have a4 := GItemM.sound hσ hRS c htop hseg hl hthl htab hhead hN g2 h2 h2p (t := 1)
    (by rw [hl2]; simp)
  rw [hl1] at a1 a2
  rw [hl2] at a3 a4
  simp only [List.getD_cons_zero, List.getD_cons_succ, fz_neg, fz_two_pow', fz_natCast] at a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4, SigL.sound hRS c htop hseg s hl hthl hs⟩

end MertensNote.ModelL
