/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.MGF
import MertensNote.Numerics.SBound
import MertensNote.Discharge

/-!
# `G(λ) = E e^{λX}` for a pair `(N, δ)`

`G(λ) = ∏_{p<N} g_p(λ)`, `g_p(λ) = E e^{λY_p}` (independence: `expect_prod`). For the primes
`p < min(N, 1000)`, `g_p(λ)` is bounded by `MGF.gM_le`, the coefficients `a_{p^j}` being enclosed by
the prime certificates of `SBound` (`PrimeCert.coeffA_mem`); the product of these bounds is
`prodHi`. For the primes `p ≥ 1000`, Lemma 3.4 (i) bounds the product by
`exp((λ²/2)(∑_j √v_j)²)`. `GCert.G_le` is the result: the bound for `G(λ)` at each `λ` of the
certificate, up to the factor for the primes `p ≥ 1000`.
-/

namespace MertensNote.MGF

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.Trapezoid
open Real MeasureTheory ProbabilityTheory

/-- The checks on a prime certificate that the coefficients need (those of `PrimeCert.ok` without
the ones for the bound on `max Y_p`). -/
def okC (pr : Pair) (pc : PrimeCert) : Bool :=
  2 ≤ pc.p && 1 ≤ pc.h && pc.p ^ pc.h ≤ pr.M - 1 && pr.M ≤ pc.p ^ (pc.h + 1) &&
    logOk pc.p pc.ll pc.lh && pc.coeffOk pr pc.h

/-- `[(aL_j, aH_j)]_{j = 1, …, h}` from the certificate. -/
def coeffList (pr : Pair) (pc : PrimeCert) : List (ℕ × ℕ) :=
  (List.range pc.h).map fun i ↦ (pc.aL pr (i + 1), pc.aH pr (i + 1))

/-- The data for a prime `p < min(N, 1000)`: its certificate (`p`, `log p`, `(p^j)^{-1/2}`), the
coefficients `cs` (those of the certificate), `K` and `k` for `gOkS`, and the bounds `Bs` for the
`λ`'s of the pair, in order. -/
structure GPrime where
  pc : PrimeCert
  cs : List (ℕ × ℕ)
  K : ℕ
  k : ℕ
  Bs : List ℤ
  deriving Repr

/-- The checks for one prime; `nodeXs[k-2]` are the nodes for `k` and `nodeDs[k-2]` their widths
(`nodeOk`, checked once for each `k`). -/
def GPrime.ok (pr : Pair) (lams : List ℤ) (nodeXs : List (List SN)) (nodeDs : List ℕ)
    (g : GPrime) : Bool :=
  okC pr g.pc && g.cs == coeffList pr g.pc && g.Bs.length == lams.length && 2 ≤ g.k &&
    g.k - 2 < nodeXs.length &&
    gOkS g.cs g.K g.k (nodeDs.getD (g.k - 2) 0) (nodeXs.getD (g.k - 2) []) (lams.zip g.Bs)

/-- The facts about the nodes, for every `k` of the tables. -/
def NodesOk (tab svs : List (ℕ × ℕ)) (nodeXs : List (List SN)) (nodeDs : List ℕ) : Prop :=
  ∀ j < nodeXs.length,
    nodeOk tab (svs.getD j (0, 0)) (j + 2) (nodeDs.getD j 0) (nodeXs.getD j []) = true

lemma sum_Icc_eq_sum_range (f : ℕ → ℝ) (h : ℕ) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ i ∈ Finset.range h, f (i + 1) := by
  induction h with
  | zero => simp
  | succ h ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- **`g_p(λ)` for one prime of the certificate.** -/
theorem GPrime.g_le {pr : Pair} (hpr : pr.ok = true) {lams : List ℤ} {tab svs : List (ℕ × ℕ)}
    {nodeXs : List (List SN)} {nodeDs : List ℕ} (htab : tabOk tab = true)
    (hhead : tab.headD (0, 0) = (0, 0)) (hN : NodesOk tab svs nodeXs nodeDs) {g : GPrime}
    (hg : g.ok pr lams nodeXs nodeDs = true) (hp : g.pc.p.Prime) {t : ℕ} (ht : t < lams.length) :
    ∫ x, Real.exp (fz (lams.getD t 0) * modelY pr.N pr.δ g.pc.p x)
        ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) ≤ fz (g.Bs.getD t 0) := by
  simp only [GPrime.ok, okC, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp2, hh1⟩, hph⟩, hMh⟩, hlog⟩, hco⟩, hcs⟩, hlen⟩, hk2⟩, hkl⟩, hgok⟩ := hg
  have hnode := hN (g.k - 2) hkl
  rw [show g.k - 2 + 2 = g.k by omega] at hnode
  set h := g.pc.h with hhdef
  set b : ℕ → ℝ := fun j ↦ coeffA pr.N pr.δ (g.pc.p ^ j) with hbdef
  have hl := log_mem (by omega) hlog
  have hMb := Pair.M_bounds hpr
  have hcl : g.cs.length = h := by rw [hcs]; simp [coeffList, hhdef]
  have hb : CoeffMem g.cs b := by
    intro i hi
    rw [hcl] at hi
    have hget : g.cs.getD i (0, 0) = (g.pc.aL pr (i + 1), g.pc.aH pr (i + 1)) := by
      rw [hcs, List.getD_eq_getElem _ _ (by simp [coeffList]; omega)]
      simp [coeffList]
    rw [hget]
    obtain ⟨hpt, hsq⟩ := PrimeCert.coeffOk_le h hco (i + 1) (by omega) (by omega)
    have hjN : (g.pc.p : ℝ) ^ (i + 1) < pr.N := by
      have : g.pc.p ^ (i + 1) ≤ pr.M - 1 :=
        (Nat.pow_le_pow_right (by omega) (by omega)).trans hph
      have : ((g.pc.p ^ (i + 1) : ℕ) : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith [hMb.1]
    exact PrimeCert.coeffA_mem hpr hp hl (by omega) hjN hpt hsq
  have hY : ∀ θ, modelY pr.N pr.δ g.pc.p θ = Yb b g.cs.length θ := by
    intro θ
    rw [modelY, Pair.powersBelow_eq hpr hp2 hph hMh, Yb, hcl,
      sum_Icc_eq_sum_range (fun j ↦ coeffA pr.N pr.δ (g.pc.p ^ j) * Real.cos (j * θ))]
  simp only [hY]
  rw [integral_uniform]
  have hmem : (lams.getD t 0, g.Bs.getD t 0) ∈ lams.zip g.Bs := by
    have htz : t < (lams.zip g.Bs).length := by simp [List.length_zip]; omega
    have := List.getElem_mem htz
    rw [List.getElem_zip] at this
    rwa [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ (by omega)]
  exact gM_leS htab hhead hnode hgok hb hmem

/-! ### The product over the primes -/

/-- `∏ B_t` over the primes of the list, rounded up. -/
def prodHi (gs : List GPrime) (t : ℕ) : ℕ :=
  gs.foldr (fun g acc ↦ mulHi P (g.Bs.getD t 0).toNat acc) one

lemma fz_le_fx_toNat' (z : ℤ) : fz z ≤ fx P z.toNat := by
  rw [← fz_natCast]; exact fz_mono (Int.self_le_toNat z)

-- (`simp` and `show` on these goals, which contain `one = 2^64`, run out of memory; `rw` does not.)
lemma prod_le_prodHi {t : ℕ} {f : GPrime → ℝ} :
    ∀ gs : List GPrime, (∀ g ∈ gs, 0 ≤ f g ∧ f g ≤ fz (g.Bs.getD t 0)) →
      (gs.map f).prod ≤ fx P (prodHi gs t)
  | [], _ => by
    rw [List.map_nil, List.prod_nil, prodHi, List.foldr_nil, fx_two_pow]
  | g :: rest, hall => by
    rw [List.map_cons, List.prod_cons, prodHi, List.foldr_cons]
    have hg := hall g (List.mem_cons_self ..)
    have ih := prod_le_prodHi rest fun g' hg' ↦ hall g' (List.mem_cons_of_mem _ hg')
    rw [prodHi] at ih
    have h0 : 0 ≤ (rest.map f).prod :=
      List.prod_nonneg fun x hx ↦ by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hx
        exact (hall g' (List.mem_cons_of_mem _ hg')).1
    exact le_mulHi hg.1 h0 (hg.2.trans (fz_le_fx_toNat' _)) ih

/-! ### The certificate for a pair -/

/-- The certificate for `G(λ)`, `λ ∈ lams`, for a pair: the primes `p < min(N, 1000)` and the
claimed bounds `Gs` for the product over them. -/
structure GCert where
  pr : Pair
  lams : List ℤ
  gs : List GPrime
  Gs : List ℕ
  deriving Repr

namespace GCert

/-- `min(1000, M)`. -/
def L (c : GCert) : ℕ := min P0 c.pr.M

/-- The primes of the certificate are those below `min(1000, M)`. -/
def checkList (c : GCert) : Bool :=
  c.gs.map (·.pc.p) == (List.range c.L).filter fun n ↦ (Sieve.primeMask c.L (Nat.sqrt c.L)).testBit n

/-- The checks on the products. -/
def checkProd (c : GCert) : Bool :=
  c.Gs.length == c.lams.length &&
    (List.range c.lams.length).all fun t ↦ decide (prodHi c.gs t ≤ c.Gs.getD t 0)

/-- **The check**, in parts that can be given to separate kernel calls. -/
def check (c : GCert) (nodeXs : List (List SN)) (nodeDs : List ℕ) : Bool :=
  c.pr.ok && c.checkList && c.gs.all (·.ok c.pr c.lams nodeXs nodeDs) && c.checkProd

lemma mem_primesBelow_iff {pr : Pair} (hpr : pr.ok = true) {n : ℕ} :
    n ∈ primesBelow pr.N ↔ n < pr.M ∧ Nat.Prime n := by
  unfold primesBelow; rw [Pair.ceil_N hpr, Finset.mem_filter, Finset.mem_range]

/-- The primes `p ≥ 1000` below `N`. -/
noncomputable def bigPrimes (N : ℝ) : Finset (primesBelow N) :=
  Finset.univ.filter fun p ↦ P0 ≤ p.1

/-- **`G(λ)` for the pair**, up to the factor of the primes `p ≥ 1000`. -/
theorem G_le (c : GCert) {tab svs : List (ℕ × ℕ)} {nodeXs : List (List SN)} {nodeDs : List ℕ}
    (htab : tabOk tab = true) (hhead : tab.headD (0, 0) = (0, 0))
    (hN : NodesOk tab svs nodeXs nodeDs) (hc : c.check nodeXs nodeDs = true) {t : ℕ}
    (ht : t < c.lams.length) :
    modelG c.pr.N c.pr.δ (fz (c.lams.getD t 0)) ≤ fx P (c.Gs.getD t 0) *
      Real.exp (fz (c.lams.getD t 0) ^ 2 / 2 * (∑ j ∈ Finset.range ⌈c.pr.N⌉₊,
        Real.sqrt (modelV c.pr.N c.pr.δ (bigPrimes c.pr.N) j)) ^ 2) := by
  classical
  simp only [check, checkList, checkProd, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hpr, hlist⟩, hall⟩, hGlen, hprod⟩ := hc
  set N := c.pr.N
  set δ := c.pr.δ
  set lam := fz (c.lams.getD t 0)
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ c.pr.M := hpr'.2
  have hceil := Pair.ceil_N hpr
  have hL2 : 2 ≤ c.L := by simp only [L, P0]; omega
  have hLM : c.L ≤ c.pr.M := min_le_right _ _
  have hmask : ∀ n < c.L, (Sieve.primeMask c.L (Nat.sqrt c.L)).testBit n = true ↔ Nat.Prime n :=
    fun n hn ↦ by
      rw [Sieve.testBit_primeMask hL2 (Nat.lt_succ_sqrt c.L).le n]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩
  -- independence
  set g : primesBelow N → ℝ → ℝ := fun p x ↦ Real.exp (lam * modelY N δ p x) with hgdef
  have hG : modelG N δ lam = ∏ p, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) := by
    rw [modelG, ← expect_prod]
    congr 1; funext θ
    rw [modelX, Finset.mul_sum, Real.exp_sum]
  set small : Finset (primesBelow N) := Finset.univ.filter fun p ↦ ¬ P0 ≤ p.1 with hsmall
  have hsplit : ∏ p, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) =
      (∏ p ∈ bigPrimes N, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)])) *
        ∏ p ∈ small, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) := by
    rw [bigPrimes, hsmall, Finset.prod_filter_mul_prod_filter_not]
  -- the primes `p ≥ 1000`
  have hbig : ∏ p ∈ bigPrimes N, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) ≤
      Real.exp (lam ^ 2 / 2 * (∑ j ∈ Finset.range ⌈N⌉₊,
        Real.sqrt (modelV N δ (bigPrimes N) j)) ^ 2) := by
    rw [← expect_prod]
    have := (lemma_3_4_i_holds N δ (Pair.one_lt_N hpr) (Pair.δ_pos hpr)).1 (bigPrimes N) lam
    refine le_of_eq_of_le ?_ this
    congr 1; funext θ
    rw [hgdef]; simp only
    rw [Finset.mul_sum, Real.exp_sum]
  have hint0 : ∀ p, 0 ≤ ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) :=
    fun p ↦ integral_nonneg fun x ↦ (Real.exp_pos _).le
  -- the primes `p < 1000`, as the list of the certificate
  set f : ℕ → ℝ := fun n ↦ ∫ x, Real.exp (lam * modelY N δ n x)
    ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) with hfdef
  have hnodup : (c.gs.map (·.pc.p)).Nodup := by rw [hlist]; exact List.nodup_range.filter _
  have hsmallset : small.map (Function.Embedding.subtype _) = (c.gs.map (·.pc.p)).toFinset := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, List.mem_toFinset, hsmall]
    rw [hlist, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' := (mem_primesBelow_iff hpr).mp p.2
      have hpL : p.1 < c.L := by simp only [L, P0] at hp ⊢; omega
      exact ⟨hpL, by simpa using (hmask p.1 hpL).mpr hp'.2⟩
    · rintro ⟨hnL, hn⟩
      have hnp : Nat.Prime n := (hmask n hnL).mp (by simpa using hn)
      have hmem : n ∈ primesBelow N :=
        (mem_primesBelow_iff hpr).mpr ⟨lt_of_lt_of_le hnL hLM, hnp⟩
      refine ⟨⟨n, hmem⟩, ?_, rfl⟩
      show ¬ P0 ≤ n
      simp only [L, P0] at hnL ⊢; omega
  have hsmallprod : ∏ p ∈ small, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) =
      (c.gs.map fun gp ↦ f gp.pc.p).prod := by
    have e1 : ∏ p ∈ small, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) =
        ∏ n ∈ small.map (Function.Embedding.subtype _), f n := by
      rw [Finset.prod_map]; rfl
    rw [e1, hsmallset, List.prod_toFinset _ hnodup, List.map_map]
    rfl
  have hmemp : ∀ gp ∈ c.gs, Nat.Prime gp.pc.p := by
    intro gp hgp
    have : gp.pc.p ∈ (c.gs.map (·.pc.p)) := List.mem_map_of_mem hgp
    rw [hlist, List.mem_filter, List.mem_range] at this
    exact (hmask _ this.1).mp (by simpa using this.2)
  have hsmallle : (c.gs.map fun gp ↦ f gp.pc.p).prod ≤ fx P (prodHi c.gs t) := by
    refine prod_le_prodHi c.gs fun gp hgp ↦ ⟨integral_nonneg fun x ↦ (Real.exp_pos _).le, ?_⟩
    exact GPrime.g_le hpr htab hhead hN (hall gp hgp) (hmemp gp hgp) ht
  have hGt : fx P (prodHi c.gs t) ≤ fx P (c.Gs.getD t 0) :=
    fx_mono (hprod t (List.mem_range.mpr ht))
  rw [hG, hsplit, mul_comm]
  have hb0 : 0 ≤ ∏ p ∈ bigPrimes N, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) :=
    Finset.prod_nonneg fun p _ ↦ hint0 p
  calc (∏ p ∈ small, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)])) *
        ∏ p ∈ bigPrimes N, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)])
      ≤ fx P (c.Gs.getD t 0) * ∏ p ∈ bigPrimes N, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) :=
        mul_le_mul_of_nonneg_right (by rw [hsmallprod]; exact hsmallle.trans hGt) hb0
    _ ≤ _ := mul_le_mul_of_nonneg_left hbig (fx_nonneg _ _)

end GCert

end MertensNote.MGF
