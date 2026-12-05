/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.SigQ
import MertensNote.QRH.Lemma34Q
import MertensNote.Numerics.ModelLM
import MertensNote.Numerics.ModelLData.Tab
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# `G*(λ)` for a pair (QRH)

`G*(λ) = ∏_{p<N} g_p(λ)`, `g_p(λ) = E e^{λY*_p}` (independence, `expect_prod`). For a prime
`p < 1000` (a certificate `SQ`), either `g_p(λ) ≤ e^{λ B}` for `λ > 0` (`max Y*_p ≤ B`,
`SQ.modelYQ_le`) and `g_p(λ) ≤ e^{|λ| sup}` for `λ ≤ 0` (`|Y*_p| ≤ ∑_j a*_{p^j} ≤ sup`), or
`MGF.gM_leS` bounds the mean of `e^{λ Y}`, `Y` the first `hx` harmonics (with the enclosures `as` of
the certificate, `SQ.as_mem`), and the other harmonics add at most `|λ| eps` (`SQ.tail_le`). For the
primes `p ≥ 1000`, together with the primes `P1 ≤ p < 1000` (for which `p² ≥ N`: their moments,
with `a*_p` only bounded above, are poor), Lemma 3.4 (i) bounds their product by
`exp((λ²/2)(∑_j √v_j)²)`, with `v_1 ≤ (Vb + poolV)/2` (`SCertQ.big_le`, `pool_le`),
`v_j ≤ 4·1000^{-7(j-1)/4} Vb/2` for `j ≥ 2` (`coeffAQ_pow_sq_le`), so that
`∑_j √v_j ≤ √((Vb + poolV)/2)·211/210` (`1000^{-7/8} ≤ 1/421`). `GItemQ.sound` gives
`G*(λ_t) ≤ e^{lg_t}`.
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval MertensNote.ModelL
  MertensNote.MGF Finset Real MeasureTheory ProbabilityTheory

/-! ### One prime below `1000` -/

namespace SQ

variable (sp : SQ)

/-- `∑_{j ≤ hx} aH_j + eps ≥ ∑_{j ≤ h} a*_{p^j}`. -/
def sup : ℕ := sumHi sp.as + sp.eps

variable {qp : QPair} {sp}

lemma coeffMem (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) :
    CoeffMem sp.as (fun j ↦ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j)) := fun i hi ↦ by
  have := as_mem hq h hp (j := i + 1) (by omega) (by unfold hx; omega)
  unfold aL aH at this
  rwa [Nat.add_sub_cancel] at this

lemma coeff_nonneg (hq : qp.ok = true) (h : sp.ok qp = true) {j : ℕ} (hj : 1 ≤ j)
    (hjh : j ≤ sp.h) : 0 ≤ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) := by
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨-, hyN, -⟩ := pow_facts h hj hjh
  exact QRH.coeffAQ_nonneg (by linarith) hδ hyN.le

/-- `Y*_p = Y_{hx} + R`, `|R| ≤ eps`. -/
lemma modelYQ_split (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) (θ : ℝ) :
    |modelYQ qp.pr.N qp.pr.δ sp.p θ -
      Yb (fun j ↦ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j)) sp.as.length θ| ≤ fx P sp.eps := by
  obtain ⟨-, -, -, -, -, -, -, hx1, hxh, -⟩ := ok_spec h
  set b : ℕ → ℝ := fun j ↦ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j)
  have hsplit : Icc 1 sp.h = Icc 1 sp.hx ∪ Ioc sp.hx sp.h := by
    ext j; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 sp.hx) (Ioc sp.hx sp.h) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hY : modelYQ qp.pr.N qp.pr.δ sp.p θ = Yb b sp.as.length θ -
      ∑ j ∈ Ioc sp.hx sp.h, b j * Real.cos (j * θ) := by
    rw [modelYQ, powersBelow_eq h, hsplit, sum_union hdisj, Yb,
      sum_Icc_eq_sum_range (fun j ↦ b j * Real.cos (j * θ))]
    unfold hx
    push_cast; ring
  rw [hY, sub_sub_cancel_left, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj ↦ ?_).trans (tail_le hq h hp))
  rw [mem_Ioc] at hj
  have hb0 := coeff_nonneg hq h (j := j) (by omega) hj.2
  rw [abs_mul, abs_of_nonneg hb0]
  exact mul_le_of_le_one_right hb0 (Real.abs_cos_le_one _)

/-- `|Y*_p| ≤ sup`. -/
lemma abs_modelYQ_le (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) (θ : ℝ) :
    |modelYQ qp.pr.N qp.pr.δ sp.p θ| ≤ fx P sp.sup := by
  have h1 := modelYQ_split hq h hp θ
  have h2 := abs_Yb_le (coeffMem hq h hp) θ
  have h3 := abs_add_le (modelYQ qp.pr.N qp.pr.δ sp.p θ -
    Yb (fun j ↦ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j)) sp.as.length θ)
    (Yb (fun j ↦ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j)) sp.as.length θ)
  rw [sub_add_cancel] at h3
  unfold sup
  rw [fx_add]
  linarith

lemma continuous_modelYQ (N δ : ℝ) (p : ℕ) : Continuous (modelYQ N δ p) := by
  unfold modelYQ
  fun_prop

end SQ

/-- A certificate for `g_p(λ)`, `λ ∈ lams`, by the moments of the first `hx` harmonics (as
`MGF.GPrime`): the degree `K`, the number `2^k` of nodes and the bounds `Bs`. -/
structure GPrimeQ where
  K : ℕ
  k : ℕ
  Bs : List ℤ
  deriving Repr

/-- The checks for one prime, with the nodes of `ModelL.Data.nodeXsL`. -/
def GPrimeQ.ok (lams : List ℤ) (sp : SQ) (g : GPrimeQ) : Bool :=
  g.Bs.length == lams.length && 2 ≤ g.k && g.k - 2 < Data.nodeXsL.length &&
    gOkS sp.as g.K g.k (Data.nodeDsL.getD (g.k - 2) 0) (Data.nodeXsL.getD (g.k - 2) [])
      (lams.zip g.Bs)

/-- **`g_p(λ)` for one prime, by moments**, with the factor `e^{|λ| eps}`. -/
theorem GPrimeQ.g_le {qp : QPair} (hq : qp.ok = true) {lams : List ℤ} {sp : SQ}
    (hsp : sp.ok qp = true) (hp : sp.p.Prime) {g : GPrimeQ} (hg : g.ok lams sp = true) {t : ℕ}
    (ht : t < lams.length) :
    ∫ x, Real.exp (fz (lams.getD t 0) * modelYQ qp.pr.N qp.pr.δ sp.p x)
        ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) ≤
      fz (g.Bs.getD t 0) * Real.exp (|fz (lams.getD t 0)| * fx P sp.eps) := by
  simp only [GPrimeQ.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  obtain ⟨⟨⟨hlen, hk2⟩, hkl⟩, hgok⟩ := hg
  have hnode := Data.nodesL_ok (g.k - 2) hkl
  rw [show g.k - 2 + 2 = g.k by omega] at hnode
  set b : ℕ → ℝ := fun j ↦ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) with hbdef
  have hb := SQ.coeffMem hq hsp hp
  set lam := fz (lams.getD t 0) with hlam
  have hR := SQ.modelYQ_split hq hsp hp
  rw [integral_uniform]
  have hπ := Real.pi_pos
  have hc1 : Continuous fun θ ↦ Real.exp (lam * modelYQ qp.pr.N qp.pr.δ sp.p θ) := by
    have := SQ.continuous_modelYQ qp.pr.N qp.pr.δ sp.p
    fun_prop
  have hc2 : Continuous fun θ ↦ Real.exp (lam * Yb b sp.as.length θ) := by
    have := Yb_continuous b sp.as.length
    fun_prop
  have hle : ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * modelYQ qp.pr.N qp.pr.δ sp.p θ) ≤
      ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Yb b sp.as.length θ) *
        Real.exp (|lam| * fx P sp.eps) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hc1.intervalIntegrable _ _)
      ((hc2.mul continuous_const).intervalIntegrable _ _) fun θ _ ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := hR θ
    have h2 : lam * (modelYQ qp.pr.N qp.pr.δ sp.p θ - Yb b sp.as.length θ) ≤ |lam| * fx P sp.eps :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    linarith
  rw [intervalIntegral.integral_mul_const] at hle
  have hmem : (lams.getD t 0, g.Bs.getD t 0) ∈ lams.zip g.Bs := by
    have htz : t < (lams.zip g.Bs).length := by simp [List.length_zip]; omega
    have := List.getElem_mem htz
    rw [List.getElem_zip] at this
    rwa [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ (by omega)]
  have hm := gM_leS Data.tabL_ok Data.tabL_head hnode hgok hb hmem
  have he := Real.exp_pos (|lam| * fx P sp.eps)
  calc 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * modelYQ qp.pr.N qp.pr.δ sp.p θ)
      ≤ 1 / (2 * π) * ((∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Yb b sp.as.length θ)) *
          Real.exp (|lam| * fx P sp.eps)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Yb b sp.as.length θ)) *
          Real.exp (|lam| * fx P sp.eps) := by ring
    _ ≤ fz (g.Bs.getD t 0) * Real.exp (|lam| * fx P sp.eps) :=
        mul_le_mul_of_nonneg_right hm he.le

/-! ### The product over the primes below `1000` -/

/-- `∏ B_t` over the primes with a certificate by moments, rounded up. -/
def prodMQ (t : ℕ) : List (SQ × Option GPrimeQ) → ℕ
  | [] => 2 ^ P
  | (_, some g) :: rest => mulHi P (g.Bs.getD t 0).toNat (prodMQ t rest)
  | (_, none) :: rest => prodMQ t rest

/-- `∑ B` (`pos`, for `λ > 0`: `max Y*_p ≤ B`) or `∑ sup` (`|Y*_p| ≤ sup`) over the other primes,
and the harmonics left out of the moments. -/
def supT (pos : Bool) : List (SQ × Option GPrimeQ) → ℕ
  | [] => 0
  | (sp, some _) :: rest => sp.eps + supT pos rest
  | (sp, none) :: rest => (if pos then sp.B else sp.sup) + supT pos rest

lemma prodMQ_le {t : ℕ} {lam : ℝ} {pos : Bool} {F : SQ → ℝ} :
    ∀ L : List (SQ × Option GPrimeQ), (∀ q ∈ L, 0 ≤ F q.1 ∧
      (∀ g, q.2 = some g → F q.1 ≤ fz (g.Bs.getD t 0) * Real.exp (|lam| * fx P q.1.eps)) ∧
      (q.2 = none → F q.1 ≤ Real.exp (|lam| * fx P (if pos then q.1.B else q.1.sup)))) →
      (L.map fun q ↦ F q.1).prod ≤ fx P (prodMQ t L) * Real.exp (|lam| * fx P (supT pos L))
  | [], _ => by simp [prodMQ, supT, fx]
  | (sp, some g) :: rest, hall => by
    rw [List.map_cons, List.prod_cons, prodMQ, supT]
    have hq := hall (sp, some g) (List.mem_cons_self ..)
    have ih := prodMQ_le rest fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)
    have h0 : 0 ≤ (rest.map fun q ↦ F q.1).prod :=
      List.prod_nonneg fun x hx ↦ by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        exact (hall q (List.mem_cons_of_mem _ hq')).1
    rw [fx_add, mul_add, Real.exp_add]
    have het := Real.exp_pos (|lam| * fx P sp.eps)
    have h1 : F sp ≤ fx P (g.Bs.getD t 0).toNat * Real.exp (|lam| * fx P sp.eps) :=
      (hq.2.1 g rfl).trans (mul_le_mul_of_nonneg_right (fz_le_fx_toNat' _) het.le)
    calc F sp * (rest.map fun q ↦ F q.1).prod
        ≤ (fx P (g.Bs.getD t 0).toNat * Real.exp (|lam| * fx P sp.eps)) *
            (fx P (prodMQ t rest) * Real.exp (|lam| * fx P (supT pos rest))) :=
          mul_le_mul h1 ih h0 (mul_nonneg (fx_nonneg _ _) het.le)
      _ = fx P (g.Bs.getD t 0).toNat * fx P (prodMQ t rest) *
            (Real.exp (|lam| * fx P sp.eps) * Real.exp (|lam| * fx P (supT pos rest))) := by ring
      _ ≤ fx P (mulHi P (g.Bs.getD t 0).toNat (prodMQ t rest)) *
            (Real.exp (|lam| * fx P sp.eps) * Real.exp (|lam| * fx P (supT pos rest))) :=
          mul_le_mul_of_nonneg_right (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
            (by positivity)
  | (sp, none) :: rest, hall => by
    rw [List.map_cons, List.prod_cons, prodMQ, supT, fx_add, mul_add, Real.exp_add]
    have hq := hall (sp, none) (List.mem_cons_self ..)
    have ih := prodMQ_le rest fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)
    have h0 : 0 ≤ (rest.map fun q ↦ F q.1).prod :=
      List.prod_nonneg fun x hx ↦ by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        exact (hall q (List.mem_cons_of_mem _ hq')).1
    have h1 := hq.2.2 rfl
    calc F sp * (rest.map fun q ↦ F q.1).prod
        ≤ Real.exp (|lam| * fx P (if pos then sp.B else sp.sup)) *
            (fx P (prodMQ t rest) * Real.exp (|lam| * fx P (supT pos rest))) :=
          mul_le_mul h1 ih h0 (Real.exp_pos _).le
      _ = _ := by ring

/-! ### The primes `p ≥ 1000` -/

/-- `(211/210)² ≤ k211/2^64`. -/
def k211 : ℕ := (211 ^ 2 * 2 ^ P + (210 ^ 2 - 1)) / 210 ^ 2

lemma k211_ge : ((211 : ℝ) / 210) ^ 2 ≤ fx P k211 := by
  have := fx_div_le_divNatHi (211 ^ 2 * 2 ^ P) (210 ^ 2) (by norm_num)
  rw [fx_mul_nat, fx_two_pow] at this
  unfold divNatHi at this
  unfold k211
  refine le_trans (le_of_eq ?_) this
  push_cast; ring

/-! ### The primes `P1 ≤ p < 1000`, pooled with the primes `p ≥ 1000` -/

/-- `∑ sup²` over the primes `p ≥ P1` of the list, rounded up. -/
def poolV (P1 : ℕ) : List SQ → ℕ
  | [] => 0
  | sp :: rest => (if sp.p < P1 then 0 else mulHi P sp.sup sp.sup) + poolV P1 rest

/-- `0 ≤ a*_p ≤ sup`. -/
lemma SQ.coeff_le_sup {qp : QPair} {sp : SQ} (hq : qp.ok = true) (h : sp.ok qp = true)
    (hp : sp.p.Prime) :
    0 ≤ coeffAQ qp.pr.N qp.pr.δ sp.p ∧ coeffAQ qp.pr.N qp.pr.δ sp.p ≤ fx P sp.sup := by
  obtain ⟨-, h1, -, -, -, -, -, hx1, -⟩ := SQ.ok_spec h
  have h0 := SQ.coeff_nonneg hq h (j := 1) le_rfl h1
  have hm := (SQ.as_mem hq h hp (j := 1) le_rfl hx1).2
  rw [pow_one] at h0 hm
  refine ⟨h0, hm.trans (fx_mono ?_)⟩
  unfold SQ.aH SQ.sup
  unfold SQ.hx at hx1
  cases has : sp.as with
  | nil => rw [has] at hx1; simp at hx1
  | cons a rest => simp only [List.getD_cons_zero, Nat.sub_self, sumHi]; omega

/-- `∑_{p ≥ P1} (a*_p)² ≤ poolV`. -/
lemma pool_le {qp : QPair} (hq : qp.ok = true) (P1 : ℕ) :
    ∀ l : List SQ, (∀ sp ∈ l, sp.ok qp = true ∧ sp.p.Prime) →
      ((l.filter fun sp ↦ ¬ sp.p < P1).map fun sp ↦ coeffAQ qp.pr.N qp.pr.δ sp.p ^ 2).sum ≤
        fx P (poolV P1 l)
  | [], _ => by simp [poolV, fx]
  | sp :: rest, hall => by
    have ih := pool_le hq P1 rest fun s hs ↦ hall s (List.mem_cons_of_mem _ hs)
    obtain ⟨hok, hp⟩ := hall sp (List.mem_cons_self ..)
    rw [poolV, fx_add]
    by_cases h1 : sp.p < P1
    · rw [List.filter_cons_of_neg (by simp [h1]), ite_eq_left h1]
      simpa [fx] using ih
    · rw [List.filter_cons_of_pos (by simp [h1]), ite_eq_right h1, List.map_cons, List.sum_cons]
      obtain ⟨h0, hle⟩ := SQ.coeff_le_sup hq hok hp
      have : coeffAQ qp.pr.N qp.pr.δ sp.p ^ 2 ≤ fx P (mulHi P sp.sup sp.sup) := by
        rw [sq]; exact le_mulHi h0 h0 hle hle
      linarith

/-- **The primes `p ≥ 1000`, and the primes `P1 ≤ p < 1000`** (for which `p² ≥ N`):
`∑_j √v_j ≤ τ` when `τ² ≥ ((Vb + poolV)/2)(211/210)²`. -/
theorem big_tauP (hRS : Inputs.PsiBoundRS62) {c : SCertQ} (hc : c.check = true)
    (hbig : c.bigOk = true) {P1 : ℕ} (hP1 : ∀ sp ∈ c.sm, sp.p < P1 ∨ sp.h = 1) {tau : ℕ}
    (htau : mulHi P (BigCert.halfHi (c.Vb + poolV P1 c.sm)) k211 * 2 ^ P ≤ tau * tau) :
    ∑ j ∈ Finset.range ⌈c.qp.pr.N⌉₊, Real.sqrt (modelVQ c.qp.pr.N c.qp.pr.δ
      (Finset.univ.filter fun p : primesBelow c.qp.pr.N ↦ ¬ (p.1 < 1000 ∧ p.1 < P1)) j) ≤
        fx P tau := by
  classical
  obtain ⟨hq, hsm, -⟩ := SCertQ.check_spec hc
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨-, hok, -⟩ := smallsOk_spec hsm
  set N := c.qp.pr.N
  set δ := c.qp.pr.δ
  have hV := (SCertQ.big_le hRS hc hbig).2
  -- the pooled primes
  set Fb := (primesBelow N).filter (fun p ↦ ¬ p < 1000) with hFb
  set Fp := (primesBelow N).filter (fun p ↦ p < 1000 ∧ ¬ p < P1) with hFpdef
  have hmemF : ∀ n, n ∈ (c.sm.filter fun sp ↦ ¬ sp.p < P1).map (·.p) ↔
      n ∈ c.sm.map (·.p) ∧ ¬ n < P1 := by
    intro n
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨sp, ⟨hsp, hlt⟩, rfl⟩; exact ⟨⟨sp, hsp, rfl⟩, hlt⟩
    · rintro ⟨⟨sp, hsp, rfl⟩, hlt⟩; exact ⟨sp, ⟨hsp, hlt⟩, rfl⟩
  have hFp : Fp = ((c.sm.filter fun sp ↦ ¬ sp.p < P1).map (·.p)).toFinset := by
    ext n
    rw [hFpdef, mem_filter, List.mem_toFinset, hmemF, mem_smalls hsm, primesBelow, mem_filter,
      mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h2, h3, Nat.lt_ceil.mp h1⟩, h4⟩
    · rintro ⟨⟨h2, h3, h1⟩, h4⟩; exact ⟨⟨Nat.lt_ceil.mpr h1, h2⟩, h3, h4⟩
  have hnd : ((c.sm.filter fun sp ↦ ¬ sp.p < P1).map (·.p)).Nodup :=
    (nodup_smalls hsm).sublist ((List.filter_sublist).map _)
  have hpool : ∑ p ∈ Fp, coeffAQ N δ p ^ 2 ≤ fx P (poolV P1 c.sm) := by
    rw [hFp, List.sum_toFinset _ hnd, List.map_map]
    exact pool_le hq P1 c.sm fun sp hsp ↦
      ⟨hok sp hsp, ((mem_smalls hsm sp.p).mp (List.mem_map_of_mem hsp)).1⟩
  set V1 := fx P (BigCert.halfHi (c.Vb + poolV P1 c.sm)) with hV1
  have hb0 : 0 ≤ ∑ p ∈ Fb, coeffAQ N δ p ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp0 : 0 ≤ ∑ p ∈ Fp, coeffAQ N δ p ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV1' : 1 / 2 * (∑ p ∈ Fb, coeffAQ N δ p ^ 2 + ∑ p ∈ Fp, coeffAQ N δ p ^ 2) ≤ V1 := by
    have := BigCert.fx_half_le (c.Vb + poolV P1 c.sm)
    rw [fx_add] at this
    linarith
  have hVb : 1 / 2 * ∑ p ∈ Fb, coeffAQ N δ p ^ 2 ≤ V1 := by linarith
  have hdisj : Disjoint Fb Fp := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2.1
  have hV10 : 0 ≤ V1 := fx_nonneg _ _
  set r : ℝ := (1000 : ℝ) ^ (-(7 / 8) : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r ≤ 1 / 421 := rpow_neg78_le le_rfl
  have hr2 : (1000 : ℝ) ^ (-(7 / 4) : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  -- each term
  have hterm : ∀ j, Real.sqrt (modelVQ N δ
      (Finset.univ.filter fun p : primesBelow N ↦ ¬ (p.1 < 1000 ∧ p.1 < P1)) j) ≤
      if j = 0 then 0 else if j = 1 then Real.sqrt V1 else 2 * r ^ (j - 1) * Real.sqrt V1 := by
    intro j
    have hmv : modelVQ N δ (Finset.univ.filter fun p : primesBelow N ↦ ¬ (p.1 < 1000 ∧ p.1 < P1))
        j = 1 / 2 * ∑ m ∈ (primesBelow N).filter
          (fun m ↦ ¬ (m < 1000 ∧ m < P1) ∧ j ∈ powersBelow N m), coeffAQ N δ (m ^ j) ^ 2 := by
      unfold modelVQ
      congr 1
      rw [Finset.filter_filter]
      exact sum_subtype_filter (N := N) (fun m ↦ ¬ (m < 1000 ∧ m < P1) ∧ j ∈ powersBelow N m)
        (fun m ↦ coeffAQ N δ (m ^ j) ^ 2)
    rw [hmv]
    split_ifs with h0 h1
    · have : (primesBelow N).filter
          (fun m ↦ ¬ (m < 1000 ∧ m < P1) ∧ j ∈ powersBelow N m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        rw [mem_filter, powersBelow, mem_filter] at hm
        omega
      rw [this, sum_empty, mul_zero, Real.sqrt_zero]
    · subst h1
      simp only [pow_one]
      refine Real.sqrt_le_sqrt (le_trans ?_ hV1')
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Finset.sum_union hdisj]
      refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun p _ _ ↦ sq_nonneg _
      rw [mem_filter] at hm
      rw [mem_union, hFb, hFpdef, mem_filter, mem_filter]
      by_cases h1000 : m < 1000
      · exact Or.inr ⟨hm.1, h1000, fun h ↦ hm.2.1 ⟨h1000, h⟩⟩
      · exact Or.inl ⟨hm.1, h1000⟩
    · have hj : 2 ≤ j := by omega
      have hsub2 : (primesBelow N).filter (fun m ↦ ¬ (m < 1000 ∧ m < P1) ∧ j ∈ powersBelow N m) ⊆
          (primesBelow N).filter (fun m ↦ ¬ m < 1000 ∧ j ∈ powersBelow N m) := by
        intro m hm
        rw [mem_filter] at hm ⊢
        refine ⟨hm.1, fun hm1000 ↦ ?_, hm.2.2⟩
        have hmP1 : ¬ m < P1 := fun h ↦ hm.2.1 ⟨hm1000, h⟩
        have hmp := mem_filter.mp hm.1
        have hmem : m ∈ c.sm.map (·.p) :=
          (mem_smalls hsm m).mpr ⟨hmp.2, hm1000, Nat.lt_ceil.mp (mem_range.mp hmp.1)⟩
        obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hmem
        have hh1 : sp.h = 1 := (hP1 sp hsp).resolve_left hmP1
        have hj' := hm.2.2
        rw [SQ.powersBelow_eq (hok sp hsp), hh1, mem_Icc] at hj'
        omega
      have hsub : (primesBelow N).filter (fun m ↦ ¬ m < 1000 ∧ j ∈ powersBelow N m) ⊆ Fb :=
        fun m hm ↦ by
          rw [mem_filter] at hm; rw [hFb, mem_filter]; exact ⟨hm.1, hm.2.1⟩
      have hle : 1 / 2 * ∑ m ∈ (primesBelow N).filter (fun m ↦ ¬ m < 1000 ∧ j ∈ powersBelow N m),
          coeffAQ N δ (m ^ j) ^ 2 ≤ (2 * r ^ (j - 1)) ^ 2 * V1 := by
        have hterm' : ∀ m ∈ (primesBelow N).filter (fun m ↦ ¬ m < 1000 ∧ j ∈ powersBelow N m),
            coeffAQ N δ (m ^ j) ^ 2 ≤ (2 * r ^ (j - 1)) ^ 2 * coeffAQ N δ m ^ 2 := by
          intro m hm
          rw [mem_filter] at hm
          obtain ⟨hmb, hm1000, hmj⟩ := hm
          have hmp := (mem_filter.mp hmb).2
          rw [powersBelow, mem_filter] at hmj
          have hmjN : ((m ^ j : ℕ) : ℝ) < N := by push_cast; exact hmj.2.2
          have := (coeffAQ_pow_sq_le hN hδ hmp (by omega) (by omega) hmjN).2
          rw [hr2, ← pow_mul] at this
          calc coeffAQ N δ (m ^ j) ^ 2 ≤ 4 * r ^ (2 * (j - 1)) * coeffAQ N δ m ^ 2 := this
            _ = (2 * r ^ (j - 1)) ^ 2 * coeffAQ N δ m ^ 2 := by ring
        calc 1 / 2 * ∑ m ∈ (primesBelow N).filter (fun m ↦ ¬ m < 1000 ∧ j ∈ powersBelow N m),
              coeffAQ N δ (m ^ j) ^ 2
            ≤ 1 / 2 * ∑ m ∈ (primesBelow N).filter (fun m ↦ ¬ m < 1000 ∧ j ∈ powersBelow N m),
                (2 * r ^ (j - 1)) ^ 2 * coeffAQ N δ m ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum hterm') (by norm_num)
          _ = (2 * r ^ (j - 1)) ^ 2 * (1 / 2 * ∑ m ∈ (primesBelow N).filter
                (fun m ↦ ¬ m < 1000 ∧ j ∈ powersBelow N m), coeffAQ N δ m ^ 2) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (2 * r ^ (j - 1)) ^ 2 * V1 := by
              refine mul_le_mul_of_nonneg_left (le_trans ?_ hVb) (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
                fun p hp _ ↦ sq_nonneg _) (by norm_num)
      have hle2 : 1 / 2 * ∑ m ∈ (primesBelow N).filter
          (fun m ↦ ¬ (m < 1000 ∧ m < P1) ∧ j ∈ powersBelow N m), coeffAQ N δ (m ^ j) ^ 2 ≤
          (2 * r ^ (j - 1)) ^ 2 * V1 :=
        le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub2
          fun _ _ _ ↦ sq_nonneg _) (by norm_num)) hle
      calc Real.sqrt (1 / 2 * ∑ m ∈ (primesBelow N).filter
            (fun m ↦ ¬ (m < 1000 ∧ m < P1) ∧ j ∈ powersBelow N m), coeffAQ N δ (m ^ j) ^ 2)
          ≤ Real.sqrt ((2 * r ^ (j - 1)) ^ 2 * V1) := Real.sqrt_le_sqrt hle2
        _ = 2 * r ^ (j - 1) * Real.sqrt V1 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- the sum over `j`
  set cc : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else if j = 1 then Real.sqrt V1 else 2 * r ^ (j - 1) * Real.sqrt V1 with hcc
  have hs0 := Real.sqrt_nonneg V1
  have hcc0 : ∀ j, 0 ≤ cc j := fun j ↦ by
    simp only [hcc]; split_ifs <;> positivity
  have hgeo : ∀ M : ℕ, ∑ j ∈ Finset.range M, cc j ≤ 211 / 210 * Real.sqrt V1 := by
    intro M
    have hr1' : r < 1 := by linarith
    have hgs : ∑ k ∈ Finset.range M, r ^ k ≤ 1 / (1 - r) := by
      have := geom_sum_Ico_le_of_lt_one hr0 hr1' (m := 0) (n := M)
      rw [pow_zero] at this
      rwa [Finset.range_eq_Ico]
    calc ∑ j ∈ Finset.range M, cc j ≤ ∑ j ∈ Finset.range (M + 2), cc j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            fun j _ _ ↦ hcc0 j
      _ = ∑ j ∈ Finset.range 2, cc j + ∑ j ∈ Finset.Ico 2 (M + 2), cc j :=
          (Finset.sum_range_add_sum_Ico _ (by omega)).symm
      _ = Real.sqrt V1 + ∑ k ∈ Finset.range M, 2 * r ^ (k + 1) * Real.sqrt V1 := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          congr 1
          · simp [hcc, Finset.sum_range_succ]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [hcc]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), show 2 + k - 1 = k + 1 by omega]
      _ = Real.sqrt V1 + 2 * r * Real.sqrt V1 * ∑ k ∈ Finset.range M, r ^ k := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ ≤ Real.sqrt V1 + 2 * r * Real.sqrt V1 * (1 / (1 - r)) := by
          gcongr
      _ ≤ 211 / 210 * Real.sqrt V1 := by
          have h1 : 2 * r * (1 / (1 - r)) ≤ 1 / 210 := by
            rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          nlinarith
  calc ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelVQ N δ
        (Finset.univ.filter fun p : primesBelow N ↦ ¬ (p.1 < 1000 ∧ p.1 < P1)) j)
      ≤ ∑ j ∈ Finset.range ⌈N⌉₊, cc j := Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ 211 / 210 * Real.sqrt V1 := hgeo _
    _ ≤ fx P tau := by
        have h1 : V1 * ((211 : ℝ) / 210) ^ 2 ≤
            fx P (mulHi P (BigCert.halfHi (c.Vb + poolV P1 c.sm)) k211) :=
          le_mulHi hV10 (by positivity) le_rfl k211_ge
        have h2 := sqrt_fx_le htau
        have h3 : Real.sqrt (V1 * ((211 : ℝ) / 210) ^ 2) = 211 / 210 * Real.sqrt V1 := by
          rw [Real.sqrt_mul hV10, Real.sqrt_sq (by norm_num), mul_comm]
        rw [← h3]
        exact (Real.sqrt_le_sqrt h1).trans h2

/-! ### The certificate for `G*(λ)` -/

/-- A bound `G*(λ_t) ≤ e^{lg_t}` for the `λ_t = lams_t/2^64`: for each prime `p < P1` below `1000`
(in the order of the certificate), moments or (`none`) the bound `e^{λ B}` (`λ > 0`) or
`e^{|λ| sup}`; for the primes
`p ≥ 1000` and the primes `P1 ≤ p < 1000` (which must have `p² ≥ N`), Lemma 3.4 (i) with
`∑_j √v_j ≤ τ`. `lgA_t` bounds the logarithm of the product of the moments' bounds. The entries of
`gs` for the primes `p ≥ P1` are not used. -/
structure GItemQ where
  lams : List ℤ
  P1 : ℕ
  gs : List (Option GPrimeQ)
  tau : ℕ
  lgAs : List ℤ
  lgs : List ℤ
  deriving Repr

/-- The check of one prime by moments. -/
def primeOkQ (lams : List ℤ) (q : SQ × Option GPrimeQ) : Bool :=
  match q.2 with
  | some g => g.ok lams q.1
  | none => true

namespace GItemQ

/-- The primes `p < P1`, with their certificates. -/
def small (c : SCertQ) (g : GItemQ) : List (SQ × Option GPrimeQ) :=
  (c.sm.zip g.gs).filter fun q ↦ q.1.p < g.P1

/-- The checks of the primes by moments; they can be split among kernel calls. -/
def okPrimes (c : SCertQ) (g : GItemQ) : Bool := (c.sm.zip g.gs).all (primeOkQ g.lams)

/-- The other checks. -/
def okTop (c : SCertQ) (g : GItemQ) : Bool :=
  c.bigOk && g.gs.length == c.sm.length &&
    c.sm.all (fun sp ↦ decide (sp.p < g.P1) || sp.h == 1) &&
    mulHi P (BigCert.halfHi (c.Vb + poolV g.P1 c.sm)) k211 * 2 ^ P ≤ g.tau * g.tau &&
    g.lgAs.length == g.lams.length && g.lgs.length == g.lams.length &&
    (List.range g.lams.length).all fun t ↦
      decide (prodMQ t (g.small c) ≤ expLo (g.lgAs.getD t 0)) &&
        decide (g.lgAs.getD t 0 + ((mulHi P (g.lams.getD t 0).natAbs
          (supT (decide (0 < g.lams.getD t 0)) (g.small c)) +
          BigCert.halfHi (mulHi P (mulHi P (g.lams.getD t 0).natAbs (g.lams.getD t 0).natAbs)
            (mulHi P g.tau g.tau)) : ℕ) : ℤ) ≤ g.lgs.getD t 0)

/-- **`G*(λ_t) ≤ e^{lg_t}`.** -/
theorem sound (hσ : lemma_3_4_i_qrh) (hRS : Inputs.PsiBoundRS62) {c : SCertQ}
    (hc : c.check = true) {g : GItemQ} (hg : g.okTop c = true) (hgp : g.okPrimes c = true) {t : ℕ}
    (ht : t < g.lams.length) :
    modelGQ c.qp.pr.N c.qp.pr.δ (fz (g.lams.getD t 0)) ≤ Real.exp (fz (g.lgs.getD t 0)) := by
  classical
  simp only [okTop, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hg
  obtain ⟨⟨⟨⟨⟨⟨hbig, hlen⟩, hP1⟩, htau⟩, -⟩, -⟩, hall⟩ := hg
  obtain ⟨hprod, hlg⟩ := hall t ht
  simp only [okPrimes, List.all_eq_true] at hgp
  obtain ⟨hq, hsm, -⟩ := SCertQ.check_spec hc
  set N := c.qp.pr.N with hNdef
  set δ := c.qp.pr.δ
  have hN1 := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hlp, hok, -⟩ := smallsOk_spec hsm
  set lam := fz (g.lams.getD t 0) with hlam
  have habs : |lam| = fx P (g.lams.getD t 0).natAbs := by
    rw [hlam, fz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P), fx]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  set μ := volume[|Set.Ioc (0 : ℝ) (2 * π)]
  set H : ℕ → ℝ := fun m ↦ ∫ x, Real.exp (lam * modelYQ N δ m x) ∂μ with hH
  -- independence
  have hG : modelGQ N δ lam = ∏ p : primesBelow N, H p.1 := by
    rw [modelGQ, ← expect_prod N Finset.univ (fun p x ↦ Real.exp (lam * modelYQ N δ p x))]
    congr 1; funext θ
    rw [modelXQ, Finset.mul_sum, Real.exp_sum]
  set S1 : Finset (primesBelow N) := Finset.univ.filter fun p ↦ p.1 < 1000 ∧ p.1 < g.P1
  set Q : Finset (primesBelow N) := Finset.univ.filter fun p ↦ ¬ (p.1 < 1000 ∧ p.1 < g.P1)
  have hsplit : ∏ p : primesBelow N, H p.1 = (∏ p ∈ S1, H p.1) * ∏ p ∈ Q, H p.1 :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hH0 : ∀ m, 0 ≤ H m := fun m ↦ integral_nonneg fun x ↦ (Real.exp_pos _).le
  -- the primes `p ≥ 1000` and `P1 ≤ p < 1000`
  have hQ : ∏ p ∈ Q, H p.1 ≤ Real.exp (lam ^ 2 / 2 * fx P g.tau ^ 2) := by
    have h1 : ∏ p ∈ Q, H p.1 ≤ Real.exp (lam ^ 2 / 2 *
        (∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelVQ N δ Q j)) ^ 2) := by
      rw [← expect_prod]
      refine le_of_eq_of_le ?_ ((hσ N δ hN1 hδ).1 Q lam)
      congr 1; funext θ
      rw [Finset.mul_sum, Real.exp_sum]
    have hτ := big_tauP hRS hc hbig hP1 htau
    have hτ0 : 0 ≤ ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (modelVQ N δ Q j) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hτ0 hτ 2) (by positivity)))
  -- the primes `p < P1` below `1000`, as a product over the list
  have hzip : (c.sm.zip g.gs).map Prod.fst = c.sm := List.map_fst_zip (by omega)
  have hzp : (c.sm.zip g.gs).map (·.1.p) = c.sm.map (·.p) := by
    conv_rhs => rw [← hzip]
    rw [List.map_map]; rfl
  have hnd : ((g.small c).map (·.1.p)).Nodup := by
    have hs := (List.filter_sublist (p := fun q : SQ × Option GPrimeQ ↦ decide (q.1.p < g.P1))
      (l := c.sm.zip g.gs)).map (·.1.p)
    rw [hzp] at hs
    exact (nodup_smalls hsm).sublist hs
  have hmemS : ∀ n, n ∈ (g.small c).map (·.1.p) ↔ n ∈ c.sm.map (·.p) ∧ n < g.P1 := by
    intro n
    rw [← hzp]
    simp only [small, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨q, ⟨hq', hlt⟩, rfl⟩; exact ⟨⟨q, hq', rfl⟩, hlt⟩
    · rintro ⟨⟨q, hq', rfl⟩, hlt⟩; exact ⟨q, ⟨hq', hlt⟩, rfl⟩
  have hset : (primesBelow N).filter (fun m ↦ m < 1000 ∧ m < g.P1) =
      ((g.small c).map (·.1.p)).toFinset := by
    ext n
    rw [mem_filter, List.mem_toFinset, hmemS, mem_smalls hsm, primesBelow, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h2, h3, Nat.lt_ceil.mp h1⟩, h4⟩
    · rintro ⟨⟨h2, h3, h1⟩, h4⟩; exact ⟨⟨Nat.lt_ceil.mpr h1, h2⟩, h3, h4⟩
  have hS1eq : ∏ p ∈ S1, H p.1 = ((g.small c).map fun q ↦ H q.1.p).prod := by
    rw [prod_subtype_filter (N := N) (fun m ↦ m < 1000 ∧ m < g.P1) H, hset,
      List.prod_toFinset _ hnd, List.map_map]
    rfl
  set pos := decide (0 < g.lams.getD t 0) with hpos
  have hS1 : ∏ p ∈ S1, H p.1 ≤
      fx P (prodMQ t (g.small c)) * Real.exp (|lam| * fx P (supT pos (g.small c))) := by
    rw [hS1eq]
    refine prodMQ_le (F := fun sp ↦ H sp.p) (g.small c) fun q hqs ↦ ?_
    have hqz : q ∈ c.sm.zip g.gs := (List.mem_filter.mp hqs).1
    have hq1 : q.1 ∈ c.sm := (List.of_mem_zip hqz).1
    have hp := ((mem_smalls hsm q.1.p).mp (List.mem_map_of_mem hq1)).1
    refine ⟨hH0 _, fun gp hgq ↦ ?_, fun hgq ↦ ?_⟩
    · have hok' := hgp q hqz
      simp only [primeOkQ, hgq] at hok'
      exact GPrimeQ.g_le hq (hok q.1 hq1) hp hok' ht
    · by_cases hl : 0 < g.lams.getD t 0
      · -- `λ > 0`: `λ Y*_p ≤ λ B`
        have hpos' : pos = true := by rw [hpos]; exact decide_eq_true hl
        rw [hpos', ite_eq_left rfl]
        have hlam0 : 0 < lam := by
          rw [hlam, fz]; exact div_pos (by exact_mod_cast hl) (by positivity)
        rw [abs_of_pos hlam0]
        have hle : ∀ x, Real.exp (lam * modelYQ N δ q.1.p x) ≤ Real.exp (lam * fx P q.1.B) :=
          fun x ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (SQ.modelYQ_le hq (hok q.1 hq1) hp x) hlam0.le)
        calc ∫ x, Real.exp (lam * modelYQ N δ q.1.p x) ∂μ
            ≤ ∫ _x, Real.exp (lam * fx P q.1.B) ∂μ :=
              MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
                (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall hle)
          _ = Real.exp (lam * fx P q.1.B) := by simp [μ]
      · have hpos' : pos = false := by rw [hpos]; exact decide_eq_false hl
        rw [hpos', ite_eq_right (by simp)]
        exact integral_exp_le (SQ.abs_modelYQ_le hq (hok q.1 hq1) hp) lam
  -- assembly
  rw [hG, hsplit]
  have hprod' : fx P (prodMQ t (g.small c)) ≤ Real.exp (fz (g.lgAs.getD t 0)) :=
    (fx_mono hprod).trans (expLo_spec _)
  have hS1' : ∏ p ∈ S1, H p.1 ≤ Real.exp (fz (g.lgAs.getD t 0)) *
      Real.exp (|lam| * fx P (supT pos (g.small c))) :=
    hS1.trans (mul_le_mul_of_nonneg_right hprod' (Real.exp_pos _).le)
  refine (mul_le_mul hS1' hQ (Finset.prod_nonneg fun p _ ↦ hH0 _) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  -- fixed point
  set S := supT pos (g.small c)
  set L := (g.lams.getD t 0).natAbs
  set τ := g.tau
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

end GItemQ

/-! ### The model bounds of a pair -/

/-- **The model bounds of a pair**: `G*(±1)`, `G*(±λ)`, `λ = lamn/2^64`, and `σ̃*`. -/
theorem pair_soundQ (hσ : lemma_3_4_i_qrh) (hRS : Inputs.PsiBoundRS62) {c : SCertQ}
    (hc : c.check = true) {s : SigQ} (hs : s.check c = true) {lamn : ℕ} {g1 g2 : GItemQ}
    (hl1 : g1.lams = [2 ^ P, -2 ^ P]) (hl2 : g2.lams = [(lamn : ℤ), -(lamn : ℤ)])
    (h1 : g1.okTop c = true) (h1p : g1.okPrimes c = true)
    (h2 : g2.okTop c = true) (h2p : g2.okPrimes c = true) :
    modelGQ c.qp.pr.N c.qp.pr.δ 1 ≤ Real.exp (fz (g1.lgs.getD 0 0)) ∧
      modelGQ c.qp.pr.N c.qp.pr.δ (-1) ≤ Real.exp (fz (g1.lgs.getD 1 0)) ∧
      modelGQ c.qp.pr.N c.qp.pr.δ (fx P lamn) ≤ Real.exp (fz (g2.lgs.getD 0 0)) ∧
      modelGQ c.qp.pr.N c.qp.pr.δ (-fx P lamn) ≤ Real.exp (fz (g2.lgs.getD 1 0)) ∧
      modelSigmaQ c.qp.pr.N c.qp.pr.δ ≤ fx P s.ts.sum := by
  have a1 := GItemQ.sound hσ hRS hc h1 h1p (t := 0) (by rw [hl1]; simp)
  have a2 := GItemQ.sound hσ hRS hc h1 h1p (t := 1) (by rw [hl1]; simp)
  have a3 := GItemQ.sound hσ hRS hc h2 h2p (t := 0) (by rw [hl2]; simp)
  have a4 := GItemQ.sound hσ hRS hc h2 h2p (t := 1) (by rw [hl2]; simp)
  rw [hl1] at a1 a2
  rw [hl2] at a3 a4
  simp only [List.getD_cons_zero, List.getD_cons_succ, fz_neg, fz_two_pow', fz_natCast] at a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4, SigQ.sound hRS hc hs⟩

end MertensNote.QRHNum
