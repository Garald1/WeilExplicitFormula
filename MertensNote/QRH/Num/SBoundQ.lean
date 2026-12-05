/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.TailQ

/-!
# `max X* ≤ S` for a pair (QRH)

`X* = ∑_{p<N} Y*_p(θ_p)`. For `p < 1000`, `max Y*_p ≤ B_p` (`SQ.modelYQ_le`). For `p ≥ 1000`,
`a*_{p^j} ≤ 2 p^{-7(j-1)/8} a*_p` (`coeffAQ_pow_le`): in particular `a*_p ≥ 4 a*_{p²}`, so that
`max(-a*_p cos θ - a*_{p²} cos 2θ) = a*_p - a*_{p²} ≤ a*_p`, and the harmonics `j ≥ 3` add at most
`2p^{-7/4}/(1 - p^{-7/8}) < 1.2·10^{-5}` times `a*_p`: `max Y*_p ≤ (1 + 1.2·10^{-5}) a*_p`
(`modelYQ_big_le`). The sum of `a*_p` over `1000 ≤ p < N` is bounded by the bins up to `Y`
(`BinsQ.sound`) and, beyond `Y`, by the next table bins when `N` lies in them (`up = part`) or by
Lemma 3.4 (iii) (`up = tail`, `tail_S_le`). `SCertQ.sound` is the result.
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval
  MertensNote.PrimeTable Finset Real

/-! ### The harmonics of the primes `p ≥ 1000` -/

/-- `w(y) ≥ 1/(2y^{7/8})` for `y ≥ 1`. -/
lemma wq_ge {y : ℝ} (hy : 1 ≤ y) : 1 / (2 * y ^ (7 / 8 : ℝ)) ≤ wq y := by
  unfold wq
  have hy0 : 0 < y := by linarith
  have h1 : y ^ (1 / 8 : ℝ) ≤ y ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **`a*_{p^j} ≤ 2 p^{-7(j-1)/8} a*_p`** for `p^j < N`. -/
theorem coeffAQ_pow_le {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hpj : ((p ^ j : ℕ) : ℝ) < N) :
    coeffAQ N δ (p ^ j) ≤ 2 * (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) * coeffAQ N δ p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpp : (p : ℝ) ≤ ((p ^ j : ℕ) : ℝ) := by
    push_cast; exact le_self_pow₀ hp1.le (by omega)
  have e1 := coeffAQ_prime_pow (N := N) (δ := δ) hp hj
  have e0 := coeffAQ_prime_pow (N := N) (δ := δ) hp (j := 1) le_rfl
  rw [pow_one] at e0
  rw [e1, e0]
  have hI : Isum N δ ((p ^ j : ℕ) : ℝ) ≤ Isum N δ p :=
    antitoneOn_Isum hN hδ ⟨hp1, by linarith⟩ ⟨by linarith, hpj.le⟩ hpp
  have hI0 : 0 ≤ Isum N δ ((p ^ j : ℕ) : ℝ) := Isum_nonneg hN hδ (by linarith) hpj.le
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  -- `w(p^j) ≤ p^{-7j/8} = p^{-7(j-1)/8} p^{-7/8} ≤ 2 p^{-7(j-1)/8} w(p)`
  have hw1 : wq ((p ^ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (-(7 / 8) * (j : ℝ)) := by
    refine (wq_le (by linarith)).trans (le_of_eq ?_)
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; ring_nf
  have hw2 : (p : ℝ) ^ (-(7 / 8) * (j : ℝ)) ≤ 2 * (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) * wq p := by
    have hwp := wq_ge hp1.le
    have e : (p : ℝ) ^ (-(7 / 8) * (j : ℝ)) =
        (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) * (2 * (1 / (2 * (p : ℝ) ^ (7 / 8 : ℝ)))) := by
      rw [show -(7 / 8) * (j : ℝ) = -(7 / 8) * (j - 1 : ℝ) + -(7 / 8) by ring,
        Real.rpow_add hp0, Real.rpow_neg hp0.le]
      field_simp
    rw [e]
    have hq0 : 0 ≤ (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) := Real.rpow_nonneg hp0.le _
    nlinarith
  have hwj0 := wq_nonneg (Nat.cast_nonneg (p ^ j))
  calc Real.log p * (weightI N δ ((p ^ j : ℕ) : ℝ) + weightI N (δ + 3 / 4) ((p ^ j : ℕ) : ℝ)) *
        wq ((p ^ j : ℕ) : ℝ)
      = Real.log p * Isum N δ ((p ^ j : ℕ) : ℝ) * wq ((p ^ j : ℕ) : ℝ) := rfl
    _ ≤ Real.log p * Isum N δ p * (2 * (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) * wq p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hI hlog0) (hw1.trans hw2) hwj0
          (mul_nonneg hlog0 (hI0.trans hI))
    _ = 2 * (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) *
        (Real.log p * (weightI N δ (p : ℝ) + weightI N (δ + 3 / 4) (p : ℝ)) * wq p) := by
        unfold Isum; ring

/-- `∑_{2 < j ≤ M} q^{j-1} ≤ q²/(1 - q)`. -/
lemma geom_shift_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ j ∈ Ioc 2 M, q ^ (j - 1) ≤ q ^ 2 / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rw [Finset.Ioc_eq_empty (by omega), sum_empty, zero_mul]; positivity
  · have key : ∀ m, (∑ j ∈ Ioc 2 (m + 2), q ^ (j - 1)) * (1 - q) = q ^ 2 - q ^ (m + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show m + 1 + 2 = (m + 2) + 1 by ring, Finset.sum_Ioc_succ_top (by omega), add_mul, ih,
          show m + 2 + 1 - 1 = m + 2 by omega]
        ring
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
    rw [key]
    have := pow_nonneg hq0 (m + 2)
    linarith

/-- `1000^{7/8} ≥ 421`. -/
lemma rpow_1000 : (421 : ℝ) ≤ (1000 : ℝ) ^ (7 / 8 : ℝ) := by
  have h : ((1000 : ℝ) ^ (7 / 8 : ℝ)) ^ 8 = 1000 ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra hc
  push Not at hc
  have : ((1000 : ℝ) ^ (7 / 8 : ℝ)) ^ 8 < 421 ^ 8 :=
    pow_lt_pow_left₀ hc (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  rw [h] at this; norm_num at this

/-- For `p ≥ 1000`: `p^{-7/8} ≤ 1/421`. -/
lemma rpow_neg78_le {p : ℝ} (hp : 1000 ≤ p) : p ^ (-(7 / 8) : ℝ) ≤ 1 / 421 := by
  rw [Real.rpow_neg (by linarith), ← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (rpow_1000.trans (Real.rpow_le_rpow (by norm_num) hp (by norm_num)))

/-- **`max Y*_p ≤ (1 + 1.2·10^{-5}) a*_p`** for a prime `1000 ≤ p < N`. -/
theorem modelYQ_big_le {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) {p : ℕ} (hp : p.Prime)
    (hp1000 : 1000 ≤ p) (hpN : (p : ℝ) < N) (θ : ℝ) :
    modelYQ N δ p θ ≤ (1 + 0.000012) * coeffAQ N δ p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1000' : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
  set s := powersBelow N p with hs
  set b : ℕ → ℝ := fun j ↦ coeffAQ N δ (p ^ j) with hb
  have hb0 : ∀ j ∈ s, 0 ≤ b j := fun j hj ↦ by
    have hj' := (mem_filter.mp hj).2
    simp only [hb]
    rw [coeffAQ_prime_pow hp hj'.1]
    exact mul_nonneg (mul_nonneg (Real.log_nonneg (by linarith))
      (Isum_nonneg hN hδ (by positivity) (by push_cast; exact hj'.2.le))) (wq_nonneg (by positivity))
  have hbj : ∀ j ∈ s, b j ≤ 2 * (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) * b 1 := fun j hj ↦ by
    have hj' := (mem_filter.mp hj).2
    simp only [hb, pow_one]
    exact coeffAQ_pow_le hN hδ hp hj'.1 (by push_cast; exact hj'.2)
  have h1s : 1 ∈ s := by
    simp only [hs, powersBelow, mem_filter, mem_range, pow_one]
    have h1p : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    exact ⟨Nat.lt_ceil.mpr (by norm_num; linarith), le_rfl, hpN⟩
  have hb1 : 0 ≤ b 1 := hb0 1 h1s
  -- split off `j = 1` and `j = 2`
  have hY : modelYQ N δ p θ = -(b 1 * Real.cos (1 * θ)) +
      ((if 2 ∈ s then -(b 2 * Real.cos (2 * θ)) else 0) +
        -∑ j ∈ s.filter (fun j ↦ 3 ≤ j), b j * Real.cos (j * θ)) := by
    have hsplit : s = insert 1 ((s.filter (fun j ↦ j = 2)) ∪ s.filter (fun j ↦ 3 ≤ j)) := by
      ext j
      simp only [mem_insert, mem_union, mem_filter]
      constructor
      · intro hj
        have := (mem_filter.mp hj).2.1
        rcases Nat.lt_or_ge j 3 with h3 | h3
        · rcases Nat.lt_or_ge j 2 with h2 | h2
          · left; omega
          · right; left; exact ⟨hj, by omega⟩
        · right; right; exact ⟨hj, h3⟩
      · rintro (rfl | ⟨hj, -⟩ | ⟨hj, -⟩) <;> assumption
    have h1n : 1 ∉ (s.filter (fun j ↦ j = 2)) ∪ s.filter (fun j ↦ 3 ≤ j) := by simp
    have hdisj : Disjoint (s.filter (fun j ↦ j = 2)) (s.filter (fun j ↦ 3 ≤ j)) := by
      rw [disjoint_filter]; intro j _ h2 h3; omega
    rw [modelYQ, ← hs]
    conv_lhs => rw [hsplit]
    rw [sum_insert h1n, sum_union hdisj]
    have h2 : ∑ j ∈ s.filter (fun j ↦ j = 2), b j * Real.cos (j * θ) =
        if 2 ∈ s then b 2 * Real.cos (2 * θ) else 0 := by
      split_ifs with h
      · rw [show s.filter (fun j ↦ j = 2) = {2} by
          ext j; simp only [mem_filter, mem_singleton]; constructor
          · exact fun h' ↦ h'.2
          · rintro rfl; exact ⟨h, rfl⟩]
        simp
      · rw [show s.filter (fun j ↦ j = 2) = ∅ by
          ext j; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro hj rfl; exact h hj]
        simp
    simp only [hb] at h2 ⊢
    rw [h2]
    push_cast
    split_ifs <;> ring
  rw [hY]
  -- the first two harmonics: at most `b₁`
  have hc1 := Real.neg_one_le_cos θ
  have hc2 := Real.cos_le_one θ
  have h12 : -(b 1 * Real.cos (1 * θ)) + (if 2 ∈ s then -(b 2 * Real.cos (2 * θ)) else 0) ≤ b 1 := by
    rw [one_mul]
    split_ifs with h2
    · have hb2 := hb0 2 h2
      have h4 : 4 * b 2 ≤ b 1 := by
        have := hbj 2 h2
        have hr : (p : ℝ) ^ (-(7 / 8) * ((2 : ℕ) - 1 : ℝ)) ≤ 1 / 421 := by
          norm_num; exact rpow_neg78_le hp1000'
        nlinarith
      rw [Real.cos_two_mul]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + Real.cos θ)
        (by nlinarith : 0 ≤ b 1 - 2 * b 2 * (1 - Real.cos θ))]
    · nlinarith
  -- the harmonics `j ≥ 3`
  have h3 : -∑ j ∈ s.filter (fun j ↦ 3 ≤ j), b j * Real.cos (j * θ) ≤ 0.000012 * b 1 := by
    have hq := rpow_neg78_le hp1000'
    set q := (p : ℝ) ^ (-(7 / 8) : ℝ) with hqdef
    have hq0 : 0 ≤ q := Real.rpow_nonneg hp0.le _
    have hbound : ∀ j ∈ s.filter (fun j ↦ 3 ≤ j), b j ≤ 2 * b 1 * q ^ (j - 1) := fun j hj ↦ by
      have hj' := mem_filter.mp hj
      have := hbj j hj'.1
      have e : (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) = q ^ (j - 1) := by
        rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at this; linarith
    calc -∑ j ∈ s.filter (fun j ↦ 3 ≤ j), b j * Real.cos (j * θ)
        ≤ ∑ j ∈ s.filter (fun j ↦ 3 ≤ j), b j := by
          rw [← sum_neg_distrib]
          refine sum_le_sum fun j hj ↦ ?_
          have := hb0 j (mem_filter.mp hj).1
          nlinarith [Real.neg_one_le_cos (j * θ), Real.cos_le_one (j * θ)]
      _ ≤ ∑ j ∈ s.filter (fun j ↦ 3 ≤ j), 2 * b 1 * q ^ (j - 1) := sum_le_sum hbound
      _ = 2 * b 1 * ∑ j ∈ s.filter (fun j ↦ 3 ≤ j), q ^ (j - 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * b 1 * ∑ j ∈ Ioc 2 ⌈N⌉₊, q ^ (j - 1) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
            (fun j _ _ ↦ pow_nonneg hq0 _)) (by positivity)
          have hj' := mem_filter.mp hj
          have := (mem_filter.mp hj'.1).1
          rw [mem_range] at this
          rw [mem_Ioc]; omega
      _ ≤ 2 * b 1 * (q ^ 2 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (geom_shift_le hq0 (by linarith) _) (by positivity)
      _ ≤ 0.000012 * b 1 := by
          have h1 : q ^ 2 / (1 - q) ≤ (1 / 421) ^ 2 / (1 - 1 / 421) := by
            apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hq0 hq 2) (by norm_num) (by linarith)
          have h2 : (2 : ℝ) * ((1 / 421) ^ 2 / (1 - 1 / 421)) ≤ 0.000012 := by norm_num
          nlinarith
  have hb1e : b 1 = coeffAQ N δ p := by simp only [hb, pow_one]
  linarith

/-! ### The certificate of a pair -/

/-- What lies beyond the last end `Y` of the bins: nothing (`N ≤ 1000`), the next `g` table bins
(merged), which contain `N` (`part`), or the nodes of Lemma 3.4 (iii) (`tail`). -/
inductive UpQ
  | none
  | part (g : ℕ) (e : Edge)
  | tail (ns : List (ℕ × ℕ))
  deriving Repr

/-- `c₀ = 1.03883 ≤ c0H/2^64`; `1 + 1.2·10^{-5} ≤ e3H/2^64`. -/
def c0H : ℕ := 19163031146091693506
def e3H : ℕ := 18446965434638436131

lemma c0H_ge : (1.03883 : ℝ) ≤ fx P c0H := by unfold fx c0H; norm_num
lemma e3H_ge : (1 + 0.000012 : ℝ) ≤ fx P e3H := by unfold fx e3H; norm_num

/-! ### Building certificates from tables -/

/-- The ends of the bins merged by `gs` after the first: after each group, the end of its last bin. -/
def edgesFor (tab : List Edge) : List ℕ → List Edge
  | [] => []
  | g :: gs => (tab.drop g).headD default :: edgesFor (tab.drop g) gs

/-- A certificate of a prime from `(p, ll, lh, tl, th)` and `(h, as, IsH, meth, Mn, B)`. -/
def mkSQ (b : ℕ × ℕ × ℕ × ℕ × ℕ) (d : ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) : SQ :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
    d.2.2.2.2.2⟩

/-- The certificate of `max X* ≤ S` for a pair. -/
structure SCertQ where
  qp : QPair
  sm : List SQ
  m0 : ℕ
  llm : ℕ
  bq : BinsQ
  up : UpQ
  S : ℕ
  deriving Repr

namespace SCertQ

variable (c : SCertQ)

def smallTotal : ℕ := (c.sm.map (·.B)).sum

/-- The last end of the bins, with its claimed `Ĩ`. -/
def lastE : Edge × ℕ := c.bq.es.getLastD default

/-- `θ(Y) ≥ thetaLo`. -/
def thetaLo : ℕ := (c.sm.map (·.ll)).sum + walkT c.bq.bins c.bq.es

/-- The table bins after those of `bq`, merged. -/
def nextBin (g : ℕ) : PBin := mergeAll ((primeTable.drop c.bq.gs.sum).take g)

/-- The bound for the primes `Y < p < N`. -/
def upS : ℕ :=
  match c.up with
  | .none => 0
  | .part g e => (c.nextBin g).cnt * mulHi P e.fac (c.lastE.1.FH c.lastE.2)
  | .tail ns => mulHi P c0H (tailS ns) +
      mulHi P (mulHi P c0H (c.lastE.1.y * 2 ^ P) - c.thetaLo) (mulHi P c.lastE.2 c.lastE.1.r78)

def upOk : Bool :=
  match c.up with
  | .none => false
  | .part g e => 1 ≤ g && c.bq.gs.sum + g ≤ 502 && e.ok && (c.nextBin g).A == c.lastE.1.y &&
      e.y == (c.nextBin g).B && c.qp.pr.lam ≤ e.ll
  | .tail ns => tailOk c.qp c.lastE.1.ll ns

def check : Bool :=
  c.qp.ok && smallsOk c.qp c.sm c.m0 c.llm &&
    (if c.m0 < 1000 then c.bq.gs == [] else c.bq.ok c.qp && c.upOk) &&
    c.smallTotal + mulHi P e3H (walkS c.bq.bins c.bq.es + c.upS) ≤ c.S

/-! #### The check in parts

The kernel keeps every intermediate value of a declaration, so the certificates of the primes below
`1000`, the ends of the bins and the nodes are checked in chunks, in separate declarations;
`checkRest` is the rest of `check` (`check_of`). -/

/-- The nodes of the tail, if any. -/
def nodes : List (ℕ × ℕ) :=
  match c.up with
  | .tail ns => ns
  | _ => []

def upOkR : Bool :=
  match c.up with
  | .none => false
  | .part g e => 1 ≤ g && c.bq.gs.sum + g ≤ 502 && e.ok && (c.nextBin g).A == c.lastE.1.y &&
      e.y == (c.nextBin g).B && c.qp.pr.lam ≤ e.ll
  | .tail ns => nodesInc ns && 2 ^ P ≤ (ns.headD (0, 0)).1 && (ns.headD (0, 0)).1 ≤ c.lastE.1.ll &&
      (ns.getLastD (0, 0)).1 == c.qp.pr.lam && (ns.getLastD (0, 0)).2 == 0 &&
      zS c.qp.pr.lam ≤ 2 ^ (P + nsq)

def checkRest : Bool :=
  c.qp.ok && c.sm.map (·.p) == (Sieve.smallPrimes 999).filter (· < c.m0) &&
    (1000 ≤ c.m0 || (2 ^ P ≤ c.m0 * expBigLo c.llm && c.qp.pr.lam ≤ c.llm)) &&
    (if c.m0 < 1000 then c.bq.gs == [] else
      c.bq.gs.all (fun g ↦ 1 ≤ g) && c.bq.gs.sum ≤ 502 && endsOk c.bq.bins c.bq.es &&
        (c.bq.es.headD default).1.y == 999 && c.upOkR) &&
    c.smallTotal + mulHi P e3H (walkS c.bq.bins c.bq.es + c.upS) ≤ c.S

variable {c}

theorem check_of (hr : c.checkRest = true) (hsm : c.sm.all (·.ok c.qp) = true)
    (hes : c.bq.es.all (edgeOk c.qp) = true) (hns : c.nodes.all (nodeOk c.qp) = true) :
    c.check = true := by
  unfold checkRest at hr
  unfold check smallsOk BinsQ.ok upOk
  simp only [Bool.and_eq_true] at hr ⊢
  obtain ⟨⟨⟨⟨hq, hmap⟩, hm⟩, hif⟩, hS⟩ := hr
  refine ⟨⟨⟨hq, ⟨⟨hmap, hsm⟩, hm⟩⟩, ?_⟩, hS⟩
  split_ifs at hif ⊢ with h
  · exact hif
  · simp only [Bool.and_eq_true] at hif ⊢
    obtain ⟨⟨⟨⟨hg, hlen⟩, hends⟩, h999⟩, hup⟩ := hif
    refine ⟨⟨⟨⟨⟨hg, hlen⟩, hends⟩, hes⟩, h999⟩, ?_⟩
    unfold upOkR at hup
    unfold nodes at hns
    rcases hc : c.up with _ | ⟨g, e⟩ | ns
    · rw [hc] at hup; simp at hup
    · rw [hc] at hup; exact hup
    · rw [hc] at hup hns
      simp only [tailOk, Bool.and_eq_true] at hup ⊢
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hup
      exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hns⟩, h6⟩

lemma endsOk_ne : ∀ (ms : List PBin) (es : List (Edge × ℕ)), endsOk ms es = true → es ≠ []
  | [], [], h => by simp [endsOk] at h
  | _ :: _, [], h => by simp [endsOk] at h
  | _, _ :: _, _ => List.cons_ne_nil _ _

lemma lastE_ok (hb : c.bq.ok c.qp = true) : edgeOk c.qp c.lastE = true := by
  have hb' := hb
  simp only [BinsQ.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hb'
  obtain ⟨⟨⟨⟨-, -⟩, hends⟩, hall⟩, -⟩ := hb'
  have hne := endsOk_ne _ _ hends
  refine hall _ ?_
  unfold lastE
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact List.getLast_mem hne

/-- **Beyond `Y`, `N` in the next bins (`up = part`)**: `a*_p ≤ F(Y)/(1 + B^{-3/4})` on `(Y, N)`,
`F` being non-increasing, and the bins `(Y, B]` have `cnt` primes. -/
lemma part_le (hq : c.qp.ok = true) (hb : c.bq.ok c.qp = true) {g : ℕ} {e : Edge}
    (hg1 : 1 ≤ g) (hglen : c.bq.gs.sum + g ≤ 502) (heok : e.ok = true)
    (hA : (c.nextBin g).A = c.lastE.1.y) (hB : e.y = (c.nextBin g).B) (hlam : c.qp.pr.lam ≤ e.ll) :
    ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime, coeffAQ c.qp.pr.N c.qp.pr.δ p ≤
      fx P ((c.nextBin g).cnt * mulHi P e.fac (c.lastE.1.FH c.lastE.2)) := by
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hYok, hYN, hlogY, hIY⟩ := edgeOk_spec hq (lastE_ok hb)
  have hY2 := (Edge.ok_spec hYok).1
  have hY1 : (1 : ℝ) < c.lastE.1.y := by exact_mod_cast (by omega : 1 < c.lastE.1.y)
  -- the merged bin
  have hLne : (primeTable.drop c.bq.gs.sum).take g ≠ [] := by
    intro h0
    rw [List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · have := congrArg List.length h0
      rw [List.length_drop, primeTable_length] at this
      simp only [List.length_nil] at this
      omega
  have hLch := chained_take _ g (chained_drop _ c.bq.gs.sum primeTable_chained)
  have hLok := all_take (all_drop primeTable_ok c.bq.gs.sum) g
  obtain ⟨-, hcnt, -⟩ := mergeAll_spec _ hLne hLch hLok
  have hnb : c.nextBin g = mergeAll ((primeTable.drop c.bq.gs.sum).take g) := rfl
  rw [hnb] at hA hB ⊢
  -- `N ≤ B`
  have hBN : c.qp.pr.N ≤ e.y := by
    have hl := Edge.log_mem heok
    have h1 : Real.log c.qp.pr.N ≤ Real.log e.y := by
      rw [← Pair.fx_lam]; exact (fx_mono hlam).trans hl.1
    exact (Real.log_le_log_iff (by linarith) (Edge.y_pos heok)).mp h1
  -- the primes of `(Y, N)` lie in the bin
  have hsub : (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime ⊆
      (Ioc (mergeAll ((primeTable.drop c.bq.gs.sum).take g)).A
        (mergeAll ((primeTable.drop c.bq.gs.sum).take g)).B).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, Finset.mem_Ioo] at hp
    rw [mem_filter, mem_Ioc, hA, ← hB]
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have h1 : (p : ℝ) < c.qp.pr.N := Nat.lt_ceil.mp hp.1.2
    exact_mod_cast (h1.trans_le hBN).le
  have hcard := (card_le_card hsub).trans hcnt.le
  -- one prime
  have hpt : ∀ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
      coeffAQ c.qp.pr.N c.qp.pr.δ p ≤ fx P e.fac * fx P (c.lastE.1.FH c.lastE.2) := by
    intro p hp
    have hp' := hp
    rw [mem_filter, Finset.mem_Ioo] at hp'
    have hpp := hp'.2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hYp : (c.lastE.1.y : ℝ) ≤ p := by exact_mod_cast hp'.1.1.le
    have hpN : (p : ℝ) < c.qp.pr.N := Nat.lt_ceil.mp hp'.1.2
    have hpB : (p : ℝ) ≤ e.y := hpN.le.trans hBN
    rw [(coeffAQ_prime_eq hpp).1, mul_comm]
    have hF := antitoneOn_FQ hN hδ hY1 (by linarith) ⟨le_rfl, hYN.le⟩ ⟨hYp, hpN.le⟩ hYp
    have hFY := Edge.FQ_le hYok hN hδ hYN.le hIY
    have hfac : 1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ)) ≤ fx P e.fac := by
      refine le_trans ?_ (Edge.fac_le heok)
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.rpow_le_rpow_of_nonpos hp0 hpB (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
      linarith
    exact mul_le_mul hfac (hF.trans hFY)
      (FQ_nonneg hN hδ (by linarith) hpN.le) (fx_nonneg _ _)
  calc ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime, coeffAQ c.qp.pr.N c.qp.pr.δ p
      ≤ ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
          fx P e.fac * fx P (c.lastE.1.FH c.lastE.2) := sum_le_sum hpt
    _ = ((Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime).card *
          (fx P e.fac * fx P (c.lastE.1.FH c.lastE.2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (mergeAll ((primeTable.drop c.bq.gs.sum).take g)).cnt *
          fx P (mulHi P e.fac (c.lastE.1.FH c.lastE.2)) :=
        mul_le_mul (by exact_mod_cast hcard) (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
          (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _)) (Nat.cast_nonneg _)
    _ = _ := (fx_mul_nat _ _ _).symm

/-- `θ(Y) ≥ thetaLo`, from the primes below `1000` and the bins. -/
lemma thetaLo_le (hq : c.qp.ok = true) (hb : c.bq.ok c.qp = true)
    (hsm : smallsOk c.qp c.sm c.m0 c.llm = true) :
    fx P c.thetaLo ≤ Chebyshev.theta c.lastE.1.y := by
  obtain ⟨h999, -, -, -, hT⟩ := BinsQ.sound hq hb
  have hYeq : c.bq.Y = c.lastE.1.y := rfl
  rw [hYeq] at h999 hT
  rw [Chebyshev.theta, Nat.floor_natCast]
  have hsplit : (Ioc 0 c.lastE.1.y).filter Nat.Prime =
      (Ioc 0 999).filter Nat.Prime ∪ (Ioc 999 c.lastE.1.y).filter Nat.Prime := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by norm_num) h999]
  have hdisj : Disjoint ((Ioc 0 999).filter Nat.Prime) ((Ioc 999 c.lastE.1.y).filter Nat.Prime) :=
    disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
  rw [hsplit, sum_union hdisj, thetaLo, fx_add]
  refine add_le_add ?_ hT
  -- the primes below `1000`
  have hsub : (c.sm.map (·.p)).toFinset ⊆ (Ioc 0 999).filter Nat.Prime := by
    intro n hn
    rw [List.mem_toFinset, mem_smalls hsm] at hn
    rw [mem_filter, mem_Ioc]
    exact ⟨⟨hn.1.pos, by omega⟩, hn.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp hn).2.one_lt.le))
  rw [List.sum_toFinset _ (nodup_smalls hsm), List.map_map, fx_list_sum, List.map_map]
  obtain ⟨-, hsok, -⟩ := smallsOk_spec hsm
  exact List.sum_le_sum fun sp hsp ↦ (SQ.log_mem (hsok sp hsp)).1

/-- **Beyond `Y`, Lemma 3.4 (iii) (`up = tail`).** -/
lemma tail_le (hRS : Inputs.PsiBoundRS62) (hq : c.qp.ok = true) (hb : c.bq.ok c.qp = true)
    (hsm : smallsOk c.qp c.sm c.m0 c.llm = true) {ns : List (ℕ × ℕ)}
    (ht : tailOk c.qp c.lastE.1.ll ns = true) :
    ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime, coeffAQ c.qp.pr.N c.qp.pr.δ p ≤
      fx P (mulHi P c0H (tailS ns) +
        mulHi P (mulHi P c0H (c.lastE.1.y * 2 ^ P) - c.thetaLo) (mulHi P c.lastE.2 c.lastE.1.r78)) := by
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hYok, hYN, hlogY, hIY⟩ := edgeOk_spec hq (lastE_ok hb)
  have hY2 := (Edge.ok_spec hYok).1
  have hy0 := Edge.y_pos hYok
  have h := tail_S_le hRS hq ht hY2 (Edge.log_mem hYok).1 hYN
  have hθ := thetaLo_le hq hb hsm
  refine h.trans ?_
  rw [fx_add]
  refine add_le_add ?_ ?_
  · exact le_mulHi (by norm_num) (fx_nonneg _ _) c0H_ge le_rfl
  · set f := Isum c.qp.pr.N c.qp.pr.δ c.lastE.1.y * (c.lastE.1.y : ℝ) ^ (-(7 / 8) : ℝ)
    have hf0 : 0 ≤ f := mul_nonneg (Isum_nonneg hN hδ hy0 hYN.le) (Real.rpow_nonneg hy0.le _)
    have hf : f ≤ fx P (mulHi P c.lastE.2 c.lastE.1.r78) :=
      le_mulHi (Isum_nonneg hN hδ hy0 hYN.le) (Real.rpow_nonneg hy0.le _) hIY (Edge.r78_le hYok)
    rcases le_or_gt (1.03883 * (c.lastE.1.y : ℝ) - Chebyshev.theta c.lastE.1.y) 0 with hD | hD
    · exact (mul_nonpos_of_nonpos_of_nonneg hD hf0).trans (fx_nonneg _ _)
    · have hc0 : 1.03883 * (c.lastE.1.y : ℝ) ≤ fx P (mulHi P c0H (c.lastE.1.y * 2 ^ P)) := by
        refine le_mulHi (by norm_num) hy0.le c0H_ge ?_
        rw [fx_mul_nat, fx_two_pow, mul_one]
      have hD' : 1.03883 * (c.lastE.1.y : ℝ) - Chebyshev.theta c.lastE.1.y ≤
          fx P (mulHi P c0H (c.lastE.1.y * 2 ^ P) - c.thetaLo) :=
        le_trans (by linarith) fz_nat_sub_le
      exact le_mulHi hD.le hf0 hD' hf

/-- **`max X* ≤ S`** for a checked certificate. -/
theorem sound (hRS : Inputs.PsiBoundRS62) (hc : c.check = true) (θ : primesBelow c.qp.pr.N → ℝ) :
    modelXQ c.qp.pr.N c.qp.pr.δ θ ≤ fx P c.S := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hq, hsm⟩, hcase⟩, hS⟩ := hc
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hsml, hsok, hm0⟩ := smallsOk_spec hsm
  -- `θ`, extended to `ℕ`
  set Yθ : ℕ → ℝ := fun p ↦ if h : p ∈ primesBelow c.qp.pr.N then
    modelYQ c.qp.pr.N c.qp.pr.δ p (θ ⟨p, h⟩) else 0 with hYθ
  have hX : modelXQ c.qp.pr.N c.qp.pr.δ θ = ∑ x ∈ primesBelow c.qp.pr.N, Yθ x := by
    rw [modelXQ, ← sum_attach (primesBelow c.qp.pr.N) Yθ, ← univ_eq_attach]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [hYθ, dite_eq_left x.2]
  rw [hX, ← sum_filter_add_sum_filter_not (primesBelow c.qp.pr.N) (· < 1000)]
  -- the primes below `1000`
  have hsmall : ∑ x ∈ (primesBelow c.qp.pr.N).filter (· < 1000), Yθ x ≤ fx P c.smallTotal := by
    have hset : (primesBelow c.qp.pr.N).filter (· < 1000) = (c.sm.map (·.p)).toFinset := by
      ext n
      rw [mem_filter, List.mem_toFinset, mem_smalls hsm, primesBelow, mem_filter, mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3, Nat.lt_ceil.mp h1⟩
      · rintro ⟨h2, h3, h1⟩; exact ⟨⟨Nat.lt_ceil.mpr h1, h2⟩, h3⟩
    rw [hset, List.sum_toFinset _ (nodup_smalls hsm), List.map_map]
    unfold smallTotal
    rw [fx_list_sum, List.map_map]
    refine List.sum_le_sum fun sp hsp ↦ ?_
    simp only [Function.comp]
    have hp : sp.p.Prime := ((mem_smalls hsm sp.p).mp (List.mem_map_of_mem hsp)).1
    have hpN : (sp.p : ℝ) < c.qp.pr.N := ((mem_smalls hsm sp.p).mp (List.mem_map_of_mem hsp)).2.2
    have hmem : sp.p ∈ primesBelow c.qp.pr.N := by
      rw [primesBelow, mem_filter, mem_range]; exact ⟨Nat.lt_ceil.mpr hpN, hp⟩
    simp only [hYθ, dite_eq_left hmem]
    exact SQ.modelYQ_le hq (hsok sp hsp) hp _
  -- the primes `p ≥ 1000`
  have hbig : ∑ x ∈ (primesBelow c.qp.pr.N).filter (fun x ↦ ¬ x < 1000), Yθ x ≤
      (1 + 0.000012) * ∑ x ∈ (primesBelow c.qp.pr.N).filter (fun x ↦ ¬ x < 1000),
        coeffAQ c.qp.pr.N c.qp.pr.δ x := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨hxpb, hx1000⟩ := mem_filter.mp hx
    have hxpb' := mem_filter.mp hxpb
    have hxN : (x : ℝ) < c.qp.pr.N := Nat.lt_ceil.mp (mem_range.mp hxpb'.1)
    simp only [hYθ, dite_eq_left hxpb]
    exact modelYQ_big_le hN hδ hxpb'.2 (by omega) hxN _
  have hbigA : ∑ x ∈ (primesBelow c.qp.pr.N).filter (fun x ↦ ¬ x < 1000),
      coeffAQ c.qp.pr.N c.qp.pr.δ x ≤ fx P (walkS c.bq.bins c.bq.es + c.upS) := by
    split_ifs at hcase with hm
    · -- `N ≤ m₀ < 1000`: no such primes
      rcases hm0 with h | ⟨h1, h2⟩
      · omega
      · have hNm := N_le_of h1 h2
        rw [Finset.sum_eq_zero]
        · exact fx_nonneg _ _
        · intro x hx
          obtain ⟨hxpb, hx1000⟩ := mem_filter.mp hx
          have hxN : (x : ℝ) < c.qp.pr.N := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hxpb).1)
          have : (x : ℝ) < c.m0 := lt_of_lt_of_le hxN hNm
          have : x < c.m0 := by exact_mod_cast this
          omega
    · simp only [Bool.and_eq_true] at hcase
      obtain ⟨hb, hup⟩ := hcase
      obtain ⟨h999, hS1, -, -, hT⟩ := BinsQ.sound hq hb
      have hlast := lastE_ok hb
      obtain ⟨hYok, hYN, hlogY, hIY⟩ := edgeOk_spec hq hlast
      have hYeq : c.bq.Y = c.lastE.1.y := rfl
      rw [hYeq] at h999 hS1 hT
      set Y := c.lastE.1.y with hYdef
      have hYN' : Y < ⌈c.qp.pr.N⌉₊ := Nat.lt_ceil.mpr hYN
      have hsplit : (primesBelow c.qp.pr.N).filter (fun x ↦ ¬ x < 1000) =
          (Ioc 999 Y).filter Nat.Prime ∪ (Finset.Ioo Y ⌈c.qp.pr.N⌉₊).filter Nat.Prime := by
        ext x
        simp only [primesBelow, mem_filter, mem_range, mem_union, mem_Ioc, Finset.mem_Ioo]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_or_ge Y x with h | h
          · right; exact ⟨⟨h, h1⟩, h2⟩
          · left; exact ⟨⟨by omega, h⟩, h2⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨⟨by omega, h3⟩, by omega⟩
          · exact ⟨⟨h2, h3⟩, by omega⟩
      have hdisj : Disjoint ((Ioc 999 Y).filter Nat.Prime) ((Finset.Ioo Y ⌈c.qp.pr.N⌉₊).filter Nat.Prime) :=
        disjoint_filter_filter (by
          rw [Finset.disjoint_left]; intro x h1 h2
          rw [mem_Ioc] at h1; rw [Finset.mem_Ioo] at h2; omega)
      rw [hsplit, sum_union hdisj, fx_add]
      refine add_le_add hS1 ?_
      -- the primes `Y < p < N`
      unfold upOk at hup
      unfold upS
      rcases hc' : c.up with _ | ⟨g, e⟩ | ns
      · rw [hc'] at hup; simp at hup
      · rw [hc'] at hup
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hup
        obtain ⟨⟨⟨⟨⟨hg1, hglen⟩, heok⟩, hA⟩, hB⟩, hlam⟩ := hup
        exact part_le hq hb hg1 hglen heok hA hB hlam
      · rw [hc'] at hup
        exact tail_le hRS hq hb hsm hup
  calc ∑ x ∈ (primesBelow c.qp.pr.N).filter (· < 1000), Yθ x +
        ∑ x ∈ (primesBelow c.qp.pr.N).filter (fun x ↦ ¬ x < 1000), Yθ x
      ≤ fx P c.smallTotal + (1 + 0.000012) * fx P (walkS c.bq.bins c.bq.es + c.upS) := by
        refine add_le_add hsmall (hbig.trans ?_)
        exact mul_le_mul_of_nonneg_left hbigA (by norm_num)
    _ ≤ fx P c.smallTotal + fx P (mulHi P e3H (walkS c.bq.bins c.bq.es + c.upS)) := by
        refine add_le_add le_rfl ?_
        exact le_mulHi (by norm_num) (fx_nonneg _ _) e3H_ge le_rfl
    _ ≤ fx P c.S := by rw [← fx_add]; exact fx_mono hS

end SCertQ

end MertensNote.QRHNum
