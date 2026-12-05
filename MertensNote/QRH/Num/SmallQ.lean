/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.ConvexityQ
import MertensNote.QRH.Num.TrigQ
import MertensNote.QRH.Num.FastI
import MertensNote.Numerics.SegSieve

/-!
# The primes `p < 1000` of the QRH model

A pair `(N, δ)` with `Jb` terms for `δ̄` (`QPair`, checked by `QPair.ok`). For a prime `p < 1000`
below `N`, a certificate `SQ` gives `log p ∈ [ll, lh]/2^64` (`logOk`), `p^{1/8} ∈ [tl, th]/2^64`
(`rootOk`), the number `h` of harmonics (`p^h < N ≤ p^{h+1}`, through `h lh < log N ≤ (h + 1) ll`),
and enclosures `as = [(aL_j, aH_j)]` of `a*_{p^j}` for `j ≤ hx = |as|`, checked once each
(`asOk`, through `Pair.Ihi`, `Pair.Ilo` (evaluated as `IhiF`, `IbothF`), `QP.Ibhi`, `QP.Iblo` and
`w_mem`; a lower bound `0` is not checked). The harmonics `hx < j ≤ h` are bounded through `Ĩ(p^j) ≤ Ĩ(p^{hx}) ≤ IsH` and
`w(p^j) ≤ p^{-7j/8}` by a geometric series (`eps`). The bound `B ≥ max_θ Y*_p` comes from
`TrigQ.trigY_le_bound` (`SQ.modelYQ_le`).

`smallsOk` checks that the certificates are those of the primes `p < min(1000, N)`.
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval Finset

lemma fx_lt_fx {a b : ℕ} (h : a < b) : fx P a < fx P b := by
  unfold fx; gcongr

/-- A pair, with the number of terms `Jb` of (2.3) for `δ̄ = δ + 3/4`. -/
structure QPair where
  pr : Pair
  Jb : ℕ
  deriving Repr

namespace QPair

def ok (qp : QPair) : Bool := qp.pr.okL && QP.okB qp.pr

variable {qp : QPair}

lemma ok_spec (h : qp.ok = true) : qp.pr.okL = true ∧ QP.okB qp.pr = true := by
  simpa [ok] using h

/-- **`a*_y`'s two `I`s** at a point `y ∈ (1, N)` with `log y ∈ [ll, lh]`. -/
theorem I_mem (h : qp.ok = true) {y : ℝ} (hy : 1 < y) (hyN : y < qp.pr.N) {ll lh : ℕ}
    (hl : fx P ll ≤ Real.log y ∧ Real.log y ≤ fx P lh) (hpt : qp.pr.pointOk ll lh = true) :
    (fx P (qp.pr.Ilo lh) ≤ weightI qp.pr.N qp.pr.δ y ∧ weightI qp.pr.N qp.pr.δ y ≤ fx P (qp.pr.Ihi ll)) ∧
    (fx P (QP.Iblo qp.pr qp.Jb lh) ≤ weightI qp.pr.N (qp.pr.δ + 3 / 4) y ∧
      weightI qp.pr.N (qp.pr.δ + 3 / 4) y ≤ fx P (QP.Ibhi qp.pr qp.Jb ll)) := by
  obtain ⟨h1, h2⟩ := ok_spec h
  have hpt' := hpt
  simp only [Pair.pointOk, Bool.and_eq_true, decide_eq_true_eq] at hpt'
  exact ⟨Pair.I_mem_L h1 hy hyN hl hpt, QP.Ib_mem h1 h2 qp.Jb hy hyN hl hpt'.1.1.1 hpt'.1.1.2⟩

end QPair

/-- The certificate of a prime `p < 1000` for a pair. -/
structure SQ where
  p : ℕ
  ll : ℕ
  lh : ℕ
  tl : ℕ
  th : ℕ
  h : ℕ
  as : List (ℕ × ℕ)
  IsH : ℕ
  meth : ℕ
  Mn : ℕ
  B : ℕ
  deriving Repr

/-- The checks of one enclosure `a` of `a*_{p^j}`, from `r = (Ihi(j ll), Ilo(j lh))`. -/
def encOk (pr : Pair) (Jb ll lh tl th j : ℕ) (a r : ℕ × ℕ) : Bool :=
  decide (aHi lh r.1 (QP.Ibhi pr Jb (j * ll)) (wHi (powLo tl j)) ≤ a.2) &&
    decide (a.1 ≤ aLo ll r.2 (QP.Iblo pr Jb (j * lh)) (wLo (IEval.powHi P th j)))

/-- The checks of the claimed enclosures `as` of `a*_{p^j}`, `j = j₀, j₀ + 1, …`. -/
def asOk (pr : Pair) (Jb ll lh tl th : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | j, a :: rest => pr.pointOk (j * ll) (j * lh) && 0 < powLo tl j &&
      (if a.1 = 0 then
        decide (aHi lh (IhiF pr (j * ll)) (QP.Ibhi pr Jb (j * ll)) (wHi (powLo tl j)) ≤ a.2)
      else encOk pr Jb ll lh tl th j a (IbothF pr (j * ll) (j * lh))) &&
      asOk pr Jb ll lh tl th (j + 1) rest

lemma asOk_spec {pr : Pair} {Jb ll lh tl th : ℕ} : ∀ (j : ℕ) (as : List (ℕ × ℕ)),
    asOk pr Jb ll lh tl th j as = true → ∀ i < as.length,
      pr.pointOk ((j + i) * ll) ((j + i) * lh) = true ∧ 0 < powLo tl (j + i) ∧
      aHi lh (pr.Ihi ((j + i) * ll)) (QP.Ibhi pr Jb ((j + i) * ll)) (wHi (powLo tl (j + i))) ≤
        (as.getD i (0, 0)).2 ∧
      ((as.getD i (0, 0)).1 = 0 ∨ (as.getD i (0, 0)).1 ≤ aLo ll (pr.Ilo ((j + i) * lh))
        (QP.Iblo pr Jb ((j + i) * lh)) (wLo (IEval.powHi P th (j + i))))
  | _, [], _ => fun i hi ↦ by simp at hi
  | j, a :: rest, h => by
    simp only [asOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h34⟩, h5⟩ := h
    have h34' : aHi lh (pr.Ihi (j * ll)) (QP.Ibhi pr Jb (j * ll)) (wHi (powLo tl j)) ≤ a.2 ∧
        (a.1 = 0 ∨ a.1 ≤ aLo ll (pr.Ilo (j * lh)) (QP.Iblo pr Jb (j * lh))
          (wLo (IEval.powHi P th j))) := by
      split_ifs at h34 with ha
      · rw [decide_eq_true_eq, IhiF_eq] at h34
        exact ⟨h34, Or.inl ha⟩
      · simp only [encOk, IbothF_eq, Bool.and_eq_true, decide_eq_true_eq] at h34
        exact ⟨h34.1, Or.inr h34.2⟩
    intro i hi
    rcases i with _ | i
    · simpa using ⟨h1, h2, h34'.1, h34'.2⟩
    · have := asOk_spec (j + 1) rest h5 i (by simpa using hi)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      simpa using this

namespace SQ

variable (qp : QPair) (sp : SQ)

/-- The number of harmonics with enclosures. -/
def hx : ℕ := sp.as.length

def aL (j : ℕ) : ℕ := (sp.as.getD (j - 1) (0, 0)).1
def aH (j : ℕ) : ℕ := (sp.as.getD (j - 1) (0, 0)).2

/-- `p^{-7/8} ≤ rH`; `∑_{j > hx} (p^{-7/8})^j ≤ geo`. -/
def rH : ℕ := divHi P (2 ^ P) (powLo sp.tl 7)
def geo : ℕ := divHi P (IEval.powHi P sp.rH (sp.hx + 1)) (2 ^ P - sp.rH)

/-- The bound for `∑_{hx < j ≤ h} a*_{p^j}`. -/
def eps : ℕ := if sp.hx < sp.h then mulHi P sp.lh (mulHi P sp.IsH sp.geo) else 0

/-- The checks. -/
def ok : Bool :=
  2 ≤ sp.p && 1 ≤ sp.h && sp.h * sp.lh < qp.pr.lam && qp.pr.lam ≤ (sp.h + 1) * sp.ll &&
    logOk sp.p sp.ll sp.lh && rootOk sp.p sp.tl sp.th && 0 < sp.tl &&
    1 ≤ sp.hx && sp.hx ≤ sp.h &&
    asOk qp.pr qp.Jb sp.ll sp.lh sp.tl sp.th 1 sp.as &&
    IhiF qp.pr (sp.hx * sp.ll) + QP.Ibhi qp.pr qp.Jb (sp.hx * sp.ll) ≤ sp.IsH &&
    0 < powLo sp.tl 7 && sp.rH < 2 ^ P &&
    TrigQ.methOk sp.aL sp.aH sp.hx sp.meth sp.Mn &&
    TrigQ.bound sp.aL sp.aH sp.hx sp.meth sp.Mn + sp.eps ≤ sp.B

variable {qp sp}

lemma ok_spec (h : sp.ok qp = true) :
    2 ≤ sp.p ∧ 1 ≤ sp.h ∧ sp.h * sp.lh < qp.pr.lam ∧ qp.pr.lam ≤ (sp.h + 1) * sp.ll ∧
      logOk sp.p sp.ll sp.lh = true ∧ rootOk sp.p sp.tl sp.th = true ∧ 0 < sp.tl ∧
      1 ≤ sp.hx ∧ sp.hx ≤ sp.h ∧ asOk qp.pr qp.Jb sp.ll sp.lh sp.tl sp.th 1 sp.as = true ∧
      qp.pr.Ihi (sp.hx * sp.ll) + QP.Ibhi qp.pr qp.Jb (sp.hx * sp.ll) ≤ sp.IsH ∧
      0 < powLo sp.tl 7 ∧ sp.rH < 2 ^ P ∧
      TrigQ.methOk sp.aL sp.aH sp.hx sp.meth sp.Mn = true ∧
      TrigQ.bound sp.aL sp.aH sp.hx sp.meth sp.Mn + sp.eps ≤ sp.B := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  rw [IhiF_eq] at h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

lemma log_mem (h : sp.ok qp = true) : fx P sp.ll ≤ Real.log sp.p ∧ Real.log sp.p ≤ fx P sp.lh := by
  obtain ⟨h2, -, -, -, hl, -⟩ := ok_spec h
  exact SBound.log_mem (by omega) hl

lemma root_mem' (h : sp.ok qp = true) :
    fx P sp.tl ≤ (sp.p : ℝ) ^ (1 / 8 : ℝ) ∧ (sp.p : ℝ) ^ (1 / 8 : ℝ) ≤ fx P sp.th := by
  obtain ⟨-, -, -, -, -, hr, -⟩ := ok_spec h
  exact root_mem hr

/-- `p^j < N` for `j ≤ h`. -/
lemma pow_lt_N (h : sp.ok qp = true) {j : ℕ} (hj : j ≤ sp.h) : (sp.p : ℝ) ^ j < qp.pr.N := by
  obtain ⟨h2, -, h3, -⟩ := ok_spec h
  have hl := log_mem h
  have hp0 : (0 : ℝ) < sp.p := by exact_mod_cast (by omega : 0 < sp.p)
  have hlog0 : 0 ≤ Real.log sp.p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sp.p))
  have hN0 : 0 < qp.pr.N := Real.exp_pos _
  rw [← Real.exp_log (pow_pos hp0 j), ← Real.exp_log hN0, Real.exp_lt_exp, Real.log_pow,
    ← Pair.fx_lam]
  have h1 : (j : ℝ) * Real.log sp.p ≤ sp.h * fx P sp.lh :=
    mul_le_mul (by exact_mod_cast hj) hl.2 hlog0 (by positivity)
  have h2 : (sp.h : ℝ) * fx P sp.lh < fx P qp.pr.lam := by
    rw [← fx_mul_nat]; exact fx_lt_fx h3
  linarith

/-- `N ≤ p^j` for `j ≥ h + 1`. -/
lemma N_le_pow (h : sp.ok qp = true) {j : ℕ} (hj : sp.h + 1 ≤ j) : qp.pr.N ≤ (sp.p : ℝ) ^ j := by
  obtain ⟨h2, -, -, h4, -⟩ := ok_spec h
  have hl := log_mem h
  have hp0 : (0 : ℝ) < sp.p := by exact_mod_cast (by omega : 0 < sp.p)
  have hN0 : 0 < qp.pr.N := Real.exp_pos _
  rw [← Real.exp_log (pow_pos hp0 j), ← Real.exp_log hN0, Real.exp_le_exp, Real.log_pow,
    ← Pair.fx_lam]
  have h1 : fx P qp.pr.lam ≤ (sp.h + 1 : ℕ) * fx P sp.ll := by
    rw [← fx_mul_nat]; exact fx_mono h4
  have h0 : 0 ≤ fx P sp.ll := fx_nonneg _ _
  have h3 : ((sp.h + 1 : ℕ) : ℝ) * fx P sp.ll ≤ j * Real.log sp.p :=
    mul_le_mul (by exact_mod_cast hj) hl.1 h0 (by positivity)
  linarith

/-- **`powersBelow N p = {1, …, h}`.** -/
theorem powersBelow_eq (h : sp.ok qp = true) : powersBelow qp.pr.N sp.p = Icc 1 sp.h := by
  obtain ⟨h2, -⟩ := ok_spec h
  ext j
  simp only [powersBelow, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨-, hj1, hjN⟩
    refine ⟨hj1, ?_⟩
    by_contra hc
    exact absurd hjN (not_lt.mpr (N_le_pow h (by omega)))
  · rintro ⟨hj1, hjh⟩
    have hN := pow_lt_N h hjh
    refine ⟨?_, hj1, hN⟩
    have hjp : j < sp.p ^ j := Nat.lt_pow_self (by omega)
    have : (j : ℝ) < qp.pr.N := by
      have : ((sp.p ^ j : ℕ) : ℝ) < qp.pr.N := by push_cast; exact hN
      have h' : (j : ℝ) < ((sp.p ^ j : ℕ) : ℝ) := by exact_mod_cast hjp
      linarith
    exact Nat.lt_ceil.mpr this

/-- The facts at `y = p^j`, `1 ≤ j ≤ h`. -/
lemma pow_facts (h : sp.ok qp = true) {j : ℕ} (hj : 1 ≤ j) (hjh : j ≤ sp.h) :
    (1 : ℝ) < ((sp.p ^ j : ℕ) : ℝ) ∧ ((sp.p ^ j : ℕ) : ℝ) < qp.pr.N ∧
      fx P (j * sp.ll) ≤ Real.log ((sp.p ^ j : ℕ) : ℝ) ∧
      Real.log ((sp.p ^ j : ℕ) : ℝ) ≤ fx P (j * sp.lh) := by
  obtain ⟨hp2, -⟩ := ok_spec h
  have hl := log_mem h
  have h1 : 1 < sp.p ^ j := Nat.one_lt_pow (by omega) (by omega)
  refine ⟨by exact_mod_cast h1, by push_cast; exact pow_lt_N h hjh, ?_, ?_⟩ <;>
    rw [Nat.cast_pow, Real.log_pow, fx_mul_nat]
  · exact mul_le_mul_of_nonneg_left hl.1 (by positivity)
  · exact mul_le_mul_of_nonneg_left hl.2 (by positivity)

/-- **The enclosures `as`**: `aL_j ≤ a*_{p^j} ≤ aH_j` for `1 ≤ j ≤ hx`. -/
theorem as_mem (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) {j : ℕ} (hj : 1 ≤ j)
    (hjx : j ≤ sp.hx) :
    fx P (sp.aL j) ≤ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) ∧
      coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) ≤ fx P (sp.aH j) := by
  obtain ⟨-, -, -, -, -, -, htl, -, hxh, has, -⟩ := ok_spec h
  obtain ⟨hpt, htj, haH, haL⟩ := asOk_spec 1 sp.as has (j - 1) (by unfold hx at hjx; omega)
  rw [show 1 + (j - 1) = j by omega] at hpt htj haH haL
  obtain ⟨hy1, hyN, hl1, hl2⟩ := pow_facts h hj (hjx.trans hxh)
  obtain ⟨hI, hIb⟩ := QPair.I_mem hq hy1 hyN ⟨hl1, hl2⟩ hpt
  have ht : fx P (powLo sp.tl j) ≤ ((sp.p ^ j : ℕ) : ℝ) ^ (1 / 8 : ℝ) ∧
      ((sp.p ^ j : ℕ) : ℝ) ^ (1 / 8 : ℝ) ≤ fx P (IEval.powHi P sp.th j) := by
    rw [rpow_eighth_natPow]; exact pow_mem (root_mem' h) j
  have hc := coeffAQ_mem hp hj (log_mem h) hI hIb ht htj
  constructor
  · unfold aL
    rcases haL with h0 | hle
    · rw [h0]; simp only [fx, Nat.cast_zero, zero_div]
      exact (fx_nonneg _ _).trans hc.1
    · exact (fx_mono hle).trans hc.1
  · exact hc.2.trans (fx_mono haH)

/-- `Ĩ(p^{hx}) ≤ IsH`. -/
lemma Isum_hx_le (hq : qp.ok = true) (h : sp.ok qp = true) :
    Isum qp.pr.N qp.pr.δ ((sp.p ^ sp.hx : ℕ) : ℝ) ≤ fx P sp.IsH := by
  obtain ⟨-, -, -, -, -, -, -, hx1, hxh, has, hIs, -⟩ := ok_spec h
  obtain ⟨hpt, -⟩ := asOk_spec 1 sp.as has (sp.hx - 1) (by unfold hx at hx1 ⊢; omega)
  rw [show 1 + (sp.hx - 1) = sp.hx by omega] at hpt
  obtain ⟨hy1, hyN, hl1, hl2⟩ := pow_facts h hx1 hxh
  obtain ⟨hI, hIb⟩ := QPair.I_mem hq hy1 hyN ⟨hl1, hl2⟩ hpt
  unfold Isum
  have := fx_mono (P := P) hIs
  rw [fx_add] at this
  linarith [hI.2, hIb.2]

/-- **The harmonics `hx < j ≤ h`**: `a*_{p^j} ≤ lh IsH rH^j`. -/
lemma coeff_tail_le (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) {j : ℕ}
    (hj : sp.hx < j) (hjh : j ≤ sp.h) :
    coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) ≤ fx P sp.lh * fx P sp.IsH * fx P sp.rH ^ j := by
  obtain ⟨hp2, -, -, -, -, -, htl, hx1, hxh, -, -, h7, -⟩ := ok_spec h
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  rw [coeffAQ_prime_pow hp (by omega)]
  have hp0 : (0 : ℝ) < sp.p := by exact_mod_cast (by omega : 0 < sp.p)
  obtain ⟨hy1, hyN, -⟩ := pow_facts h (by omega : 1 ≤ j) hjh
  obtain ⟨hx1', hxN, -⟩ := pow_facts h hx1 hxh
  have hl := log_mem h
  have hlog0 : 0 ≤ Real.log sp.p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sp.p))
  -- `Ĩ(p^j) ≤ Ĩ(p^{hx})`
  have hmono : Isum qp.pr.N qp.pr.δ ((sp.p ^ j : ℕ) : ℝ) ≤
      Isum qp.pr.N qp.pr.δ ((sp.p ^ sp.hx : ℕ) : ℝ) := by
    refine antitoneOn_Isum hN hδ ⟨hx1', hxN.le⟩ ⟨hy1, hyN.le⟩ ?_
    exact_mod_cast Nat.pow_le_pow_right (by omega) hj.le
  have hI := (hmono.trans (Isum_hx_le hq h))
  have hI0 : 0 ≤ Isum qp.pr.N qp.pr.δ ((sp.p ^ j : ℕ) : ℝ) := Isum_nonneg hN hδ (by linarith) hyN.le
  -- `w(p^j) ≤ (p^{-7/8})^j ≤ rH^j`
  have hw : wq ((sp.p ^ j : ℕ) : ℝ) ≤ fx P sp.rH ^ j := by
    refine (wq_le (by linarith)).trans ?_
    have hr : (sp.p : ℝ) ^ (-(7 / 8) : ℝ) ≤ fx P sp.rH := by
      have ht := root_mem' h
      have h7p := pow_mem ht 7
      have e : (sp.p : ℝ) ^ (-(7 / 8) : ℝ) = 1 / ((sp.p : ℝ) ^ (1 / 8 : ℝ)) ^ 7 := by
        rw [Real.rpow_neg hp0.le, ← rpow_seven_eighths hp0.le, one_div]
      rw [e]
      exact le_divHi h7 zero_le_one (fx_two_pow P).ge h7p.1
    have e : (((sp.p ^ j : ℕ) : ℝ)) ^ (-(7 / 8) : ℝ) = ((sp.p : ℝ) ^ (-(7 / 8) : ℝ)) ^ j := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
        ← Real.rpow_mul hp0.le, mul_comm]
    rw [e]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hr j
  have hw0 := wq_nonneg (Nat.cast_nonneg (sp.p ^ j))
  calc Real.log sp.p * (weightI qp.pr.N qp.pr.δ ((sp.p ^ j : ℕ) : ℝ) +
        weightI qp.pr.N (qp.pr.δ + 3 / 4) ((sp.p ^ j : ℕ) : ℝ)) * wq ((sp.p ^ j : ℕ) : ℝ)
      = Real.log sp.p * Isum qp.pr.N qp.pr.δ ((sp.p ^ j : ℕ) : ℝ) * wq ((sp.p ^ j : ℕ) : ℝ) := rfl
    _ ≤ fx P sp.lh * fx P sp.IsH * fx P sp.rH ^ j :=
        mul_le_mul (mul_le_mul hl.2 hI hI0 (fx_nonneg _ _)) hw hw0
          (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))

/-- `∑_{a < j ≤ b} r^j ≤ r^{a+1}/(1 - r)`. -/
lemma geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ j ∈ Ioc a b, r ^ j ≤ r ^ (a + 1) / (1 - r) := by
  rcases le_or_gt b a with hab | hab
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) (by linarith)
  · have e : Ioc a b = Ico (a + 1) (b + 1) := by ext j; simp only [mem_Ioc, mem_Ico]; omega
    rw [e, geom_sum_Ico (by linarith : r ≠ 1) (by omega)]
    have e2 : (r ^ (b + 1) - r ^ (a + 1)) / (r - 1) = (r ^ (a + 1) - r ^ (b + 1)) / (1 - r) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e2]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr0 _)) (by linarith)

/-- `∑_{hx < j ≤ h} a*_{p^j} ≤ eps`. -/
lemma tail_le (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) :
    ∑ j ∈ Ioc sp.hx sp.h, coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) ≤ fx P sp.eps := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h7, hr1, -⟩ := ok_spec h
  have hr0 : 0 ≤ fx P sp.rH := fx_nonneg _ _
  have hr1' : fx P sp.rH < 1 := by rw [← fx_two_pow P]; exact fx_lt_fx hr1
  unfold eps
  split_ifs with hlt
  · calc ∑ j ∈ Ioc sp.hx sp.h, coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j)
          ≤ ∑ j ∈ Ioc sp.hx sp.h, fx P sp.lh * fx P sp.IsH * fx P sp.rH ^ j :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [mem_Ioc] at hj; exact coeff_tail_le hq h hp hj.1 hj.2
        _ = fx P sp.lh * fx P sp.IsH * ∑ j ∈ Ioc sp.hx sp.h, fx P sp.rH ^ j := by
            rw [Finset.mul_sum]
        _ ≤ fx P sp.lh * fx P sp.IsH * (fx P sp.rH ^ (sp.hx + 1) / (1 - fx P sp.rH)) :=
            mul_le_mul_of_nonneg_left (geom_le hr0 hr1' _ _)
              (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))
        _ ≤ fx P (mulHi P sp.lh (mulHi P sp.IsH sp.geo)) := by
            rw [mul_assoc]
            have hg : fx P sp.rH ^ (sp.hx + 1) / (1 - fx P sp.rH) ≤ fx P sp.geo := by
              unfold geo
              have hd : fx P (2 ^ P - sp.rH) = 1 - fx P sp.rH := by
                unfold fx; rw [Nat.cast_sub hr1.le]; push_cast; field_simp
              refine le_divHi (by omega) (pow_nonneg hr0 _)
                (IEval.le_powHi hr0 le_rfl _) (by rw [hd])
            have hq0 : 0 ≤ fx P sp.rH ^ (sp.hx + 1) / (1 - fx P sp.rH) :=
              div_nonneg (pow_nonneg hr0 _) (by linarith)
            have i1 : fx P sp.IsH * (fx P sp.rH ^ (sp.hx + 1) / (1 - fx P sp.rH)) ≤
                fx P (mulHi P sp.IsH sp.geo) :=
              le_mulHi (fx_nonneg _ _) hq0 le_rfl hg
            exact le_mulHi (fx_nonneg _ _) (mul_nonneg (fx_nonneg _ _) hq0) le_rfl i1
  · have : Ioc sp.hx sp.h = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; exact fx_nonneg _ _

/-- **`max_θ Y*_p ≤ B`.** -/
theorem modelYQ_le (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) (θ : ℝ) :
    modelYQ qp.pr.N qp.pr.δ sp.p θ ≤ fx P sp.B := by
  obtain ⟨-, -, -, -, -, -, -, hx1, hxh, -, -, -, -, hm, hB⟩ := ok_spec h
  set b : ℕ → ℝ := fun j ↦ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) with hbdef
  have hY : modelYQ qp.pr.N qp.pr.δ sp.p θ = TrigMax.trigY (Icc 1 sp.h) b θ := by
    rw [modelYQ, powersBelow_eq h]; rfl
  have hsplit : Icc 1 sp.h = Icc 1 sp.hx ∪ Ioc sp.hx sp.h := by
    ext j; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 sp.hx) (Ioc sp.hx sp.h) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hY2 : TrigMax.trigY (Icc 1 sp.h) b θ =
      TrigMax.trigY (Icc 1 sp.hx) b θ + TrigMax.trigY (Ioc sp.hx sp.h) b θ := by
    unfold TrigMax.trigY; rw [hsplit, Finset.sum_union hdisj]; ring
  have h1 := TrigQ.trigY_le_bound hx1 hm (b := b) (fun j hj1 hjx ↦ as_mem hq h hp hj1 hjx) θ
  have h2 : TrigMax.trigY (Ioc sp.hx sp.h) b θ ≤ fx P sp.eps := by
    refine (TrigMax.trigY_le_sum_abs _ _ θ).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg ?_)) (tail_le hq h hp)
    rw [mem_Ioc] at hj
    have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
    have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
    obtain ⟨hy1, hyN, -⟩ := pow_facts h (by omega : 1 ≤ j) hj.2
    show 0 ≤ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j)
    rw [coeffAQ_prime_pow hp (by omega)]
    exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
      (Isum_nonneg hN hδ (by linarith) hyN.le)) (wq_nonneg (by positivity))
  rw [hY, hY2]
  have := fx_mono (P := P) hB
  rw [fx_add] at this
  linarith

end SQ

/-! ### The list of the primes `p < min(1000, N)` -/

/-- The certificates are those of the primes `p < min(1000, N)`: their primes are the primes
below `m₀`, and either `m₀ ≥ 1000` or `N ≤ m₀` (through `llm ≤ log m₀`, `log N ≤ llm`). -/
def smallsOk (qp : QPair) (l : List SQ) (m₀ llm : ℕ) : Bool :=
  l.map (·.p) == (Sieve.smallPrimes 999).filter (· < m₀) && l.all (·.ok qp) &&
    (1000 ≤ m₀ || (2 ^ P ≤ m₀ * expBigLo llm && qp.pr.lam ≤ llm))

lemma smallsOk_spec {qp : QPair} {l : List SQ} {m₀ llm : ℕ} (h : smallsOk qp l m₀ llm = true) :
    l.map (·.p) = (Sieve.smallPrimes 999).filter (· < m₀) ∧ (∀ sp ∈ l, sp.ok qp = true) ∧
      (1000 ≤ m₀ ∨ (2 ^ P ≤ m₀ * expBigLo llm ∧ qp.pr.lam ≤ llm)) := by
  simp only [smallsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `N ≤ m₀` from `llm ≤ log m₀` and `log N ≤ llm`. -/
lemma N_le_of {qp : QPair} {m₀ llm : ℕ} (h1 : 2 ^ P ≤ m₀ * expBigLo llm) (h2 : qp.pr.lam ≤ llm) :
    qp.pr.N ≤ m₀ := by
  have hm0 : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | h0
    · subst h0; simp at h1
    · exact h0
  have hm0' : (0 : ℝ) < m₀ := by exact_mod_cast hm0
  have hlog : fx P llm ≤ Real.log m₀ := by
    rw [Real.le_log_iff_exp_le hm0']
    have e1 := (expBig_spec llm).1
    have : (1 : ℝ) ≤ m₀ * fx P (expBigLo llm) := by
      unfold fx
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast h1
    have h3 : 1 ≤ (m₀ : ℝ) * Real.exp (-fx P llm) :=
      this.trans (mul_le_mul_of_nonneg_left e1 hm0'.le)
    rw [Real.exp_neg] at h3
    have hpos := Real.exp_pos (fx P llm)
    rw [← div_eq_mul_inv, one_le_div hpos] at h3
    exact h3
  have hN : Real.log qp.pr.N ≤ Real.log m₀ := by
    rw [← Pair.fx_lam]; exact (fx_mono h2).trans hlog
  rw [Pair.N] at hN ⊢
  rw [Real.log_exp] at hN
  rw [← Real.exp_log hm0']
  exact Real.exp_le_exp.mpr hN

/-- **The primes `p < 1000` below `N` are those of the list.** -/
theorem mem_smalls {qp : QPair} {l : List SQ} {m₀ llm : ℕ} (h : smallsOk qp l m₀ llm = true)
    (n : ℕ) : n ∈ l.map (·.p) ↔ n.Prime ∧ n < 1000 ∧ (n : ℝ) < qp.pr.N := by
  obtain ⟨hl, hok, hm⟩ := smallsOk_spec h
  rw [hl, List.mem_filter, Sieve.mem_smallPrimes (by norm_num), decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hn, hp⟩, hnm⟩
    refine ⟨hp, by omega, ?_⟩
    -- `n` is the prime of a certificate, with `h ≥ 1`
    have : n ∈ l.map (·.p) := by
      rw [hl, List.mem_filter, Sieve.mem_smallPrimes (by norm_num), decide_eq_true_eq]
      exact ⟨⟨hn, hp⟩, hnm⟩
    obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp this
    have hsok := hok sp hsp
    have := SQ.pow_lt_N hsok (SQ.ok_spec hsok).2.1
    rwa [pow_one] at this
  · rintro ⟨hp, hn, hnN⟩
    refine ⟨⟨by omega, hp⟩, ?_⟩
    rcases hm with hm | ⟨h1, h2⟩
    · omega
    · have := N_le_of h1 h2
      have : (n : ℝ) < m₀ := lt_of_lt_of_le hnN this
      exact_mod_cast this

lemma nodup_smalls {qp : QPair} {l : List SQ} {m₀ llm : ℕ} (h : smallsOk qp l m₀ llm = true) :
    (l.map (·.p)).Nodup := by
  rw [(smallsOk_spec h).1]; exact (Sieve.smallPrimes_nodup _).filter _

end MertensNote.QRHNum
