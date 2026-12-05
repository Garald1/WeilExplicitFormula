/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.SBoundQ
import MertensNote.QRH.ThreeLinesQ

/-!
# The primes `p ≥ 1000` for `σ̃*` and `v*_j` (QRH)

For a checked certificate `c` of `max X* ≤ S` (`SCertQ.check`):
* `∑_{1000 ≤ p < N} (a*_p)² p^{1/2} ≤ Wb` and `∑_{1000 ≤ p < N} (a*_p)² ≤ Vb` (`bigW_le`, `bigV_le`):
  the bins up to `Y` (`BinsQ.sound`), then either the next table bins (`up = part`), with
  `(a*_p)² p^{1/2} = (H(p)/(1 + p^{-3/4}))²`, `H` non-increasing, or Lemma 3.4 (iii)
  (`up = tail`, `tail_log_le` with `c = -1/4`, `-3/4`);
* for `j ≥ 2`, `a*_{p^j} ≤ 2p^{-7(j-1)/8} a*_p` (`coeffAQ_pow_le`) gives
  `(a*_{p^j})² p^{j/2} ≤ 4·1000^{-5(j-1)/4} (a*_p)² p^{1/2}` and
  `(a*_{p^j})² ≤ 4·1000^{-7(j-1)/4} (a*_p)²` for `p ≥ 1000` (`bigPowW_le`, `bigPowV_le`).
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval
  MertensNote.PrimeTable Finset

/-- `H` is non-increasing on `[A, N]` for `A > 1`, `log A ≥ 2`. -/
theorem antitoneOn_HQ {N δ A : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A) (hlA : 2 ≤ Real.log A) :
    AntitoneOn (HQ N δ) (Set.Icc A N) := by
  have hA0 : 0 < A := by linarith
  have hg := antitoneOn_logPowA (a := 5 / 8) (B := N) (by norm_num) hA0 (by norm_num; linarith)
  have hI : AntitoneOn (Isum N δ) (Set.Icc A N) :=
    (antitoneOn_Isum hN hδ).mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  intro y₁ hy₁ y₂ hy₂ h12
  exact mul_le_mul (hg hy₁ hy₂ h12) (hI hy₁ hy₂ h12) (Isum_nonneg hN hδ (by linarith [hy₂.1]) hy₂.2)
    ((logPowA_nonneg _ (by linarith [hy₂.1])).trans (hg hy₁ hy₂ h12))

namespace Edge

variable (e : Edge)

/-- `y^{-5/4} ≤ r108`, `y^{-7/4} ≤ r148`. -/
def r108 : ℕ := divHi P (2 ^ P) (powLo e.tl 10)
def r148 : ℕ := divHi P (2 ^ P) (powLo e.tl 14)

variable {e}

lemma r108_le (h : e.ok = true) (h10 : 0 < powLo e.tl 10) :
    (e.y : ℝ) ^ (-(5 / 4) : ℝ) ≤ fx P e.r108 := by
  have := rpow_neg_le h h10; norm_num at this ⊢; exact this

lemma r148_le (h : e.ok = true) (h14 : 0 < powLo e.tl 14) :
    (e.y : ℝ) ^ (-(7 / 4) : ℝ) ≤ fx P e.r148 := by
  have := rpow_neg_le h h14; norm_num at this ⊢; exact this

end Edge

/-- `(a*_p)² p^{1/2} ≤ (log p)² Ĩ(p)² p^{-5/4}` and `(a*_p)² ≤ (log p)² Ĩ(p)² p^{-7/4}`. -/
lemma coeffAQ_sq_le {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) {p : ℕ} (hp : p.Prime) (hpN : (p : ℝ) ≤ N) :
    coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤
        Real.log p * (Real.log p * Isum N δ p ^ 2 * (p : ℝ) ^ (-(1 / 4) - 1 : ℝ)) ∧
      coeffAQ N δ p ^ 2 ≤ Real.log p * (Real.log p * Isum N δ p ^ 2 * (p : ℝ) ^ (-(3 / 4) - 1 : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e := coeffAQ_prime_pow (N := N) (δ := δ) hp (j := 1) le_rfl
  rw [pow_one] at e
  have hw := wq_le hp0
  have hw0 := wq_nonneg hp0.le
  have hI := Isum_nonneg hN hδ hp0 hpN
  have hl := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p)
  have ha0 : 0 ≤ coeffAQ N δ p := by
    rw [e]; exact mul_nonneg (mul_nonneg hl hI) hw0
  have ha : coeffAQ N δ p ≤ Real.log p * Isum N δ p * (p : ℝ) ^ (-(7 / 8) : ℝ) := by
    rw [e]; exact mul_le_mul_of_nonneg_left hw (mul_nonneg hl hI)
  have hsq : coeffAQ N δ p ^ 2 ≤ (Real.log p * Isum N δ p * (p : ℝ) ^ (-(7 / 8) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ ha0 ha 2
  have r1 : ((p : ℝ) ^ (-(7 / 8) : ℝ)) ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-(1 / 4) - 1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]; norm_num
  have r2 : ((p : ℝ) ^ (-(7 / 8) : ℝ)) ^ 2 = (p : ℝ) ^ (-(3 / 4) - 1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hs0 := Real.rpow_nonneg hp0.le (1 / 2 : ℝ)
  constructor
  · calc coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ)
        ≤ (Real.log p * Isum N δ p * (p : ℝ) ^ (-(7 / 8) : ℝ)) ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq hs0
      _ = Real.log p * (Real.log p * Isum N δ p ^ 2 *
            (((p : ℝ) ^ (-(7 / 8) : ℝ)) ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ = _ := by rw [r1]
  · calc coeffAQ N δ p ^ 2 ≤ (Real.log p * Isum N δ p * (p : ℝ) ^ (-(7 / 8) : ℝ)) ^ 2 := hsq
      _ = Real.log p * (Real.log p * Isum N δ p ^ 2 * ((p : ℝ) ^ (-(7 / 8) : ℝ)) ^ 2) := by ring
      _ = _ := by rw [r2]

namespace SCertQ

variable (c : SCertQ)

/-- The bounds beyond `Y` for `∑ (a*_p)² p^{1/2}` (`upW`) and `∑ (a*_p)²` (`upV`). -/
def upW : ℕ :=
  match c.up with
  | .none => 0
  | .part g e => (c.nextBin g).cnt * mulHi P (mulHi P e.fac e.fac)
      (mulHi P (c.lastE.1.HH c.lastE.2) (c.lastE.1.HH c.lastE.2))
  | .tail ns => mulHi P c0H (tailG ns) +
      mulHi P (mulHi P c0H (c.lastE.1.y * 2 ^ P) - c.thetaLo)
        (mulHi P c.lastE.1.lh (mulHi P (mulHi P c.lastE.2 c.lastE.2) c.lastE.1.r108))

def upV : ℕ :=
  match c.up with
  | .none => 0
  | .part g e => (c.nextBin g).cnt * mulHi P (mulHi P e.fac e.fac)
      (mulHi P (c.lastE.1.FH c.lastE.2) (c.lastE.1.FH c.lastE.2))
  | .tail ns => mulHi P c0H (tailV ns) +
      mulHi P (mulHi P c0H (c.lastE.1.y * 2 ^ P) - c.thetaLo)
        (mulHi P c.lastE.1.lh (mulHi P (mulHi P c.lastE.2 c.lastE.2) c.lastE.1.r148))

/-- `∑_{1000 ≤ p < N} (a*_p)² p^{1/2} ≤ Wb`, `∑_{1000 ≤ p < N} (a*_p)² ≤ Vb`. -/
def Wb : ℕ := if c.m0 < 1000 then 0 else walkG c.bq.bins c.bq.es + c.upW
def Vb : ℕ := if c.m0 < 1000 then 0 else walkV c.bq.bins c.bq.es + c.upV

/-- The checks that `Wb`, `Vb` need beyond `check`. -/
def bigOk : Bool := 0 < powLo c.lastE.1.tl 10 && 0 < powLo c.lastE.1.tl 14

variable {c}

lemma check_spec (hc : c.check = true) :
    c.qp.ok = true ∧ smallsOk c.qp c.sm c.m0 c.llm = true ∧
      (if c.m0 < 1000 then c.bq.gs == [] else c.bq.ok c.qp && c.upOk) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2⟩

/-- The bins of the next group, as in `part_le`. -/
lemma part_facts (hq : c.qp.ok = true) {g : ℕ} {e : Edge}
    (hg1 : 1 ≤ g) (hglen : c.bq.gs.sum + g ≤ 502) (heok : e.ok = true)
    (hA : (c.nextBin g).A = c.lastE.1.y) (hB : e.y = (c.nextBin g).B) (hlam : c.qp.pr.lam ≤ e.ll) :
    ((Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime).card ≤ (c.nextBin g).cnt ∧
      c.qp.pr.N ≤ e.y := by
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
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
  have hBN : c.qp.pr.N ≤ e.y := by
    have hl := Edge.log_mem heok
    have h1 : Real.log c.qp.pr.N ≤ Real.log e.y := by
      rw [← Pair.fx_lam]; exact (fx_mono hlam).trans hl.1
    exact (Real.log_le_log_iff (by linarith) (Edge.y_pos heok)).mp h1
  refine ⟨le_trans (card_le_card fun p hp ↦ ?_) hcnt.le, hBN⟩
  rw [mem_filter, Finset.mem_Ioo] at hp
  rw [mem_filter, mem_Ioc, hA, ← hB]
  refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
  have h1 : (p : ℝ) < c.qp.pr.N := Nat.lt_ceil.mp hp.1.2
  exact_mod_cast (h1.trans_le hBN).le

/-- The primes `Y < p < N` for `σ̃*`, in the case `part`. -/
lemma partW_le (hq : c.qp.ok = true) (hb : c.bq.ok c.qp = true) {g : ℕ} {e : Edge}
    (hg1 : 1 ≤ g) (hglen : c.bq.gs.sum + g ≤ 502) (heok : e.ok = true)
    (hA : (c.nextBin g).A = c.lastE.1.y) (hB : e.y = (c.nextBin g).B) (hlam : c.qp.pr.lam ≤ e.ll) :
    ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
        coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤
      fx P ((c.nextBin g).cnt * mulHi P (mulHi P e.fac e.fac)
        (mulHi P (c.lastE.1.HH c.lastE.2) (c.lastE.1.HH c.lastE.2))) ∧
    ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime, coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 ≤
      fx P ((c.nextBin g).cnt * mulHi P (mulHi P e.fac e.fac)
        (mulHi P (c.lastE.1.FH c.lastE.2) (c.lastE.1.FH c.lastE.2))) := by
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hYok, hYN, hlogY, hIY⟩ := edgeOk_spec hq (lastE_ok hb)
  have hY2 := (Edge.ok_spec hYok).1
  have hY1 : (1 : ℝ) < c.lastE.1.y := by exact_mod_cast (by omega : 1 < c.lastE.1.y)
  obtain ⟨hcard, hBN⟩ := part_facts hq hg1 hglen heok hA hB hlam
  -- one prime: the factor, `F` and `H` at `Y`
  have hfac : ∀ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
      0 ≤ 1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ)) ∧ 1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ)) ≤ fx P e.fac ∧
        (c.lastE.1.y : ℝ) ≤ p ∧ (p : ℝ) < c.qp.pr.N := by
    intro p hp
    rw [mem_filter, Finset.mem_Ioo] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hpN : (p : ℝ) < c.qp.pr.N := Nat.lt_ceil.mp hp.1.2
    refine ⟨by positivity, le_trans ?_ (Edge.fac_le heok), by exact_mod_cast hp.1.1.le, hpN⟩
    apply one_div_le_one_div_of_le (by positivity)
    have := Real.rpow_le_rpow_of_nonpos hp0 (hpN.le.trans hBN) (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
    linarith
  have hHY := Edge.HQ_le hYok hN hδ hYN.le hIY
  have hFY := Edge.FQ_le hYok hN hδ hYN.le hIY
  have hHm := antitoneOn_HQ hN hδ hY1 (by linarith)
  have hFm := antitoneOn_FQ hN hδ hY1 (by linarith)
  have hYI : (c.lastE.1.y : ℝ) ∈ Set.Icc (c.lastE.1.y : ℝ) c.qp.pr.N := ⟨le_rfl, hYN.le⟩
  set K := ((Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime).card
  have hK : (K : ℝ) ≤ (c.nextBin g).cnt := by exact_mod_cast hcard
  constructor
  · have hpt : ∀ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
        coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤
          fx P (mulHi P e.fac e.fac) * fx P (mulHi P (c.lastE.1.HH c.lastE.2) (c.lastE.1.HH c.lastE.2)) := by
      intro p hp
      obtain ⟨hf0, hf1, hYp, hpN⟩ := hfac p hp
      have hpp := (mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have e2 := (coeffAQ_prime_eq (N := c.qp.pr.N) (δ := c.qp.pr.δ) hpp).2
      have hsq : coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) =
          (coeffAQ c.qp.pr.N c.qp.pr.δ p * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hp0.le]; norm_num
      have hH0 : 0 ≤ HQ c.qp.pr.N c.qp.pr.δ p :=
        mul_nonneg (logPowA_nonneg _ (by linarith)) (Isum_nonneg hN hδ hp0 hpN.le)
      have hHp : HQ c.qp.pr.N c.qp.pr.δ p ≤ fx P (c.lastE.1.HH c.lastE.2) :=
        (hHm hYI ⟨hYp, hpN.le⟩ hYp).trans hHY
      rw [hsq, e2, mul_pow]
      have h1 : (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) ^ 2 ≤ fx P (mulHi P e.fac e.fac) := by
        rw [sq]; exact le_mulHi hf0 hf0 hf1 hf1
      have h2 : HQ c.qp.pr.N c.qp.pr.δ p ^ 2 ≤
          fx P (mulHi P (c.lastE.1.HH c.lastE.2) (c.lastE.1.HH c.lastE.2)) := by
        rw [sq]; exact le_mulHi hH0 hH0 hHp hHp
      rw [mul_comm (HQ _ _ _ ^ 2)]
      exact mul_le_mul h1 h2 (sq_nonneg _) (fx_nonneg _ _)
    calc ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
          coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ)
        ≤ ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
            fx P (mulHi P e.fac e.fac) *
              fx P (mulHi P (c.lastE.1.HH c.lastE.2) (c.lastE.1.HH c.lastE.2)) := sum_le_sum hpt
      _ = K * (fx P (mulHi P e.fac e.fac) *
            fx P (mulHi P (c.lastE.1.HH c.lastE.2) (c.lastE.1.HH c.lastE.2))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (c.nextBin g).cnt * fx P (mulHi P (mulHi P e.fac e.fac)
            (mulHi P (c.lastE.1.HH c.lastE.2) (c.lastE.1.HH c.lastE.2))) :=
          mul_le_mul hK (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
            (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _)) (Nat.cast_nonneg _)
      _ = _ := (fx_mul_nat _ _ _).symm
  · have hpt : ∀ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
        coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 ≤
          fx P (mulHi P e.fac e.fac) * fx P (mulHi P (c.lastE.1.FH c.lastE.2) (c.lastE.1.FH c.lastE.2)) := by
      intro p hp
      obtain ⟨hf0, hf1, hYp, hpN⟩ := hfac p hp
      have hpp := (mem_filter.mp hp).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have e1 := (coeffAQ_prime_eq (N := c.qp.pr.N) (δ := c.qp.pr.δ) hpp).1
      have hF0 : 0 ≤ FQ c.qp.pr.N c.qp.pr.δ p := FQ_nonneg hN hδ (by linarith) hpN.le
      have hFp : FQ c.qp.pr.N c.qp.pr.δ p ≤ fx P (c.lastE.1.FH c.lastE.2) :=
        (hFm hYI ⟨hYp, hpN.le⟩ hYp).trans hFY
      rw [e1, mul_pow]
      have h1 : (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) ^ 2 ≤ fx P (mulHi P e.fac e.fac) := by
        rw [sq]; exact le_mulHi hf0 hf0 hf1 hf1
      have h2 : FQ c.qp.pr.N c.qp.pr.δ p ^ 2 ≤
          fx P (mulHi P (c.lastE.1.FH c.lastE.2) (c.lastE.1.FH c.lastE.2)) := by
        rw [sq]; exact le_mulHi hF0 hF0 hFp hFp
      rw [mul_comm (FQ _ _ _ ^ 2)]
      exact mul_le_mul h1 h2 (sq_nonneg _) (fx_nonneg _ _)
    calc ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime, coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2
        ≤ ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
            fx P (mulHi P e.fac e.fac) *
              fx P (mulHi P (c.lastE.1.FH c.lastE.2) (c.lastE.1.FH c.lastE.2)) := sum_le_sum hpt
      _ = K * (fx P (mulHi P e.fac e.fac) *
            fx P (mulHi P (c.lastE.1.FH c.lastE.2) (c.lastE.1.FH c.lastE.2))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (c.nextBin g).cnt * fx P (mulHi P (mulHi P e.fac e.fac)
            (mulHi P (c.lastE.1.FH c.lastE.2) (c.lastE.1.FH c.lastE.2))) :=
          mul_le_mul hK (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
            (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _)) (Nat.cast_nonneg _)
      _ = _ := (fx_mul_nat _ _ _).symm

/-- The fixed-point form of the term `(c₀Y - θ(Y)) f(Y)` of Lemma 3.4 (iii). -/
lemma rs_term_le {Y : ℕ} {θY f : ℝ} {tl F : ℕ} (hf0 : 0 ≤ f) (hf : f ≤ fx P F) (hY0 : (0 : ℝ) ≤ Y)
    (hθ : fx P tl ≤ θY) :
    (1.03883 * (Y : ℝ) - θY) * f ≤ fx P (mulHi P (mulHi P c0H (Y * 2 ^ P) - tl) F) := by
  rcases le_or_gt (1.03883 * (Y : ℝ) - θY) 0 with hD | hD
  · exact (mul_nonpos_of_nonpos_of_nonneg hD hf0).trans (fx_nonneg _ _)
  · have hc0 : 1.03883 * (Y : ℝ) ≤ fx P (mulHi P c0H (Y * 2 ^ P)) := by
      refine le_mulHi (by norm_num) hY0 c0H_ge ?_
      rw [fx_mul_nat, fx_two_pow, mul_one]
    have hD' : 1.03883 * (Y : ℝ) - θY ≤ fx P (mulHi P c0H (Y * 2 ^ P) - tl) :=
      le_trans (by linarith) fz_nat_sub_le
    exact le_mulHi hD.le hf0 hD' hf

/-- The primes `Y < p < N`, in the case `tail`. -/
lemma tailWV_le (hRS : Inputs.PsiBoundRS62) (hq : c.qp.ok = true) (hb : c.bq.ok c.qp = true)
    (hsm : smallsOk c.qp c.sm c.m0 c.llm = true) (hbig : c.bigOk = true) {ns : List (ℕ × ℕ)}
    (ht : tailOk c.qp c.lastE.1.ll ns = true) :
    ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
        coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤
      fx P (mulHi P c0H (tailG ns) + mulHi P (mulHi P c0H (c.lastE.1.y * 2 ^ P) - c.thetaLo)
        (mulHi P c.lastE.1.lh (mulHi P (mulHi P c.lastE.2 c.lastE.2) c.lastE.1.r108))) ∧
    ∑ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime, coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 ≤
      fx P (mulHi P c0H (tailV ns) + mulHi P (mulHi P c0H (c.lastE.1.y * 2 ^ P) - c.thetaLo)
        (mulHi P c.lastE.1.lh (mulHi P (mulHi P c.lastE.2 c.lastE.2) c.lastE.1.r148))) := by
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hYok, hYN, hlogY, hIY⟩ := edgeOk_spec hq (lastE_ok hb)
  have hY2 := (Edge.ok_spec hYok).1
  have hy0 := Edge.y_pos hYok
  have hy1 : (1 : ℝ) ≤ c.lastE.1.y := by exact_mod_cast (by omega : 1 ≤ c.lastE.1.y)
  have hθ := thetaLo_le hq hb hsm
  simp only [bigOk, Bool.and_eq_true, decide_eq_true_eq] at hbig
  have hl := Edge.log_mem hYok
  have hlog0 : 0 ≤ Real.log c.lastE.1.y := Real.log_nonneg hy1
  have hI0 := Isum_nonneg hN hδ hy0 hYN.le
  have hI2 : Isum c.qp.pr.N c.qp.pr.δ c.lastE.1.y ^ 2 ≤ fx P (mulHi P c.lastE.2 c.lastE.2) := by
    rw [sq]; exact le_mulHi hI0 hI0 hIY hIY
  -- the sums over the primes, by `tail_log_le`
  have hsumW : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) < c.qp.pr.N) →
      ∑ p ∈ s, coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤
        ∑ p ∈ s, Real.log p * (Real.log p * Isum c.qp.pr.N c.qp.pr.δ p ^ 2 *
          (p : ℝ) ^ (-(1 / 4) - 1 : ℝ)) :=
    fun s hs ↦ sum_le_sum fun p hp ↦ (coeffAQ_sq_le hN hδ (hs p hp).1 (hs p hp).2.le).1
  have hsumV : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ (p : ℝ) < c.qp.pr.N) →
      ∑ p ∈ s, coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 ≤
        ∑ p ∈ s, Real.log p * (Real.log p * Isum c.qp.pr.N c.qp.pr.δ p ^ 2 *
          (p : ℝ) ^ (-(3 / 4) - 1 : ℝ)) :=
    fun s hs ↦ sum_le_sum fun p hp ↦ (coeffAQ_sq_le hN hδ (hs p hp).1 (hs p hp).2.le).2
  have hs : ∀ p ∈ (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime,
      p.Prime ∧ (p : ℝ) < c.qp.pr.N := fun p hp ↦ by
    rw [mem_filter, Finset.mem_Ioo] at hp; exact ⟨hp.2, Nat.lt_ceil.mp hp.1.2⟩
  have hW := tail_log_le hRS hq ht hY2 hl.1 hYN (c := -(1 / 4)) (by norm_num)
    (KaH := KaG) (KbH := KbG) (fun a b ha hb hab ↦ KG_le hab ha hb)
  have hV := tail_log_le hRS hq ht hY2 hl.1 hYN (c := -(3 / 4)) (by norm_num)
    (KaH := KaV) (KbH := KbV) (fun a b ha hb hab ↦ KV_le hab ha hb)
  have hW' := (hsumW _ hs).trans hW
  have hV' := (hsumV _ hs).trans hV
  have hr108 := Edge.r108_le hYok hbig.1
  have hr148 := Edge.r148_le hYok hbig.2
  have e54 : (c.lastE.1.y : ℝ) ^ (-(1 / 4) - 1 : ℝ) = (c.lastE.1.y : ℝ) ^ (-(5 / 4) : ℝ) := by norm_num
  have e74 : (c.lastE.1.y : ℝ) ^ (-(3 / 4) - 1 : ℝ) = (c.lastE.1.y : ℝ) ^ (-(7 / 4) : ℝ) := by norm_num
  have hfW : Real.log c.lastE.1.y * Isum c.qp.pr.N c.qp.pr.δ c.lastE.1.y ^ 2 *
      (c.lastE.1.y : ℝ) ^ (-(1 / 4) - 1 : ℝ) ≤
        fx P (mulHi P c.lastE.1.lh (mulHi P (mulHi P c.lastE.2 c.lastE.2) c.lastE.1.r108)) := by
    rw [e54, mul_assoc]
    exact le_mulHi hlog0 (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hy0.le _)) hl.2
      (le_mulHi (sq_nonneg _) (Real.rpow_nonneg hy0.le _) hI2 hr108)
  have hfV : Real.log c.lastE.1.y * Isum c.qp.pr.N c.qp.pr.δ c.lastE.1.y ^ 2 *
      (c.lastE.1.y : ℝ) ^ (-(3 / 4) - 1 : ℝ) ≤
        fx P (mulHi P c.lastE.1.lh (mulHi P (mulHi P c.lastE.2 c.lastE.2) c.lastE.1.r148)) := by
    rw [e74, mul_assoc]
    exact le_mulHi hlog0 (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hy0.le _)) hl.2
      (le_mulHi (sq_nonneg _) (Real.rpow_nonneg hy0.le _) hI2 hr148)
  have hf0 : ∀ cc : ℝ, 0 ≤ Real.log c.lastE.1.y * Isum c.qp.pr.N c.qp.pr.δ c.lastE.1.y ^ 2 *
      (c.lastE.1.y : ℝ) ^ cc := fun cc ↦
    mul_nonneg (mul_nonneg hlog0 (sq_nonneg _)) (Real.rpow_nonneg hy0.le _)
  constructor
  · refine hW'.trans ?_
    rw [fx_add]
    refine add_le_add ?_ (rs_term_le (hf0 _) hfW hy0.le hθ)
    exact le_mulHi (by norm_num) (fx_nonneg _ _) c0H_ge le_rfl
  · refine hV'.trans ?_
    rw [fx_add]
    refine add_le_add ?_ (rs_term_le (hf0 _) hfV hy0.le hθ)
    exact le_mulHi (by norm_num) (fx_nonneg _ _) c0H_ge le_rfl

/-- **The primes `p ≥ 1000`**: `∑ (a*_p)² p^{1/2} ≤ Wb`, `∑ (a*_p)² ≤ Vb`. -/
theorem big_le (hRS : Inputs.PsiBoundRS62) (hc : c.check = true) (hbig : c.bigOk = true) :
    ∑ p ∈ (primesBelow c.qp.pr.N).filter (fun p ↦ ¬ p < 1000),
        coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ fx P c.Wb ∧
      ∑ p ∈ (primesBelow c.qp.pr.N).filter (fun p ↦ ¬ p < 1000),
        coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 ≤ fx P c.Vb := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hq, hsm⟩, hcase⟩, -⟩ := hc
  obtain ⟨-, -, hm0⟩ := smallsOk_spec hsm
  unfold Wb Vb
  split_ifs at hcase ⊢ with hm
  · -- no prime `p ≥ 1000` below `N`
    rcases hm0 with h | ⟨h1, h2⟩
    · omega
    · have hNm := N_le_of h1 h2
      have hempty : (primesBelow c.qp.pr.N).filter (fun p ↦ ¬ p < 1000) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxpb, hx1000⟩ := mem_filter.mp hx
        have hxN : (x : ℝ) < c.qp.pr.N := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hxpb).1)
        have : (x : ℝ) < c.m0 := lt_of_lt_of_le hxN hNm
        have : x < c.m0 := by exact_mod_cast this
        omega
      rw [hempty, sum_empty, sum_empty]
      exact ⟨fx_nonneg _ _, fx_nonneg _ _⟩
  · simp only [Bool.and_eq_true] at hcase
    obtain ⟨hb, hup⟩ := hcase
    obtain ⟨h999, -, hG1, hV1, -⟩ := BinsQ.sound hq hb
    have hlast := lastE_ok hb
    obtain ⟨hYok, hYN, hlogY, hIY⟩ := edgeOk_spec hq hlast
    have hYeq : c.bq.Y = c.lastE.1.y := rfl
    rw [hYeq] at h999 hG1 hV1
    have hYN' : c.lastE.1.y < ⌈c.qp.pr.N⌉₊ := Nat.lt_ceil.mpr hYN
    have hsplit : (primesBelow c.qp.pr.N).filter (fun x ↦ ¬ x < 1000) =
        (Ioc 999 c.lastE.1.y).filter Nat.Prime ∪
          (Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime := by
      ext x
      simp only [primesBelow, mem_filter, mem_range, mem_union, mem_Ioc, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases Nat.lt_or_ge c.lastE.1.y x with h | h
        · right; exact ⟨⟨h, h1⟩, h2⟩
        · left; exact ⟨⟨by omega, h⟩, h2⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨by omega, h3⟩, by omega⟩
        · exact ⟨⟨h2, h3⟩, by omega⟩
    have hdisj : Disjoint ((Ioc 999 c.lastE.1.y).filter Nat.Prime)
        ((Finset.Ioo c.lastE.1.y ⌈c.qp.pr.N⌉₊).filter Nat.Prime) :=
      disjoint_filter_filter (by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [mem_Ioc] at h1; rw [Finset.mem_Ioo] at h2; omega)
    rw [hsplit, sum_union hdisj, sum_union hdisj, fx_add, fx_add]
    unfold upOk at hup
    unfold upW upV
    rcases hc' : c.up with _ | ⟨g, e⟩ | ns
    · rw [hc'] at hup; simp at hup
    · rw [hc'] at hup
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hup
      obtain ⟨⟨⟨⟨⟨hg1, hglen⟩, heok⟩, hA⟩, hB⟩, hlam⟩ := hup
      obtain ⟨h1, h2⟩ := partW_le hq hb hg1 hglen heok hA hB hlam
      exact ⟨add_le_add hG1 h1, add_le_add hV1 h2⟩
    · rw [hc'] at hup
      obtain ⟨h1, h2⟩ := tailWV_le hRS hq hb hsm hbig hup
      exact ⟨add_le_add hG1 h1, add_le_add hV1 h2⟩

end SCertQ

end MertensNote.QRHNum
