/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.Data.G.Chain
import MertensNote.QRH.DischargeQ
import MertensNote.QRH.TailQ

/-!
# Theorem 1.2 (the case QRH(7/8))

Under QRH(7/8), `|M(x)| ≤ x^{7/8} exp(c log x/log log x)` with `c = 0.2` for `x ≥ 10^85`,
`c = 0.1` for `x ≥ 10^270` and `c = 0.05` for `x ≥ 10^{10^4}` (`theorem_1_2`, in `Statement.lean`):

* for `85 log 10 ≤ log x ≤ 10^10`, Lemma 4.4 under QRH (`lemma_4_4_qrh`) on the chains of
  intervals of the certificate (`Data/G/Chain.lean`): chain `A` with `c = 0.2` up to
  `log x = 270 log 10`, chain `B` with `c = 0.1` up to `10^4 log 10`, chain `C` with `c = 0.05`;
* for `log x ≥ 10^10`, the bound with `c = 0.05` from the last assertion of Theorem 1.2
  (`boundQ_of_tail`);
* and `boundQ c x` increases with `c` (`boundQ_mono`).

What remains as hypotheses are the IEANTN nodes `RosserSchoenfeld1962.v1` (E1),
`ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3).
-/

namespace MertensNote

open MertensNote.Fixed MertensNote.SBound MertensNote.GBoundQ MertensNote.GBoundQ.Data

private lemma opt_all_mem {α : Type*} {f : α → Bool} {o : Option α} (h : o.all f = true) :
    ∀ a ∈ o, f a = true := by
  cases o <;> simp_all

/-- The bound on one chain. -/
private lemma chain_le (hG : lemma_4_4_qrh) (hσ : lemma_3_4_i_qrh) (hQ : QuasiRH (7 / 8))
    {L : List (PSetQ × IvQ)} {n1 n2 cn : ℕ} {c : ℝ}
    (hL : ∀ p ∈ L, p.1.ok = true ∧
      (∀ pc ∈ p.1.ps, ∀ θ, modelXQ pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true)
    (hK : ∀ p ∈ L, ∀ pc ∈ p.1.ps, pc.ModelOK) (hch : chainOkQ L = true) (hne : L ≠ [])
    (hhead : L.head?.all (fun p ↦ p.2.n1 ≤ n1) = true)
    (hlast : L.getLast?.all (fun p ↦ n2 ≤ p.2.n2) = true)
    (hcn : L.all (fun p ↦ p.2.cn ≤ cn) = true) (hc : fx P cn ≤ c) (hc0 : 0 ≤ c)
    {x : ℝ} (hx0 : 0 < x) (h1 : fx P n1 ≤ Real.log x) (h2 : Real.log x ≤ fx P n2) :
    |mertens x| ≤ boundQ c x := by
  refine chain_bound hG hσ hQ L hL hK hch hne hc0
    (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp hcn p hp)).trans hc) hx0
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · exact (fx_mono (by simpa using opt_all_mem hhead p hp)).trans h1
  · exact h2.trans (fx_mono (by simpa using opt_all_mem hlast p hp))

/-- **Theorem 1.2**, from `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and
`WeilExplicitFormula.v1`. -/
theorem theorem_1_2_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_2 := by
  intro hQ
  have hG := lemma_4_4_qrh_of hE2 hE3
  have hσ := lemma_3_4_i_qrh_holds
  have htail := theorem_1_2_tail_of hE1 hE2 hE3
  obtain ⟨hl10, -⟩ := log_mem (by norm_num) l10_ok
  rw [Nat.cast_ofNat] at hl10
  -- the three chains
  have cA : ∀ x : ℝ, 0 < x → fx P n1A ≤ Real.log x → Real.log x ≤ fx P n2A →
      |mertens x| ≤ boundQ 0.2 x := fun x hx0 h1 h2 ↦
    chain_le hG hσ hQ (chainA_spec hE1) (chainA_K hE1) chainA_chain chainA_ne chainA_head
      chainA_last chainA_c (by unfold cnA fx; norm_num) (by norm_num) hx0 h1 h2
  have cB : ∀ x : ℝ, 0 < x → fx P n1B ≤ Real.log x → Real.log x ≤ fx P n2B →
      |mertens x| ≤ boundQ 0.1 x := fun x hx0 h1 h2 ↦
    chain_le hG hσ hQ (chainB_spec hE1) (chainB_K hE1) chainB_chain chainB_ne chainB_head
      chainB_last chainB_c (by unfold cnB fx; norm_num) (by norm_num) hx0 h1 h2
  have cC : ∀ x : ℝ, 0 < x → fx P n1C ≤ Real.log x → Real.log x ≤ fx P n2C →
      |mertens x| ≤ boundQ 0.05 x := fun x hx0 h1 h2 ↦
    chain_le hG hσ hQ (chainC_spec hE1) (chainC_K hE1) chainC_chain chainC_ne chainC_head
      chainC_last chainC_c (by unfold cnC fx; norm_num) (by norm_num) hx0 h1 h2
  have hn2C : fx P n2C = 10 ^ 10 := by rw [n2C_eq, fx_mul_nat, fx_two_pow]; norm_num
  have hBA : fx P n1B ≤ fx P n2A := fx_mono n1B_le_n2A
  have hCB : fx P n1C ≤ fx P n2B := fx_mono n1C_le_n2B
  -- `log x ≥ k log 10 ≥ fx P n1` for `x ≥ 10^k`
  have hstart : ∀ (k : ℕ) (n1 : ℕ), n1 ≤ k * l10lo → ∀ x : ℝ, (10 : ℝ) ^ k ≤ x →
      0 < x ∧ fx P n1 ≤ Real.log x := by
    intro k n1 hn x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    refine ⟨hx0, ?_⟩
    have hlog : (k : ℝ) * Real.log 10 ≤ Real.log x := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hx
    calc fx P n1 ≤ fx P (k * l10lo) := fx_mono hn
      _ = k * fx P l10lo := by rw [fx_mul_nat]
      _ ≤ k * Real.log 10 := mul_le_mul_of_nonneg_left hl10 (Nat.cast_nonneg _)
      _ ≤ Real.log x := hlog
  -- `boundQ` increases with `c` for `log x ≥ 10`
  have hmono : ∀ {c c' x : ℝ}, c ≤ c' → 0 < x → 10 ≤ Real.log x → boundQ c x ≤ boundQ c' x := by
    intro c c' x hcc hx0 hx
    refine boundQ_mono hcc hx0 (by linarith) (Real.log_nonneg (by linarith))
  have h10 : ∀ x : ℝ, fx P n1A ≤ Real.log x → 10 ≤ Real.log x := by
    intro x hx
    have : (10 : ℝ) ≤ fx P n1A := by unfold n1A fx; norm_num
    linarith
  -- `c = 0.05` from `log x ≥ fx P n1C`
  have tC : ∀ x : ℝ, 0 < x → fx P n1C ≤ Real.log x → |mertens x| ≤ boundQ 0.05 x := by
    intro x hx0 h1
    rcases le_or_gt (Real.log x) (fx P n2C) with h | h
    · exact cC x hx0 h1 h
    · exact boundQ_of_tail htail hQ hx0 (by rw [hn2C] at h; exact h.le)
  -- `c = 0.1` from `log x ≥ fx P n1B`
  have tB : ∀ x : ℝ, 0 < x → fx P n1B ≤ Real.log x → |mertens x| ≤ boundQ 0.1 x := by
    intro x hx0 h1
    rcases le_or_gt (Real.log x) (fx P n2B) with h | h
    · exact cB x hx0 h1 h
    · have h10x : 10 ≤ Real.log x := by
        have : (10 : ℝ) ≤ fx P n1B := by unfold n1B fx; norm_num
        linarith
      exact (tC x hx0 (hCB.trans h.le)).trans (hmono (by norm_num) hx0 h10x)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hx0, h1⟩ := hstart 85 n1A n1A_le x (by exact_mod_cast hx)
    rcases le_or_gt (Real.log x) (fx P n2A) with h | h
    · exact cA x hx0 h1 h
    · exact (tB x hx0 (hBA.trans h.le)).trans (hmono (by norm_num) hx0 (h10 x h1))
  · obtain ⟨hx0, h1⟩ := hstart 270 n1B n1B_le x (by exact_mod_cast hx)
    exact tB x hx0 h1
  · have hx' : (10 : ℝ) ^ (10000 : ℕ) ≤ x := by
      rw [show (10000 : ℕ) = 10 ^ 4 by norm_num]; exact hx
    obtain ⟨hx0, h1⟩ := hstart 10000 n1C n1C_le x hx'
    exact tC x hx0 h1

end MertensNote
