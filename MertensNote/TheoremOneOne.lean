/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.AveragedLow
import MertensNote.AveragedHigh
import MertensNote.Proofs.Prop43
import MertensNote.Numerics.AvData6.Set6
import MertensNote.Numerics.AvLData78.Chain

/-!
# Theorem 1.1, (1.4)

Under RH, (1.4) holds with the six constants of the note's Theorem 1.1 (`theorem_1_1`, in
`Statement.lean`): `c = 0.93` for `x ≥ 10^12`, `0.85` from `10^16`, `0.8` from `10^19`, `0.7` from
`10^28`, `0.6` from `10^42` and `0.5` from `10^73`.

* Up to `x = 10^219`: `theorem_1_1_low` (sets 0–5 of the small certificate, `AveragedLow.lean`).
* Beyond, (1.4) with `c = 1/2`, which implies the six clauses since `bound c x` increases with `c`
  (`bound_mono`):
  - set 6 (`AvData6/`, with the checker of sets 0–5) for `log x` from `504.266…` (just below
    `219 log 10`) to `1512.79…` (`mertens_set_6_of`);
  - sets 7 and 8 (`AvLData78/`, with the checker of sets 9–14) to `15127984.06…`
    (`mertens_sets_7_8_of`);
  - sets 9–14 to `10^40` (`mertens_sets_9_14_of`, `AveragedHigh.lean`);
  - Proposition 4.3 beyond (`bound_half_of_proposition_4_3`).

What remains as hypotheses are the IEANTN nodes `RosserSchoenfeld1962.v1` (E1),
`ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3), as in `Discharge.lean`.
-/

namespace MertensNote

open MertensNote.Fixed MertensNote.SBound

private lemma opt_all_mem {α : Type*} {f : α → Bool} {o : Option α} (h : o.all f = true) :
    ∀ a ∈ o, f a = true := by
  cases o <;> simp_all

open GBound.AvData6 in
/-- **(1.4) with `c = 1/2` on set 6**: `504.266… ≤ log x ≤ 1512.79…`. -/
theorem mertens_set_6_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) (hRH : RiemannHypothesis) {x : ℝ}
    (h1 : fx P n1A6 ≤ Real.log x) (h2 : Real.log x ≤ fx P n2A6) : |mertens x| ≤ bound 0.5 x := by
  have hG := lemma_4_4_of hE2 hE3
  have hσ := lemma_3_4_i_holds
  have hc : fx P (2 ^ 63) ≤ 0.5 := by unfold fx; norm_num
  refine GBound.chain_bound hG hσ hRH fromA6 (fromA6_spec hE1) fromA6_K fromA6_chain fromA6_ne
    (by norm_num) (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromA6_c p hp)).trans hc)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · exact (fx_mono (by simpa using opt_all_mem fromA6_head p hp)).trans h1
  · exact h2.trans (fx_mono (by simpa using opt_all_mem fromA6_last p hp))

open GBoundL.AvLData78 in
/-- **(1.4) with `c = 1/2` on sets 7 and 8**: `1512.79… ≤ log x ≤ 15127984.06…`. -/
theorem mertens_sets_7_8_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) (hRH : RiemannHypothesis) {x : ℝ}
    (h1 : fx P n1M7 ≤ Real.log x) (h2 : Real.log x ≤ fx P n2M8) : |mertens x| ≤ bound 0.5 x := by
  have hG := lemma_4_4_of hE2 hE3
  have hσ := lemma_3_4_i_holds
  have hc : fx P (2 ^ 63) ≤ 0.5 := by unfold fx; norm_num
  refine GBoundL.chain_bound hG hσ hRH fromM7 (fromM7_spec hE1) (fromM7_K hE1) fromM7_chain
    fromM7_ne (by norm_num)
    (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromM7_c p hp)).trans hc)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · exact (fx_mono (by simpa using opt_all_mem fromM7_head p hp)).trans h1
  · exact h2.trans (fx_mono (by simpa using opt_all_mem fromM7_last p hp))

/-- **(1.4) with `c = 1/2` for `x > 10^219`.** -/
theorem mertens_half_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) (hRH : RiemannHypothesis) {x : ℝ} (hx : 10 ^ 219 < x) :
    |mertens x| ≤ bound 0.5 x := by
  have hx0 : 0 < x := lt_trans (by positivity) hx
  -- `log x > 219 log 10 ≥ n1A6`
  obtain ⟨hl1, -⟩ := log_mem (by norm_num) GBound.AvData.l10_ok
  rw [Nat.cast_ofNat] at hl1
  have h219 : (219 : ℝ) * Real.log 10 < Real.log x := by
    have e : Real.log ((10 : ℝ) ^ 219) = 219 * Real.log 10 := by rw [Real.log_pow]; norm_num
    rw [← e]
    exact Real.log_lt_log (by positivity) hx
  have h6 : fx P GBound.AvData6.n1A6 ≤ Real.log x := by
    have hn : GBound.AvData6.n1A6 ≤ 219 * GBound.AvData.l10lo := by decide +kernel
    calc fx P GBound.AvData6.n1A6 ≤ fx P (219 * GBound.AvData.l10lo) := fx_mono hn
      _ = 219 * fx P GBound.AvData.l10lo := by rw [fx_mul_nat]; norm_num
      _ ≤ 219 * Real.log 10 := by linarith
      _ ≤ Real.log x := h219.le
  rcases le_or_gt (Real.log x) (fx P GBound.AvData6.n2A6) with h | h
  · exact mertens_set_6_of hE1 hE2 hE3 hRH h6 h
  have h7 : fx P GBoundL.AvLData78.n1M7 ≤ Real.log x := by
    have hn : GBoundL.AvLData78.n1M7 ≤ GBound.AvData6.n2A6 := by decide +kernel
    exact (fx_mono hn).trans h.le
  rcases le_or_gt (Real.log x) (fx P GBoundL.AvLData78.n2M8) with h' | h'
  · exact mertens_sets_7_8_of hE1 hE2 hE3 hRH h7 h'
  have h9 : fx P GBoundL.AvLData.n1L9 ≤ Real.log x := by
    have hn : GBoundL.AvLData.n1L9 ≤ GBoundL.AvLData78.n2M8 := by decide +kernel
    exact (fx_mono hn).trans h'.le
  rcases le_or_gt (Real.log x) (10 ^ 40) with h'' | h''
  · exact mertens_sets_9_14_of hE1 hE2 hE3 hRH h9 h''
  · exact bound_half_of_proposition_4_3 (proposition_4_3_of hE2 hE3 hE1) hRH x h''.le

/-- **Theorem 1.1, (1.4)**, from `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and
`WeilExplicitFormula.v1`. -/
theorem theorem_1_1_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_1 := by
  intro hRH
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := theorem_1_1_low_of hE2 hE3 hRH
  have high : ∀ c x : ℝ, 0.5 ≤ c → 10 ^ 219 < x → |mertens x| ≤ bound c x := by
    intro c x hc hx
    have hx0 : 0 < x := lt_trans (by positivity) hx
    have he : Real.exp 1 ≤ x := by
      have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h219 : (3 : ℝ) ≤ 10 ^ 219 := by norm_num
      linarith
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr he
    have hlog : 0 ≤ Real.log x := by linarith
    have hloglog : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
    exact (mertens_half_of hE1 hE2 hE3 hRH hx).trans (bound_mono hc hlog hloglog)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l1 x hx h
    · exact high _ x (by norm_num) h
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l2 x hx h
    · exact high _ x (by norm_num) h
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l3 x hx h
    · exact high _ x (by norm_num) h
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l4 x hx h
    · exact high _ x (by norm_num) h
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l5 x hx h
    · exact high _ x (by norm_num) h
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l6 x hx h
    · exact high _ x (by norm_num) h

end MertensNote
