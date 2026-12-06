/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Discharge
import MertensNote.StatementV2
import MertensNote.AveragedHigh
import MertensNote.Proofs.Prop43
import MertensNote.Numerics.AvData6.Set6
import MertensNote.Numerics.AvLData78.Chain

/-!
# Theorem 1.1 beyond `10^219`: the pieces `MertensBoundsUnderRH_mid` and `MertensBoundsUnderRH`

Beyond `10^219`, (1.4) holds with `c = 1/2`, which implies the three clauses of `theorem_1_1_v2` since
`bound c x` increases with `c` (`bound_mono`):
- set 6 (`AvData6/`, with the checker of sets 0–5) for `log x` from `504.266…` (just below
  `219 log 10`) to `1512.79…` (`mertens_set_6_of`);
- sets 7 and 8 (`AvLData78/`, with the checker of sets 9–14) to `B = 15127984.06…`
  (`mertens_sets_7_8_of`); together, `theorem_1_1_v2_mid_of` (the node `MertensBoundsUnderRH_mid`);
- sets 9–14 to `10^40` (`mertens_sets_9_14_of`, `AveragedHigh.lean`);
- Proposition 4.3 beyond (`bound_half_of_proposition_4_3`).

`theorem_1_1_v2_of_parts` is the node `MertensBoundsUnderRH`: from `theorem_1_1_v2_low` (below
`10^219`), `theorem_1_1_v2_mid` (from `10^219` to `e^B`) and the IEANTN nodes `RosserSchoenfeld1962.v1` (E1),
`ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3), it proves `theorem_1_1_v2`. This file
imports neither the data of sets 0–5 nor the decade data (`DecData/`), which only
`theorem_1_1_v2_low_of` needs.
-/

namespace MertensNote

/-- `log 10 ∈ [l10lo', l10hi']/2^64`: the same bounds as `GBound.AvData.l10_ok`, restated here so that
this file does not import the data of sets 0–5. -/
def l10lo' : ℕ := 42475197918399868763
def l10hi' : ℕ := 42475197918399869276
theorem l10_ok' : SBound.logOk 10 l10lo' l10hi' = true := by decide +kernel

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
  obtain ⟨hl1, -⟩ := log_mem (by norm_num) l10_ok'
  rw [Nat.cast_ofNat] at hl1
  have h219 : (219 : ℝ) * Real.log 10 < Real.log x := by
    have e : Real.log ((10 : ℝ) ^ 219) = 219 * Real.log 10 := by rw [Real.log_pow]; norm_num
    rw [← e]
    exact Real.log_lt_log (by positivity) hx
  have h6 : fx P GBound.AvData6.n1A6 ≤ Real.log x := by
    have hn : GBound.AvData6.n1A6 ≤ 219 * l10lo' := by decide +kernel
    calc fx P GBound.AvData6.n1A6 ≤ fx P (219 * l10lo') := fx_mono hn
      _ = 219 * fx P l10lo' := by rw [fx_mul_nat]; norm_num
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

/-- `B`, the end of set 8 and the start of set 9. -/
lemma fx_n2M8 : fx P GBoundL.AvLData78.n2M8 = logEndMid := by
  unfold fx logEndMid GBoundL.AvLData78.n2M8; norm_num

lemma fx_n1L9 : fx P GBoundL.AvLData.n1L9 = logEndMid := by
  unfold fx logEndMid GBoundL.AvLData.n1L9; norm_num

/-- `log x > 219 log 10 ≥ n1A6` for `x ≥ 10^219`. -/
lemma fx_n1A6_le {x : ℝ} (hx : 10 ^ 219 ≤ x) : fx P GBound.AvData6.n1A6 ≤ Real.log x := by
  obtain ⟨hl1, -⟩ := log_mem (by norm_num) l10_ok'
  rw [Nat.cast_ofNat] at hl1
  have h219 : (219 : ℝ) * Real.log 10 ≤ Real.log x := by
    have e : Real.log ((10 : ℝ) ^ 219) = 219 * Real.log 10 := by rw [Real.log_pow]; norm_num
    rw [← e]
    exact Real.log_le_log (by positivity) hx
  have hn : GBound.AvData6.n1A6 ≤ 219 * l10lo' := by decide +kernel
  calc fx P GBound.AvData6.n1A6 ≤ fx P (219 * l10lo') := fx_mono hn
    _ = 219 * fx P l10lo' := by rw [fx_mul_nat]; norm_num
    _ ≤ 219 * Real.log 10 := by linarith
    _ ≤ Real.log x := h219

/-- **(1.4) with `c = 1/2` from `10^219` to `e^B`** (sets 6–8; the node `MertensBoundsUnderRH_mid`),
from `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and `WeilExplicitFormula.v1`. -/
theorem theorem_1_1_v2_mid_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_1_v2_mid := by
  intro hRH x hx hB
  rcases le_or_gt (Real.log x) (fx P GBound.AvData6.n2A6) with h | h
  · exact mertens_set_6_of hE1 hE2 hE3 hRH (fx_n1A6_le hx) h
  have h7 : fx P GBoundL.AvLData78.n1M7 ≤ Real.log x := by
    have hn : GBoundL.AvLData78.n1M7 ≤ GBound.AvData6.n2A6 := by decide +kernel
    exact (fx_mono hn).trans h.le
  exact mertens_sets_7_8_of hE1 hE2 hE3 hRH h7 (fx_n2M8 ▸ hB)

/-- `0 ≤ log x` and `0 ≤ log log x` for `x ≥ 3`. -/
lemma log_loglog_nonneg {x : ℝ} (hx : 3 ≤ x) : 0 ≤ Real.log x ∧ 0 ≤ Real.log (Real.log x) := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans hx
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr he
  exact ⟨by linarith, Real.log_nonneg hlog1⟩

/-- **Theorem 1.1, (1.4)** (the node `MertensBoundsUnderRH`), from `theorem_1_1_v2_low`,
`theorem_1_1_v2_mid`, `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and `WeilExplicitFormula.v1`: beyond
`e^B`, sets 9–14 and Proposition 4.3. -/
theorem theorem_1_1_v2_of_parts (hlow : theorem_1_1_v2_low) (hmid : theorem_1_1_v2_mid)
    (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_1_v2 := by
  intro hRH
  obtain ⟨l1, l2, l3⟩ := hlow hRH
  have half : ∀ x : ℝ, 10 ^ 219 < x → |mertens x| ≤ bound 0.5 x := by
    intro x hx
    rcases le_or_gt (Real.log x) logEndMid with h | h
    · exact hmid hRH x hx.le h
    rcases le_or_gt (Real.log x) (10 ^ 40) with h' | h'
    · exact mertens_sets_9_14_of hE1 hE2 hE3 hRH (fx_n1L9 ▸ h.le) h'
    · exact bound_half_of_proposition_4_3 (proposition_4_3_of hE2 hE3 hE1) hRH x h'.le
  have high : ∀ c x : ℝ, 0.5 ≤ c → 10 ^ 219 < x → |mertens x| ≤ bound c x := by
    intro c x hc hx
    obtain ⟨hlog, hloglog⟩ := log_loglog_nonneg (x := x) (by linarith [show (3 : ℝ) ≤ 10 ^ 219 by norm_num])
    exact (half x hx).trans (bound_mono hc hlog hloglog)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l1 x hx h
    · exact high _ x (by norm_num) h
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l2 x hx h
    · exact high _ x (by norm_num) h
  · rcases le_or_gt x (10 ^ 219) with h | h
    · exact l3 x hx h
    · exact high _ x (by norm_num) h

end MertensNote
