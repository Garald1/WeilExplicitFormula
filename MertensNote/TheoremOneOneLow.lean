/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.AveragedLow
import MertensNote.Decades
import MertensNote.StatementV2

/-!
# Theorem 1.1 up to `10^219`: the piece `MertensBoundsUnderRH_low`

`theorem_1_1_v2_low`: under RH, (1.4) holds for `x ≤ 10^219` with `c = 0.877` from `10^14`, `c = 0.75`
from `10^23` and `c = 0.5` from `10^73`.

* `c = 0.877`: on `[10^14, 10^15]` and `[10^15, 10^16]`, the decades 14 and 15 of the decade
  certificate (`DecData/`, constants `0.877` and `0.858`); from `10^16`, the clause `c = 0.85` of
  sets 0–5 of the small certificate (`theorem_1_1_low`, `AveragedLow.lean`).
* `c = 0.75`: on the decades 23 to 27 (constants `0.747`, `0.735`, `0.725`, `0.715`, `0.706`); from
  `10^28`, the clause `c = 0.7` of `theorem_1_1_low`.
* `c = 0.5`: the clause `c = 0.5` of `theorem_1_1_low`.

What remains as hypotheses are the IEANTN nodes `ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1`
(E3), as in `Discharge.lean`.
-/

namespace MertensNote

open MertensNote.GBound MertensNote.GBound.DecData MertensNote.Fixed MertensNote.SBound

/-- `0 ≤ log x` and `0 ≤ log log x` for `x ≥ 3`. -/
private lemma log_loglog_nonneg_low {x : ℝ} (hx : 3 ≤ x) :
    0 ≤ Real.log x ∧ 0 ≤ Real.log (Real.log x) := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans hx
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr he
  exact ⟨by linarith, Real.log_nonneg hlog1⟩

/-- **Theorem 1.1 up to `10^219`** (the node `MertensBoundsUnderRH_low`), from `ZetaHadamard.v1` and
`WeilExplicitFormula.v1`. -/
theorem theorem_1_1_v2_low_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula) :
    theorem_1_1_v2_low := by
  intro hRH
  have hG := lemma_4_4_of hE2 hE3
  have hσ := lemma_3_4_i_holds
  obtain ⟨-, l16, -, l28, -, l73⟩ := theorem_1_1_low_of hE2 hE3 hRH
  have e877 : (((0.877 : ℚ) : ℝ)) = 0.877 := by norm_num
  have e75 : (((0.75 : ℚ) : ℝ)) = 0.75 := by norm_num
  have d14 := decade_of (k := 14) (c := 0.877) hRH hG hσ chainD14_spec chainD14_K chainD14_chain
    chainD14_ne chainD14_c (by unfold fx cD14; norm_num) chainD14_head chainD14_last
  have d15 := decade_of (k := 15) (c := 0.877) hRH hG hσ chainD15_spec chainD15_K chainD15_chain
    chainD15_ne chainD15_c (by unfold fx cD15; norm_num) chainD15_head chainD15_last
  have d23 := decade_of (k := 23) (c := 0.75) hRH hG hσ chainD23_spec chainD23_K chainD23_chain
    chainD23_ne chainD23_c (by unfold fx cD23; norm_num) chainD23_head chainD23_last
  have d24 := decade_of (k := 24) (c := 0.75) hRH hG hσ chainD24_spec chainD24_K chainD24_chain
    chainD24_ne chainD24_c (by unfold fx cD24; norm_num) chainD24_head chainD24_last
  have d25 := decade_of (k := 25) (c := 0.75) hRH hG hσ chainD25_spec chainD25_K chainD25_chain
    chainD25_ne chainD25_c (by unfold fx cD25; norm_num) chainD25_head chainD25_last
  have d26 := decade_of (k := 26) (c := 0.75) hRH hG hσ chainD26_spec chainD26_K chainD26_chain
    chainD26_ne chainD26_c (by unfold fx cD26; norm_num) chainD26_head chainD26_last
  have d27 := decade_of (k := 27) (c := 0.75) hRH hG hσ chainD27_spec chainD27_K chainD27_chain
    chainD27_ne chainD27_c (by unfold fx cD27; norm_num) chainD27_head chainD27_last
  rw [e877] at d14 d15
  rw [e75] at d23 d24 d25 d26 d27
  refine ⟨fun x hx hx' ↦ ?_, fun x hx hx' ↦ ?_, fun x hx hx' ↦ l73 x hx hx'⟩
  · rcases le_or_gt x (10 ^ 15) with h | h
    · exact d14 x hx (h.trans (by norm_num))
    rcases le_or_gt x (10 ^ 16) with h' | h'
    · exact d15 x h.le (h'.trans (by norm_num))
    obtain ⟨hlog, hloglog⟩ := log_loglog_nonneg_low (x := x) (by linarith)
    exact (l16 x h'.le hx').trans (bound_mono (by norm_num) hlog hloglog)
  · rcases le_or_gt x (10 ^ 24) with h | h
    · exact d23 x hx (h.trans (by norm_num))
    rcases le_or_gt x (10 ^ 25) with h' | h'
    · exact d24 x h.le (h'.trans (by norm_num))
    rcases le_or_gt x (10 ^ 26) with h'' | h''
    · exact d25 x h'.le (h''.trans (by norm_num))
    rcases le_or_gt x (10 ^ 27) with h₃ | h₃
    · exact d26 x h''.le (h₃.trans (by norm_num))
    rcases le_or_gt x (10 ^ 28) with h₄ | h₄
    · exact d27 x h₃.le (h₄.trans (by norm_num))
    obtain ⟨hlog, hloglog⟩ := log_loglog_nonneg_low (x := x) (by linarith)
    exact (l28 x h₄.le hx').trans (bound_mono (by norm_num) hlog hloglog)

end MertensNote
