/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.TheoremOneOneLow
import MertensNote.TheoremOneOneParts

/-!
# Theorem 1.1, (1.4), and Table 2

* `theorem_1_1_v2_of`: Theorem 1.1 as restated on 6 December 2026 (`theorem_1_1_v2`, in
  `StatementV2.lean`): under RH, (1.4) holds with `c = 0.877` for `x ≥ 10^14`, `c = 0.75` for
  `x ≥ 10^23` and `c = 0.5` for `x ≥ 10^73`. It is assembled from the three pieces that are the
  IEANTN nodes: `theorem_1_1_v2_low_of` (`MertensBoundsUnderRH_low`, below `10^219`),
  `theorem_1_1_v2_mid_of` (`MertensBoundsUnderRH_mid`, from `10^219` to `e^B`) and
  `theorem_1_1_v2_of_parts` (`MertensBoundsUnderRH`, beyond `e^B`, and the assembly).
* `theorem_1_1_of`: the earlier statement (`theorem_1_1`, in `Statement.lean`), with the six values
  of `c` of sets 0–5 of the small certificate: below `10^219` it is `theorem_1_1_low`; beyond,
  (1.4) with `c = 1/2` (`mertens_half_of`).
* `table_2_of`: the column "Theorem 1.1" of Table 2 of the note (`table_2`), the eight clauses of
  the two statements above.

What remains as hypotheses are the IEANTN nodes `RosserSchoenfeld1962.v1` (E1),
`ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3), as in `Discharge.lean`.
-/

namespace MertensNote

/-- **Theorem 1.1, (1.4)**, from `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and
`WeilExplicitFormula.v1`. -/
theorem theorem_1_1_v2_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_1_v2 :=
  theorem_1_1_v2_of_parts (theorem_1_1_v2_low_of hE2 hE3) (theorem_1_1_v2_mid_of hE1 hE2 hE3)
    hE1 hE2 hE3

/-- (1.4) with any `c ≥ 1/2` beyond `10^219`. -/
private lemma high_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) (hRH : RiemannHypothesis) :
    ∀ c x : ℝ, 0.5 ≤ c → 10 ^ 219 < x → |mertens x| ≤ bound c x := by
  intro c x hc hx
  obtain ⟨hlog, hloglog⟩ :=
    log_loglog_nonneg (x := x) (by linarith [show (3 : ℝ) ≤ 10 ^ 219 by norm_num])
  exact (mertens_half_of hE1 hE2 hE3 hRH hx).trans (bound_mono hc hlog hloglog)

/-- **The earlier Theorem 1.1** (six clauses), from `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and
`WeilExplicitFormula.v1`. -/
theorem theorem_1_1_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_1 := by
  intro hRH
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := theorem_1_1_low_of hE2 hE3 hRH
  have high := high_of hE1 hE2 hE3 hRH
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

/-- **Table 2, column "Theorem 1.1"**, from `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and
`WeilExplicitFormula.v1`. -/
theorem table_2_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : table_2 := by
  intro hRH
  obtain ⟨c12, c16, c19, c28, c42, c73⟩ := theorem_1_1_of hE1 hE2 hE3 hRH
  obtain ⟨n14, n23, -⟩ := theorem_1_1_v2_of hE1 hE2 hE3 hRH
  exact ⟨c12, n14, c16, c19, n23, c28, c42, c73⟩

end MertensNote
