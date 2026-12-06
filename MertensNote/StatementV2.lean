/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Statement

/-!
# Theorem 1.1 of the Mertens note, as restated on 6 December 2026

*Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude). Theorem 1.1 now
has three clauses: `c = 0.877` from `10^14`, `0.75` from `10^23`, `0.5` from `10^73`
(`theorem_1_1_v2`). The six clauses of the earlier statement (`theorem_1_1`, in `Statement.lean`) are
kept in Table 2 (`table_2`). `Statement.lean` itself is not changed: about 1600 modules, the data of
the numerics among them, import it.

These are the statements of the IEANTN nodes `MertensBoundsUnderRH` (`theorem_1_1_v2` and
`theorem_1_1_tail`), `MertensBoundsUnderRH_low` (`theorem_1_1_v2_low`) and `MertensBoundsUnderRH_mid`
(`theorem_1_1_v2_mid`).
-/

namespace MertensNote

/-- **Theorem 1.1, (1.4).** Under RH, `|M(x)| ≤ √x exp(c log x / log log x)` with `c = 0.877` for
`x ≥ 10^14`, `c = 0.75` for `x ≥ 10^23` and `c = 0.5` for `x ≥ 10^73`. Since 6 December 2026; until then
Theorem 1.1 was `theorem_1_1`, whose six clauses are now in `table_2`. -/
def theorem_1_1_v2 : Prop :=
  RiemannHypothesis →
    (∀ x : ℝ, 10 ^ 14 ≤ x → |mertens x| ≤ bound 0.877 x) ∧
    (∀ x : ℝ, 10 ^ 23 ≤ x → |mertens x| ≤ bound 0.75 x) ∧
    (∀ x : ℝ, 10 ^ 73 ≤ x → |mertens x| ≤ bound 0.5 x)

/-- **Table 2, column "Theorem 1.1".** Under RH, (1.4) holds with `c = 0.93` for `x ≥ 10^12`, `0.877`
for `x ≥ 10^14`, `0.85` for `x ≥ 10^16`, `0.8` for `x ≥ 10^19`, `0.75` for `x ≥ 10^23`, `0.7` for
`x ≥ 10^28`, `0.6` for `x ≥ 10^42` and `0.5` for `x ≥ 10^73`. -/
def table_2 : Prop :=
  RiemannHypothesis →
    (∀ x : ℝ, 10 ^ 12 ≤ x → |mertens x| ≤ bound 0.93 x) ∧
    (∀ x : ℝ, 10 ^ 14 ≤ x → |mertens x| ≤ bound 0.877 x) ∧
    (∀ x : ℝ, 10 ^ 16 ≤ x → |mertens x| ≤ bound 0.85 x) ∧
    (∀ x : ℝ, 10 ^ 19 ≤ x → |mertens x| ≤ bound 0.8 x) ∧
    (∀ x : ℝ, 10 ^ 23 ≤ x → |mertens x| ≤ bound 0.75 x) ∧
    (∀ x : ℝ, 10 ^ 28 ≤ x → |mertens x| ≤ bound 0.7 x) ∧
    (∀ x : ℝ, 10 ^ 42 ≤ x → |mertens x| ≤ bound 0.6 x) ∧
    (∀ x : ℝ, 10 ^ 73 ≤ x → |mertens x| ≤ bound 0.5 x)

/-- **Theorem 1.1, (1.4), up to `10^219`** (the node `MertensBoundsUnderRH_low`). Under RH, the three
clauses of `theorem_1_1_v2` hold for `x ≤ 10^219`. -/
def theorem_1_1_v2_low : Prop :=
  RiemannHypothesis →
    (∀ x : ℝ, 10 ^ 14 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.877 x) ∧
    (∀ x : ℝ, 10 ^ 23 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.75 x) ∧
    (∀ x : ℝ, 10 ^ 73 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.5 x)

/-- The end of sets 6–8 of the small certificate: `B = 2030443649883725 / 2^27 = 15127984.0609…`, just
below `6570000 log 10` (by less than `2·10^-9`). -/
noncomputable def logEndMid : ℝ := 2030443649883725 / 2 ^ 27

/-- **(1.4) with `c = 1/2` from `10^219` to `e^B`** (sets 6–8; the node `MertensBoundsUnderRH_mid`). -/
def theorem_1_1_v2_mid : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 10 ^ 219 ≤ x → Real.log x ≤ logEndMid → |mertens x| ≤ bound 0.5 x

end MertensNote
