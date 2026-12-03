/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Discharge
import MertensNote.Statement
import MertensNote.Numerics.AvLData.Chain

/-!
# (1.4) with `c = 1/2` from `log x = 15127984.06…` to `log x = 10^40` (sets 9–14)

Under RH, `|M(x)| ≤ √x exp((1/2) log x/log log x)` for `log x` between the start of set 9 of the
note's small certificate (`L₁ = 15127984.06…`, about `x = 10^{6570000}`) and `10^40`: sets 9–14,
checked by the kernel, from Lemma 4.4 (in the scaled fixed point of `GBoundL`).

* `SRSData/`: `S ≥ max X` for the 77 pairs `(N, δ)` of these sets, from Rosser and Schoenfeld;
* `ModelLData/`: bounds for `G(±1)`, `G(±λ_j)` and `σ̃` for the same pairs;
* `AvLData/`: the 6 sets of pieces (`𝔐_j ≤ e^{Sm}` and `𝔈_j ≤ e^{lE}` checked by `PieceL.mOk`) and
  the 723 intervals `[L₁, L₂]` with their `l`, each checked by `IvL.check`, chained up to
  `L₂ ≥ 10^40`.

What remains as hypotheses are the IEANTN nodes `RosserSchoenfeld1962.v1` (E1),
`ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3), as in `Discharge.lean`.
-/

namespace MertensNote

open MertensNote.GBoundL MertensNote.GBoundL.AvLData MertensNote.Fixed MertensNote.SBound

private lemma opt_all' {α : Type*} {f : α → Bool} {o : Option α} (h : o.all f = true) :
    ∀ a ∈ o, f a = true := by
  cases o <;> simp_all

/-- **(1.4) with `c = 1/2` for `15127984.06… ≤ log x ≤ 10^40`** (sets 9–14 of the small certificate),
from `RosserSchoenfeld1962.v1`, `ZetaHadamard.v1` and `WeilExplicitFormula.v1`. -/
theorem mertens_sets_9_14_of (hE1 : Inputs.PsiBoundRS62) (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) (hRH : RiemannHypothesis) {x : ℝ}
    (h1 : fx P n1L9 ≤ Real.log x) (h2 : Real.log x ≤ 10 ^ 40) : |mertens x| ≤ bound 0.5 x := by
  have hG := lemma_4_4_of hE2 hE3
  have hσ := lemma_3_4_i_holds
  have hc : fx P (2 ^ 63) ≤ 0.5 := by unfold fx; norm_num
  have htop : (10 : ℝ) ^ 40 = fx P (10 ^ 40 * 2 ^ 64) := by unfold fx; norm_num
  refine chain_bound hG hσ hRH fromL9 (fromL9_spec hE1) (fromL9_K hE1) fromL9_chain fromL9_ne
    (by norm_num) (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromL9_c p hp)).trans hc)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · exact (fx_mono (by simpa using opt_all' fromL9_head p hp)).trans h1
  · exact h2.trans (htop ▸ fx_mono (by simpa using opt_all' fromL9_last p hp))

end MertensNote
