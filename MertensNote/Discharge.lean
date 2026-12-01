/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Classical.Binet
import MertensNote.Classical.Zeta
import MertensNote.Proofs.Ineq26Proof
import MertensNote.Proofs.Newman
import MertensNote.Proofs.Averaging
import MertensNote.Proofs.Subgaussian
import MertensNote.Proofs.Digamma
import MertensNote.Proofs.Lemma44
import MertensNote.Proofs.Asymptotic
import MertensNote.Proofs.Prop43

/-!
# The results with the classical inputs discharged

The proofs in `MertensNote/Proofs/` take the classical inputs of `MertensNote/Inputs.lean` as
hypotheses, and `MertensNote/Classical/` proves A1–C2. Here the two are combined. What remains as
hypotheses are the IEANTN nodes (`ZetaHadamard.v1` as E2, `Inputs.ZetaPartialFractions`;
`WeilExplicitFormula.v1` as E3, `Inputs.WeilExplicitFormula`) and Lemma 2.5, not yet proved.
`RosserSchoenfeld1962.v1` (`Inputs.PsiBoundRS62`) and D1–D2 enter Lemmas 3.4(iii) and 4.2 and
Lemma 3.2 directly (`proof_lemma_3_4_iii`, `proof_lemma_4_2`, `proof_lemma_3_2`).
-/

namespace MertensNote

/-- **Lemma 2.1**, with B1 proved. -/
theorem lemma_2_1_holds : lemma_2_1 :=
  proof_lemma_2_1 Inputs.fourierPoissonKernel

/-- **Lemma 2.4**, with A3 proved. -/
theorem lemma_2_4_holds : lemma_2_4 :=
  proof_lemma_2_4 Inputs.binetDigamma

/-- **Lemma 3.4 (i)**, with B3 proved. -/
theorem lemma_3_4_i_holds : lemma_3_4_i :=
  proof_lemma_3_4_i Inputs.besselBound

/-- **Identity (2.4)** from `ZetaHadamard.v1`, with C1 proved. -/
theorem identity_2_4_of (hE2 : Inputs.ZetaPartialFractions) : identity_2_4 :=
  proof_identity_2_4 hE2 Inputs.sumReInvZeros

/-- **(2.6)** from `ZetaHadamard.v1` and `WeilExplicitFormula.v1`, with A1, A2, B1 and C1 proved. -/
theorem ineq_2_6_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula) :
    ineq_2_6 :=
  proof_ineq_2_6 hE3 (identity_2_4_of hE2) Inputs.gaussIntegral Inputs.poissonIntegralDigamma
    Inputs.fourierPoissonKernel

/-- **Proposition 2.2** from `ZetaHadamard.v1` and `WeilExplicitFormula.v1`. -/
theorem proposition_2_2_of (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : proposition_2_2 :=
  proof_proposition_2_2 (ineq_2_6_of hE2 hE3) lemma_2_1_holds lemma_2_4_holds
    Inputs.integralPoissonSqrt Inputs.digammaReal Inputs.zetaRightOfOne

/-- **Proposition 3.3** from `ZetaHadamard.v1` and `WeilExplicitFormula.v1`. -/
theorem proposition_3_3_of (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : proposition_3_3 :=
  proof_proposition_3_3 (proposition_2_2_of hE2 hE3)

/-- **Lemma 4.1** from `ZetaHadamard.v1`, `WeilExplicitFormula.v1` and Lemma 2.5. -/
theorem lemma_4_1_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula)
    (h25 : lemma_2_5) : lemma_4_1 :=
  proof_lemma_4_1 (proposition_2_2_of hE2 hE3) h25 Inputs.zetaRightOfOne

/-- **(4.2)** from `ZetaHadamard.v1`, `WeilExplicitFormula.v1` and Lemma 2.5. -/
theorem bound_4_2_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula)
    (h25 : lemma_2_5) : bound_4_2 :=
  proof_bound_4_2 (lemma_4_1_of hE2 hE3 h25) (proposition_3_3_of hE2 hE3)

/-- **Lemma 4.4** from `ZetaHadamard.v1`, `WeilExplicitFormula.v1` and Lemma 2.5. -/
theorem lemma_4_4_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula)
    (h25 : lemma_2_5) : lemma_4_4 :=
  proof_lemma_4_4 (bound_4_2_of hE2 hE3 h25)

/-- **Proposition 4.3** ((1.5) for `log x ≥ 10^40`) from `ZetaHadamard.v1`,
`WeilExplicitFormula.v1`, `RosserSchoenfeld1962.v1` and Lemma 2.5. -/
theorem proposition_4_3_of (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) (hRS : Inputs.PsiBoundRS62) (h25 : lemma_2_5) :
    proposition_4_3 :=
  proof_proposition_4_3 (lemma_4_1_of hE2 hE3 h25) (proposition_2_2_of hE2 hE3)
    (proof_lemma_4_2 hRS)

end MertensNote
