/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Lemma44Q
import MertensNote.QRH.Lemma34Q

/-!
# The results of §§3–4 under QRH(7/8), from E2 and E3

As `MertensNote/Discharge.lean` for the RH case: Proposition 3.3, (4.2) and Lemma 4.4 under
QRH(7/8), with Proposition 2.6 and Lemma 4.1 under QRH(7/8) proved from E2
(`Inputs.ZetaPartialFractions`) and E3 (`Inputs.WeilExplicitFormula`).
-/

namespace MertensNote

/-- Proposition 3.3 under QRH(7/8), from E2 and E3. -/
theorem proposition_3_3_qrh_of (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : proposition_3_3_qrh :=
  proof_proposition_3_3_qrh (QRH.proof_proposition_2_6_pos hE2 hE3)

/-- (4.2) under QRH(7/8), from E2 and E3. -/
theorem bound_4_2_qrh_of (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : bound_4_2_qrh :=
  proof_bound_4_2_qrh (QRH.lemma_4_1_qrh_of hE2 hE3) (proposition_3_3_qrh_of hE2 hE3)

/-- Lemma 4.4 under QRH(7/8), from E2 and E3. -/
theorem lemma_4_4_qrh_of (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : lemma_4_4_qrh :=
  proof_lemma_4_4_qrh (bound_4_2_qrh_of hE2 hE3)

end MertensNote
