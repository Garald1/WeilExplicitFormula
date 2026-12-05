/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.GSoundQK
import MertensNote.QRH.Num.GQ

/-!
# The hypotheses of a piece from the certificates of its pair

A piece `pc` whose pair is that of a certificate `c` of `max X* ≤ S` (`SCertQ`), with `S = c.S`,
has `X* ≤ S` (`PieceQ.S_of`). If its bounds for `G*(±1)`, `G*(±λ)` and `σ̃*` are those of
certificates `g1` (`λ = ±1`), `g2` (with `±λ` at the positions `t`, `t + 1`) and `s` of that pair
(`GItemQ`, `SigQ`), then `pc.ModelOK` (`PieceQ.modelOK_of`).
-/

namespace MertensNote.GBoundQ

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.QRHNum

namespace PieceQ

/-- **`X* ≤ S`** for a piece with the pair and `S` of a certificate. -/
theorem S_of (hRS : Inputs.PsiBoundRS62) {pc : PieceQ} {c : SCertQ} (hqp : pc.qp = c.qp)
    (hS : pc.S = c.S) (hc : c.check = true) :
    ∀ θ, modelXQ pc.pr.N pc.pr.δ θ ≤ fx P pc.S := by
  have e : pc.pr = c.qp.pr := by rw [PieceQ.pr, hqp]
  rw [e, hS]
  exact SCertQ.sound hRS hc

/-- **The model bounds of a piece** from the certificates of its pair. -/
theorem modelOK_of (hσ : lemma_3_4_i_qrh) (hRS : Inputs.PsiBoundRS62) {pc : PieceQ}
    {c : SCertQ} (hqp : pc.qp = c.qp) (hc : c.check = true) {s : SigQ} (hs : s.check c = true)
    {g1 g2 : GItemQ} (hl1 : g1.lams = [2 ^ P, -2 ^ P]) (h1 : g1.okTop c = true)
    (h1p : g1.okPrimes c = true) (h2 : g2.okTop c = true) (h2p : g2.okPrimes c = true) {t : ℕ}
    (ht : t + 1 < g2.lams.length) (hlt : g2.lams.getD t 0 = (pc.lamn : ℤ))
    (hlt1 : g2.lams.getD (t + 1) 0 = -(pc.lamn : ℤ))
    (hg : pc.lg1 = g1.lgs.getD 0 0 ∧ pc.lgm1 = g1.lgs.getD 1 0 ∧ pc.lgl = g2.lgs.getD t 0 ∧
      pc.lgml = g2.lgs.getD (t + 1) 0 ∧ pc.sg = s.ts.sum) :
    pc.ModelOK := by
  intro _
  obtain ⟨e1, e2, e3, e4, e5⟩ := hg
  have a1 := GItemQ.sound hσ hRS hc h1 h1p (t := 0) (by rw [hl1]; simp)
  have a2 := GItemQ.sound hσ hRS hc h1 h1p (t := 1) (by rw [hl1]; simp)
  have a3 := GItemQ.sound hσ hRS hc h2 h2p (t := t) (by omega)
  have a4 := GItemQ.sound hσ hRS hc h2 h2p (t := t + 1) ht
  rw [hl1] at a1 a2
  simp only [List.getD_cons_zero, List.getD_cons_succ, fz_neg, ModelL.fz_two_pow'] at a1 a2
  rw [hlt, fz_natCast] at a3
  rw [hlt1, fz_neg, fz_natCast] at a4
  have hs' := SigQ.sound hRS hc hs
  have e : pc.pr = c.qp.pr := by rw [PieceQ.pr, hqp]
  rw [e, e1, e2, e3, e4, e5]
  exact ⟨a1, a2, a3, a4, hs'⟩

end PieceQ

end MertensNote.GBoundQ
