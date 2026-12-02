/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.GSoundK
import MertensNote.Numerics.GTail

/-!
# The model bounds of a piece with `k_j ≥ 1`, from the certificates for `G(λ)` and `σ̃`

`Piece.modelChk` checks the bounds `g1`, `gm1`, `gl`, `gml` of a piece against `GCert.GFin` at the
values `1`, `-1`, `λ_j`, `-λ_j` among the `λ`s of a certificate for `G` (`GMData/`, `GTData/`), and
`sg` against a bound for `σ̃` (`SigData/`). `Piece.modelOK_of` turns these checks into
`Piece.ModelOK`.
-/

namespace MertensNote.GBound

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.MGF

/-- `G(z/2^64) ≤ g/2^64`, checked through `GCert.GFin` at the index of `z` among the `λ`s of `c`. -/
def gOk (c : GCert) (tc : TailCert) (z : ℤ) (g : ℕ) : Bool :=
  decide (c.lams.idxOf z < c.lams.length) && decide (halfSq z (tc.t1 + tc.t2) ≤ 2 ^ (P + nsq)) &&
    decide (c.GFin tc (c.lams.idxOf z) ≤ g)

lemma gOk_spec {c : GCert} {tc : TailCert} {tab svs : List (ℕ × ℕ)} {nodeXs : List (List SN)}
    {nodeDs : List ℕ} (htab : tabOk tab = true) (hhead : tab.headD (0, 0) = (0, 0))
    (hN : NodesOk tab svs nodeXs nodeDs) (hc : c.check nodeXs nodeDs = true)
    (htc : tc.check c.pr = true) {z : ℤ} {g : ℕ} (h : gOk c tc z g = true) :
    modelG c.pr.N c.pr.δ (fz z) ≤ fx P g := by
  simp only [gOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, hX⟩, hg⟩ := h
  have hz : c.lams.getD (c.lams.idxOf z) 0 = z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_idxOf hi]
  have hG := c.G_fin tc htab hhead hN hc htc hi (by rw [hz]; exact hX)
  rw [hz] at hG
  exact hG.trans (fx_mono hg)

lemma fz_two_pow : fz (2 ^ P : ℤ) = 1 := by
  unfold fz; push_cast; exact div_self (by positivity)

namespace Piece

/-- The checks of the model bounds of a piece with `k_j ≥ 1` against a certificate `c` for `G`,
with its tail `tc`, and a bound `sg₀` for `σ̃`. -/
def modelChk (pc : Piece) (c : GCert) (tc : TailCert) (sg₀ : ℕ) : Bool :=
  pc.k == 0 || (gOk c tc (2 ^ P) pc.g1 && gOk c tc (-(2 ^ P)) pc.gm1 && gOk c tc pc.lamn pc.gl &&
    gOk c tc (-(pc.lamn : ℤ)) pc.gml && decide (sg₀ ≤ pc.sg))

/-- **The model bounds of a piece**, from the certificates for `G(λ)` and `σ̃` of its pair. -/
theorem modelOK_of {pc : Piece} {c : GCert} {tc : TailCert} {sg₀ : ℕ} {tab svs : List (ℕ × ℕ)}
    {nodeXs : List (List SN)} {nodeDs : List ℕ} (htab : tabOk tab = true)
    (hhead : tab.headD (0, 0) = (0, 0)) (hN : NodesOk tab svs nodeXs nodeDs)
    (hc : c.check nodeXs nodeDs = true) (htc : tc.check c.pr = true) (hpr : c.pr = pc.pr)
    (hsg : modelSigma pc.pr.N pc.pr.δ ≤ fx P sg₀) (h : pc.modelChk c tc sg₀ = true) :
    pc.ModelOK := by
  intro hk
  simp only [modelChk, Bool.or_eq_true, beq_iff_eq, hk, false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have g : ∀ {z : ℤ} {g : ℕ}, gOk c tc z g = true → modelG pc.pr.N pc.pr.δ (fz z) ≤ fx P g :=
    fun hz ↦ hpr ▸ gOk_spec htab hhead hN hc htc hz
  refine ⟨?_, ?_, ?_, ?_, hsg.trans (fx_mono h5)⟩
  · have := g h1; rwa [fz_two_pow] at this
  · have := g h2; rwa [fz_neg, fz_two_pow] at this
  · have := g h3; rwa [fz_natCast] at this
  · have := g h4; rwa [fz_neg, fz_natCast] at this

end Piece

end MertensNote.GBound
