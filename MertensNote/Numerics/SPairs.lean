/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SData.P00
import MertensNote.Numerics.SData.P01
import MertensNote.Numerics.SData.P02
import MertensNote.Numerics.SData.P03
import MertensNote.Numerics.SData.P04
import MertensNote.Numerics.SData.P05
import MertensNote.Numerics.SData.P06
import MertensNote.Numerics.SData.P07
import MertensNote.Numerics.SData.P08
import MertensNote.Numerics.SData.P09
import MertensNote.Numerics.SData.P10
import MertensNote.Numerics.SData.P11
import MertensNote.Numerics.SData.P12
import MertensNote.Numerics.SData.P13
import MertensNote.Numerics.SData.P14
import MertensNote.Numerics.SData.P15
import MertensNote.Numerics.SData.P16
import MertensNote.Numerics.SData.P17
import MertensNote.Numerics.SData.P18
import MertensNote.Numerics.SData.P19
import MertensNote.Numerics.SData.P20
import MertensNote.Numerics.SData.P21
import MertensNote.Numerics.SData.P22
import MertensNote.Numerics.SData.P23
import MertensNote.Numerics.SData.P24
import MertensNote.Numerics.SData.P25
import MertensNote.Numerics.SData.P26

/-!
# `S_j ≥ max X` for the pairs `(N, δ)` of the pointwise certificate below `10^1260`

The 27 pairs of sets 0–3 of the note's pointwise certificate (`cert_pw.json`):

  `P00`: `N = e^{2.75}`, `δ` of set 0 (piece 0).
  `P01`: `N = e^{3}`, `δ` of set 0 (piece 1).
  `P02`: `N = e^{3.25}`, `δ` of set 0 (piece 2).
  `P03`: `N = e^{3.5}`, `δ` of set 0 (piece 3).
  `P04`: `N = e^{3.75}`, `δ` of set 0 (piece 4).
  `P05`: `N = e^{4}`, `δ` of set 0 (piece 5).
  `P06`: `N = e^{4.25}`, `δ` of set 0 (piece 6).
  `P07`: `N = e^{4.5}`, `δ` of set 0 (piece 7).
  `P08`: `N = e^{4.75}`, `δ` of set 0 (piece 8).
  `P09`: `N = e^{5}`, `δ` of set 0 (piece 9).
  `P10`: `N = e^{5.25}`, `δ` of set 0 (piece 10).
  `P11`: `N = e^{5.75}`, `δ` of set 0 (piece 11).
  `P12`: `N = e^{7}`, `δ` of set 0 (piece 12).
  `P13`: `N = e^{7.25}`, `δ` of set 0 (piece 13).
  `P14`: `N = e^{6.5}`, `δ` of set 1 (piece 0).
  `P15`: `N = e^{7}`, `δ` of set 1 (piece 1).
  `P16`: `N = e^{7.25}`, `δ` of set 1 (piece 2).
  `P17`: `N = e^{7.5}`, `δ` of set 1 (piece 3).
  `P18`: `N = e^{8}`, `δ` of set 1 (piece 4).
  `P19`: `N = e^{8.5}`, `δ` of set 1 (piece 5).
  `P20`: `N = e^{8.25}`, `δ` of set 2 (piece 0).
  `P21`: `N = e^{8.5}`, `δ` of set 2 (piece 1).
  `P22`: `N = e^{8.75}`, `δ` of set 2 (piece 2).
  `P23`: `N = e^{9.25}`, `δ` of set 2 (piece 3).
  `P24`: `N = e^{10}`, `δ` of set 2 (piece 4).
  `P25`: `N = e^{12}`, `δ` of set 2 (piece 5).
  `P26`: `N = e^{12.25}`, `δ` of set 3 (piece 0).

For each, `sBoundPnn` proves `∀ θ, modelX N δ θ ≤ S` from a certificate checked by the kernel
(`decide +kernel`, standard axioms only). `sBounds` collects them.
-/

namespace MertensNote.SBound.Data

/-- The 27 certificates, in the order of the pointwise certificate. -/
def pointwiseCerts : List Cert := [certP00, certP01, certP02, certP03, certP04, certP05, certP06, certP07, certP08, certP09, certP10, certP11, certP12, certP13, certP14, certP15, certP16, certP17, certP18, certP19, certP20, certP21, certP22, certP23, certP24, certP25, certP26]

/-- **`max X ≤ S`** for the 27 pairs `(N, δ)` of the pointwise certificate below `10^1260`. -/
theorem sBounds : ∀ c ∈ pointwiseCerts, ∀ θ : primesBelow c.pr.N → ℝ,
    modelX c.pr.N c.pr.δ θ ≤ Fixed.fx P c.S := by
  simp only [pointwiseCerts, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨sBoundP00, sBoundP01, sBoundP02, sBoundP03, sBoundP04, sBoundP05, sBoundP06, sBoundP07, sBoundP08, sBoundP09, sBoundP10, sBoundP11, sBoundP12, sBoundP13, sBoundP14, sBoundP15, sBoundP16, sBoundP17, sBoundP18, sBoundP19, sBoundP20, sBoundP21, sBoundP22, sBoundP23, sBoundP24, sBoundP25, sBoundP26⟩

end MertensNote.SBound.Data
