/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.BigQ

/-!
# Certificates with no prime `p ≥ 1000`

The checks of `SigQ` and `GItemQ` ask for `SCertQ.bigOk`, a condition on the last end of the bins.
A certificate with `m0 < 1000` (so that `N ≤ m0 < 1000`) has no bins; its last end is the default
one, with `tl = 0`, and `bigOk` fails, although nothing needs it. `SCertQ.withEs` gives such a
certificate an end of the bins. By `check_withEs` the new certificate is still checked; it has the
same `qp`, `sm`, `m0`, `S`, and the same `Wb = Vb = 0`.
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval

namespace SCertQ

/-- `c`, with the ends of its bins replaced by `es`. -/
def withEs (c : SCertQ) (es : List (Edge × ℕ)) : SCertQ := { c with bq := ⟨c.bq.gs, es⟩ }

/-- A single end of the bins, with `tl = 1`. -/
def oneEs : List (Edge × ℕ) := [(⟨1, 0, 0, 2 ^ P, 0⟩, 0)]

theorem bigOk_oneEs (c : SCertQ) : (c.withEs oneEs).bigOk = true := by
  show (decide (0 < powLo (2 ^ P) 10) && decide (0 < powLo (2 ^ P) 14)) = true
  decide +kernel

theorem check_withEs {c : SCertQ} (hm : c.m0 < 1000) (hup : c.up = .none) (hc : c.check = true)
    (es : List (Edge × ℕ)) : (c.withEs es).check = true := by
  have hm' : (c.withEs es).m0 < 1000 := hm
  have hgs : c.bq.gs = [] := by
    simp only [check, Bool.and_eq_true, hm, ↓reduceIte, beq_iff_eq] at hc
    exact hc.1.2
  have hb : c.bq.bins = [] := by
    unfold BinsQ.bins; rw [hgs]; rfl
  have hb' : (c.withEs es).bq.bins = [] := hb
  have hup' : (c.withEs es).up = .none := hup
  have e1 : (c.withEs es).upS = c.upS := by
    unfold upS; rw [hup, hup']
  have e2 : walkS (c.withEs es).bq.bins (c.withEs es).bq.es = walkS c.bq.bins c.bq.es := by
    rw [hb', hb]; rfl
  have e3 : (c.withEs es).bq.gs = c.bq.gs := rfl
  simp only [check, Bool.and_eq_true, hm, hm', ↓reduceIte, e1, e2, e3] at hc ⊢
  exact hc

end SCertQ

end MertensNote.QRHNum
