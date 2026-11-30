/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Three definitions of IEANTN's zeta vocabulary, copied verbatim

`zetaZeroes`, `zetaZeroesIn` and `zetaOrder`, with their docstrings, copied character for character
from `IEANTN/Vocabulary/Zeta.lean` (teorth/IEANTN), under the same names in namespace `IEANTN`, so
that the statements in `MertensNote` read exactly as they will in IEANTN. This package does not
depend on IEANTN. When the statements move into IEANTN, delete this file and import
`IEANTN.Vocabulary.Zeta` instead. Do not import this file together with IEANTN.
-/

namespace IEANTN

/-- The zero set of `ζ`, as a subset of `ℂ`.  This includes the trivial zeroes at the negative
even integers; restrict with `zeroesIn` when the intended set is the nontrivial zeroes. -/
def zetaZeroes : Set ℂ := {s : ℂ | riemannZeta s = 0}

/-- The zeroes of `ζ` in the rectangle `{Re s ∈ I, Im s ∈ J}`.

Taking `I = Set.Ioo 0 1` restricts to the critical strip, hence to the nontrivial zeroes. -/
def zetaZeroesIn (I J : Set ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ I ∧ s.im ∈ J ∧ s ∈ zetaZeroes}

/-- The order of vanishing of `ζ` at `s`, as an integer; `0` away from zeroes and poles.

Used to count zeroes with multiplicity. -/
noncomputable def zetaOrder (s : ℂ) : ℤ := (meromorphicOrderAt riemannZeta s).untopD 0

end IEANTN
