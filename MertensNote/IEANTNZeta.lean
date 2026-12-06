/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Four definitions of IEANTN's zeta vocabulary, copied verbatim

`zetaZeroes`, `zetaZeroesIn`, `zetaOrder` and `zetaZeroesSum`, with their docstrings, copied
character for character
from `IEANTN/Vocabulary/Zeta.lean` (teorth/IEANTN), under the same names but in namespace
`MertensNote.ZetaVocab` (until 6 December 2026 they were in namespace `IEANTN`, which clashed with
IEANTN's own Vocabulary in the solutions of the IEANTN nodes that apply this library). This package
does not depend on IEANTN; the copies are definitionally equal to IEANTN's, so IEANTN's conclusions
apply wherever the statements here are expected.
-/

namespace MertensNote.ZetaVocab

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

/-- The sum of `f` over the zeroes of `ζ` in a rectangle, counted with multiplicity.

**Junk-value warning — read before using this in a statement.**  `tsum` returns `0` when the family
is not `Summable`, so a statement built from `zetaZeroesSum` can typecheck and be *vacuously* wrong
rather than false.  This bites in practice: a bare `∑_ρ f(s - ρ)` over the nontrivial zeroes is
typically **not** summable, because the terms carry a `f(0)/(s - ρ)` tail whose absolute sum
diverges even after the Riemann–von Mangoldt bound is applied.  The fix is to state the
pole-subtracted or paired form — `∑_ρ (f(0)/(s-ρ) - F(s-ρ))`, or `∑_ρ (1/ρ + 1/(s-ρ))` — whose
regularised packets genuinely are summable.  Whenever a node's conclusion contains a sum over
zeroes, establish summability first, or restate in regularised form. -/
noncomputable def zetaZeroesSum {α : Type*} [RCLike α] (I J : Set ℝ) (f : ℂ → α) : α :=
  ∑' ρ : zetaZeroesIn I J, f ρ * (zetaOrder ρ : ℤ)

end MertensNote.ZetaVocab
