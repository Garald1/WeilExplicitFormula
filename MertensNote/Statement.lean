/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theorem 1.1 of the Mertens note

*Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude, version of
1 December 2026). Draft of the statement for an IEANTN node; `mertens` would go to Vocabulary.

`RiemannHypothesis` is Mathlib's: every zero of `ζ` other than the trivial ones and `s = 1` has real
part `1/2`. For `x ≥ 10^12` we have `log log x > 0`, and for `log x ≥ 10^40` we have
`log log x > log 24`, so no denominator below is zero.
-/

open Real

namespace MertensNote

/-- The Mertens function `M(x) = ∑_{n ≤ x} μ(n)`. -/
noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)

/-- The right side of (1.4): `√x exp(c log x / log log x)`. -/
noncomputable def bound (c x : ℝ) : ℝ :=
  Real.sqrt x * Real.exp (c * (Real.log x / Real.log (Real.log x)))

/-- **Theorem 1.1, (1.4).** Under RH, `|M(x)| ≤ √x exp(c log x / log log x)` with `c = 0.93` for
`x ≥ 10^12`, `0.85` for `x ≥ 10^16`, `0.8` for `x ≥ 10^19`, `0.7` for `x ≥ 10^28`, `0.6` for
`x ≥ 10^42` and `0.5` for `x ≥ 10^73`. (Until 1 December 2026 the first clause read `c = 0.85` for
`x ≥ 3`; below `10^16` that rested on a computation of `M(x)`, which the note no longer uses.) -/
def theorem_1_1 : Prop :=
  RiemannHypothesis →
    (∀ x : ℝ, 10 ^ 12 ≤ x → |mertens x| ≤ bound 0.93 x) ∧
    (∀ x : ℝ, 10 ^ 16 ≤ x → |mertens x| ≤ bound 0.85 x) ∧
    (∀ x : ℝ, 10 ^ 19 ≤ x → |mertens x| ≤ bound 0.8 x) ∧
    (∀ x : ℝ, 10 ^ 28 ≤ x → |mertens x| ≤ bound 0.7 x) ∧
    (∀ x : ℝ, 10 ^ 42 ≤ x → |mertens x| ≤ bound 0.6 x) ∧
    (∀ x : ℝ, 10 ^ 73 ≤ x → |mertens x| ≤ bound 0.5 x)

/-- **Theorem 1.1, (1.5)** (Proposition 4.3). Under RH, for `log x ≥ 10^40`,
`|M(x)| ≤ (√x/5) exp((1/4) log(27/4) · log x / (log log x - log 24))`. -/
def theorem_1_1_tail : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 10 ^ 40 ≤ Real.log x →
    |mertens x| ≤ Real.sqrt x / 5 *
      Real.exp (Real.log (27 / 4) / 4 * (Real.log x / (Real.log (Real.log x) - Real.log 24)))

/-- **Table 2, last column, up to `10^1260`** (§4.2 of the note, "Without averaging"). Under RH,
(1.4) holds with `c = 0.95` for `10^16 ≤ x ≤ 10^1260`, with `c = 0.85` for `10^93 ≤ x ≤ 10^1260` and
with `c = 0.8` for `10^188 ≤ x ≤ 10^1260`. The note proves this column, without the averaging over
`t` of §3, up to `exp(10^40)` by a certificate and beyond by Proposition 4.3; below `10^1260` every
bandwidth of its certificate is at most `e^{12.25}`, so that only the primes below `2.1·10^5` occur. -/
def pointwise_low : Prop :=
  RiemannHypothesis →
    (∀ x : ℝ, 10 ^ 16 ≤ x → x ≤ 10 ^ 1260 → |mertens x| ≤ bound 0.95 x) ∧
    (∀ x : ℝ, 10 ^ 93 ≤ x → x ≤ 10 ^ 1260 → |mertens x| ≤ bound 0.85 x) ∧
    (∀ x : ℝ, 10 ^ 188 ≤ x → x ≤ 10 ^ 1260 → |mertens x| ≤ bound 0.8 x)

/-- **Theorem 1.1, (1.4), up to `10^219`** (sets 0–5 of the note's certificate, §4.2). Under RH, the six
clauses of `theorem_1_1` hold for `x ≤ 10^219`: `c = 0.93` from `10^12`, `0.85` from `10^16`, `0.8`
from `10^19`, `0.7` from `10^28`, `0.6` from `10^42` and `0.5` from `10^73`. -/
def theorem_1_1_low : Prop :=
  RiemannHypothesis →
    (∀ x : ℝ, 10 ^ 12 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.93 x) ∧
    (∀ x : ℝ, 10 ^ 16 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.85 x) ∧
    (∀ x : ℝ, 10 ^ 19 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.8 x) ∧
    (∀ x : ℝ, 10 ^ 28 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.7 x) ∧
    (∀ x : ℝ, 10 ^ 42 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.6 x) ∧
    (∀ x : ℝ, 10 ^ 73 ≤ x → x ≤ 10 ^ 219 → |mertens x| ≤ bound 0.5 x)

end MertensNote
