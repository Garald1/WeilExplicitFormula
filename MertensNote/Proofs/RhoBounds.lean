/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bounds for `ϱ` of Proposition 3.3

`ϱ = (cosh V - P_k(V))/P_k(λV)`, with `P_k(y) = ∑_{i ≤ k} y^{2i}/(2i)!` (`evenTaylor`). The
numerator is nonnegative and at most `cosh V`; when `r = V²/((2k+3)(2k+4)) < 1`, it is at most
`(V^{2k+2}/(2k+2)!)/(1 - r)` (`cosh_sub_evenTaylor_le`), since the terms of the series of `cosh`
after those of `P_k` decrease at least by the factor `r`. `P_k` is increasing on `[0, ∞)`
(`evenTaylor_mono`).
-/

namespace MertensNote

open Real Finset

lemma evenTaylor_nonneg (k : ℕ) (y : ℝ) : 0 ≤ evenTaylor k y :=
  sum_nonneg fun i _ ↦ div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg y) i)
    (by positivity)

lemma evenTaylor_mono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    evenTaylor k x ≤ evenTaylor k y :=
  sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)

/-- The terms of the series of `cosh`. -/
noncomputable def coshTerm (y : ℝ) (n : ℕ) : ℝ := y ^ (2 * n) / (2 * n).factorial

lemma coshTerm_nonneg (y : ℝ) (n : ℕ) : 0 ≤ coshTerm y n := by
  unfold coshTerm; rw [pow_mul]; positivity

lemma hasSum_cosh_tail (k : ℕ) (y : ℝ) :
    HasSum (fun n ↦ coshTerm y (n + (k + 1))) (cosh y - evenTaylor k y) := by
  have h := Real.hasSum_cosh y
  rw [← hasSum_nat_add_iff' (k + 1)] at h
  simpa [coshTerm, evenTaylor] using h

lemma cosh_sub_evenTaylor_nonneg (k : ℕ) (y : ℝ) : 0 ≤ cosh y - evenTaylor k y :=
  (hasSum_cosh_tail k y).nonneg fun _ ↦ coshTerm_nonneg y _

lemma coshTerm_succ (y : ℝ) (n : ℕ) :
    coshTerm y (n + 1) = coshTerm y n * (y ^ 2 / ((2 * n + 1) * (2 * n + 2))) := by
  unfold coshTerm
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The tail of the series of `cosh`**: for `r = V²/((2k+3)(2k+4)) < 1`,
`cosh V - P_k(V) ≤ (V^{2k+2}/(2k+2)!)/(1 - r)`. -/
theorem cosh_sub_evenTaylor_le (k : ℕ) {y : ℝ} (hr : y ^ 2 / ((2 * k + 3) * (2 * k + 4)) < 1) :
    cosh y - evenTaylor k y ≤
      y ^ (2 * k + 2) / (2 * k + 2).factorial / (1 - y ^ 2 / ((2 * k + 3) * (2 * k + 4))) := by
  set r := y ^ 2 / ((2 * k + 3) * (2 * k + 4)) with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ n, coshTerm y (n + (k + 1)) ≤ coshTerm y (k + 1) * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + (k + 1) = (n + (k + 1)) + 1 by ring, coshTerm_succ]
      have hq : y ^ 2 / ((2 * ((n + (k + 1) : ℕ) : ℝ) + 1) * (2 * ((n + (k + 1) : ℕ) : ℝ) + 2)) ≤
          r := by
        rw [hr_def]
        apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
        push_cast
        nlinarith
      calc coshTerm y (n + (k + 1)) *
            (y ^ 2 / ((2 * ((n + (k + 1) : ℕ) : ℝ) + 1) * (2 * ((n + (k + 1) : ℕ) : ℝ) + 2)))
          ≤ coshTerm y (n + (k + 1)) * r := mul_le_mul_of_nonneg_left hq (coshTerm_nonneg y _)
        _ ≤ coshTerm y (k + 1) * r ^ n * r := mul_le_mul_of_nonneg_right ih hr0
        _ = coshTerm y (k + 1) * r ^ (n + 1) := by rw [pow_succ]; ring
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr).mul_left (coshTerm y (k + 1))
  have hle := hasSum_le hterm (hasSum_cosh_tail k y) hgeo
  refine hle.trans (le_of_eq ?_)
  unfold coshTerm
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  ring

end MertensNote
