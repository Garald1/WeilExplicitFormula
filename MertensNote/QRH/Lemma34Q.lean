/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.ModelQ
import MertensNote.Proofs.Subgaussian
import MertensNote.Discharge

/-!
# Lemma 3.4 (i) for the coefficients `a*_n`

`expect_exp_le` (the general form of Lemma 3.4 (i) in `MertensNote/Proofs/Subgaussian.lean`) holds
for any coefficients; here it is applied to `a*_{p^j}` and to `p^{j/4} a*_{p^j}`.
-/

open Real MeasureTheory ProbabilityTheory

namespace MertensNote

/-- **Lemma 3.4 (i)** for `a*_n`, from the bound for the modified Bessel function (B3). -/
theorem proof_lemma_3_4_i_qrh (hB3 : Inputs.BesselBound) : lemma_3_4_i_qrh := by
  intro N δ _ _
  constructor
  · intro Q lam
    have h := expect_exp_le hB3 N Q (fun p j ↦ coeffAQ N δ (p ^ j)) lam
    have e : ∀ θ : primesBelow N → ℝ, ∑ p ∈ Q, modelYQ N δ p (θ p) =
        -∑ p ∈ Q, ∑ j ∈ powersBelow N p, coeffAQ N δ (p ^ j) * Real.cos (j * θ p) := by
      intro θ
      unfold modelYQ
      rw [Finset.sum_neg_distrib]
    simp_rw [e]
    exact h
  · intro μ
    have h := expect_exp_le hB3 N Finset.univ
      (fun p j ↦ ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffAQ N δ (p ^ j)) μ
    have e : ∀ j, sumV N Finset.univ
        (fun p j ↦ ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffAQ N δ (p ^ j)) j =
        1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : primesBelow N ↦ j ∈ powersBelow N p),
          coeffAQ N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) := by
      intro j
      unfold sumV primesJ
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
      rw [mul_pow, ← Real.rpow_natCast (((p : ℝ) ^ j) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hp]
      norm_num
      ring
    simp_rw [e] at h
    unfold modelXtQ modelSigmaQ
    convert h using 2
    ring

/-- Lemma 3.4 (i) for `a*_n`, with B3 proved. -/
theorem lemma_3_4_i_qrh_holds : lemma_3_4_i_qrh :=
  proof_lemma_3_4_i_qrh Inputs.besselBound

end MertensNote
