/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integrals `F_j` of (4.2)

`F_j = ∫_{e^{b_j}}^{h_j} w(t) t^κ dt` with `w(t) = (Ā² - t²/T̄²)/t` (`pieceSum42`). For
`0 < a ≤ b` and `κ > 0`,

  `∫_a^b w(t) t^κ dt = g(b) - g(a)`,  `g(t) = Ā² t^κ/κ - t^{κ+2}/((κ + 2)T̄²)`  (`integral_piece`),

and the two bounds used for the certificate without averaging are
* `F ≤ Ā² (b^κ - a^κ)/κ` (drop the second term: `integral_piece_le`);
* `F ≤ 2 Ā^{κ+2} T̄^κ/(κ(κ + 2))` when `b ≤ ĀT̄` (`integral_piece_le_top`): `g(a) ≥ 0`, and `g`
  increases up to `ĀT̄`, where it equals the bound.
-/

namespace MertensNote.PieceIntegral

open Real intervalIntegral

/-- `g(t) = Ā² t^κ/κ - t^{κ+2}/((κ + 2)T̄²)`. -/
noncomputable def g (A T κ t : ℝ) : ℝ := A ^ 2 * t ^ κ / κ - t ^ (κ + 2) / ((κ + 2) * T ^ 2)

lemma integrand_eq {A T κ t : ℝ} (ht : 0 < t) :
    (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ = A ^ 2 * t ^ (κ - 1) - t ^ (κ + 1) / T ^ 2 := by
  have h1 : t ^ (κ - 1) = t ^ κ / t := Real.rpow_sub_one ht.ne' κ
  have h2 : t ^ (κ + 1) = t ^ κ * t := Real.rpow_add_one ht.ne' κ
  rw [h1, h2]
  field_simp

/-- **The closed form.** -/
theorem integral_piece {A T κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ = g A T κ b - g A T κ a := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := fun h ↦ lt_irrefl _ (hpos 0 h)
  rw [integral_congr (g := fun t ↦ A ^ 2 * t ^ (κ - 1) - t ^ (κ + 1) / T ^ 2)
    fun t ht ↦ integrand_eq (hpos t ht)]
  have i1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (κ - 1)) MeasureTheory.volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have i2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (κ + 1)) MeasureTheory.volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  rw [integral_sub (i1.const_mul _) (i2.div_const _), integral_const_mul, integral_div,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  unfold g
  rw [show κ - 1 + 1 = κ by ring, show κ + 1 + 1 = κ + 2 by ring]
  have hκ2 : κ + 2 ≠ 0 := by linarith
  field_simp
  ring

lemma g_nonneg {A T κ t : ℝ} (hκ : 0 < κ) (hT : 0 < T) (ht : 0 ≤ t) (htA : t ≤ A * T) :
    0 ≤ g A T κ t := by
  unfold g
  have h1 : t ^ (κ + 2) = t ^ κ * t ^ 2 := by
    rw [Real.rpow_add' ht (by linarith : κ + 2 ≠ 0)]; norm_cast
  rw [h1]
  have hsq : t ^ 2 ≤ A ^ 2 * T ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ht htA 2
  have htk : 0 ≤ t ^ κ := Real.rpow_nonneg ht κ
  have e : A ^ 2 * t ^ κ / κ - t ^ κ * t ^ 2 / ((κ + 2) * T ^ 2) =
      t ^ κ * (A ^ 2 / κ - t ^ 2 / ((κ + 2) * T ^ 2)) := by ring
  rw [e]
  refine mul_nonneg htk (sub_nonneg.mpr ?_)
  have hT2 : 0 < T ^ 2 := by positivity
  calc t ^ 2 / ((κ + 2) * T ^ 2) ≤ A ^ 2 * T ^ 2 / ((κ + 2) * T ^ 2) := by gcongr
    _ = A ^ 2 / (κ + 2) := by field_simp
    _ ≤ A ^ 2 / κ := by gcongr; linarith

/-- **`F ≤ Ā²(b^κ - a^κ)/κ`.** -/
theorem integral_piece_le {A T κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ ≤ A ^ 2 * (b ^ κ - a ^ κ) / κ := by
  rw [integral_piece hκ ha hab]
  unfold g
  have h : a ^ (κ + 2) ≤ b ^ (κ + 2) := Real.rpow_le_rpow ha.le hab (by linarith)
  have hd : 0 ≤ (κ + 2) * T ^ 2 := by positivity
  have : a ^ (κ + 2) / ((κ + 2) * T ^ 2) ≤ b ^ (κ + 2) / ((κ + 2) * T ^ 2) :=
    div_le_div_of_nonneg_right h hd
  have e : A ^ 2 * (b ^ κ - a ^ κ) / κ = A ^ 2 * b ^ κ / κ - A ^ 2 * a ^ κ / κ := by ring
  rw [e]
  linarith

/-- **`F ≤ 2Ā^{κ+2}T̄^κ/(κ(κ + 2))`** when `b ≤ ĀT̄`. -/
theorem integral_piece_le_top {A T κ a b : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hA : 0 ≤ A) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ A * T) :
    ∫ t in a..b, (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ ≤
      2 * A ^ (κ + 2) * T ^ κ / (κ * (κ + 2)) := by
  rw [integral_piece hκ ha hab]
  have hga := g_nonneg hκ hT ha.le (hab.trans hb)
  -- `g` increases up to `ĀT̄`
  have hmono : g A T κ b ≤ g A T κ (A * T) := by
    have hbpos : 0 < b := ha.trans_le hab
    have h := integral_piece (A := A) (T := T) hκ hbpos hb
    have hnn : 0 ≤ ∫ t in b..A * T, (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ := by
      refine intervalIntegral.integral_nonneg hb fun t ht ↦ ?_
      have ht0 : 0 < t := hbpos.trans_le ht.1
      have : t ^ 2 / T ^ 2 ≤ A ^ 2 := by
        rw [div_le_iff₀ (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ ht0.le ht.2 2
      have : 0 ≤ A ^ 2 - t ^ 2 / T ^ 2 := by linarith
      positivity
    linarith
  have htop : g A T κ (A * T) = 2 * A ^ (κ + 2) * T ^ κ / (κ * (κ + 2)) := by
    unfold g
    have hAT : 0 ≤ A * T := mul_nonneg hA hT.le
    rw [Real.mul_rpow hA hT.le, Real.mul_rpow hA hT.le]
    have e1 : A ^ (κ + 2) = A ^ κ * A ^ 2 := by
      rw [Real.rpow_add' hA (by linarith : κ + 2 ≠ 0)]; norm_cast
    have e2 : T ^ (κ + 2) = T ^ κ * T ^ 2 := by
      rw [Real.rpow_add' hT.le (by linarith : κ + 2 ≠ 0)]; norm_cast
    rw [e1, e2]
    have hκ2 : κ + 2 ≠ 0 := by linarith
    have hT2 : T ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  linarith

end MertensNote.PieceIntegral
