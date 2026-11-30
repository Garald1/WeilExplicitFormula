/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Inputs
import MertensNote.Hilbert.HilbertReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# D1 and D2 from the ported weighted Hilbert inequality

`TernaryGoldbach.Prelim.Hilbert.hilbert_weighted` (ported from `calr3/ternary-goldbach`) is the
Montgomery–Vaughan weighted Hilbert inequality with the constant `4.66 < 3π/2`, for a finite set of
real frequencies. Here it is transferred to an indexed family, which gives `HilbertInequalityMV`
(D1); the mean value theorem `MeanValueMV` (D2) follows from it as in the proof of Lemma 3.2 of the
note.
-/

open Finset

namespace MertensNote.Inputs

/-- **D1**, from `hilbert_weighted`. -/
theorem hilbertInequalityMV : HilbertInequalityMV := by
  intro ι _ s lam δ u hδ hsep
  classical
  have hinj : Set.InjOn lam s := by
    intro r hr q hq hrq
    by_contra hne
    have h1 := hsep r hr q hq hne
    rw [hrq, sub_self, abs_zero] at h1
    exact absurd (hδ r hr) (not_lt.2 h1)
  let w : ℝ → ℂ := fun y ↦ ∑ r ∈ s.filter (fun r ↦ lam r = y), u r
  let δ' : ℝ → ℝ := fun y ↦ ∑ r ∈ s.filter (fun r ↦ lam r = y), δ r
  have hfib : ∀ r ∈ s, s.filter (fun q ↦ lam q = lam r) = {r} := by
    intro r hr
    ext q
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hq, hqr⟩
      exact hinj hq hr hqr
    · rintro rfl
      exact ⟨hr, rfl⟩
  have hw : ∀ r ∈ s, w (lam r) = u r := by
    intro r hr
    simp only [w, hfib r hr, sum_singleton]
  have hδ' : ∀ r ∈ s, δ' (lam r) = δ r := by
    intro r hr
    simp only [δ', hfib r hr, sum_singleton]
  have hpos : ∀ y ∈ s.image lam, 0 < δ' y := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
    rw [hδ' r hr]
    exact hδ r hr
  have hsepS : ∀ y ∈ s.image lam, ∀ z ∈ s.image lam, z ≠ y → δ' y ≤ |y - z| := by
    intro y hy z hz hzy
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
    rw [hδ' r hr]
    exact hsep r hr q hq fun h ↦ hzy (by rw [h])
  have key := TernaryGoldbach.Prelim.Hilbert.hilbert_weighted (s.image lam) δ' hpos hsepS w
  -- the form, as a sum over `s`
  have hform_eq : TernaryGoldbach.Prelim.Hilbert.hform (s.image lam) w =
      ∑ r ∈ s, ∑ q ∈ s, if r = q then (0 : ℂ) else
        starRingEnd ℂ (u r) * u q / ((lam r - lam q : ℝ) : ℂ) := by
    unfold TernaryGoldbach.Prelim.Hilbert.hform
    rw [sum_image hinj]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [sum_image hinj]
    refine sum_congr rfl fun q hq ↦ ?_
    by_cases hrq : r = q
    · subst hrq
      simp
    · have hlam : lam r ≠ lam q := fun h ↦ hrq (hinj hr hq h)
      simp [hrq, hlam, hw r hr, hw q hq]
  -- our sum is the conjugate of the form
  have hconj : (∑ r ∈ s, ∑ q ∈ s.erase r, u r * starRingEnd ℂ (u q) / ((lam r - lam q : ℝ) : ℂ)) =
      starRingEnd ℂ (TernaryGoldbach.Prelim.Hilbert.hform (s.image lam) w) := by
    rw [hform_eq, map_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, ← filter_ne' s r, sum_filter]
    refine sum_congr rfl fun q _ ↦ ?_
    by_cases hqr : q = r
    · subst hqr
      simp
    · have hrq : r ≠ q := fun h ↦ hqr h.symm
      simp [hqr, hrq, map_div₀, Complex.conj_ofReal]
  -- the right side, as a sum over `s`
  have hrhs : ∑ n ∈ s.image lam, ‖w n‖ ^ 2 / δ' n = ∑ r ∈ s, ‖u r‖ ^ 2 / δ r := by
    rw [sum_image hinj]
    exact sum_congr rfl fun r hr ↦ by rw [hw r hr, hδ' r hr]
  have hnonneg : 0 ≤ ∑ r ∈ s, ‖u r‖ ^ 2 / δ r :=
    sum_nonneg fun r hr ↦ div_nonneg (sq_nonneg _) (hδ r hr).le
  have hc : (4.66 : ℝ) ≤ 3 * Real.pi / 2 := by
    have := Real.pi_gt_d2
    linarith
  rw [hconj, Complex.norm_conj]
  calc ‖TernaryGoldbach.Prelim.Hilbert.hform (s.image lam) w‖
      ≤ 4.66 * ∑ n ∈ s.image lam, ‖w n‖ ^ 2 / δ' n := key
    _ = 4.66 * ∑ r ∈ s, ‖u r‖ ^ 2 / δ r := by rw [hrhs]
    _ ≤ 3 * Real.pi / 2 * ∑ r ∈ s, ‖u r‖ ^ 2 / δ r :=
        mul_le_mul_of_nonneg_right hc hnonneg

/-- The row `r` of the off-diagonal form of D1, for the coefficients `u_r e^{iλ_r T}`. -/
private noncomputable def offDiagTerm {ι : Type} [DecidableEq ι] (s : Finset ι) (lam : ι → ℝ)
    (u : ι → ℂ) (r : ι) (T : ℝ) : ℂ :=
  ∑ q ∈ s.erase r,
    (u r * Complex.exp (Complex.I * lam r * T)) *
      starRingEnd ℂ (u q * Complex.exp (Complex.I * lam q * T)) / ((lam r - lam q : ℝ) : ℂ)

/-- The off-diagonal form of D1, for the coefficients `u_r e^{iλ_r T}`. -/
private noncomputable def offDiag {ι : Type} [DecidableEq ι] (s : Finset ι) (lam : ι → ℝ)
    (u : ι → ℂ) (T : ℝ) : ℂ :=
  ∑ r ∈ s, offDiagTerm s lam u r T

/-- `u_r e^{iλ_r t} · conj(u_q e^{iλ_q t}) = u_r conj(u_q) e^{i(λ_r - λ_q)t}`. -/
private lemma mul_conj_exp (ur uq : ℂ) (a b t : ℝ) :
    (ur * Complex.exp (Complex.I * a * t)) * starRingEnd ℂ (uq * Complex.exp (Complex.I * b * t)) =
      ur * starRingEnd ℂ uq * Complex.exp (Complex.I * ((a - b : ℝ) : ℂ) * t) := by
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **D2**, from D1. -/
theorem meanValueMV : MeanValueMV := by
  intro ι _ s lam δ u hδ hsep t₁ ℓ hℓ
  classical
  have hne : ∀ r ∈ s, ∀ q ∈ s, r ≠ q → lam r ≠ lam q := by
    intro r hr q hq hrq h
    have h1 := hsep r hr q hq hrq
    rw [h, sub_self, abs_zero] at h1
    exact absurd (hδ r hr) (not_lt.2 h1)
  set X := ∑ r ∈ s, ‖u r‖ ^ 2 / δ r with hX
  -- D1 for the coefficients `u_r e^{iλ_r T}`
  have hA : ∀ T : ℝ, ‖offDiag s lam u T‖ ≤ 3 * Real.pi / 2 * X := by
    intro T
    have h := hilbertInequalityMV s lam δ (fun r ↦ u r * Complex.exp (Complex.I * lam r * T)) hδ hsep
    have hn : ∀ r, ‖u r * Complex.exp (Complex.I * lam r * T)‖ = ‖u r‖ := by
      intro r
      rw [norm_mul, show Complex.I * (lam r : ℂ) * (T : ℂ) = Complex.I * ((lam r * T : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]
    unfold offDiag offDiagTerm
    rw [hX]
    simpa only [hn] using h
  -- the square, expanded
  have hsq : ∀ t : ℝ, ‖∑ r ∈ s, u r * Complex.exp (Complex.I * lam r * t)‖ ^ 2 =
      RCLike.re (∑ r ∈ s, ∑ q ∈ s,
        u r * starRingEnd ℂ (u q) * Complex.exp (Complex.I * ((lam r - lam q : ℝ) : ℂ) * t)) := by
    intro t
    rw [← Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_conj_exp (u r) (u q)
      (lam r) (lam q) t, ← Finset.sum_mul_sum, ← map_sum, RCLike.mul_conj]
    simp [← Complex.ofReal_pow]
  have hcont : ∀ r q, Continuous fun t : ℝ ↦
      u r * starRingEnd ℂ (u q) * Complex.exp (Complex.I * ((lam r - lam q : ℝ) : ℂ) * t) := by
    intro r q
    fun_prop
  simp only [hsq]
  rw [intervalIntegral.intervalIntegral_re (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_finsetSum fun r _ ↦
    (continuous_finsetSum _ fun q _ ↦ hcont r q).intervalIntegrable _ _]
  -- the inner integrals
  have hinner : ∀ r ∈ s, ∫ t in t₁..t₁ + ℓ, ∑ q ∈ s,
        u r * starRingEnd ℂ (u q) * Complex.exp (Complex.I * ((lam r - lam q : ℝ) : ℂ) * t) =
      (‖u r‖ ^ 2 : ℂ) * ℓ + (offDiagTerm s lam u r (t₁ + ℓ) - offDiagTerm s lam u r t₁) /
        Complex.I := by
    intro r hr
    rw [intervalIntegral.integral_finsetSum fun q _ ↦ (hcont r q).intervalIntegrable _ _]
    rw [← Finset.add_sum_erase s (fun q ↦ ∫ t in t₁..t₁ + ℓ,
      u r * starRingEnd ℂ (u q) * Complex.exp (Complex.I * ((lam r - lam q : ℝ) : ℂ) * t)) hr]
    congr 1
    · rw [intervalIntegral.integral_const_mul]
      simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, mul_one]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    · unfold offDiagTerm
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqr : q ≠ r := Finset.ne_of_mem_erase hq
      have hΔ : ((lam r - lam q : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.2 (hne r hr q (Finset.mem_of_mem_erase hq) (Ne.symm hqr))
      rw [intervalIntegral.integral_const_mul,
        integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero hΔ), mul_conj_exp, mul_conj_exp]
      field_simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, map_add]
  have h1 : RCLike.re (∑ r ∈ s, (‖u r‖ ^ 2 : ℂ) * (ℓ : ℂ)) = ℓ * ∑ r ∈ s, ‖u r‖ ^ 2 := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
      mul_comm]
  have h2 : RCLike.re ((∑ r ∈ s, offDiagTerm s lam u r (t₁ + ℓ) -
      ∑ r ∈ s, offDiagTerm s lam u r t₁) / Complex.I) ≤ 3 * Real.pi * X := by
    change RCLike.re ((offDiag s lam u (t₁ + ℓ) - offDiag s lam u t₁) / Complex.I) ≤ _
    calc _ ≤ ‖(offDiag s lam u (t₁ + ℓ) - offDiag s lam u t₁) / Complex.I‖ := RCLike.re_le_norm _
      _ = ‖offDiag s lam u (t₁ + ℓ) - offDiag s lam u t₁‖ := by
          rw [norm_div, Complex.norm_I, div_one]
      _ ≤ ‖offDiag s lam u (t₁ + ℓ)‖ + ‖offDiag s lam u t₁‖ := norm_sub_le _ _
      _ ≤ 3 * Real.pi / 2 * X + 3 * Real.pi / 2 * X := add_le_add (hA _) (hA _)
      _ = 3 * Real.pi * X := by ring
  rw [h1]
  linarith [h2]

end MertensNote.Inputs
