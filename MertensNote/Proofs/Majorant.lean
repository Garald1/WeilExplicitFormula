/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import MertensNote.Inputs
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lemma 2.1: the majorant `M_{a,N}` of the Poisson kernel

The note's proof: the second factor of `M_a` vanishes at `z = ±ia`, so `M_a` is entire; the Fourier
transform follows from `sin² y = 1/2 - (e^{2iy} + e^{-2iy})/4` and `P̂_a(ξ) = π e^{-2πa|ξ|}`
(`Inputs.FourierPoissonKernel`, B1).

In Lean the entire function is `(a/sinh²(aL/2)) S(z - ia) S(z + ia)`, where `L = log N` and
`S = dslope (w ↦ sin(wL/2)) 0` is entire by the removable singularity theorem; it agrees with `M_a`
off `±ia` because `sin(A - iB) sin(A + iB) = sin² A + sinh² B`.
-/

open Real Complex MeasureTheory Set Filter

namespace MertensNote

/-! ### `M_a` is entire -/

lemma sin_sub_mul_sin_add (A B : ℂ) :
    Complex.sin (A - B * I) * Complex.sin (A + B * I) = Complex.sin A ^ 2 + Complex.sinh B ^ 2 := by
  rw [Complex.sin_sub, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
  linear_combination (Complex.sin A) ^ 2 * Complex.cosh_sq B +
    (Complex.sinh B) ^ 2 * Complex.sin_sq_add_cos_sq A -
    (Complex.cos A) ^ 2 * (Complex.sinh B) ^ 2 * Complex.I_sq

lemma majorant_entire {a N : ℝ} (hS : Real.sinh (a * Real.log N / 2) ≠ 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z : ℂ, (a : ℂ) ^ 2 + z ^ 2 ≠ 0 → f z = majorant a N z := by
  set g : ℂ → ℂ := fun w ↦ Complex.sin (w * Real.log N / 2) with hg
  have hgd : Differentiable ℂ g := by fun_prop
  have hd : Differentiable ℂ (dslope g 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
    exact hgd.differentiableOn
  set S : ℂ := ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ) with hSdef
  have hS0 : S ≠ 0 := by
    rw [hSdef]
    exact_mod_cast pow_ne_zero 2 hS
  refine ⟨fun z ↦ (a : ℂ) / S * dslope g 0 (z - a * I) * dslope g 0 (z + a * I), ?_, ?_⟩
  · exact ((differentiable_const _).mul (hd.comp (differentiable_id.sub_const _))).mul
      (hd.comp (differentiable_id.add_const _))
  · intro z hz
    have h1 : z - a * I ≠ 0 := fun h ↦ hz (by
      rw [sub_eq_zero.1 h, mul_pow, Complex.I_sq]
      ring)
    have h2 : z + a * I ≠ 0 := fun h ↦ hz (by
      rw [eq_neg_of_add_eq_zero_left h, neg_pow, mul_pow, Complex.I_sq]
      ring)
    have hprod : (a : ℂ) ^ 2 + z ^ 2 = (z - a * I) * (z + a * I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    have key : g (z - a * I) * g (z + a * I) =
        Complex.sin (z * Real.log N / 2) ^ 2 + S := by
      simp only [hg, hSdef]
      push_cast
      rw [show (z - a * I) * Real.log N / 2 = z * Real.log N / 2 - (a * Real.log N / 2) * I by ring,
        show (z + a * I) * Real.log N / 2 = z * Real.log N / 2 + (a * Real.log N / 2) * I by ring]
      exact sin_sub_mul_sin_add _ _
    simp only
    rw [dslope_of_ne _ h1, dslope_of_ne _ h2, slope_def_field, slope_def_field]
    have hg0 : g 0 = 0 := by simp [hg]
    rw [hg0, sub_zero, sub_zero, sub_zero, sub_zero]
    unfold majorant
    rw [← hSdef]
    calc (a : ℂ) / S * (g (z - a * I) / (z - a * I)) * (g (z + a * I) / (z + a * I))
        = (a : ℂ) / S * ((g (z - a * I) * g (z + a * I)) / ((z - a * I) * (z + a * I))) := by
          rw [mul_assoc, div_mul_div_comm]
      _ = (a : ℂ) / S * ((Complex.sin (z * Real.log N / 2) ^ 2 + S) / ((a : ℂ) ^ 2 + z ^ 2)) := by
          rw [key, hprod]
      _ = (a : ℂ) / ((a : ℂ) ^ 2 + z ^ 2) * (1 + Complex.sin (z * Real.log N / 2) ^ 2 / S) := by
          field_simp
          ring

/-! ### `M_a` on the real line -/

lemma majorant_ofReal (a N x : ℝ) : majorant a N x =
    ((a / (a ^ 2 + x ^ 2) *
      (1 + Real.sin (x * Real.log N / 2) ^ 2 / Real.sinh (a * Real.log N / 2) ^ 2) : ℝ) : ℂ) := by
  unfold majorant
  push_cast
  ring

lemma integrable_poisson {a : ℝ} (ha : 0 < a) : Integrable fun x : ℝ ↦ a / (a ^ 2 + x ^ 2) := by
  have h := (integrable_inv_one_add_sq.comp_div ha.ne').const_mul (1 / a)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  field_simp

lemma integrable_poisson_exp {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    Integrable fun x : ℝ ↦ ((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.exp (-2 * π * I * x * ξ) := by
  refine (integrable_poisson ha).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (by fun_prop : Measurable fun x : ℝ ↦
      ((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.exp (-2 * π * I * x * ξ)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    simp

/-- `sin² w = 1/2 - (e^{2iw} + e^{-2iw})/4`. -/
lemma sin_sq_eq_exp (w : ℂ) : Complex.sin w ^ 2 =
    1 / 2 - (Complex.exp (2 * w * I) + Complex.exp (-(2 * w) * I)) / 4 := by
  rw [← Complex.two_cos]
  linear_combination Complex.sin_sq_add_cos_sq w - Complex.cos_sq w

/-- The pointwise identity behind the Fourier transform of `M_a`: three modulated Poisson kernels. -/
lemma majorant_mul_exp (a N x ξ : ℝ) :
    majorant a N x * Complex.exp (-2 * π * I * x * ξ) =
      (1 + 1 / (2 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))) *
        (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.exp (-2 * π * I * x * ξ)) -
      1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)) *
        (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) *
          Complex.exp (-2 * π * I * x * ((ξ - Real.log N / (2 * π) : ℝ) : ℂ))) -
      1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)) *
        (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) *
          Complex.exp (-2 * π * I * x * ((ξ + Real.log N / (2 * π) : ℝ) : ℂ))) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : Complex.exp (-2 * π * I * x * ((ξ - Real.log N / (2 * π) : ℝ) : ℂ)) =
      Complex.exp (-2 * π * I * x * ξ) * Complex.exp (2 * ((x : ℂ) * Real.log N / 2) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have e2 : Complex.exp (-2 * π * I * x * ((ξ + Real.log N / (2 * π) : ℝ) : ℂ)) =
      Complex.exp (-2 * π * I * x * ξ) * Complex.exp (-(2 * ((x : ℂ) * Real.log N / 2)) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [e1, e2]
  unfold majorant
  rw [sin_sq_eq_exp]
  push_cast
  ring

/-- The Fourier transform of `M_a`, from B1. -/
lemma fourier_majorant (hB1 : Inputs.FourierPoissonKernel) {a : ℝ} (ha : 0 < a) (N ξ : ℝ) :
    ∫ x : ℝ, majorant a N x * Complex.exp (-2 * π * I * x * ξ) =
      (1 + 1 / (2 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))) *
          ((π * Real.exp (-2 * π * a * |ξ|) : ℝ) : ℂ) -
        1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)) *
          ((π * Real.exp (-2 * π * a * |ξ - Real.log N / (2 * π)|) : ℝ) : ℂ) -
        1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)) *
          ((π * Real.exp (-2 * π * a * |ξ + Real.log N / (2 * π)|) : ℝ) : ℂ) := by
  have hfun : (fun x : ℝ ↦ majorant a N x * Complex.exp (-2 * π * I * x * ξ)) =
      fun x : ℝ ↦ (1 + 1 / (2 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ))) *
        (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.exp (-2 * π * I * x * ξ)) -
      1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)) *
        (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) *
          Complex.exp (-2 * π * I * x * ((ξ - Real.log N / (2 * π) : ℝ) : ℂ))) -
      1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)) *
        (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) *
          Complex.exp (-2 * π * I * x * ((ξ + Real.log N / (2 * π) : ℝ) : ℂ))) :=
    funext fun x ↦ majorant_mul_exp a N x ξ
  have hA := (integrable_poisson_exp ha ξ).const_mul
    (1 + 1 / (2 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)))
  have hB := (integrable_poisson_exp ha (ξ - Real.log N / (2 * π))).const_mul
    (1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)))
  have hC := (integrable_poisson_exp ha (ξ + Real.log N / (2 * π))).const_mul
    (1 / (4 * ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ)))
  rw [hfun, integral_sub ?_ hC, integral_sub hA hB, integral_const_mul,
    integral_const_mul, integral_const_mul, hB1 a ha ξ, hB1 a ha, hB1 a ha]
  exact hA.sub hB

/-- `sinh²(aL/2) = (1 - q)²/(4q)` for `q = e^{-aL}`. -/
lemma sinh_sq_eq (a L : ℝ) :
    Real.sinh (a * L / 2) ^ 2 = (1 - Real.exp (-a * L)) ^ 2 / (4 * Real.exp (-a * L)) := by
  have hu : 0 < Real.exp (a * L / 2) := Real.exp_pos _
  have hq : Real.exp (-a * L) = (Real.exp (a * L / 2))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, sq, ← Real.exp_add]
    congr 1
    ring
  rw [Real.sinh_eq, Real.exp_neg, hq]
  field_simp
  ring

/-- **Lemma 2.1** ([CCM19, Lemma 9]), from the Fourier transform of the Poisson kernel (B1). -/
theorem proof_lemma_2_1 (hB1 : Inputs.FourierPoissonKernel) : lemma_2_1 := by
  intro a N ha hN
  have hL : 0 < Real.log N := Real.log_pos hN
  have hN0 : 0 < N := by linarith
  have hs : 0 < Real.sinh (a * Real.log N / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hπ : 0 < π := Real.pi_pos
  set q := Real.exp (-a * Real.log N) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hS := sinh_sq_eq a (Real.log N)
  rw [← hq] at hS
  have hNa : N ^ (-a) = q := by
    rw [Real.rpow_def_of_pos hN0, hq]
    ring_nf
  have hN2a : N ^ (-2 * a) = q ^ 2 := by
    rw [Real.rpow_def_of_pos hN0, hq, sq, ← Real.exp_add]
    ring_nf
  refine ⟨majorant_entire hs.ne', ?_, ?_, ?_, ?_, ?_⟩
  · -- `M_a ≥ P_a` on `ℝ`
    intro x
    rw [majorant_ofReal, Complex.ofReal_re]
    unfold poisson
    have h1 : 0 ≤ Real.sin (x * Real.log N / 2) ^ 2 / Real.sinh (a * Real.log N / 2) ^ 2 := by
      positivity
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · -- `M_a` is integrable
    have hfun : (fun x : ℝ ↦ majorant a N x) = fun x : ℝ ↦ ((a / (a ^ 2 + x ^ 2) *
        (1 + Real.sin (x * Real.log N / 2) ^ 2 / Real.sinh (a * Real.log N / 2) ^ 2) : ℝ) : ℂ) :=
      funext fun x ↦ majorant_ofReal a N x
    rw [hfun]
    have hint : Integrable fun x : ℝ ↦ a / (a ^ 2 + x ^ 2) *
        (1 + Real.sin (x * Real.log N / 2) ^ 2 / Real.sinh (a * Real.log N / 2) ^ 2) := by
      refine ((integrable_poisson ha).mul_const
        (1 + 1 / Real.sinh (a * Real.log N / 2) ^ 2)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (by fun_prop : Measurable fun x : ℝ ↦ a / (a ^ 2 + x ^ 2) *
          (1 + Real.sin (x * Real.log N / 2) ^ 2 /
            Real.sinh (a * Real.log N / 2) ^ 2)).aestronglyMeasurable
      · have hP : 0 ≤ a / (a ^ 2 + x ^ 2) := by positivity
        have h1 : 0 ≤ Real.sin (x * Real.log N / 2) ^ 2 / Real.sinh (a * Real.log N / 2) ^ 2 := by
          positivity
        have h2 : Real.sin (x * Real.log N / 2) ^ 2 / Real.sinh (a * Real.log N / 2) ^ 2 ≤
            1 / Real.sinh (a * Real.log N / 2) ^ 2 :=
          div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
        rw [Real.norm_of_nonneg (mul_nonneg hP (by linarith))]
        exact mul_le_mul_of_nonneg_left (by linarith) hP
    exact hint.ofReal
  · -- the Fourier transform for `1 ≤ n ≤ N`
    intro n hn1 hnN
    have hn0 : 0 < n := by linarith
    have hln : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hlnN : Real.log n ≤ Real.log N := Real.log_le_log hn0 hnN
    set p := Real.exp (-a * Real.log n) with hp
    have hp0 : 0 < p := Real.exp_pos _
    have hF := fourier_majorant hB1 ha N (Real.log n / (2 * π))
    rw [show ((Real.log n : ℂ) / (2 * π)) = ((Real.log n / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      hF]
    have h1 : Real.exp (-2 * π * a * |Real.log n / (2 * π)|) = p := by
      rw [abs_of_nonneg (by positivity), hp]
      congr 1
      field_simp
    have h2 : Real.exp (-2 * π * a * |Real.log n / (2 * π) - Real.log N / (2 * π)|) = q / p := by
      rw [abs_of_nonpos (by rw [sub_nonpos]; gcongr), hp, hq, ← Real.exp_sub]
      congr 1
      field_simp
      ring
    have h3 : Real.exp (-2 * π * a * |Real.log n / (2 * π) + Real.log N / (2 * π)|) = q * p := by
      rw [abs_of_nonneg (by positivity), hp, hq, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have hna : n ^ (-a) = p := by
      rw [Real.rpow_def_of_pos hn0, hp]
      ring_nf
    have hna' : n ^ a = p⁻¹ := by
      rw [Real.rpow_def_of_pos hn0, hp, ← Real.exp_neg]
      ring_nf
    rw [h1, h2, h3, hna, hna', hN2a, hNa, hS]
    have hq1' : (1 : ℂ) - q ≠ 0 := by exact_mod_cast (sub_pos.2 hq1).ne'
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    push_cast
    field_simp
    ring
  · -- the Fourier transform vanishes for `n ≥ N`
    intro n hNn
    have hn0 : 0 < n := by linarith
    have hln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hlnN : Real.log N ≤ Real.log n := Real.log_le_log hN0 hNn
    set p := Real.exp (-a * Real.log n) with hp
    have hp0 : 0 < p := Real.exp_pos _
    have hF := fourier_majorant hB1 ha N (Real.log n / (2 * π))
    rw [show ((Real.log n : ℂ) / (2 * π)) = ((Real.log n / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      hF]
    have h1 : Real.exp (-2 * π * a * |Real.log n / (2 * π)|) = p := by
      rw [abs_of_nonneg (by positivity), hp]
      congr 1
      field_simp
    have h2 : Real.exp (-2 * π * a * |Real.log n / (2 * π) - Real.log N / (2 * π)|) = p / q := by
      rw [abs_of_nonneg (by rw [sub_nonneg]; gcongr), hp, hq, ← Real.exp_sub]
      congr 1
      field_simp
      ring
    have h3 : Real.exp (-2 * π * a * |Real.log n / (2 * π) + Real.log N / (2 * π)|) = q * p := by
      rw [abs_of_nonneg (by positivity), hp, hq, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [h1, h2, h3, hS]
    have hq1' : (1 : ℂ) - q ≠ 0 := by exact_mod_cast (sub_pos.2 hq1).ne'
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    push_cast
    field_simp
    ring
  · -- `∫ (M_a - P_a) = 2πN^{-a}/(1 - N^{-a})`
    have hPint := integrable_poisson ha
    have hcos : ∀ x : ℝ, (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * π * I * x * ((Real.log N / (2 * π) : ℝ) : ℂ))).re =
        a / (a ^ 2 + x ^ 2) * Real.cos (x * Real.log N) := by
      intro x
      have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      have e : -2 * π * I * x * ((Real.log N / (2 * π) : ℝ) : ℂ) =
          ((-(x * Real.log N) : ℝ) : ℂ) * I := by
        push_cast
        field_simp
      rw [Complex.re_ofReal_mul, e, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hPcos : Integrable fun x : ℝ ↦ a / (a ^ 2 + x ^ 2) * Real.cos (x * Real.log N) := by
      refine hPint.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hcosint : ∫ x : ℝ, a / (a ^ 2 + x ^ 2) * Real.cos (x * Real.log N) = π * q := by
      have hre := integral_re (integrable_poisson_exp ha (Real.log N / (2 * π)))
      simp only [RCLike.re_to_complex] at hre
      rw [hB1 a ha, Complex.ofReal_re] at hre
      simp only [hcos] at hre
      rw [hre, abs_of_nonneg (by positivity), hq]
      congr 2
      field_simp
    have hPi : ∫ x : ℝ, a / (a ^ 2 + x ^ 2) = π := by
      have h := hB1 a ha 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, abs_zero,
        Real.exp_zero] at h
      rw [integral_complex_ofReal] at h
      exact_mod_cast h
    have hpt : (fun x : ℝ ↦ (majorant a N x).re - poisson a x) = fun x : ℝ ↦
        1 / (2 * Real.sinh (a * Real.log N / 2) ^ 2) *
          (a / (a ^ 2 + x ^ 2) - a / (a ^ 2 + x ^ 2) * Real.cos (x * Real.log N)) := by
      funext x
      rw [majorant_ofReal, Complex.ofReal_re, poisson, Real.sin_sq, Real.cos_sq,
        show 2 * (x * Real.log N / 2) = x * Real.log N by ring]
      field_simp
      ring
    rw [hpt, integral_const_mul, integral_sub hPint hPcos, hPi, hcosint, hS, hNa]
    have hq1' : 1 - q ≠ 0 := (sub_pos.2 hq1).ne'
    field_simp
    ring

end MertensNote
