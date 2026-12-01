/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Majorant
import MertensNote.Proofs.Prop22

/-!
# The Fourier pair `M_a ↔ M̂_a` (proof of (2.6))

`M̂_a(ξ)` is defined by the formula of `fourier_majorant` (three Poisson transforms). It vanishes
for `|ξ| ≥ log N/2π`, and equals `π(e^{-2πa|ξ|} - q² e^{2πa|ξ|})/(1 - q)²` with `q = N^{-a}` on
`|ξ| ≤ log N/2π`. The inverse transform is computed directly: for every complex `z` with
`a² + z² ≠ 0`, `∫ M̂_a(ξ) e^{2πiξz} dξ = M_a(z)`, a sum of four integrals of exponentials over
`[0, log N/2π]`. This is what `Φ(s) = ∫ F(x) e^{-(s - 1/2) 2πx} dx` needs, also at the complex
points `z = t ± i/2`.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-- `M̂_a(ξ)`, the Fourier transform of `M_a`, in the form of `fourier_majorant`. -/
noncomputable def hatM (a N ξ : ℝ) : ℝ :=
  (1 + 1 / (2 * Real.sinh (a * Real.log N / 2) ^ 2)) * (π * Real.exp (-2 * π * a * |ξ|)) -
    1 / (4 * Real.sinh (a * Real.log N / 2) ^ 2) *
      (π * Real.exp (-2 * π * a * |ξ - Real.log N / (2 * π)|)) -
    1 / (4 * Real.sinh (a * Real.log N / 2) ^ 2) *
      (π * Real.exp (-2 * π * a * |ξ + Real.log N / (2 * π)|))

lemma fourier_majorant_eq_hatM (hB1 : Inputs.FourierPoissonKernel) {a : ℝ} (ha : 0 < a)
    (N ξ : ℝ) :
    ∫ x : ℝ, majorant a N x * Complex.exp (-2 * π * I * x * ξ) = (hatM a N ξ : ℂ) := by
  rw [fourier_majorant hB1 ha N ξ]
  unfold hatM
  push_cast
  ring

lemma hatM_neg (a N ξ : ℝ) : hatM a N (-ξ) = hatM a N ξ := by
  unfold hatM
  rw [abs_neg, show -ξ - Real.log N / (2 * π) = -(ξ + Real.log N / (2 * π)) by ring,
    show -ξ + Real.log N / (2 * π) = -(ξ - Real.log N / (2 * π)) by ring, abs_neg, abs_neg]
  ring

lemma continuous_hatM (a N : ℝ) : Continuous (hatM a N) := by
  unfold hatM
  fun_prop

/-- The common setting: `q = e^{-a log N}`, `A = log N/2π`, and `sinh²(a log N/2) = (1-q)²/4q`. -/
lemma hatM_nonneg_side {a N ξ : ℝ} (ha : 0 < a) (hN : 1 < N) (hξ : 0 ≤ ξ) :
    hatM a N ξ = π * (Real.exp (-2 * π * a * ξ) * (1 + 2 * Real.exp (-a * Real.log N) /
        (1 - Real.exp (-a * Real.log N)) ^ 2) -
      Real.exp (-a * Real.log N) / (1 - Real.exp (-a * Real.log N)) ^ 2 *
        (Real.exp (-2 * π * a * |ξ - Real.log N / (2 * π)|) +
          Real.exp (-2 * π * a * (ξ + Real.log N / (2 * π))))) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  set q := Real.exp (-a * Real.log N) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hS := sinh_sq_eq a (Real.log N)
  rw [← hq] at hS
  have h1q : (1 - q) ≠ 0 := by linarith
  unfold hatM
  rw [hS, abs_of_nonneg hξ, abs_of_nonneg (by positivity : 0 ≤ ξ + Real.log N / (2 * π))]
  field_simp
  ring

lemma hatM_eq_zero {a N ξ : ℝ} (ha : 0 < a) (hN : 1 < N) (hξ : Real.log N / (2 * π) ≤ |ξ|) :
    hatM a N ξ = 0 := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hπ := Real.pi_pos
  wlog hξ0 : 0 ≤ ξ generalizing ξ
  · rw [← hatM_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hξ0] at hξ
  rw [hatM_nonneg_side ha hN hξ0, abs_of_nonneg (by linarith)]
  set q := Real.exp (-a * Real.log N) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : (1 - q) ≠ 0 := by linarith
  have e1 : Real.exp (-2 * π * a * (ξ - Real.log N / (2 * π))) = Real.exp (-2 * π * a * ξ) / q := by
    rw [hq, ← Real.exp_sub]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (-2 * π * a * (ξ + Real.log N / (2 * π))) = Real.exp (-2 * π * a * ξ) * q := by
    rw [hq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e1, e2]
  field_simp
  ring

lemma hatM_eq {a N ξ : ℝ} (ha : 0 < a) (hN : 1 < N) (hξ : |ξ| ≤ Real.log N / (2 * π)) :
    hatM a N ξ = π * (Real.exp (-2 * π * a * |ξ|) -
      Real.exp (-a * Real.log N) ^ 2 * Real.exp (2 * π * a * |ξ|)) /
        (1 - Real.exp (-a * Real.log N)) ^ 2 := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hπ := Real.pi_pos
  wlog hξ0 : 0 ≤ ξ generalizing ξ
  · rw [← hatM_neg, ← abs_neg ξ]
    exact this (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hξ0] at hξ ⊢
  rw [hatM_nonneg_side ha hN hξ0, abs_of_nonpos (by linarith)]
  set q := Real.exp (-a * Real.log N) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : (1 - q) ≠ 0 := by linarith
  have hE : Real.exp (2 * π * a * ξ) = (Real.exp (-2 * π * a * ξ))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  have e1 : Real.exp (-2 * π * a * -(ξ - Real.log N / (2 * π))) =
      q * (Real.exp (-2 * π * a * ξ))⁻¹ := by
    rw [hq, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (-2 * π * a * (ξ + Real.log N / (2 * π))) = Real.exp (-2 * π * a * ξ) * q := by
    rw [hq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hE0 : Real.exp (-2 * π * a * ξ) ≠ 0 := (Real.exp_pos _).ne'
  rw [e1, e2, hE]
  field_simp
  ring

/-! ## The inverse transform -/

lemma hatM_exp_pair {a N : ℝ} (ha : 0 < a) (hN : 1 < N) (z : ℂ) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hξA : ξ ≤ Real.log N / (2 * π)) :
    (hatM a N ξ : ℂ) * Complex.exp (2 * π * I * ξ * z) +
      (hatM a N (-ξ) : ℂ) * Complex.exp (2 * π * I * ((-ξ : ℝ) : ℂ) * z) =
      π / (1 - (Real.exp (-a * Real.log N) : ℂ)) ^ 2 *
        (Complex.exp (2 * π * (I * z - a) * ξ) + Complex.exp (2 * π * (-(I * z) - a) * ξ) -
          (Real.exp (-a * Real.log N) : ℂ) ^ 2 *
            (Complex.exp (2 * π * (I * z + a) * ξ) + Complex.exp (2 * π * (a - I * z) * ξ))) := by
  rw [hatM_neg, hatM_eq ha hN (by rwa [abs_of_nonneg hξ0]), abs_of_nonneg hξ0]
  have h1 : Complex.exp ((-2 * π * a * ξ : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * z) =
      Complex.exp (2 * π * (I * z - a) * ξ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp ((-2 * π * a * ξ : ℝ) : ℂ) * Complex.exp (2 * π * I * ((-ξ : ℝ) : ℂ) * z) =
      Complex.exp (2 * π * (-(I * z) - a) * ξ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : Complex.exp ((2 * π * a * ξ : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * z) =
      Complex.exp (2 * π * (I * z + a) * ξ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : Complex.exp ((2 * π * a * ξ : ℝ) : ℂ) * Complex.exp (2 * π * I * ((-ξ : ℝ) : ℂ) * z) =
      Complex.exp (2 * π * (a - I * z) * ξ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← h1, ← h2, ← h3, ← h4]
  push_cast
  ring

lemma hatM_mul_exp_eq_zero {a N : ℝ} (ha : 0 < a) (hN : 1 < N) (z : ℂ) {ξ : ℝ}
    (hξ : ξ ∉ Icc (-(Real.log N / (2 * π))) (Real.log N / (2 * π))) :
    (hatM a N ξ : ℂ) * Complex.exp (2 * π * I * ξ * z) = 0 := by
  have hA0 : 0 ≤ Real.log N / (2 * π) := by
    have := Real.log_pos hN
    have := Real.pi_pos
    positivity
  rw [hatM_eq_zero ha hN, Complex.ofReal_zero, zero_mul]
  rw [mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with h | h
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    exact h.le

/-- The inverse transform: `∫ M̂_a(ξ) e^{2πiξz} dξ = M_a(z)` for `a² + z² ≠ 0`. -/
lemma integral_hatM_exp {a N : ℝ} (ha : 0 < a) (hN : 1 < N) {z : ℂ}
    (hz : (a : ℂ) ^ 2 + z ^ 2 ≠ 0) :
    ∫ ξ : ℝ, (hatM a N ξ : ℂ) * Complex.exp (2 * π * I * ξ * z) = majorant a N z := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hπ := Real.pi_pos
  set A := Real.log N / (2 * π) with hAdef
  have hA : 0 < A := by positivity
  set f : ℝ → ℂ := fun ξ ↦ (hatM a N ξ : ℂ) * Complex.exp (2 * π * I * ξ * z) with hf
  have hfc : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_hatM a N)).mul (by fun_prop)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-A) A)
    (fun ξ hξ ↦ hatM_mul_exp_eq_zero ha hN z hξ), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)]
  have hneg : ∫ ξ in (-A)..0, f ξ = ∫ ξ in (0 : ℝ)..A, f (-ξ) := by
    rw [intervalIntegral.integral_comp_neg (f := f), neg_zero]
  rw [hneg, ← intervalIntegral.integral_add (show IntervalIntegrable (fun ξ ↦ f (-ξ)) volume 0 A
    from (hfc.comp continuous_neg).intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
  set q : ℂ := (Real.exp (-a * Real.log N) : ℂ) with hq
  -- the four exponentials
  have hpair : ∀ ξ ∈ uIcc 0 A, f (-ξ) + f ξ = π / (1 - q) ^ 2 *
      (Complex.exp (2 * π * (I * z - a) * ξ) + Complex.exp (2 * π * (-(I * z) - a) * ξ) -
        q ^ 2 * (Complex.exp (2 * π * (I * z + a) * ξ) +
          Complex.exp (2 * π * (a - I * z) * ξ))) := by
    intro ξ hξ
    rw [uIcc_of_le hA.le] at hξ
    rw [add_comm]
    exact hatM_exp_pair ha hN z hξ.1 hξ.2
  rw [intervalIntegral.integral_congr hpair]
  -- the nonvanishing of the four exponents
  have hfac1 : (I * z - a) * (-(I * z) - a) = (a : ℂ) ^ 2 + z ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hfac2 : (I * z + a) * (a - I * z) = (a : ℂ) ^ 2 + z ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hπ' : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hc1 : 2 * π * (I * z - a) ≠ 0 := mul_ne_zero hπ' (left_ne_zero_of_mul (hfac1 ▸ hz))
  have hc2 : 2 * π * (-(I * z) - a) ≠ 0 := mul_ne_zero hπ' (right_ne_zero_of_mul (hfac1 ▸ hz))
  have hc3 : 2 * π * (I * z + a) ≠ 0 := mul_ne_zero hπ' (left_ne_zero_of_mul (hfac2 ▸ hz))
  have hc4 : 2 * π * (a - I * z) ≠ 0 := mul_ne_zero hπ' (right_ne_zero_of_mul (hfac2 ▸ hz))
  have hie : ∀ c : ℂ, IntervalIntegrable (fun ξ : ℝ ↦ Complex.exp (c * ξ)) volume 0 A :=
    fun c ↦ (by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (c * ξ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((hie _).add (hie _)) (((hie _).add (hie _)).const_mul _),
    intervalIntegral.integral_add (hie _) (hie _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hie _) (hie _),
    integral_exp_mul_complex hc1, integral_exp_mul_complex hc2, integral_exp_mul_complex hc3,
    integral_exp_mul_complex hc4]
  -- the values at `A`
  set u := Complex.exp (I * z * Real.log N) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hq0 : q ≠ 0 := by rw [hq]; exact_mod_cast (Real.exp_pos _).ne'
  have hq1 : (1 : ℂ) - q ≠ 0 := by
    rw [hq]
    have : Real.exp (-a * Real.log N) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    exact_mod_cast (by linarith : (1 : ℝ) - Real.exp (-a * Real.log N) ≠ 0)
  have hA' : ((A : ℝ) : ℂ) = (Real.log N : ℂ) / (2 * π) := by rw [hAdef]; push_cast; ring
  have e1 : Complex.exp (2 * π * (I * z - a) * A) = u * q := by
    rw [hu, hq, Complex.ofReal_exp, ← Complex.exp_add, hA']
    congr 1
    push_cast
    field_simp
    try ring
  have e2 : Complex.exp (2 * π * (-(I * z) - a) * A) = u⁻¹ * q := by
    rw [hu, hq, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add, hA']
    congr 1
    push_cast
    field_simp
    try ring
  have e3 : Complex.exp (2 * π * (I * z + a) * A) = u * q⁻¹ := by
    rw [hu, hq, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add, hA']
    congr 1
    push_cast
    field_simp
    try ring
  have e4 : Complex.exp (2 * π * (a - I * z) * A) = u⁻¹ * q⁻¹ := by
    rw [hu, hq, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, hA']
    congr 1
    push_cast
    field_simp
    try ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [e1, e2, e3, e4]
  -- the majorant in terms of `u` and `q`
  have hS' : ((Real.sinh (a * Real.log N / 2) ^ 2 : ℝ) : ℂ) = (1 - q) ^ 2 / (4 * q) := by
    rw [sinh_sq_eq, hq]
    push_cast
    ring
  have hsin : Complex.sin (z * Real.log N / 2) ^ 2 = 1 / 2 - (u + u⁻¹) / 4 := by
    rw [sin_sq_eq_exp, hu, ← Complex.exp_neg]
    congr 3 <;> ring_nf
  have hfac : (a : ℂ) ^ 2 + z ^ 2 = (I * z - a) * (-(I * z) - a) := hfac1.symm
  unfold majorant
  rw [hsin, hS', hfac]
  have hz1 : I * z - a ≠ 0 := fun h ↦ hc1 (by rw [h, mul_zero])
  have hz2 : -(I * z) - a ≠ 0 := fun h ↦ hc2 (by rw [h, mul_zero])
  have hz3 : I * z + a ≠ 0 := fun h ↦ hc3 (by rw [h, mul_zero])
  have hz4 : (a : ℂ) - I * z ≠ 0 := fun h ↦ hc4 (by rw [h, mul_zero])
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have h34 : (I * z + a) = -(-(I * z) - a) := by ring
  have h44 : (a : ℂ) - I * z = -(I * z - a) := by ring
  rw [h34, h44]
  field_simp
  ring

end MertensNote
