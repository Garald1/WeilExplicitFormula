/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Model
import MertensNote.Inputs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lemma 3.4 (i): the model is sub-Gaussian

The note: `(1/2π) ∫₀^{2π} e^{νa cos(jθ)} dθ ≤ e^{ν²a²/4}` (B3, after `jθ ↦ θ`), so by independence
`E e^{νZ_j} ≤ e^{ν² v_j/2}` for `Z_j = -∑_{p ∈ Q} a_{p^j} cos(jθ_p)`; then Hölder's inequality with
exponents `q_j = ∑_i √v_i/√v_j`. Here the last step is Jensen's inequality for `exp` with weights
`w_j = √v_j/∑_i √v_i`, which gives the same bound:
`exp(λ ∑ Z_j) ≤ ∑ w_j exp((λ/w_j) Z_j)` and `E exp((λ/w_j) Z_j) ≤ exp((λ²/2)(∑_i √v_i)²)`.

Both parts of the lemma are instances of `expect_exp_le`, for an arbitrary coefficient function
`c(p, j)`: `a_{p^j}` for the first, `p^{j/4} a_{p^j}` for the second.
-/

open Real MeasureTheory ProbabilityTheory

namespace MertensNote

instance isProbabilityMeasure_uniform :
    IsProbabilityMeasure (volume[|Set.Ioc (0 : ℝ) (2 * π)]) :=
  cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc, Ne, ENNReal.ofReal_eq_zero, not_le]; linarith [Real.pi_pos])
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

instance isProbabilityMeasure_modelMeasure (N : ℝ) : IsProbabilityMeasure (modelMeasure N) := by
  unfold modelMeasure
  infer_instance

/-- Integrating against the uniform distribution on `(0, 2π]`. -/
lemma integral_uniform (g : ℝ → ℝ) :
    ∫ θ, g θ ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) = 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, g θ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioc, sub_zero,
    intervalIntegral.integral_of_le (by positivity), smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Independence: the expectation of a product of functions of distinct coordinates. -/
lemma expect_prod (N : ℝ) (S : Finset (primesBelow N)) (g : primesBelow N → ℝ → ℝ) :
    expect N (fun θ ↦ ∏ p ∈ S, g p (θ p)) =
      ∏ p ∈ S, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) := by
  classical
  have h1 : (fun θ : primesBelow N → ℝ ↦ ∏ p ∈ S, g p (θ p)) =
      fun θ ↦ ∏ p, (fun p x ↦ if p ∈ S then g p x else 1) p (θ p) := by
    funext θ
    simp only
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h2 : ∀ p : primesBelow N,
      ∫ x, (fun p x ↦ if p ∈ S then g p x else 1) p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) =
        if p ∈ S then ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) else 1 := by
    intro p
    split_ifs with h <;> simp [h]
  calc expect N (fun θ ↦ ∏ p ∈ S, g p (θ p))
      = ∫ θ, ∏ p, (fun p x ↦ if p ∈ S then g p x else 1) p (θ p) ∂modelMeasure N := by
        unfold expect
        rw [h1]
    _ = ∏ p, ∫ x, (fun p x ↦ if p ∈ S then g p x else 1) p x
          ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) := by
        unfold modelMeasure
        exact integral_fintype_prod_eq_prod (𝕜 := ℝ)
          (μ := fun _ : primesBelow N ↦ volume[|Set.Ioc (0 : ℝ) (2 * π)])
          (fun p x ↦ if p ∈ S then g p x else 1)
    _ = ∏ p, (if p ∈ S then ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) else 1) :=
        Finset.prod_congr rfl fun p _ ↦ h2 p
    _ = ∏ p ∈ S, ∫ x, g p x ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- `(1/2π) ∫₀^{2π} e^{x cos(jθ)} dθ ≤ e^{x²/4}` for `j ≥ 1`, from B3 and periodicity. -/
lemma bessel_bound_mul (hB3 : Inputs.BesselBound) (x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (x * Real.cos (j * θ)) ≤
      Real.exp (x ^ 2 / 4) := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hper : Function.Periodic (fun u ↦ Real.exp (x * Real.cos u)) (2 * π) := fun u ↦ by
    simp [Real.cos_add_two_pi]
  have hint : ∀ t₁ t₂, IntervalIntegrable (fun u ↦ Real.exp (x * Real.cos u)) volume t₁ t₂ :=
    fun _ _ ↦ (by fun_prop : Continuous fun u ↦ Real.exp (x * Real.cos u)).intervalIntegrable _ _
  have hz := hper.intervalIntegral_add_zsmul_eq (j : ℤ) 0 hint
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hz
  have h1 : ∫ θ in (0 : ℝ)..2 * π, Real.exp (x * Real.cos (j * θ)) =
      ∫ θ in (0 : ℝ)..2 * π, Real.exp (x * Real.cos θ) := by
    rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp (x * Real.cos u)) hj0,
      mul_zero, hz, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hj0, one_mul]
  rw [h1]
  exact hB3 x

/-- The primes `p ∈ Q` with `j ∈ powersBelow N p`, that is, `p^j < N` and `j ≥ 1`. -/
noncomputable def primesJ (N : ℝ) (Q : Finset (primesBelow N)) (j : ℕ) :
    Finset (primesBelow N) :=
  Q.filter fun p ↦ j ∈ powersBelow N p

/-- `Z_j(θ) = -∑_{p ∈ Q_j} c(p, j) cos(jθ_p)`. -/
noncomputable def sumZ (N : ℝ) (Q : Finset (primesBelow N)) (c : primesBelow N → ℕ → ℝ) (j : ℕ)
    (θ : primesBelow N → ℝ) : ℝ :=
  -∑ p ∈ primesJ N Q j, c p j * Real.cos (j * θ p)

/-- `v_j = (1/2) ∑_{p ∈ Q_j} c(p, j)²`. -/
noncomputable def sumV (N : ℝ) (Q : Finset (primesBelow N)) (c : primesBelow N → ℕ → ℝ)
    (j : ℕ) : ℝ :=
  1 / 2 * ∑ p ∈ primesJ N Q j, c p j ^ 2

lemma sumV_nonneg (N : ℝ) (Q : Finset (primesBelow N)) (c : primesBelow N → ℕ → ℝ) (j : ℕ) :
    0 ≤ sumV N Q c j := by
  unfold sumV
  positivity

lemma sumZ_eq_zero {N : ℝ} {Q : Finset (primesBelow N)} {c : primesBelow N → ℕ → ℝ} {j : ℕ}
    (hv : sumV N Q c j = 0) (θ : primesBelow N → ℝ) : sumZ N Q c j θ = 0 := by
  have h2 : ∑ p ∈ primesJ N Q j, c p j ^ 2 = 0 := by
    unfold sumV at hv
    linarith
  have hc : ∀ p ∈ primesJ N Q j, c p j = 0 := fun p hp ↦
    pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg (c p j)).1 h2 p hp)
  unfold sumZ
  rw [Finset.sum_eq_zero fun p hp ↦ by rw [hc p hp, zero_mul], neg_zero]

/-- Regrouping the model sum by `j`. -/
lemma neg_sum_eq_sum_sumZ (N : ℝ) (Q : Finset (primesBelow N)) (c : primesBelow N → ℕ → ℝ)
    (θ : primesBelow N → ℝ) :
    -∑ p ∈ Q, ∑ j ∈ powersBelow N p, c p j * Real.cos (j * θ p) =
      ∑ j ∈ Finset.range ⌈N⌉₊, sumZ N Q c j θ := by
  classical
  have h : ∀ p : primesBelow N, ∑ j ∈ powersBelow N p, c p j * Real.cos (j * θ p) =
      ∑ j ∈ Finset.range ⌈N⌉₊,
        if j ∈ powersBelow N p then c p j * Real.cos (j * θ p) else 0 := by
    intro p
    have hsub : powersBelow N p ⊆ Finset.range ⌈N⌉₊ := Finset.filter_subset _ _
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
  rw [Finset.sum_congr rfl fun p _ ↦ h p, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold sumZ primesJ
  rw [Finset.sum_filter]

lemma continuous_sumZ (N : ℝ) (Q : Finset (primesBelow N)) (c : primesBelow N → ℕ → ℝ) (j : ℕ) :
    Continuous (sumZ N Q c j) := by
  unfold sumZ
  fun_prop

lemma abs_sumZ_le (N : ℝ) (Q : Finset (primesBelow N)) (c : primesBelow N → ℕ → ℝ) (j : ℕ)
    (θ : primesBelow N → ℝ) : |sumZ N Q c j θ| ≤ ∑ p ∈ primesJ N Q j, |c p j| := by
  unfold sumZ
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma integrable_exp_mul_sumZ (N : ℝ) (Q : Finset (primesBelow N)) (c : primesBelow N → ℕ → ℝ)
    (j : ℕ) (y : ℝ) :
    Integrable (fun θ ↦ Real.exp (y * sumZ N Q c j θ)) (modelMeasure N) := by
  refine Integrable.mono' (integrable_const (Real.exp (|y| * ∑ p ∈ primesJ N Q j, |c p j|)))
    ((by have := continuous_sumZ N Q c j; fun_prop :
      Continuous fun θ ↦ Real.exp (y * sumZ N Q c j θ)).aestronglyMeasurable)
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sumZ_le N Q c j θ) (abs_nonneg y)

/-- `E e^{νZ_j} ≤ e^{ν² v_j/2}` when `Q_j` is nonempty. -/
lemma expect_exp_sumZ_le (hB3 : Inputs.BesselBound) (N : ℝ) (Q : Finset (primesBelow N))
    (c : primesBelow N → ℕ → ℝ) {j : ℕ} (hQ : (primesJ N Q j).Nonempty) (ν : ℝ) :
    expect N (fun θ ↦ Real.exp (ν * sumZ N Q c j θ)) ≤ Real.exp (ν ^ 2 / 2 * sumV N Q c j) := by
  obtain ⟨p₀, hp₀⟩ := hQ
  have hj : 1 ≤ j := by
    unfold primesJ powersBelow at hp₀
    simp only [Finset.mem_filter] at hp₀
    exact hp₀.2.2.1
  have h : (fun θ : primesBelow N → ℝ ↦ Real.exp (ν * sumZ N Q c j θ)) =
      fun θ ↦ ∏ p ∈ primesJ N Q j, Real.exp (-ν * c p j * Real.cos (j * θ p)) := by
    funext θ
    rw [← Real.exp_sum]
    congr 1
    unfold sumZ
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [h, expect_prod N (primesJ N Q j) fun p x ↦ Real.exp (-ν * c p j * Real.cos (j * x))]
  calc ∏ p ∈ primesJ N Q j, ∫ x, Real.exp (-ν * c p j * Real.cos (j * x))
          ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)])
      ≤ ∏ p ∈ primesJ N Q j, Real.exp ((-ν * c p j) ^ 2 / 4) := by
        refine Finset.prod_le_prod₀ (fun p _ ↦ integral_nonneg fun x ↦ (Real.exp_pos _).le)
          fun p _ ↦ ?_
        rw [integral_uniform]
        exact bessel_bound_mul hB3 _ hj
    _ = Real.exp (ν ^ 2 / 2 * sumV N Q c j) := by
        rw [← Real.exp_sum]
        congr 1
        unfold sumV
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- The general form of Lemma 3.4 (i). -/
theorem expect_exp_le (hB3 : Inputs.BesselBound) (N : ℝ) (Q : Finset (primesBelow N))
    (c : primesBelow N → ℕ → ℝ) (lam : ℝ) :
    expect N (fun θ ↦ Real.exp (lam *
        -∑ p ∈ Q, ∑ j ∈ powersBelow N p, c p j * Real.cos (j * θ p))) ≤
      Real.exp (lam ^ 2 / 2 *
        (∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (sumV N Q c j)) ^ 2) := by
  classical
  simp_rw [neg_sum_eq_sum_sumZ]
  set J := Finset.range ⌈N⌉₊
  set S := ∑ j ∈ J, Real.sqrt (sumV N Q c j) with hS
  have hs0 : ∀ j, 0 ≤ Real.sqrt (sumV N Q c j) := fun j ↦ Real.sqrt_nonneg _
  have hsq : ∀ j, Real.sqrt (sumV N Q c j) ^ 2 = sumV N Q c j :=
    fun j ↦ Real.sq_sqrt (sumV_nonneg N Q c j)
  rcases (Finset.sum_nonneg fun j (_ : j ∈ J) ↦ hs0 j).eq_or_lt with hS0 | hSpos
  · -- every `v_j` vanishes, so the sum is `0`
    have hv : ∀ j ∈ J, sumV N Q c j = 0 := fun j hj ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ J) ↦ hs0 j).1 hS0.symm j hj
      rwa [Real.sqrt_eq_zero (sumV_nonneg N Q c j)] at this
    have hz : ∀ θ, ∑ j ∈ J, sumZ N Q c j θ = 0 := fun θ ↦
      Finset.sum_eq_zero fun j hj ↦ sumZ_eq_zero (hv j hj) θ
    simp only [hz, mul_zero, Real.exp_zero]
    unfold expect
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ]
    exact Real.one_le_exp (by positivity)
  · -- Jensen with weights `w_j = √v_j / S`
    have hSne : S ≠ 0 := hSpos.ne'
    set w : ℕ → ℝ := fun j ↦ Real.sqrt (sumV N Q c j) / S with hw
    set y : ℕ → (primesBelow N → ℝ) → ℝ := fun j θ ↦
      if sumV N Q c j = 0 then 0 else lam / w j * sumZ N Q c j θ with hy
    have hw0 : ∀ j ∈ J, 0 ≤ w j := fun j _ ↦ div_nonneg (hs0 j) hSpos.le
    have hw1 : ∑ j ∈ J, w j = 1 := by
      rw [hw]
      simp only
      rw [← Finset.sum_div, ← hS, div_self hSne]
    have hsplit : ∀ θ, lam * ∑ j ∈ J, sumZ N Q c j θ = ∑ j ∈ J, w j * y j θ := by
      intro θ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hy]
      split_ifs with hv
      · rw [sumZ_eq_zero hv, mul_zero, mul_zero]
      · have hwj : w j ≠ 0 := by
          simp only [hw]
          exact div_ne_zero (by rwa [Ne, Real.sqrt_eq_zero (sumV_nonneg N Q c j)]) hSne
        field_simp
    have hjensen : ∀ θ, Real.exp (lam * ∑ j ∈ J, sumZ N Q c j θ) ≤
        ∑ j ∈ J, w j * Real.exp (y j θ) := by
      intro θ
      rw [hsplit]
      exact convexOn_exp.map_sum_le hw0 hw1 fun j _ ↦ Set.mem_univ _
    have hint : ∀ j, Integrable (fun θ ↦ Real.exp (y j θ)) (modelMeasure N) := by
      intro j
      simp only [hy]
      split_ifs
      · exact integrable_const _
      · exact integrable_exp_mul_sumZ N Q c j _
    have hbound : ∀ j ∈ J, w j * expect N (fun θ ↦ Real.exp (y j θ)) ≤
        w j * Real.exp (lam ^ 2 / 2 * S ^ 2) := by
      intro j hj
      by_cases hv : sumV N Q c j = 0
      · have : w j = 0 := by
          simp only [hw, hv, Real.sqrt_zero, zero_div]
        rw [this, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hw0 j hj)
        have hne : (primesJ N Q j).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          apply hv
          simp [sumV, he]
        have hsj : 0 < Real.sqrt (sumV N Q c j) :=
          Real.sqrt_pos.2 (lt_of_le_of_ne (sumV_nonneg N Q c j) (Ne.symm hv))
        simp only [hy, hv, ↓reduceIte]
        refine (expect_exp_sumZ_le hB3 N Q c hne _).trans (le_of_eq ?_)
        congr 1
        have hwj : w j = Real.sqrt (sumV N Q c j) / S := rfl
        have hsne : Real.sqrt (sumV N Q c j) ≠ 0 := hsj.ne'
        calc (lam / w j) ^ 2 / 2 * sumV N Q c j
            = (lam / w j) ^ 2 / 2 * Real.sqrt (sumV N Q c j) ^ 2 := by rw [hsq j]
          _ = lam ^ 2 / 2 * S ^ 2 := by
              rw [hwj]
              field_simp
    calc expect N (fun θ ↦ Real.exp (lam * ∑ j ∈ J, sumZ N Q c j θ))
        ≤ expect N (fun θ ↦ ∑ j ∈ J, w j * Real.exp (y j θ)) := by
          unfold expect
          refine integral_mono_of_nonneg (ae_of_all _ fun θ ↦ (Real.exp_pos _).le)
            (integrable_finsetSum _ fun j _ ↦ (hint j).const_mul _) (ae_of_all _ hjensen)
      _ = ∑ j ∈ J, w j * expect N (fun θ ↦ Real.exp (y j θ)) := by
          unfold expect
          rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ ≤ ∑ j ∈ J, w j * Real.exp (lam ^ 2 / 2 * S ^ 2) := Finset.sum_le_sum hbound
      _ = Real.exp (lam ^ 2 / 2 * S ^ 2) := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Lemma 3.4 (i)**, from the bound for the modified Bessel function (B3). -/
theorem proof_lemma_3_4_i (hB3 : Inputs.BesselBound) : lemma_3_4_i := by
  intro N δ _ _
  constructor
  · intro Q lam
    have h := expect_exp_le hB3 N Q (fun p j ↦ coeffA N δ (p ^ j)) lam
    have e : ∀ θ : primesBelow N → ℝ, ∑ p ∈ Q, modelY N δ p (θ p) =
        -∑ p ∈ Q, ∑ j ∈ powersBelow N p, coeffA N δ (p ^ j) * Real.cos (j * θ p) := by
      intro θ
      unfold modelY
      rw [Finset.sum_neg_distrib]
    simp_rw [e]
    exact h
  · intro μ
    have h := expect_exp_le hB3 N Finset.univ
      (fun p j ↦ ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffA N δ (p ^ j)) μ
    have e : ∀ j, sumV N Finset.univ
        (fun p j ↦ ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffA N δ (p ^ j)) j =
        1 / 2 * ∑ p ∈ Finset.univ.filter (fun p : primesBelow N ↦ j ∈ powersBelow N p),
          coeffA N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) := by
      intro j
      unfold sumV primesJ
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
      rw [mul_pow, ← Real.rpow_natCast (((p : ℝ) ^ j) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hp]
      norm_num
      ring
    simp_rw [e] at h
    unfold modelXt modelSigma
    convert h using 2
    ring

end MertensNote
