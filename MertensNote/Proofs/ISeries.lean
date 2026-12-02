/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The series (2.3) for `I(y)`

For `N > 1`, `δ > 0` and `1 < y < N`, with `ℓ = log y` and `Λ = log N`,

  `I(y) = ∑_{j ≥ 0} (j + 1) (e^{-δ(ℓ + jΛ)}/(ℓ + jΛ) - e^{-δ((j+2)Λ - ℓ)}/((j + 2)Λ - ℓ))`

(`hasSum_weightI`), which is (2.3) of the note: expand `(1 - N^{-a})^{-2}` into its geometric series
and integrate term by term. `weightI_le` and `le_weightI` truncate it after `J` terms with an
explicit tail, for interval arithmetic.
-/

namespace MertensNote.ISeries

open Real MeasureTheory Set Filter

/-- `∑ (j + 1) r^j = 1/(1 - r)²`. -/
theorem hasSum_succ_mul_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j) (1 / (1 - r) ^ 2) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_lt_one h0 h1)
  have hne : (1 - r) ≠ 0 := by linarith
  have e : (fun j : ℕ ↦ ((j : ℝ) + 1) * r ^ j) = fun b : ℕ ↦ (b : ℝ) * r ^ b + r ^ b := by
    funext j; ring
  rw [e, show 1 / (1 - r) ^ 2 = r / (1 - r) ^ 2 + (1 - r)⁻¹ by field_simp; ring]
  exact h

/-- `∑_{j ≥ J} (j + 1) r^j = r^J (J + 1 - J r)/(1 - r)²`, as the sum over `j = i + J`. -/
theorem hasSum_succ_mul_geometric_tail {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) :
    HasSum (fun i : ℕ ↦ (((i + J : ℕ) : ℝ) + 1) * r ^ (i + J))
      (r ^ J * ((J : ℝ) + 1 - J * r) / (1 - r) ^ 2) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := ((hasSum_succ_mul_geometric h0 h1).add
    ((hasSum_geometric_of_lt_one h0 h1).mul_left (J : ℝ))).mul_left (r ^ J)
  have hne : (1 - r) ≠ 0 := by linarith
  have e : (fun i : ℕ ↦ (((i + J : ℕ) : ℝ) + 1) * r ^ (i + J)) =
      fun i : ℕ ↦ r ^ J * (((i : ℝ) + 1) * r ^ i + (J : ℝ) * r ^ i) := by
    funext i; push_cast; ring
  rw [e, show r ^ J * ((J : ℝ) + 1 - J * r) / (1 - r) ^ 2 =
    r ^ J * (1 / (1 - r) ^ 2 + (J : ℝ) * (1 - r)⁻¹) by field_simp; ring]
  exact h

/-- The terms of (2.3): `A_j = e^{-δ(ℓ + jΛ)}/(ℓ + jΛ)`. -/
noncomputable def termA (N δ y : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-δ * (Real.log y + j * Real.log N)) / (Real.log y + j * Real.log N)

/-- The terms of (2.3): `B_j = e^{-δ((j+2)Λ - ℓ)}/((j + 2)Λ - ℓ)`. -/
noncomputable def termB (N δ y : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-δ * ((j + 2) * Real.log N - Real.log y)) / ((j + 2) * Real.log N - Real.log y)

/-- The integrand of `I(y)` with the powers written as exponentials. -/
lemma integrand_eq {N y a : ℝ} (hN : 0 < N) (hy : 0 < y) :
    (y ^ (-a) - y ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2 =
      (Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y))) /
        (1 - Real.exp (-a * Real.log N)) ^ 2 := by
  simp only [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hN]
  rw [← Real.exp_add]
  congr 2 <;> ring_nf

/-- The `j`-th term of the expanded integrand. -/
private noncomputable def F (N y : ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  ((j : ℝ) + 1) * (Real.exp (-a * (Real.log y + j * Real.log N)) -
    Real.exp (-a * ((j + 2) * Real.log N - Real.log y)))

private lemma F_nonneg {N y : ℝ} (_hN : 1 < N) (hy : 1 < y) (hyN : y < N) (j : ℕ) {a : ℝ}
    (ha : 0 < a) : 0 ≤ F N y j a := by
  have hl : Real.log y < Real.log N := Real.log_lt_log (by linarith) hyN
  unfold F
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
  nlinarith

private lemma hasSum_F {N y : ℝ} (hN : 1 < N) (_hy : 1 < y) {a : ℝ} (ha : 0 < a) :
    HasSum (fun j ↦ F N y j a)
      ((Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y))) /
        (1 - Real.exp (-a * Real.log N)) ^ 2) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  set r := Real.exp (-a * Real.log N) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h := (hasSum_succ_mul_geometric hr0 hr1).mul_left
    (Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y)))
  have e : (fun j ↦ F N y j a) = fun j : ℕ ↦
      (Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y))) *
        (((j : ℝ) + 1) * r ^ j) := by
    funext j
    have h1 : Real.exp (-a * (Real.log y + j * Real.log N)) =
        Real.exp (-a * Real.log y) * r ^ j := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-a * ((j + 2) * Real.log N - Real.log y)) =
        Real.exp (-a * (2 * Real.log N - Real.log y)) * r ^ j := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    simp only [F]
    rw [h1, h2]
    ring
  rw [e, show (Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y))) /
      (1 - r) ^ 2 = (Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y))) *
      (1 / (1 - r) ^ 2) by ring]
  exact h

private lemma integral_F {N y δ : ℝ} (hN : 1 < N) (hy : 1 < y) (hyN : y < N) (j : ℕ) :
    ∫ a in Ioi δ, F N y j a = ((j : ℝ) + 1) * (termA N δ y j - termB N δ y j) := by
  have hl : 0 < Real.log y := Real.log_pos hy
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlL : Real.log y < Real.log N := Real.log_lt_log (by linarith) hyN
  have hp : 0 < Real.log y + j * Real.log N := by positivity
  have hq : 0 < ((j : ℝ) + 2) * Real.log N - Real.log y := by nlinarith
  have e1 : ∀ a, Real.exp (-a * (Real.log y + j * Real.log N)) =
      Real.exp (-(Real.log y + j * Real.log N) * a) := fun a ↦ by ring_nf
  have e2 : ∀ a, Real.exp (-a * ((j + 2) * Real.log N - Real.log y)) =
      Real.exp (-(((j : ℝ) + 2) * Real.log N - Real.log y) * a) := fun a ↦ by ring_nf
  have i1 := integrableOn_exp_mul_Ioi (a := -(Real.log y + j * Real.log N)) (by linarith) δ
  have i2 := integrableOn_exp_mul_Ioi (a := -(((j : ℝ) + 2) * Real.log N - Real.log y))
    (by linarith) δ
  simp only [F, e1, e2]
  rw [integral_const_mul, integral_sub i1 i2, integral_exp_mul_Ioi (by linarith),
    integral_exp_mul_Ioi (by linarith)]
  unfold termA termB
  congr 1
  rw [neg_div_neg_eq, neg_div_neg_eq]
  ring_nf

/-- **(2.3)**: `I(y) = ∑_j (j + 1)(A_j - B_j)`. -/
theorem hasSum_weightI {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 1 < y) (hyN : y < N) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) * (termA N δ y j - termB N δ y j)) (weightI N δ y) := by
  have hN0 : 0 < N := by linarith
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos hy
  have hL : 0 < Real.log N := Real.log_pos hN
  -- the integrand, written as a function of `a`
  set g : ℝ → ℝ := fun a ↦
    (Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y))) /
      (1 - Real.exp (-a * Real.log N)) ^ 2 with hg
  have hw : weightI N δ y = ∫ a in Ioi δ, g a := by
    unfold weightI
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    exact integrand_eq hN0 hy0
  -- the dominating function `e^{-aℓ}/(1 - e^{-δΛ})²`
  have hE : 0 < 1 - Real.exp (-δ * Real.log N) := by
    have : Real.exp (-δ * Real.log N) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hgle : ∀ a ∈ Ioi δ, ‖g a‖ ≤ Real.exp (-Real.log y * a) / (1 - Real.exp (-δ * Real.log N)) ^ 2 := by
    intro a ha
    have ha' : δ < a := ha
    have hsum := hasSum_F hN hy (by linarith : 0 < a)
    have hg0 : 0 ≤ g a := by
      rw [hg]; dsimp only
      exact hsum.nonneg fun j ↦ F_nonneg hN hy hyN j (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hg0, hg]
    dsimp only
    have hden : (1 - Real.exp (-δ * Real.log N)) ^ 2 ≤ (1 - Real.exp (-a * Real.log N)) ^ 2 := by
      have : Real.exp (-a * Real.log N) ≤ Real.exp (-δ * Real.log N) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have : 0 ≤ 1 - Real.exp (-δ * Real.log N) := hE.le
      nlinarith
    have hnum : Real.exp (-a * Real.log y) - Real.exp (-a * (2 * Real.log N - Real.log y)) ≤
        Real.exp (-Real.log y * a) := by
      rw [show -Real.log y * a = -a * Real.log y by ring]
      linarith [Real.exp_pos (-a * (2 * Real.log N - Real.log y))]
    calc _ ≤ Real.exp (-Real.log y * a) / (1 - Real.exp (-a * Real.log N)) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden
  have hint : IntegrableOn (fun a ↦ Real.exp (-Real.log y * a) /
      (1 - Real.exp (-δ * Real.log N)) ^ 2) (Ioi δ) :=
    (integrableOn_exp_mul_Ioi (by linarith) δ).div_const _
  -- dominated convergence for series, with the terms themselves as bounds
  have hmeas : ∀ j, AEStronglyMeasurable (F N y j) (volume.restrict (Ioi δ)) := by
    intro j
    unfold F
    fun_prop
  have hlim : ∀ᵐ a ∂(volume.restrict (Ioi δ)), HasSum (fun j ↦ F N y j a) (g a) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun a ha ↦ hasSum_F hN hy (by have : δ < a := ha; linarith)
  have hsum := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi δ))
    (F := fun j a ↦ F N y j a) (f := g) (fun j a ↦ F N y j a) hmeas
    (fun j ↦ by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun a ha ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (F_nonneg hN hy hyN j
          (by have : δ < a := ha; linarith))])
    (by
      filter_upwards [hlim] with a ha using ha.summable)
    (by
      have : (fun a ↦ ∑' j, F N y j a) =ᵐ[volume.restrict (Ioi δ)] g := by
        filter_upwards [hlim] with a ha using ha.tsum_eq
      refine (Integrable.congr ?_ this.symm)
      refine Integrable.mono' hint ?_ ?_
      · exact Measurable.aestronglyMeasurable (by rw [hg]; fun_prop)
      · rw [ae_restrict_iff' measurableSet_Ioi]
        exact Eventually.of_forall hgle)
    hlim
  have e : (fun j : ℕ ↦ ((j : ℝ) + 1) * (termA N δ y j - termB N δ y j)) =
      fun j ↦ ∫ a in Ioi δ, F N y j a := funext fun j ↦ (integral_F hN hy hyN j).symm
  rw [e, hw]
  exact hsum

/-- Truncation from above: drop the negative part of the tail, and bound `A_j` for `j ≥ J` by
`e^{-δℓ} u^j/(ℓ + JΛ)`, `u = e^{-δΛ}`. -/
theorem weightI_le {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 1 < y) (hyN : y < N) (J : ℕ) :
    weightI N δ y ≤
      (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * (termA N δ y j - termB N δ y j)) +
        Real.exp (-δ * Real.log y) / (Real.log y + J * Real.log N) *
          (Real.exp (-δ * Real.log N) ^ J * ((J : ℝ) + 1 - J * Real.exp (-δ * Real.log N)) /
            (1 - Real.exp (-δ * Real.log N)) ^ 2) := by
  have hl : 0 < Real.log y := Real.log_pos hy
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlL : Real.log y < Real.log N := Real.log_lt_log (by linarith) hyN
  set u := Real.exp (-δ * Real.log N) with hu
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h := (hasSum_nat_add_iff' J).mpr (hasSum_weightI hN hδ hy hyN)
  have hmaj := (hasSum_succ_mul_geometric_tail hu0 hu1 J).mul_left
    (Real.exp (-δ * Real.log y) / (Real.log y + J * Real.log N))
  have hle := hasSum_le (fun i ↦ ?_) h hmaj
  · linarith
  · -- termwise: (j+1)(A_j - B_j) ≤ (j+1) A_j ≤ (j+1) e^{-δℓ} u^j/(ℓ + JΛ), with j = i + J
    have hB : 0 ≤ termB N δ y (i + J) := by
      unfold termB
      have : 0 < (((i + J : ℕ) : ℝ) + 2) * Real.log N - Real.log y := by nlinarith
      positivity
    have hA : termA N δ y (i + J) ≤
        Real.exp (-δ * Real.log y) / (Real.log y + J * Real.log N) * u ^ (i + J) := by
      unfold termA
      have hp : 0 < Real.log y + J * Real.log N := by positivity
      have hpi : Real.log y + J * Real.log N ≤ Real.log y + ((i + J : ℕ) : ℝ) * Real.log N := by
        push_cast; nlinarith
      rw [hu, ← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add]
      rw [show -δ * Real.log y + ((i + J : ℕ) : ℝ) * (-δ * Real.log N) =
        -δ * (Real.log y + ((i + J : ℕ) : ℝ) * Real.log N) by ring]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hp hpi
    have hj : (0 : ℝ) ≤ ((i + J : ℕ) : ℝ) + 1 := by positivity
    calc ((((i + J : ℕ) : ℝ)) + 1) * (termA N δ y (i + J) - termB N δ y (i + J))
        ≤ ((((i + J : ℕ) : ℝ)) + 1) * termA N δ y (i + J) := by nlinarith
      _ ≤ ((((i + J : ℕ) : ℝ)) + 1) *
          (Real.exp (-δ * Real.log y) / (Real.log y + J * Real.log N) * u ^ (i + J)) :=
        mul_le_mul_of_nonneg_left hA hj
      _ = _ := by ring

/-- Truncation from below: drop the positive part of the tail, and bound `B_j` for `j ≥ J` by
`e^{δℓ} u^{j+2}/((J + 2)Λ - ℓ)`. -/
theorem le_weightI {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 1 < y) (hyN : y < N) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((j : ℝ) + 1) * (termA N δ y j - termB N δ y j)) -
        Real.exp (δ * Real.log y) * Real.exp (-δ * Real.log N) ^ 2 /
          (((J : ℝ) + 2) * Real.log N - Real.log y) *
          (Real.exp (-δ * Real.log N) ^ J * ((J : ℝ) + 1 - J * Real.exp (-δ * Real.log N)) /
            (1 - Real.exp (-δ * Real.log N)) ^ 2) ≤ weightI N δ y := by
  have hl : 0 < Real.log y := Real.log_pos hy
  have hL : 0 < Real.log N := Real.log_pos hN
  have hlL : Real.log y < Real.log N := Real.log_lt_log (by linarith) hyN
  set u := Real.exp (-δ * Real.log N) with hu
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h := (hasSum_nat_add_iff' J).mpr (hasSum_weightI hN hδ hy hyN)
  have hq : 0 < ((J : ℝ) + 2) * Real.log N - Real.log y := by nlinarith
  have hmaj := ((hasSum_succ_mul_geometric_tail hu0 hu1 J).mul_left
    (Real.exp (δ * Real.log y) * u ^ 2 / (((J : ℝ) + 2) * Real.log N - Real.log y))).neg
  have hle := hasSum_le (fun i ↦ ?_) hmaj h
  · linarith
  · have hA : 0 ≤ termA N δ y (i + J) := by
      unfold termA
      have : 0 < Real.log y + ((i + J : ℕ) : ℝ) * Real.log N := by positivity
      positivity
    have hB : termB N δ y (i + J) ≤
        Real.exp (δ * Real.log y) * u ^ 2 / (((J : ℝ) + 2) * Real.log N - Real.log y) *
          u ^ (i + J) := by
      unfold termB
      have hqi : ((J : ℝ) + 2) * Real.log N - Real.log y ≤
          (((i + J : ℕ) : ℝ) + 2) * Real.log N - Real.log y := by push_cast; nlinarith
      rw [hu, ← Real.exp_nat_mul, ← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add,
        ← Real.exp_add]
      rw [show δ * Real.log y + ((2 : ℕ) : ℝ) * (-δ * Real.log N) +
          ((i + J : ℕ) : ℝ) * (-δ * Real.log N) =
          -δ * ((((i + J : ℕ) : ℝ) + 2) * Real.log N - Real.log y) by push_cast; ring]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hq hqi
    have hj : (0 : ℝ) ≤ ((i + J : ℕ) : ℝ) + 1 := by positivity
    calc -(Real.exp (δ * Real.log y) * u ^ 2 / (((J : ℝ) + 2) * Real.log N - Real.log y) *
          (((((i + J : ℕ) : ℝ)) + 1) * u ^ (i + J)))
        = -(((((i + J : ℕ) : ℝ)) + 1) * (Real.exp (δ * Real.log y) * u ^ 2 /
            (((J : ℝ) + 2) * Real.log N - Real.log y) * u ^ (i + J))) := by ring
      _ ≤ -(((((i + J : ℕ) : ℝ)) + 1) * termB N δ y (i + J)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hB hj)
      _ ≤ ((((i + J : ℕ) : ℝ)) + 1) * (termA N δ y (i + J) - termB N δ y (i + J)) := by
        nlinarith

end MertensNote.ISeries
