/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Bound42
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Lemma 4.4 from (4.2)

For `L₁ ≤ L = log x ≤ L₂` and `T = 8e^{L/2 - l}`, (4.2) holds with `Ā = 1 + σ/T₁` and `T̄ = T₂`.
Divided by `√x`, its terms are bounded by those at `L = L₁`, as in the note:
* `4x/3T = (e^l/6)√x`, and `η(L, T)` is non-increasing in `L` (`eta41_le`). The note computes
  the logarithmic derivative; here, with `u = L - L₁`, `(1 + L) ≤ (1 + L₁)e^{u/(1 + L₁)}` and
  `log(2T/c₁) ≤ (1 + u(1/2 + 1/L₁²)/A)A` with `A = log(2T₁/c₁(L₁)) ≥ 10`, against `e^{u/2}` from
  `1/T`;
* `Δ/√x ≤ Δ₁` (`delta41_le`): `K'` decreases, `(1 + L)e^{L/2}/T²` and `e^{δL}/T²` decrease, and
  the factor `((T + 2π)/2π)^κ` is at most its value at `T₂`;
* `x^σ/√x = e^{δL} ≤ e^{δL₂}` and `1/T² ≤ 1/T₁²` (the sum over the pieces is nonnegative).
The last claim uses that `log L/L` is non-increasing for `L ≥ e`.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-! ## Signs -/

lemma rho33_nonneg (k : ℕ) (S c lam : ℝ) : 0 ≤ rho33 k S c lam := by
  unfold rho33
  refine div_nonneg ?_ (zero_le_one.trans (one_le_evenTaylor k _))
  exact (hasSum_cosh_sub_evenTaylor k (S + c)).nonneg fun i ↦
    div_nonneg (by rw [pow_mul]; positivity) (by positivity)

lemma modelG_nonneg (N δ lam : ℝ) : 0 ≤ modelG N δ lam := by
  unfold modelG expect
  exact integral_nonneg fun θ ↦ (Real.exp_pos _).le

lemma frakM_nonneg (N δ : ℝ) (k : ℕ) (S c lam : ℝ) : 0 ≤ frakM N δ k S c lam := by
  unfold frakM
  split_ifs
  · exact (Real.exp_pos _).le
  · have := modelG_nonneg N δ 1
    have := modelG_nonneg N δ (-1)
    have := modelG_nonneg N δ lam
    have := modelG_nonneg N δ (-lam)
    have := rho33_nonneg k S c lam
    positivity

lemma frakE_nonneg {N : ℝ} (hN : 0 ≤ N) (k : ℕ) (S σt c lam : ℝ) :
    0 ≤ frakE N k S σt c lam := by
  unfold frakE
  split_ifs
  · exact le_rfl
  · have hρ := rho33_nonneg k S c lam
    have hN2 : 0 ≤ N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hN _
    dsimp only
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg hN2 (sq_nonneg _)) _)
        (Real.cosh_pos _).le) (Real.exp_pos _).le
    · exact mul_nonneg (mul_nonneg (mul_nonneg hρ (pow_nonneg (div_nonneg
        (mul_nonneg (sq_nonneg _) hN2) (sq_nonneg _)) _)) (Real.cosh_pos _).le)
        (Real.exp_pos _).le

lemma pieceSum42_nonneg {δ : ℝ} {J : ℕ} {b N S σt c lam : ℕ → ℝ} {k : ℕ → ℕ} {Abar Tbar : ℝ}
    (hadm : Admissible42 δ J b N S σt c lam k) (hT : 0 < Tbar) :
    0 ≤ pieceSum42 δ J b N S σt c lam k Abar Tbar := by
  obtain ⟨-, -, -, -, hbmono, hpieces⟩ := hadm
  unfold pieceSum42
  dsimp only
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjJ := Finset.mem_range.1 hj
  obtain ⟨hN, -⟩ := hpieces j hjJ
  by_cases hlt : Real.exp (b j) < Abar * Tbar
  · simp only [hlt, ↓reduceIte]
    have hhi : Real.exp (b j) ≤
        (if j + 1 < J then min (Real.exp (b (j + 1))) (Abar * Tbar) else Abar * Tbar) := by
      by_cases h : j + 1 < J
      · simp only [h, ↓reduceIte]
        exact le_min (Real.exp_lt_exp.2 (hbmono j h)).le hlt.le
      · simp only [h, ↓reduceIte]
        exact hlt.le
    have hhi' : (if j + 1 < J then min (Real.exp (b (j + 1))) (Abar * Tbar)
        else Abar * Tbar) ≤ Abar * Tbar := by
      by_cases h : j + 1 < J
      · simp only [h, ↓reduceIte]
        exact min_le_right _ _
      · simp only [h, ↓reduceIte]
        exact le_rfl
    have hF : 0 ≤ ∫ t in Real.exp (b j)..(if j + 1 < J then min (Real.exp (b (j + 1)))
        (Abar * Tbar) else Abar * Tbar),
        (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t * t ^ kappa (N j) δ := by
      refine intervalIntegral.integral_nonneg hhi fun t ht ↦ ?_
      have ht0 : 0 < t := (Real.exp_pos _).trans_le ht.1
      exact mul_nonneg (weight42_nonneg hT ht0 (ht.2.trans hhi')) (Real.rpow_nonneg ht0.le _)
    have hw : 0 ≤ (Abar ^ 2 - Real.exp (b j) ^ 2 / Tbar ^ 2) / Real.exp (b j) :=
      weight42_nonneg hT (Real.exp_pos _) hlt.le
    have hA : 0 ≤ ampA (N j) δ (Real.exp (b j)) := by
      unfold ampA
      have : 0 < (Real.exp (b j) + 1 / 2) / (2 * π) := by positivity
      positivity
    exact add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hF) (frakM_nonneg _ _ _ _ _ _))
      (mul_nonneg (mul_nonneg hw hA) (frakE_nonneg (by linarith) _ _ _ _ _))
  · simp only [hlt, ↓reduceIte, le_refl]

/-! ## Monotonicity in `L` -/

/-- `1 + L ≤ (1 + L₁) e^{(L - L₁)/2}` for `1 ≤ L₁ ≤ L`. -/
lemma one_add_le_mul_exp {L₁ L : ℝ} (hL₁ : 1 ≤ L₁) (h : L₁ ≤ L) :
    1 + L ≤ (1 + L₁) * Real.exp ((L - L₁) / 2) := by
  have h1 := Real.add_one_le_exp ((L - L₁) / (1 + L₁))
  have h2 : Real.exp ((L - L₁) / (1 + L₁)) ≤ Real.exp ((L - L₁) / 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
  have e : 1 + L = (1 + L₁) * ((L - L₁) / (1 + L₁) + 1) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)

/-- `η(L, 8e^{L/2 - l})` is non-increasing in `L` for `L > e`, if `8e^{L₁/2 - l} ≥ e^{10}`. -/
lemma eta41_le {L₁ L l : ℝ} (hL₁ : Real.exp 1 < L₁) (hL : L₁ ≤ L)
    (hT₁ : Real.exp 10 ≤ 8 * Real.exp (L₁ / 2 - l)) :
    eta41 L (8 * Real.exp (L / 2 - l)) ≤ eta41 L₁ (8 * Real.exp (L₁ / 2 - l)) := by
  have he := Real.exp_one_gt_d9
  have hL₁' : (2.7 : ℝ) < L₁ := by linarith
  have hL₁0 : 0 < L₁ := by linarith
  have hL0 : 0 < L := by linarith
  have hπ := Real.pi_pos
  set T₁ := 8 * Real.exp (L₁ / 2 - l) with hT₁def
  have hT₁0 : 0 < T₁ := by positivity
  set u := L - L₁ with hu
  have hu0 : 0 ≤ u := by linarith
  have hT : 8 * Real.exp (L / 2 - l) = T₁ * Real.exp (u / 2) := by
    rw [hT₁def, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  set c₁ := 1 + 1 / L₁ with hc₁
  set c := 1 + 1 / L with hc
  have hc₁0 : 0 < c₁ := by positivity
  have hc0 : 0 < c := by positivity
  have hcc : c ≤ c₁ := by
    rw [hc, hc₁]
    gcongr
  have hc₁2 : c₁ ≤ 2 := by
    rw [hc₁]
    have : 1 / L₁ ≤ 1 := by
      rw [div_le_one hL₁0]
      linarith
    linarith
  set A := Real.log (2 * T₁ / c₁) with hA
  have hA10 : 10 ≤ A := by
    have h1 : Real.exp 10 ≤ 2 * T₁ / c₁ := by
      rw [le_div_iff₀ hc₁0]
      nlinarith [Real.exp_pos 10]
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ A := Real.log_le_log (Real.exp_pos 10) h1
  have hA0 : 0 < A := by linarith
  -- `log(2T/c) ≤ A + u(1/2 + 1/L₁²)`
  have hlog : Real.log (2 * (T₁ * Real.exp (u / 2)) / c) ≤ A + u * (1 / 2 + 1 / L₁ ^ 2) := by
    have e1 : 2 * (T₁ * Real.exp (u / 2)) / c = 2 * T₁ / c₁ * Real.exp (u / 2) * (c₁ / c) := by
      field_simp
    rw [e1, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, ← hA]
    have h1 : Real.log (c₁ / c) ≤ c₁ / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : c₁ / c - 1 ≤ u / L₁ ^ 2 := by
      have e2 : c₁ / c - 1 = (c₁ - c) / c := by field_simp
      have e3 : c₁ - c = u / (L₁ * L) := by
        rw [hc₁, hc, hu]
        field_simp
        ring
      rw [e2, e3, div_div]
      have hc1 : 1 ≤ c := by
        rw [hc]
        have : 0 ≤ 1 / L := by positivity
        linarith
      apply div_le_div_of_nonneg_left hu0 (by positivity)
      have : L₁ * L₁ ≤ L₁ * L := mul_le_mul_of_nonneg_left hL hL₁0.le
      nlinarith
    have h3 : u / L₁ ^ 2 = u * (1 / L₁ ^ 2) := by ring
    linarith
  -- the comparison
  have hη : ∀ L' T', 0 < L' → eta41 L' T' = (L' + 1) * Real.log (2 * T' / (1 + 1 / L')) /
      (π * T') := by
    intro L' T' hL'
    unfold eta41
    congr 1
    field_simp
  rw [hη L _ hL0, hη L₁ _ hL₁0, hT]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- `(L + 1) log(2T/c) T₁ ≤ (L₁ + 1) A T₁ e^{u/2}`, up to the factor `π`
  have hp : 1 / (1 + L₁) ≤ 0.28 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hq : (1 / 2 + 1 / L₁ ^ 2) / A ≤ 0.07 := by
    rw [div_le_iff₀ hA0]
    have : 1 / L₁ ^ 2 ≤ 0.2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hexp1 := Real.add_one_le_exp (u / (1 + L₁))
  have hexp2 := Real.add_one_le_exp (u * ((1 / 2 + 1 / L₁ ^ 2) / A))
  have hprod : (u / (1 + L₁) + 1) * (u * ((1 / 2 + 1 / L₁ ^ 2) / A) + 1) ≤ Real.exp (u / 2) := by
    calc (u / (1 + L₁) + 1) * (u * ((1 / 2 + 1 / L₁ ^ 2) / A) + 1)
        ≤ Real.exp (u / (1 + L₁)) * Real.exp (u * ((1 / 2 + 1 / L₁ ^ 2) / A)) :=
          mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (u / (1 + L₁) + u * ((1 / 2 + 1 / L₁ ^ 2) / A)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (u / 2) := by
          apply Real.exp_le_exp.2
          have : u / (1 + L₁) = u * (1 / (1 + L₁)) := by ring
          rw [this]
          nlinarith
  have hL1 : L + 1 = (L₁ + 1) * (u / (1 + L₁) + 1) := by
    rw [hu]
    field_simp
    ring
  have hB : A + u * (1 / 2 + 1 / L₁ ^ 2) = A * (u * ((1 / 2 + 1 / L₁ ^ 2) / A) + 1) := by
    field_simp
    ring
  rw [hB] at hlog
  have hfold : 2 * (T₁ * Real.exp (u / 2)) / c = 2 * (T₁ * Real.exp (u / 2)) / (1 + 1 / L) := rfl
  calc (L + 1) * Real.log (2 * (T₁ * Real.exp (u / 2)) / (1 + 1 / L)) * (π * T₁)
      ≤ (L₁ + 1) * (u / (1 + L₁) + 1) * (A * (u * ((1 / 2 + 1 / L₁ ^ 2) / A) + 1)) *
          (π * T₁) := by
        rw [← hL1]
        gcongr
    _ = (L₁ + 1) * A * ((u / (1 + L₁) + 1) * (u * ((1 / 2 + 1 / L₁ ^ 2) / A) + 1)) *
          (π * T₁) := by ring
    _ ≤ (L₁ + 1) * A * Real.exp (u / 2) * (π * T₁) := by gcongr
    _ = (L₁ + 1) * Real.log (2 * T₁ / (1 + 1 / L₁)) * (π * (T₁ * Real.exp (u / 2))) := by
        rw [hA]
        ring

lemma kPrime41_nonneg {L σ T : ℝ} (hL : 0 < L) (hσ : σ ≤ 1) : 0 ≤ kPrime41 L σ T := by
  unfold kPrime41
  have h : 0 ≤ 1 / L := by positivity
  refine div_nonneg ?_ (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
  have : 0 ≤ 1 + 1 / L - σ := by linarith
  positivity

/-- `K'` decreases as `L` and `T` increase. -/
lemma kPrime41_le {L₁ L σ T₁ T : ℝ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L) (hσ : σ ≤ 1) (hT₁ : 2 < T₁)
    (hT : T₁ ≤ T) : kPrime41 L σ T ≤ kPrime41 L₁ σ T₁ := by
  have hL₁0 : 0 < L₁ := by linarith
  have hL0 : 0 < L := by linarith
  unfold kPrime41
  have h1 : 1 / L ≤ 1 / L₁ := one_div_le_one_div_of_le hL₁0 hL
  have h0 : 0 ≤ 1 / L := by positivity
  have h2 : 1 / L₁ ≤ 1 := by
    rw [div_le_one hL₁0]
    exact hL₁
  have hc₁2 : (1 + 1 / L₁) ^ 2 / T₁ ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hden : Real.sqrt (1 - (1 + 1 / L₁) ^ 2 / T₁ ^ 2) ≤
      Real.sqrt (1 - (1 + 1 / L) ^ 2 / T ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : (1 + 1 / L) ^ 2 / T ^ 2 ≤ (1 + 1 / L₁) ^ 2 / T₁ ^ 2 :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (by positivity) (pow_le_pow_left₀ (by linarith) hT 2)
    linarith
  have hden0 : 0 < Real.sqrt (1 - (1 + 1 / L₁) ^ 2 / T₁ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hnum : 2 * (1 + 1 / L) * (1 + 1 / L - σ) ≤ 2 * (1 + 1 / L₁) * (1 + 1 / L₁ - σ) := by
    have : 0 ≤ 1 + 1 / L - σ := by linarith
    nlinarith
  exact div_le_div₀ (by nlinarith) hnum (mul_pos Real.pi_pos hden0)
    (mul_le_mul_of_nonneg_left hden Real.pi_pos.le)

/-- `Δ/√x ≤ Δ₁` (Lemma 4.4). -/
lemma delta41_le {L₁ L L₂ l δ N S : ℝ} (hL₁ : Real.exp 1 < L₁) (hL : L₁ ≤ L) (hL₂ : L ≤ L₂)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hN : 1 < N)
    (hT₁ : Real.exp 10 ≤ 8 * Real.exp (L₁ / 2 - l)) :
    delta41 (Real.exp L) (1 / 2 + δ) (8 * Real.exp (L / 2 - l)) (8 * Real.exp (L / 2 - l)) N S ≤
      Real.exp (L / 2) * (Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) (1 / 2 + δ)
        (8 * Real.exp (L₁ / 2 - l)) (8 * Real.exp (L₂ / 2 - l)) N S) := by
  have he := Real.exp_one_gt_d9
  have hL₁0 : 0 < L₁ := by linarith
  have hL0 : 0 < L := by linarith
  have hπ := Real.pi_pos
  set σ := 1 / 2 + δ with hσ
  set T₁ := 8 * Real.exp (L₁ / 2 - l) with hT₁def
  set T₂ := 8 * Real.exp (L₂ / 2 - l) with hT₂def
  set ρ := Real.exp ((L - L₁) / 2) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_exp (by linarith)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hT₁0 : 0 < T₁ := by positivity
  have hscale : Real.exp (L / 2) * Real.exp (-(L₁ / 2)) = ρ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx : Real.exp L = Real.exp L₁ * ρ ^ 2 := by
    rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hT : 8 * Real.exp (L / 2 - l) = T₁ * ρ := by
    rw [hT₁def, hρ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hTT₂ : T₁ * ρ ≤ T₂ := by
    rw [← hT, hT₂def]
    gcongr
  have hT₁2 : 2 < T₁ := by
    have : (2 : ℝ) < Real.exp 10 := by
      have := Real.add_one_le_exp 10
      linarith
    linarith
  have hσ1 : σ ≤ 1 := by linarith
  have hK := kPrime41_le (L₁ := L₁) (L := L) (σ := σ) (T₁ := T₁) (T := T₁ * ρ) (by linarith) hL
    hσ1 hT₁2 (le_mul_of_one_le_right hT₁0.le hρ1)
  have hK0 : 0 ≤ kPrime41 L σ (T₁ * ρ) := kPrime41_nonneg hL0 hσ1
  have hK₁0 : 0 ≤ kPrime41 L₁ σ T₁ := kPrime41_nonneg hL₁0 hσ1
  have hκ0 := kappa_nonneg hN (show 0 < σ - 1 / 2 by rw [hσ]; linarith)
  have hF : ((T₁ * ρ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) ≤
      ((T₂ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) hκ0
  have hF0 : 0 ≤ ((T₁ * ρ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) :=
    Real.rpow_nonneg (by positivity) _
  have hM0 : 0 ≤ mSigma41 N (σ - 1 / 2) S := le_trans (by norm_num) (le_max_left _ _)
  have hxσ : Real.exp L ^ σ ≤ Real.exp L₁ ^ σ * ρ ^ 3 := by
    rw [← Real.exp_mul, ← Real.exp_mul, hρ, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have h1L := one_add_le_mul_exp (show 1 ≤ L₁ by linarith) hL
  rw [← hρ] at h1L
  have hcL : ∀ M : ℝ, 0 < M → (1 + 1 / M) * M = 1 + M := fun M hM ↦ by field_simp; ring
  unfold delta41
  rw [Real.log_exp, Real.log_exp, ← mul_assoc, hscale, hT]
  -- the three terms
  have t1 : 32 / (3 * π) ≤ ρ * (32 / (3 * π)) := le_mul_of_one_le_left (by positivity) hρ1
  have t2 : Real.exp 1 * (σ ^ 2 + kPrime41 L σ (T₁ * ρ)) * ((1 + L) * Real.exp L / (T₁ * ρ) ^ 2) ≤
      ρ * (Real.exp 1 * (σ ^ 2 + kPrime41 L₁ σ T₁) * ((1 + L₁) * Real.exp L₁ / T₁ ^ 2)) := by
    have e : (1 + L) * Real.exp L / (T₁ * ρ) ^ 2 = (1 + L) * Real.exp L₁ / T₁ ^ 2 := by
      rw [hx]
      field_simp
    rw [e]
    have : (1 + L) * Real.exp L₁ / T₁ ^ 2 ≤ ρ * ((1 + L₁) * Real.exp L₁ / T₁ ^ 2) := by
      rw [← mul_div_assoc, ← mul_assoc]
      gcongr
      linarith
    calc Real.exp 1 * (σ ^ 2 + kPrime41 L σ (T₁ * ρ)) * ((1 + L) * Real.exp L₁ / T₁ ^ 2)
        ≤ Real.exp 1 * (σ ^ 2 + kPrime41 L₁ σ T₁) *
            (ρ * ((1 + L₁) * Real.exp L₁ / T₁ ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hmax : max (mSigma41 N (σ - 1 / 2) S * Real.exp L ^ σ)
      (Real.exp 1 * (1 + 1 / L) * L * Real.exp L) ≤
      ρ ^ 3 * max (mSigma41 N (σ - 1 / 2) S * Real.exp L₁ ^ σ)
        (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁) := by
    rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ ρ ^ 3)]
    refine max_le_max ?_ ?_
    · calc mSigma41 N (σ - 1 / 2) S * Real.exp L ^ σ
          ≤ mSigma41 N (σ - 1 / 2) S * (Real.exp L₁ ^ σ * ρ ^ 3) :=
            mul_le_mul_of_nonneg_left hxσ hM0
        _ = _ := by ring
    · have e1 : Real.exp 1 * (1 + 1 / L) * L * Real.exp L =
          Real.exp 1 * (1 + L) * Real.exp L := by
        rw [mul_assoc (Real.exp 1), hcL L hL0]
      have e2 : Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁ =
          Real.exp 1 * (1 + L₁) * Real.exp L₁ := by
        rw [mul_assoc (Real.exp 1), hcL L₁ hL₁0]
      rw [e1, e2, hx]
      calc Real.exp 1 * (1 + L) * (Real.exp L₁ * ρ ^ 2)
          ≤ Real.exp 1 * ((1 + L₁) * ρ) * (Real.exp L₁ * ρ ^ 2) := by gcongr
        _ = ρ ^ 3 * (Real.exp 1 * (1 + L₁) * Real.exp L₁) := by ring
  have t3 : kPrime41 L σ (T₁ * ρ) / (T₁ * ρ) ^ 2 *
        ((T₁ * ρ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
        max (mSigma41 N (σ - 1 / 2) S * Real.exp L ^ σ)
          (Real.exp 1 * (1 + 1 / L) * L * Real.exp L) ≤
      ρ * (kPrime41 L₁ σ T₁ / T₁ ^ 2 * ((T₂ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
        max (mSigma41 N (σ - 1 / 2) S * Real.exp L₁ ^ σ)
          (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁)) := by
    have hmax0 : 0 ≤ max (mSigma41 N (σ - 1 / 2) S * Real.exp L₁ ^ σ)
        (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁) :=
      le_max_of_le_right (by positivity)
    calc kPrime41 L σ (T₁ * ρ) / (T₁ * ρ) ^ 2 *
          ((T₁ * ρ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
          max (mSigma41 N (σ - 1 / 2) S * Real.exp L ^ σ)
            (Real.exp 1 * (1 + 1 / L) * L * Real.exp L)
        ≤ kPrime41 L₁ σ T₁ / (T₁ * ρ) ^ 2 * ((T₂ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
          (ρ ^ 3 * max (mSigma41 N (σ - 1 / 2) S * Real.exp L₁ ^ σ)
            (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁)) := by
          gcongr
      _ = _ := by
          field_simp
  calc 32 / (3 * π) + Real.exp 1 * (σ ^ 2 + kPrime41 L σ (T₁ * ρ)) *
        ((1 + L) * Real.exp L / (T₁ * ρ) ^ 2) +
      kPrime41 L σ (T₁ * ρ) / (T₁ * ρ) ^ 2 * ((T₁ * ρ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
        max (mSigma41 N (σ - 1 / 2) S * Real.exp L ^ σ)
          (Real.exp 1 * (1 + 1 / L) * L * Real.exp L)
      ≤ ρ * (32 / (3 * π)) +
          ρ * (Real.exp 1 * (σ ^ 2 + kPrime41 L₁ σ T₁) * ((1 + L₁) * Real.exp L₁ / T₁ ^ 2)) +
          ρ * (kPrime41 L₁ σ T₁ / T₁ ^ 2 * ((T₂ + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
            max (mSigma41 N (σ - 1 / 2) S * Real.exp L₁ ^ σ)
              (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁)) :=
        add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-! ## Lemma 4.4 -/

lemma mertens_of_nonpos {x : ℝ} (hx : x ≤ 0) : mertens x = 0 := by
  unfold mertens
  rw [Nat.floor_eq_zero.2 (by linarith)]
  simp

/-- **Lemma 4.4**, from (4.2). -/
theorem proof_lemma_4_4 (h42 : bound_4_2) : lemma_4_4 := by
  intro hRH L₁ L₂ δ J b N S σt c lam k j₀ l hL₁ hL₁₂ hadm hj₀ hT₁ σ T₁ T₂ G x hx1 hx2
  have he := Real.exp_one_gt_d9
  have hπ := Real.pi_pos
  have hL₁0 : 0 < L₁ := by linarith
  have hδ := hadm.1
  have hδ4 := hadm.2.1
  have hpieces := hadm.2.2.2.2.2
  -- `x ≤ 0`: both sides vanish
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [mertens_of_nonpos hx0, abs_zero, Real.sqrt_eq_zero'.2 hx0, zero_mul]
    refine ⟨le_rfl, fun _ ↦ ?_⟩
    unfold bound
    rw [Real.sqrt_eq_zero'.2 hx0, zero_mul]
  set L := Real.log x with hLdef
  have hxL : x = Real.exp L := (Real.exp_log hx0).symm
  have hLL₁ : L₁ ≤ L := hx1
  have hL0 : 0 < L := by linarith
  set T := 8 * Real.exp (L / 2 - l) with hTdef
  have hT₁0 : 0 < T₁ := by positivity
  have hT₁T : T₁ ≤ T := by
    show 8 * Real.exp (L₁ / 2 - l) ≤ 8 * Real.exp (L / 2 - l)
    gcongr
  have hTT₂ : T ≤ T₂ := by
    show 8 * Real.exp (L / 2 - l) ≤ 8 * Real.exp (L₂ / 2 - l)
    gcongr
  have hT₂0 : 0 < T₂ := hT₁0.trans_le (hT₁T.trans hTT₂)
  have hσ0 : 0 < σ := by show 0 < 1 / 2 + δ; linarith
  have hA : 1 + (1 / 2 + δ) / T ≤ 1 + σ / T₁ := by
    show 1 + (1 / 2 + δ) / T ≤ 1 + (1 / 2 + δ) / T₁
    gcongr
  have hxe : Real.exp 1 ≤ x := by
    rw [hxL]
    exact Real.exp_le_exp.2 (by linarith)
  have H := h42 hRH x δ J b N S σt c lam k j₀ T (1 + σ / T₁) T₂ hxe hadm hj₀
    (hT₁.trans hT₁T) hA hTT₂
  -- the three terms, divided by `√x`
  have hsx : Real.sqrt x = Real.exp (L / 2) := by rw [hxL, Real.exp_half]
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have ha : 4 * x / (3 * T) * (1 + eta41 (Real.log x) T) ≤
      Real.sqrt x * (Real.exp l / 6 * (1 + eta41 L₁ T₁)) := by
    have e : 4 * x / (3 * T) = Real.sqrt x * (Real.exp l / 6) := by
      rw [hsx, hTdef, hxL]
      have : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2 - l) * Real.exp l := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [this]
      field_simp
      ring
    rw [e, mul_assoc]
    have hη := eta41_le hL₁ hLL₁ hT₁
    gcongr
  have hb : delta41 x (1 / 2 + δ) T T (N j₀) (S j₀) ≤
      Real.sqrt x * (Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) σ T₁ T₂ (N j₀) (S j₀)) := by
    rw [hsx]
    have hN₀ := (hpieces j₀ hj₀).1
    have := delta41_le (L₂ := L₂) (l := l) (S := S j₀) hL₁ hLL₁ hx2 hδ hδ4 hN₀ hT₁
    rw [← hxL] at this
    exact this
  have hP := pieceSum42_nonneg hadm hT₂0 (Abar := 1 + σ / T₁)
  have hc : x ^ (1 / 2 + δ) / π * (16.34 * Real.arsinh (Real.exp 2 / (1 / 2 + δ)) +
        16.34 * Real.exp 2 * Real.sqrt ((1 / 2 + δ) ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂) ≤
      Real.sqrt x * (Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂)) := by
    have hxσ : x ^ (1 / 2 + δ) ≤ Real.sqrt x * Real.exp (δ * L₂) := by
      rw [hsx, ← Real.exp_add, hxL, ← Real.exp_mul]
      apply Real.exp_le_exp.2
      nlinarith
    have harsinh : 0 ≤ Real.arsinh (Real.exp 2 / σ) := Real.arsinh_nonneg_iff.2 (by positivity)
    have hTT : 1 / T ^ 2 ≤ 1 / T₁ ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hT₁0.le hT₁T 2)
    show x ^ σ / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂) ≤ _
    have hbr : 16.34 * Real.arsinh (Real.exp 2 / σ) +
          16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
          pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂ ≤
        16.34 * Real.arsinh (Real.exp 2 / σ) +
          16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
          pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂ := by
      have e1 : 16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 =
          16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) * (1 / T ^ 2) := by ring
      have e2 : 16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 =
          16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) * (1 / T₁ ^ 2) := by ring
      rw [e1, e2]
      gcongr
    have hbr0 : 0 ≤ 16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂ := by positivity
    calc x ^ σ / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
          16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
          pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂)
        ≤ Real.sqrt x * Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
          16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
          pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂) := by
          gcongr
      _ = _ := by ring
  -- `|M(x)| ≤ √x B ≤ √x e^G`
  set B := Real.exp l / 6 * (1 + eta41 L₁ T₁) +
      Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) σ T₁ T₂ (N j₀) (S j₀) +
      Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 δ J b N S σt c lam k (1 + σ / T₁) T₂) with hB
  have hMB : |mertens x| ≤ Real.sqrt x * B := by
    refine H.trans ((add_le_add (add_le_add ha hb) hc).trans (le_of_eq ?_))
    rw [hB]
    ring
  have hB0 : 0 ≤ B := by
    have := (abs_nonneg _).trans hMB
    exact nonneg_of_mul_nonneg_right (by linarith) hsx0
  have hBG : B ≤ Real.exp G := by
    show B ≤ Real.exp (Real.log B)
    rcases hB0.eq_or_lt with h | h
    · rw [← h, Real.log_zero, Real.exp_zero]
      norm_num
    · rw [Real.exp_log h]
  have hM : |mertens x| ≤ Real.sqrt x * Real.exp G :=
    hMB.trans (mul_le_mul_of_nonneg_left hBG hsx0.le)
  refine ⟨hM, fun hG ↦ hM.trans ?_⟩
  -- `G ≤ c L/log L` with `c = G log L₁/L₁`
  unfold bound
  apply mul_le_mul_of_nonneg_left _ hsx0.le
  apply Real.exp_le_exp.2
  rw [← hLdef]
  have hlogL₁ : 0 < Real.log L₁ := Real.log_pos (by linarith)
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hanti : Real.log L / L ≤ Real.log L₁ / L₁ :=
    Real.log_div_self_antitoneOn (Set.mem_Ici.2 hL₁.le) (Set.mem_Ici.2 (hL₁.le.trans hLL₁))
      hLL₁
  have h1 : 1 ≤ Real.log L₁ / L₁ * (L / Real.log L) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
    rw [div_le_div_iff₀ hL0 hL₁0] at hanti
    linarith
  calc G = G * 1 := (mul_one G).symm
    _ ≤ G * (Real.log L₁ / L₁ * (L / Real.log L)) := mul_le_mul_of_nonneg_left h1 hG
    _ = G * Real.log L₁ / L₁ * (L / Real.log L) := by ring

end MertensNote
