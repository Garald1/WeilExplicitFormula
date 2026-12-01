/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.ThreeLines

/-!
# (4.2) from Lemma 4.1 and Proposition 3.3

The integral `∫_{t₀}^{T+σ} ((T + σ)² - t²)/(T²t) |ζ(σ + it)|^{-1} dt` of Lemma 4.1 is at most
`∫_{t₀}^{ĀT̄} w(t) |ζ(σ + it)|^{-1} dt`, `w(t) = (Ā² - t²/T̄²)/t`, since
`w(t) ≥ ((T + σ)² - t²)/(T²t)` for `0 < t ≤ T + σ` and `w ≥ 0` on `(0, ĀT̄]`. Split along the
partition, each piece is bounded by Proposition 3.3 with `w` restricted to the piece (which is
nonnegative, and `w(t)(t + 1/2)^κ` is non-increasing on `(0, ĀT̄]` for `0 ≤ κ ≤ 1`), with
`Ω = e^{C_j} F_j` since `A(t) ≤ e^{C_j} t^{κ_j}` for `t ≥ e^{b_j}`; for `k_j = 0`, by the last
part of Proposition 3.3.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-! ## The weight `w(t) = (Ā² - t²/T̄²)/t` -/

lemma weight42_nonneg {Abar Tbar t : ℝ} (hT : 0 < Tbar) (ht : 0 < t)
    (htop : t ≤ Abar * Tbar) : 0 ≤ (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t := by
  refine div_nonneg ?_ ht.le
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  have : t ^ 2 ≤ (Abar * Tbar) ^ 2 := pow_le_pow_left₀ ht.le htop 2
  nlinarith

/-- `(t + 1/2)^κ/t` is non-increasing on `(0, ∞)` for `κ ≤ 1`. -/
lemma rpow_div_antitoneOn {κ : ℝ} (hκ1 : κ ≤ 1) :
    AntitoneOn (fun t : ℝ ↦ (t + 1 / 2) ^ κ / t) (Ioi 0) := by
  intro s hs t _ hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : 0 < t := hs'.trans_le hst
  simp only
  rw [div_le_div_iff₀ ht' hs']
  have hr : 1 ≤ (t + 1 / 2) / (s + 1 / 2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h1 : ((t + 1 / 2) / (s + 1 / 2)) ^ κ ≤ (t + 1 / 2) / (s + 1 / 2) := by
    calc ((t + 1 / 2) / (s + 1 / 2)) ^ κ ≤ ((t + 1 / 2) / (s + 1 / 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr hκ1
      _ = (t + 1 / 2) / (s + 1 / 2) := Real.rpow_one _
  rw [Real.div_rpow (by linarith) (by linarith)] at h1
  have hs0 : 0 < (s + 1 / 2) ^ κ := Real.rpow_pos_of_pos (by linarith) _
  rw [div_le_iff₀ hs0] at h1
  have h2 : (t + 1 / 2) / (s + 1 / 2) * (s + 1 / 2) ^ κ ≤ t / s * (s + 1 / 2) ^ κ := by
    refine mul_le_mul_of_nonneg_right ?_ hs0.le
    rw [div_le_div_iff₀ (by linarith) hs']
    nlinarith
  have h3 := h1.trans h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hs'] at h3
  linarith

/-- `w(t)(t + 1/2)^κ` is non-increasing on `(0, ĀT̄]` for `κ ≤ 1`. -/
lemma weight42_mul_antitoneOn {Abar Tbar κ : ℝ} (hT : 0 < Tbar) (hκ1 : κ ≤ 1) :
    AntitoneOn (fun t : ℝ ↦ (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t * (t + 1 / 2) ^ κ)
      (Ioc 0 (Abar * Tbar)) := by
  intro s hs t ht hst
  have e : ∀ u : ℝ, (Abar ^ 2 - u ^ 2 / Tbar ^ 2) / u * (u + 1 / 2) ^ κ =
      (Abar ^ 2 - u ^ 2 / Tbar ^ 2) * ((u + 1 / 2) ^ κ / u) := fun u ↦ by ring
  simp only [e]
  have hg : Abar ^ 2 - t ^ 2 / Tbar ^ 2 ≤ Abar ^ 2 - s ^ 2 / Tbar ^ 2 := by
    have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.1.le hst 2
    have : s ^ 2 / Tbar ^ 2 ≤ t ^ 2 / Tbar ^ 2 := div_le_div_of_nonneg_right this (by positivity)
    linarith
  have hg0 : 0 ≤ Abar ^ 2 - t ^ 2 / Tbar ^ 2 := by
    have := weight42_nonneg hT ht.1 ht.2
    rwa [le_div_iff₀ ht.1, zero_mul] at this
  have hh := rpow_div_antitoneOn hκ1 hs.1 ht.1 hst
  have hh0 : 0 ≤ (t + 1 / 2) ^ κ / t :=
    div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) ht.1.le
  calc (Abar ^ 2 - t ^ 2 / Tbar ^ 2) * ((t + 1 / 2) ^ κ / t)
      ≤ (Abar ^ 2 - s ^ 2 / Tbar ^ 2) * ((t + 1 / 2) ^ κ / t) :=
        mul_le_mul_of_nonneg_right hg hh0
    _ ≤ (Abar ^ 2 - s ^ 2 / Tbar ^ 2) * ((s + 1 / 2) ^ κ / s) :=
        mul_le_mul_of_nonneg_left hh (hg0.trans hg)

/-- `A(t) ≤ e^C t^κ` for `t ≥ e^b`. -/
lemma ampA_le {N δ b t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ht : Real.exp b ≤ t) :
    ampA N δ t ≤ Real.exp (constC N δ b) * t ^ kappa N δ := by
  have hκ := kappa_nonneg hN hδ
  have hb := Real.exp_pos b
  have ht0 : 0 < t := hb.trans_le ht
  have hR : remainderR N δ t ≤ remainderR N δ (Real.exp b) :=
    remainderR_antitoneOn N hδ.le hb ht0 ht
  have hq : (t + 1 / 2) / (2 * π) ≤ t * ((1 + Real.exp (-b) / 2) / (2 * π)) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    have : 1 / t ≤ Real.exp (-b) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hb ht
    have h1 : t * (1 / t) = 1 := by field_simp
    nlinarith
  have hq0 : 0 ≤ (t + 1 / 2) / (2 * π) := by positivity
  have hc0 : 0 < (1 + Real.exp (-b) / 2) / (2 * π) := by positivity
  have e1 : Real.exp (remainderR N δ (Real.exp b) +
      kappa N δ * Real.log ((1 + Real.exp (-b) / 2) / (2 * π))) * t ^ kappa N δ =
      (t * ((1 + Real.exp (-b) / 2) / (2 * π))) ^ kappa N δ *
        Real.exp (remainderR N δ (Real.exp b)) := by
    rw [Real.exp_add, Real.mul_rpow ht0.le hc0.le, mul_comm (kappa N δ),
      ← Real.rpow_def_of_pos hc0]
    ring
  unfold ampA constC
  rw [e1]
  calc ((t + 1 / 2) / (2 * π)) ^ kappa N δ * Real.exp (remainderR N δ t)
      ≤ (t * ((1 + Real.exp (-b) / 2) / (2 * π))) ^ kappa N δ *
          Real.exp (remainderR N δ (Real.exp b)) :=
        mul_le_mul (Real.rpow_le_rpow hq0 hq hκ) (Real.exp_le_exp.2 hR) (Real.exp_pos _).le
          (Real.rpow_nonneg (by positivity) _)

/-! ## One piece, by Proposition 3.3 -/

lemma setIntegral_Ici_indicator_Ico {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ici a, (Ico a b).indicator f t = ∫ t in a..b, f t := by
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.2 Ico_subset_Ici_self,
    intervalIntegral.integral_of_le hab, integral_Ico_eq_integral_Ioc]

lemma continuousOn_norm_zeta (δ : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + δ + t * I)‖) (Ioi 0) := by
  intro t ht
  have hne : (1 / 2 + δ + t * I : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h
    simp at this
    exact ne_of_gt ht this
  have h1 : ContinuousAt riemannZeta (1 / 2 + δ + t * I) :=
    (differentiableAt_riemannZeta hne).continuousAt
  have h2 : ContinuousAt (fun t : ℝ ↦ (1 / 2 + δ + t * I : ℂ)) t := by fun_prop
  exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ ↦ (1 / 2 + δ + t * I : ℂ))
    (x := t) h1 h2).norm.continuousWithinAt

lemma norm_zeta_pos (hRH : RiemannHypothesis) {δ t : ℝ} (hδ : 0 < δ) :
    0 < ‖riemannZeta (1 / 2 + δ + t * I)‖ :=
  norm_pos_iff.2 (riemannZeta_ne_zero_of_RH hRH (by simp; linarith))

lemma continuousOn_remainderR (N δ : ℝ) : ContinuousOn (remainderR N δ) (Ioi 0) := by
  unfold remainderR
  refine ContinuousOn.add (continuousOn_const.div (by fun_prop) fun t ht ↦ ?_)
    (continuousOn_const.div (by fun_prop) fun t ht ↦ ?_)
  · have : (0 : ℝ) < t := ht
    exact (Real.sqrt_pos.2 (by linarith)).ne'
  · have : (0 : ℝ) < t := ht
    positivity

lemma continuousOn_ampA {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    ContinuousOn (ampA N δ) (Ioi 0) := by
  unfold ampA
  refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn (continuousOn_remainderR N δ))
  exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ (t + 1 / 2) / (2 * π)) (Ioi 0)).rpow_const
    fun _ _ ↦ Or.inr (kappa_nonneg hN hδ)

lemma continuousOn_weight42 (Abar Tbar : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t) (Ioi 0) :=
  (by fun_prop : Continuous fun t : ℝ ↦ Abar ^ 2 - t ^ 2 / Tbar ^ 2).continuousOn.div
    continuousOn_id fun t ht ↦ (ne_of_gt ht)

/-- One piece of (4.2), by Proposition 3.3: for `e^b < hi ≤ ĀT̄`,
`∫_{e^b}^{hi} w/|ζ(σ + it)| ≤ e^C (∫_{e^b}^{hi} w t^κ) 𝔐 + w(e^b) A(e^b) 𝔈`. -/
lemma piece_le (h33 : proposition_3_3) (hRH : RiemannHypothesis)
    {N δ S σt c lam b hi Abar Tbar : ℝ} {k : ℕ} (hN : 1 < N) (hδ : 0 < δ)
    (hS : ∀ θ, modelX N δ θ ≤ S) (hσt : 0 < σt)
    (hsub : ∀ μ : ℝ, expect N (fun θ ↦ Real.exp (μ * modelXt N δ θ)) ≤
      Real.exp (μ ^ 2 * σt ^ 2 / 2))
    (hc : 0 ≤ c) (hlam : 0 < lam) (hκ : 1 ≤ k → kappa N δ < 1) (hT : 0 < Tbar)
    (hlohi : Real.exp b < hi) (hhi : hi ≤ Abar * Tbar) :
    ∫ t in Real.exp b..hi,
        (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t / ‖riemannZeta (1 / 2 + δ + t * I)‖ ≤
      Real.exp (constC N δ b) *
          (∫ t in Real.exp b..hi, (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t * t ^ kappa N δ) *
          frakM N δ k S c lam +
        (Abar ^ 2 - Real.exp b ^ 2 / Tbar ^ 2) / Real.exp b * ampA N δ (Real.exp b) *
          frakE N k S σt c lam := by
  have hN0 : 0 < N := by linarith
  set lo := Real.exp b with hlo
  have hlo0 : 0 < lo := Real.exp_pos b
  set w : ℝ → ℝ := fun t ↦ (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t with hw
  set wj : ℝ → ℝ := (Ico lo hi).indicator w with hwj
  have hsub_Icc : Icc lo hi ⊆ Ioi 0 := fun t ht ↦ hlo0.trans_le ht.1
  have hw0 : ∀ t ∈ Icc lo hi, 0 ≤ w t := fun t ht ↦
    weight42_nonneg hT (hlo0.trans_le ht.1) (ht.2.trans hhi)
  have hwj0 : ∀ t ∈ Ici lo, 0 ≤ wj t := by
    intro t _
    by_cases h : t ∈ Ico lo hi
    · rw [hwj, indicator_of_mem h]
      exact hw0 t (Ico_subset_Icc_self h)
    · rw [hwj, indicator_of_notMem h]
  have hwc : ContinuousOn w (Icc lo hi) := (continuousOn_weight42 Abar Tbar).mono hsub_Icc
  have hAc : ContinuousOn (ampA N δ) (Icc lo hi) := (continuousOn_ampA hN hδ).mono hsub_Icc
  have hwA_int : IntegrableOn (fun t ↦ w t * ampA N δ t) (Icc lo hi) :=
    (hwc.mul hAc).integrableOn_Icc
  have hind : (fun t ↦ wj t * ampA N δ t) =
      (Ico lo hi).indicator (fun t ↦ w t * ampA N δ t) := by
    funext t
    by_cases h : t ∈ Ico lo hi <;> simp [hwj, h]
  have hint1 : IntegrableOn (fun t ↦ wj t * ampA N δ t) (Ici lo) := by
    rw [hind]
    exact ((hwA_int.mono_set Ico_subset_Icc_self).integrable_indicator
      measurableSet_Ico).integrableOn
  have hκ0 := kappa_nonneg hN hδ
  have hwκ : ContinuousOn (fun t ↦ w t * t ^ kappa N δ) (Icc lo hi) :=
    hwc.mul ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hκ0).mono (fun _ h ↦ h))
  have hΩ : ∫ t in Ici lo, wj t * ampA N δ t ≤
      Real.exp (constC N δ b) * ∫ t in lo..hi, w t * t ^ kappa N δ := by
    rw [hind, setIntegral_Ici_indicator_Ico hlohi.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlohi.le
      ((hwc.mul hAc).intervalIntegrable_of_Icc hlohi.le)
      ((hwκ.const_smul (Real.exp (constC N δ b))).intervalIntegrable_of_Icc hlohi.le)
      fun t ht ↦ ?_
    have h1 := ampA_le hN hδ (show Real.exp b ≤ t from ht.1)
    calc w t * ampA N δ t ≤ w t * (Real.exp (constC N δ b) * t ^ kappa N δ) :=
          mul_le_mul_of_nonneg_left h1 (hw0 t ht)
      _ = Real.exp (constC N δ b) * (w t * t ^ kappa N δ) := by ring
  have H := h33 hRH N δ hN hδ S σt hS hσt.le hsub lo
    (Real.exp (constC N δ b) * ∫ t in lo..hi, w t * t ^ kappa N δ) wj hlo0 hwj0 hint1 hΩ
  have hLHS : ∫ t in Ici lo, wj t / ‖riemannZeta (1 / 2 + δ + t * I)‖ =
      ∫ t in lo..hi, w t / ‖riemannZeta (1 / 2 + δ + t * I)‖ := by
    have e : (fun t ↦ wj t / ‖riemannZeta (1 / 2 + δ + t * I)‖) =
        (Ico lo hi).indicator (fun t ↦ w t / ‖riemannZeta (1 / 2 + δ + t * I)‖) := by
      funext t
      by_cases h : t ∈ Ico lo hi <;> simp [hwj, h]
    rw [e, setIntegral_Ici_indicator_Ico hlohi.le]
  have hwlo : wj lo = w lo := by
    rw [hwj, indicator_of_mem (left_mem_Ico.2 hlohi)]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- `k = 0`: the last part of Proposition 3.3
    have hmeas : Measurable wj := (by fun_prop : Measurable w).indicator measurableSet_Ico
    obtain ⟨-, hle⟩ := H.1 hmeas
    rw [hLHS] at hle
    simp only [frakM, frakE, hk, ite_true, mul_zero, add_zero]
    exact hle
  · -- `k ≥ 1`
    have hκ1 : kappa N δ ≤ 1 := (hκ hk).le
    have hanti : AntitoneOn (fun t ↦ wj t * (t + 1 / 2) ^ kappa N δ) (Ici lo) := by
      intro s hs t ht hst
      simp only
      by_cases htI : t ∈ Ico lo hi
      · have hsI : s ∈ Ico lo hi := ⟨hs, hst.trans_lt htI.2⟩
        rw [hwj, indicator_of_mem htI, indicator_of_mem hsI]
        exact weight42_mul_antitoneOn hT hκ1 ⟨hlo0.trans_le hsI.1, hsI.2.le.trans hhi⟩
          ⟨hlo0.trans_le htI.1, htI.2.le.trans hhi⟩ hst
      · rw [hwj, indicator_of_notMem htI, zero_mul]
        have hs0 : 0 < s := hlo0.trans_le hs
        exact mul_nonneg (hwj0 s hs) (Real.rpow_nonneg (by linarith) _)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hsq : Real.sqrt (N ^ (1 / 2 : ℝ)) = N ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
      norm_num
    have hpos : 0 < 2 * (k : ℝ) / σt ^ 2 := by positivity
    have hμ₁ : 0 < Real.sqrt (min (2 * k / σt ^ 2) (N ^ (1 / 2 : ℝ))) :=
      Real.sqrt_pos.2 (lt_min hpos (by positivity))
    have hμ₁' : Real.sqrt (min (2 * k / σt ^ 2) (N ^ (1 / 2 : ℝ))) ≤ N ^ (1 / 4 : ℝ) := by
      rw [← hsq]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    have hμ₂ : 0 < Real.sqrt (min (2 * k / σt ^ 2) (lam ^ 2 * N ^ (1 / 2 : ℝ))) :=
      Real.sqrt_pos.2 (lt_min hpos (by positivity))
    have hμ₂' : Real.sqrt (min (2 * k / σt ^ 2) (lam ^ 2 * N ^ (1 / 2 : ℝ))) ≤
        lam * N ^ (1 / 4 : ℝ) := by
      calc Real.sqrt (min (2 * k / σt ^ 2) (lam ^ 2 * N ^ (1 / 2 : ℝ)))
          ≤ Real.sqrt (lam ^ 2 * N ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = lam * N ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le, hsq]
    have H2 := H.2 hanti k c lam _ _ hk hc hlam hμ₁ hμ₁' hμ₂ hμ₂'
    simp only at H2
    obtain ⟨-, hle⟩ := H2
    rw [hLHS, hwlo] at hle
    have hk0 : k ≠ 0 := by omega
    simp only [frakM, frakE, hk0, ite_false]
    exact hle

/-! ## (4.2) -/

lemma two_le_of_admissible {J : ℕ} {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hbmono : ∀ j, j + 1 < J → b j < b (j + 1)) : ∀ j < J, 2 ≤ b j := by
  intro j hj
  induction j with
  | zero => rw [hb0]
  | succ j ih => exact (ih (by omega)).trans (hbmono j hj).le

/-- **(4.2)**, from Lemma 4.1 and Proposition 3.3. -/
theorem proof_bound_4_2 (h41 : lemma_4_1) (h33 : proposition_3_3) : bound_4_2 := by
  intro hRH x δ J b N S σt c lam k j₀ T Abar Tbar hx hadm hj₀ hT hA hTbar
  obtain ⟨hδ, hδ4, hJ, hb0, hbmono, hpieces⟩ := hadm
  have hπ := Real.pi_pos
  have hT0 : 0 < T := (Real.exp_pos 10).trans_le hT
  have hTbar0 : 0 < Tbar := hT0.trans_le hTbar
  have hσ0 : 0 < 1 / 2 + δ := by linarith
  have hA0 : 0 < Abar := lt_of_lt_of_le (by positivity) hA
  have he2 : Real.exp 2 ≤ T := (Real.exp_le_exp.2 (by norm_num)).trans hT
  have hTtop : T + (1 / 2 + δ) ≤ Abar * Tbar := by
    have h1 : T + (1 / 2 + δ) = (1 + (1 / 2 + δ) / T) * T := by field_simp
    rw [h1]
    exact mul_le_mul hA hTbar hT0.le hA0.le
  -- Lemma 4.1 with `N_{j₀}`, `S_{j₀}`
  obtain ⟨hN₀, hS₀, -⟩ := hpieces j₀ hj₀
  have hX : ∀ t, dirichletX (N j₀) (1 / 2 + δ - 1 / 2) t ≤ S j₀ := fun t ↦ by
    rw [show 1 / 2 + δ - 1 / 2 = δ by ring, dirichletX_eq_modelX]
    exact hS₀ _
  have h1 : |mertens x| ≤ 4 * x / (3 * T) * (1 + eta41 (Real.log x) T) +
      delta41 x (1 / 2 + δ) T T (N j₀) (S j₀) +
      x ^ (1 / 2 + δ) / π * (16.34 * Real.arsinh (Real.exp 2 / (1 / 2 + δ)) +
        16.34 * Real.exp 2 * Real.sqrt ((1 / 2 + δ) ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        ∫ t in Real.exp 2..T + (1 / 2 + δ), ((T + (1 / 2 + δ)) ^ 2 - t ^ 2) / (T ^ 2 * t) /
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + t * I)‖) :=
    h41 hRH x (1 / 2 + δ) T (N j₀) (S j₀) hx (by linarith) (by linarith) hT hN₀ hX
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (div_nonneg (Real.rpow_nonneg hx0.le _) hπ.le)))
  -- the integral
  have hz : ∀ t : ℝ, riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + t * I) =
      riemannZeta (1 / 2 + δ + t * I) := fun t ↦ by push_cast; rfl
  simp_rw [hz]
  set Z : ℝ → ℝ := fun t ↦ ‖riemannZeta (1 / 2 + δ + t * I)‖ with hZ
  have hZpos : ∀ t, 0 < Z t := fun t ↦ norm_zeta_pos hRH hδ
  have hZc : ContinuousOn Z (Ioi 0) := continuousOn_norm_zeta δ
  set u : ℝ → ℝ := fun t ↦ (Abar ^ 2 - t ^ 2 / Tbar ^ 2) / t / Z t with hu
  have huc : ContinuousOn u (Ioi 0) :=
    (continuousOn_weight42 Abar Tbar).div hZc fun t _ ↦ (hZpos t).ne'
  have hvc : ContinuousOn (fun t ↦ ((T + (1 / 2 + δ)) ^ 2 - t ^ 2) / (T ^ 2 * t) / Z t)
      (Ioi 0) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (T + (1 / 2 + δ)) ^ 2 - t ^ 2).continuousOn.div
      (by fun_prop) fun t ht ↦ (mul_pos (pow_pos hT0 2) ht).ne').div hZc
      fun t _ ↦ (hZpos t).ne'
  have hsub0 : ∀ p q : ℝ, Real.exp 2 ≤ p → Real.exp 2 ≤ q → uIcc p q ⊆ Ioi 0 := by
    intro p q hp hq t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Real.exp_pos 2).trans_le (hp.trans h1)
    · exact (Real.exp_pos 2).trans_le (hq.trans h1)
  have hT1 : Real.exp 2 ≤ T + (1 / 2 + δ) := by linarith
  have htop2 : Real.exp 2 ≤ Abar * Tbar := hT1.trans hTtop
  -- `v ≤ u` on `[t₀, T + σ]`
  have hvu : ∀ t ∈ Icc (Real.exp 2) (T + (1 / 2 + δ)),
      ((T + (1 / 2 + δ)) ^ 2 - t ^ 2) / (T ^ 2 * t) / Z t ≤ u t := by
    intro t ht
    have ht0 : 0 < t := (Real.exp_pos 2).trans_le ht.1
    refine div_le_div_of_nonneg_right ?_ (hZpos t).le
    have hsq : (T + (1 / 2 + δ)) ^ 2 / T ^ 2 ≤ Abar ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : T + (1 / 2 + δ) ≤ Abar * T := by
        have := mul_le_mul_of_nonneg_right hA hT0.le
        rwa [add_mul, one_mul, div_mul_cancel₀ _ hT0.ne'] at this
      have h2 := pow_le_pow_left₀ (by linarith) h1 2
      nlinarith
    have hsq2 : t ^ 2 / Tbar ^ 2 ≤ t ^ 2 / T ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
        (pow_le_pow_left₀ hT0.le hTbar 2)
    have hnum : ((T + (1 / 2 + δ)) ^ 2 - t ^ 2) / T ^ 2 ≤ Abar ^ 2 - t ^ 2 / Tbar ^ 2 := by
      rw [sub_div]
      linarith
    rw [← div_div]
    exact div_le_div_of_nonneg_right hnum ht0.le
  have step1 : (∫ t in Real.exp 2..T + (1 / 2 + δ),
      ((T + (1 / 2 + δ)) ^ 2 - t ^ 2) / (T ^ 2 * t) / Z t) ≤
      ∫ t in Real.exp 2..T + (1 / 2 + δ), u t :=
    intervalIntegral.integral_mono_on hT1
      ((hvc.mono (hsub0 _ _ le_rfl hT1)).intervalIntegrable)
      ((huc.mono (hsub0 _ _ le_rfl hT1)).intervalIntegrable) hvu
  have step2 : (∫ t in Real.exp 2..T + (1 / 2 + δ), u t) ≤ ∫ t in Real.exp 2..Abar * Tbar, u t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((huc.mono (hsub0 _ _ le_rfl hT1)).intervalIntegrable)
      ((huc.mono (hsub0 _ _ hT1 htop2)).intervalIntegrable)]
    have : 0 ≤ ∫ t in T + (1 / 2 + δ)..Abar * Tbar, u t := by
      refine intervalIntegral.integral_nonneg hTtop fun t ht ↦ ?_
      have ht0 : 0 < t := by linarith [ht.1]
      exact div_nonneg (weight42_nonneg hTbar0 ht0 ht.2) (hZpos t).le
    linarith
  -- the partition
  set a : ℕ → ℝ := fun j ↦ if j < J then min (Real.exp (b j)) (Abar * Tbar) else Abar * Tbar
    with ha
  have hb2 := two_le_of_admissible hb0 hbmono
  have ha_ge : ∀ j, Real.exp 2 ≤ a j := by
    intro j
    simp only [ha]
    split_ifs with h
    · exact le_min (Real.exp_le_exp.2 (hb2 j h)) htop2
    · exact htop2
  have ha0 : a 0 = Real.exp 2 := by
    simp only [ha, hJ, ↓reduceIte, hb0]
    exact min_eq_left htop2
  have haJ : a J = Abar * Tbar := by simp [ha]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := u) (a := a)
    (n := J) fun j _ ↦ (huc.mono (hsub0 _ _ (ha_ge j) (ha_ge (j + 1)))).intervalIntegrable
  rw [ha0, haJ] at hsum
  have step3 : ∫ t in Real.exp 2..Abar * Tbar, u t ≤
      pieceSum42 δ J b N S σt c lam k Abar Tbar := by
    rw [← hsum]
    unfold pieceSum42
    dsimp only
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjJ := Finset.mem_range.1 hj
    obtain ⟨hN, hS, hσt, hsub, hc, hlam, hκ⟩ := hpieces j hjJ
    have haj1 : a (j + 1) = if j + 1 < J then min (Real.exp (b (j + 1))) (Abar * Tbar)
        else Abar * Tbar := rfl
    by_cases hlt : Real.exp (b j) < Abar * Tbar
    · simp only [hlt, ↓reduceIte]
      have haj : a j = Real.exp (b j) := by
        simp only [ha, hjJ, ↓reduceIte]
        exact min_eq_left hlt.le
      have hhi_gt : Real.exp (b j) <
          (if j + 1 < J then min (Real.exp (b (j + 1))) (Abar * Tbar) else Abar * Tbar) := by
        by_cases h : j + 1 < J
        · simp only [h, ↓reduceIte]
          exact lt_min (Real.exp_lt_exp.2 (hbmono j h)) hlt
        · simp only [h, ↓reduceIte]
          exact hlt
      have hhi_le : (if j + 1 < J then min (Real.exp (b (j + 1))) (Abar * Tbar)
          else Abar * Tbar) ≤ Abar * Tbar := by
        by_cases h : j + 1 < J
        · simp only [h, ↓reduceIte]
          exact min_le_right _ _
        · simp only [h, ↓reduceIte]
          exact le_rfl
      rw [haj, haj1]
      exact piece_le h33 hRH hN hδ hS hσt hsub hc hlam hκ hTbar0 hhi_gt hhi_le
    · simp only [hlt, ↓reduceIte]
      have haj : a j = Abar * Tbar := by
        simp only [ha, hjJ, ↓reduceIte]
        exact min_eq_right (not_lt.1 hlt)
      have haj1' : a (j + 1) = Abar * Tbar := by
        rw [haj1]
        by_cases h : j + 1 < J
        · simp only [h, ↓reduceIte]
          exact min_eq_right ((not_lt.1 hlt).trans (Real.exp_lt_exp.2 (hbmono j h)).le)
        · simp only [h, ↓reduceIte]
      rw [haj, haj1', intervalIntegral.integral_same]
  exact step1.trans (step2.trans step3)

end MertensNote
