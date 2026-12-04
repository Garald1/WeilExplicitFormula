/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.ThreeLinesQ

/-!
# Lemma 4.1 under QRH(7/8)

Newman's contour (`MertensNote/Proofs/Newman.lean`) with QRH(7/8) in place of RH: `x^s K(s)/ζ(s)` is
holomorphic on `Re s > 7/8`, so the arc `Re s ≥ σ` of the circle can be moved to the chord
`Re s = σ` for `7/8 < σ < 1`; the bound near the circle is `norm_cpow_invZeta_le_Q`, and on the chord
`|t| ≤ t₀` Lemma 2.5 under QRH(7/8) is used. The parts of the proof that do not involve `1/ζ` are
those of `MertensNote/Proofs/Newman.lean`.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

namespace QRH

/-- Arc `σ ≤ Re s ≤ c₁`: the three-lines bound plus `|G(s)| ≤ e x (1 + L)`. -/
lemma norm_cint_diff_le_d_Q (h26 : proposition_2_6_pos)
    (hC2 : Inputs.ZetaRightOfOne) (hQ : QuasiRH (7 / 8)) {x σ N S T : ℝ} (hx : 1 < x)
    (hσ : 7 / 8 < σ) (hσ1 : σ < 1) (hN : 1 < N) (hS : ∀ t, dirichletXQ N (σ - 7 / 8) t ≤ S)
    (hT : 0 < T) {θ : ℝ} (hθ1 : σ ≤ T * Real.cos θ) (hθ2 : T * Real.cos θ ≤ 1 + 1 / Real.log x) :
    ‖cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s) θ‖ ≤
      2 * Real.cos θ * (((T + 2 * π) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
        max (MsigQ N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) +
        Real.exp 1 * x * (1 + Real.log x)) := by
  have hcos0 : 0 ≤ Real.cos θ := (pos_of_mul_pos_right (by linarith) hT.le).le
  rw [norm_cint_newmanK hT, abs_of_nonneg hcos0]
  have hre1 : σ ≤ (circleMap 0 T θ).re := by rw [circleMap_zero_re]; exact hθ1
  have hre2 : (circleMap 0 T θ).re ≤ 1 + 1 / Real.log x := by rw [circleMap_zero_re]; exact hθ2
  have hnorm : ‖circleMap 0 T θ‖ ≤ T := by rw [norm_circleMap_zero, abs_of_pos hT]
  have h1 := norm_cpow_invZeta_le_Q h26 hC2 hQ hx hσ hσ1 hN hS hre1 hre2 hnorm
  have h2 := norm_xG_le_of_re_le hx hre2
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Chord, `|t| ≤ t₀`: `|1/ζ| ≤ Z₀` (Lemma 2.5) and `|K(s)| ≤ 1/|s| + |s|/T²`. -/
lemma norm_chord_le_small_Q (hQ : QuasiRH (7 / 8)) {x σ T : ℝ} (hx : 0 < x)
    (hσ : 7 / 8 < σ) (hσ1 : σ < 1) (hT : 0 < T) {t : ℝ} (ht : |t| ≤ Real.exp 2) :
    ‖I * ((x : ℂ) ^ ((σ : ℂ) + t * I) * invZeta (σ + t * I) * newmanK T (σ + t * I))‖ ≤
      x ^ σ * (16.34 * (1 / Real.sqrt (σ ^ 2 + t ^ 2) +
        Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2)) := by
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, invZeta_of_ne (MertensNote.ne_one_of_re_lt_one hσ1),
    norm_inv]
  have hz := lemma_2_5_qrh_holds hQ σ t hσ hσ1.le ht (Or.inl hσ1)
  rw [one_div] at hz
  have hK : ‖newmanK T (σ + t * I)‖ ≤
      1 / Real.sqrt (σ ^ 2 + t ^ 2) + Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 := by
    unfold newmanK
    refine (norm_add_le _ _).trans ?_
    rw [norm_inv, norm_div, Complex.norm_add_mul_I, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT, one_div]
    have ht2 : t ^ 2 ≤ Real.exp 2 ^ 2 := by
      have : |t| ^ 2 ≤ Real.exp 2 ^ 2 := by gcongr
      rwa [sq_abs] at this
    have h1 : Real.sqrt (σ ^ 2 + t ^ 2) ≤ Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (σ ^ 2 + t ^ 2) / T ^ 2 ≤ Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  have hxσ : 0 < x ^ σ := Real.rpow_pos_of_pos hx σ
  calc x ^ σ * ‖riemannZeta (σ + t * I)‖⁻¹ * ‖newmanK T (σ + t * I)‖
      ≤ x ^ σ * 16.34 * (1 / Real.sqrt (σ ^ 2 + t ^ 2) +
          Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2) := by gcongr
    _ = _ := by ring

lemma continuousOn_chord_bound_Q (hQ : QuasiRH (7 / 8)) {σ T a b : ℝ} (hσ : 7 / 8 < σ)
    (hσ1 : σ < 1) (hT : 0 < T) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta (σ + t * I)‖)
      (Icc a b) := by
  have hz : ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0 := fun t ↦
    hQ _ (by simp; linarith)
  have hcont : Continuous (fun t : ℝ ↦ riemannZeta (σ + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ : ℂ) + t * I)
      (differentiableAt_riemannZeta (MertensNote.ne_one_of_re_lt_one hσ1)).continuousAt (by fun_prop)
  apply ContinuousOn.div
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have : 0 < t := lt_of_lt_of_le ha ht.1
    positivity
  · exact hcont.norm.continuousOn
  · intro t _
    exact norm_ne_zero_iff.2 (hz t)

/-- The contour estimate: `2π|M(x)|` is at most twice the sum of the integrals of the majorants
over `[π/2, π]`, `[θ_σ, π/2]`, `[θ₁, θ_σ]`, `[0, θ₁]` (arcs) and `[0, t₀]`, `[t₀, t₁]` (chord). -/
lemma mertens_le_integrals_Q (h26 : proposition_2_6_pos)
    (hC2 : Inputs.ZetaRightOfOne) (hcount : chi_count) (hQ : QuasiRH (7 / 8))
    {x σ T N S : ℝ} (hx : 1 < x) (hσ : 7 / 8 < σ) (hσ1 : σ < 1) (hN : 1 < N)
    (hS : ∀ t, dirichletXQ N (σ - 7 / 8) t ≤ S) (hc₁T : 1 + 1 / Real.log x < T)
    {θ₁ θσ t₁ : ℝ} (hθ₁ : θ₁ = Real.arccos ((1 + 1 / Real.log x) / T))
    (hθσ : θσ = Real.arccos (σ / T)) (ht₁ : t₁ = T * Real.sin θσ) (ht₀₁ : Real.exp 2 ≤ t₁) :
    2 * π * |mertens x| ≤
      2 * (∫ θ in (π / 2)..π, (4 / 3 * (x / T) - 16 / 3 * Real.cos θ)) +
      2 * (∫ θ in θσ..(π / 2), 2 * Real.cos θ * (Real.exp 1 * x * (1 + Real.log x))) +
      2 * (∫ θ in θ₁..θσ, 2 * Real.cos θ * (((T + 2 * π) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
        max (MsigQ N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) +
        Real.exp 1 * x * (1 + Real.log x))) +
      2 * (∫ θ in (0 : ℝ)..θ₁, (4 * x / (3 * T) *
        (1 + (1 + 1 / Real.log x) * Real.log x / (T * Real.cos θ)) + 16 / 3 * Real.cos θ)) +
      2 * (∫ t in (0 : ℝ)..(Real.exp 2), x ^ σ * (16.34 * (1 / Real.sqrt (σ ^ 2 + t ^ 2) +
        Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2))) +
      2 * (∫ t in (Real.exp 2)..t₁,
        x ^ σ * (((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta (σ + t * I)‖)) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : 0 < 1 / Real.log x := by positivity
  have hT : 0 < T := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσT : σ < T := by linarith
  have hσc₁ : σ < 1 + 1 / Real.log x := by linarith
  have hπ := Real.pi_pos
  -- the angles
  have hc₁T1 : (1 + 1 / Real.log x) / T ≤ 1 := (div_le_one hT).2 hc₁T.le
  have hc₁T0 : 0 < (1 + 1 / Real.log x) / T := by positivity
  have hσT1 : σ / T ≤ 1 := (div_le_one hT).2 hσT.le
  have hσT0 : 0 < σ / T := by positivity
  have hcosθ₁ : Real.cos θ₁ = (1 + 1 / Real.log x) / T := by
    rw [hθ₁]; exact Real.cos_arccos (by linarith) hc₁T1
  have hcosθσ : Real.cos θσ = σ / T := by
    rw [hθσ]; exact Real.cos_arccos (by linarith) hσT1
  have hθ₁0 : 0 ≤ θ₁ := by rw [hθ₁]; exact Real.arccos_nonneg _
  have hθσ0 : 0 ≤ θσ := by rw [hθσ]; exact Real.arccos_nonneg _
  have hθσπ2 : θσ < π / 2 := by rw [hθσ]; exact Real.arccos_lt_pi_div_two.2 hσT0
  have hθ₁θσ : θ₁ ≤ θσ := by
    rw [hθ₁, hθσ]
    refine (Real.strictAntiOn_arccos ⟨by linarith, hσT1⟩ ⟨by linarith, hc₁T1⟩ ?_).le
    exact div_lt_div_of_pos_right hσc₁ hT
  have hθ₁π2 : θ₁ < π / 2 := lt_of_le_of_lt hθ₁θσ hθσπ2
  have ht₁T : t₁ ≤ T := by
    rw [ht₁]
    have := Real.sin_le_one θσ
    nlinarith
  -- cosine on the arcs
  have hcos_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π → Real.cos b ≤ Real.cos a :=
    fun ha hab hb ↦ Real.cos_le_cos_of_nonneg_of_le_pi ha hb hab
  -- Newman's identity
  have hNewman := circleIntegral_xG_newmanK hx0 hT
  rw [circleIntegral_eq_integral_cint] at hNewman
  -- the integrands
  set F : ℂ → ℂ := fun s ↦ (x : ℂ) ^ s * invZeta s * newmanK T s with hF
  have hxG : Continuous (xG x) := (differentiable_xG hx0).continuous
  have hcpow : ∀ s : ℂ, DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) s := fun s ↦
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hx0.ne'))
  have hinvZ : ∀ s : ℂ, 7 / 8 < s.re → DifferentiableAt ℂ invZeta s := fun s hs ↦
    (differentiableOn_invZeta_Q hQ).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hFd : DifferentiableOn ℂ F {s | 7 / 8 < s.re} := by
    intro s hs
    have hs' : (7 : ℝ) / 8 < s.re := hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h] at hs'
      simp at hs'
      linarith
    apply DifferentiableAt.differentiableWithinAt
    refine ((hcpow s).mul (hinvZ s hs')).mul ?_
    exact (differentiableAt_id.inv hs0).add (differentiableAt_id.div_const _)
  have hreArc : ∀ θ ∈ uIcc (-θσ) θσ, σ ≤ (circleMap 0 T θ).re := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    rw [circleMap_zero_re]
    have h1 : Real.cos θσ ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact hcos_le (abs_nonneg θ) (abs_le.2 ⟨hθ.1, hθ.2⟩) (by linarith)
    rw [hcosθσ] at h1
    calc σ = T * (σ / T) := by field_simp
      _ ≤ T * Real.cos θ := by gcongr
  have hΓG : Continuous (cint T (fun s ↦ xG x s * newmanK T s)) :=
    continuousOn_univ.1 (continuousOn_cint_newmanK hT (fun θ _ ↦ hxG.continuousAt))
  have hΓZ : ContinuousOn (cint T F) (uIcc (-θσ) θσ) :=
    continuousOn_cint_newmanK hT (G := fun s ↦ (x : ℂ) ^ s * invZeta s) (fun θ hθ ↦
      ((hcpow _).mul (hinvZ _ (by linarith [hreArc θ hθ]))).continuousAt)
  have hD : ContinuousOn (cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s))
      (uIcc (-θσ) θσ) :=
    continuousOn_cint_newmanK hT (fun θ hθ ↦
      (((hcpow _).mul (hinvZ _ (by linarith [hreArc θ hθ]))).continuousAt).sub hxG.continuousAt)
  have hch : Continuous (fun t : ℝ ↦ I * F (σ + t * I)) := by
    have hFc : ∀ t : ℝ, ContinuousAt F ((σ : ℂ) + t * I) := fun t ↦
      (hFd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp; linarith))).continuousAt
    have hγc : Continuous (fun t : ℝ ↦ (σ : ℂ) + t * I) := by fun_prop
    rw [continuous_iff_continuousAt]
    intro t
    exact continuousAt_const.mul (ContinuousAt.comp (g := F) (f := fun t : ℝ ↦ (σ : ℂ) + t * I)
      (x := t) (hFc t) hγc.continuousAt)
  -- the arc `Re s ≥ σ` and the chord
  have hchord := arc_eq_chord (a := 7 / 8) (σ := σ) (T := T) (F := F) (by norm_num) hσ hσT hFd
  rw [← hθσ, ← ht₁] at hchord
  -- splitting
  have e1 := integral_split_symm (f := cint T (fun s ↦ xG x s * newmanK T s)) (a := π / 2)
    (b := π) (by linarith) (by linarith) (hΓG.intervalIntegrable _ _)
  have e2 := integral_split_symm (f := cint T (fun s ↦ xG x s * newmanK T s)) (a := θσ)
    (b := π / 2) hθσ0 hθσπ2.le (hΓG.intervalIntegrable _ _)
  have e3 : ∫ θ in (-θσ)..θσ, cint T (fun s ↦ xG x s * newmanK T s) θ =
      (∫ θ in (-θσ)..θσ, cint T F θ) -
        ∫ θ in (-θσ)..θσ, cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s) θ := by
    rw [← intervalIntegral.integral_sub hΓZ.intervalIntegrable hD.intervalIntegrable]
    congr 1
    funext θ
    rw [← cint_sub_cint]
    ring
  have e4 := integral_split_symm
    (f := cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s)) (a := θ₁) (b := θσ)
    hθ₁0 hθ₁θσ hD.intervalIntegrable
  have e5 := integral_split_symm
    (f := cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s)) (a := 0) (b := θ₁)
    le_rfl hθ₁0 ((hD.mono (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) hθ₁θσ)).intervalIntegrable)
  rw [neg_zero, intervalIntegral.integral_same] at e5
  have e7 := integral_split_symm (f := fun t : ℝ ↦ I * F (σ + t * I)) (a := Real.exp 2) (b := t₁)
    (Real.exp_pos 2).le ht₀₁ (hch.intervalIntegrable _ _)
  have e8 := integral_split_symm (f := fun t : ℝ ↦ I * F (σ + t * I)) (a := 0) (b := Real.exp 2)
    le_rfl (Real.exp_pos 2).le (hch.intervalIntegrable _ _)
  rw [neg_zero, intervalIntegral.integral_same] at e8
  rw [e1, e2, e3, hchord, e7, e8, e4, e5] at hNewman
  -- the bounds on the pieces
  have hb := norm_integral_symm_le (f := cint T (fun s ↦ xG x s * newmanK T s))
    (g := fun θ ↦ 4 / 3 * (x / T) - 16 / 3 * Real.cos θ) (a := π / 2) (b := π) (by linarith)
    (fun θ hθ ↦ by
      have hc : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
      refine ⟨norm_cint_xG_left hcount hx.le hT hc, ?_⟩
      have := norm_cint_xG_left hcount hx.le hT (θ := -θ) (by rw [Real.cos_neg]; exact hc)
      rwa [Real.cos_neg] at this)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))
  have hc := norm_integral_symm_le (f := cint T (fun s ↦ xG x s * newmanK T s))
    (g := fun θ ↦ 2 * Real.cos θ * (Real.exp 1 * x * (1 + Real.log x))) (a := θσ) (b := π / 2)
    hθσπ2.le
    (fun θ hθ ↦ by
      have hc0 : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1]) hθ.2
      have hcs : T * Real.cos θ ≤ σ := by
        have := hcos_le hθσ0 hθ.1 (by linarith [hθ.2])
        rw [hcosθσ] at this
        calc T * Real.cos θ ≤ T * (σ / T) := by gcongr
          _ = σ := by field_simp
      refine ⟨norm_cint_xG_mid hx hT hσ1.le hc0 hcs, ?_⟩
      have := norm_cint_xG_mid hx hT hσ1.le (θ := -θ) (by rw [Real.cos_neg]; exact hc0)
        (by rw [Real.cos_neg]; exact hcs)
      rwa [Real.cos_neg] at this)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))
  have hd := norm_integral_symm_le
    (f := cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s))
    (g := fun θ ↦ 2 * Real.cos θ * (((T + 2 * π) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
        max (MsigQ N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) +
        Real.exp 1 * x * (1 + Real.log x))) (a := θ₁) (b := θσ) hθ₁θσ
    (fun θ hθ ↦ by
      have h1 : σ ≤ T * Real.cos θ := by
        have := hcos_le (by linarith [hθ.1]) hθ.2 (by linarith)
        rw [hcosθσ] at this
        calc σ = T * (σ / T) := by field_simp
          _ ≤ T * Real.cos θ := by gcongr
      have h2 : T * Real.cos θ ≤ 1 + 1 / Real.log x := by
        have := hcos_le hθ₁0 hθ.1 (by linarith [hθ.2])
        rw [hcosθ₁] at this
        calc T * Real.cos θ ≤ T * ((1 + 1 / Real.log x) / T) := by gcongr
          _ = 1 + 1 / Real.log x := by field_simp
      refine ⟨norm_cint_diff_le_d_Q h26 hC2 hQ hx hσ hσ1 hN hS hT h1 h2, ?_⟩
      have := norm_cint_diff_le_d_Q h26 hC2 hQ hx hσ hσ1 hN hS hT (θ := -θ)
        (by rw [Real.cos_neg]; exact h1) (by rw [Real.cos_neg]; exact h2)
      rwa [Real.cos_neg] at this)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))
  have ha := norm_integral_symm_le
    (f := cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s))
    (g := fun θ ↦ 4 * x / (3 * T) * (1 + (1 + 1 / Real.log x) * Real.log x / (T * Real.cos θ)) +
      16 / 3 * Real.cos θ) (a := 0) (b := θ₁) hθ₁0
    (fun θ hθ ↦ by
      have h1 : 1 + 1 / Real.log x ≤ T * Real.cos θ := by
        have := hcos_le hθ.1 hθ.2 (by linarith)
        rw [hcosθ₁] at this
        calc 1 + 1 / Real.log x = T * ((1 + 1 / Real.log x) / T) := by field_simp
          _ ≤ T * Real.cos θ := by gcongr
      refine ⟨norm_cint_diff_le_a hcount hx hT h1, ?_⟩
      have := norm_cint_diff_le_a hcount hx hT (θ := -θ) (by rw [Real.cos_neg]; exact h1)
      rwa [Real.cos_neg] at this)
    (intervalIntegrable_bound_a hT hθ₁π2 hθ₁0)
  rw [neg_zero] at ha
  have he1 := norm_integral_symm_le (f := fun t : ℝ ↦ I * F (σ + t * I))
    (g := fun t ↦ x ^ σ * (16.34 * (1 / Real.sqrt (σ ^ 2 + t ^ 2) +
        Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2))) (a := 0) (b := Real.exp 2)
    (Real.exp_pos 2).le
    (fun t ht ↦ by
      have h1 : |t| ≤ Real.exp 2 := by rw [abs_of_nonneg ht.1]; exact ht.2
      refine ⟨norm_chord_le_small_Q hQ hx0 hσ hσ1 hT h1, ?_⟩
      have := norm_chord_le_small_Q hQ hx0 hσ hσ1 hT (t := -t) (by rw [abs_neg]; exact h1)
      rwa [neg_sq] at this)
    (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.mul
      ((continuous_const.div (by fun_prop) fun t ↦ (Real.sqrt_pos.2 (by positivity)).ne').add
        continuous_const))) _ _)
  rw [neg_zero] at he1
  have he2 := norm_integral_symm_le (f := fun t : ℝ ↦ I * F (σ + t * I))
    (g := fun t ↦ x ^ σ * (((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta (σ + t * I)‖))
    (a := Real.exp 2) (b := t₁) ht₀₁
    (fun t ht ↦ by
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht.1
      have h1 : |t| ≤ T := by rw [abs_of_pos htpos]; linarith [ht.2]
      have h2 := norm_chord_le_large hx0 (by linarith) hσ1 hT htpos.ne' h1
      rw [abs_of_pos htpos] at h2
      refine ⟨h2, ?_⟩
      have h3 := norm_chord_le_large hx0 (by linarith) hσ1 hT (t := -t) (neg_ne_zero.2 htpos.ne')
        (by rw [abs_neg]; exact h1)
      rwa [abs_neg, abs_of_pos htpos, neg_sq] at h3)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht₀₁]
      exact continuousOn_const.mul (continuousOn_chord_bound_Q hQ hσ hσ1 hT (Real.exp_pos 2)))
  -- conclusion
  have hnorm : ‖2 * π * I * (mertens x : ℂ)‖ = 2 * π * |mertens x| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hπ, Complex.norm_ofNat]
    ring
  rw [← hnorm, ← hNewman]
  refine (norm_combo_le _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith

/-- **Lemma 4.1 under QRH(7/8)**, from Proposition 2.6 (for `t > 0`) and C2. -/
theorem proof_lemma_4_1_Q (h26 : proposition_2_6_pos)
    (hC2 : Inputs.ZetaRightOfOne) : lemma_4_1_qrh := by
  have hcount := proof_chi_count
  intro hQ x σ T N S hx hσ hσ1 hT hN hS
  dsimp only
  have hx1 : 1 < x := exp_one_lt_of hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hL : 0 < Real.log x := by linarith
  have hσ0 : 0 < σ := by linarith
  have hπ := Real.pi_pos
  have hc₁1 : 1 < 1 + 1 / Real.log x := by
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hc₁2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := by rw [div_le_one hL]; exact hL1
    linarith
  have hT11 : 11 ≤ T := by have := Real.add_one_le_exp 10; linarith
  have hT0 : 0 < T := by linarith
  have hc₁T : 1 + 1 / Real.log x < T := by linarith
  have hσT : σ < T := by linarith
  -- the angles
  set θ₁ := Real.arccos ((1 + 1 / Real.log x) / T) with hθ₁
  set θσ := Real.arccos (σ / T) with hθσ
  set t₁ := T * Real.sin θσ with ht₁
  have hσT1 : σ / T ≤ 1 := (div_le_one hT0).2 hσT.le
  have hσT0 : 0 < σ / T := by positivity
  have hc₁T1 : (1 + 1 / Real.log x) / T ≤ 1 := (div_le_one hT0).2 hc₁T.le
  have hc₁T1' : (1 + 1 / Real.log x) / T < 1 := (div_lt_one hT0).2 hc₁T
  have hc₁T0 : 0 < (1 + 1 / Real.log x) / T := by positivity
  have hθ₁0 : 0 ≤ θ₁ := Real.arccos_nonneg _
  have hθ₁pos : 0 < θ₁ := Real.arccos_pos.2 hc₁T1'
  have hθ₁π2 : θ₁ < π / 2 := Real.arccos_lt_pi_div_two.2 hc₁T0
  have hθσ0 : 0 ≤ θσ := Real.arccos_nonneg _
  have hθσπ : θσ ≤ π := Real.arccos_le_pi _
  have hcosθ₁ : Real.cos θ₁ = (1 + 1 / Real.log x) / T := Real.cos_arccos (by linarith) hc₁T1
  have hcosθσ : Real.cos θσ = σ / T := Real.cos_arccos (by linarith) hσT1
  have hsθσ0 : 0 ≤ Real.sin θσ := Real.sin_nonneg_of_nonneg_of_le_pi hθσ0 hθσπ
  have hsθσ1 : Real.sin θσ ≤ 1 := Real.sin_le_one _
  have hsθ₁0 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁pos (by linarith)
  have hsθ₁1 : Real.sin θ₁ ≤ 1 := Real.sin_le_one _
  have hp2 : Real.sin θσ ^ 2 = 1 - σ ^ 2 / T ^ 2 := by
    have := Real.sin_sq_add_cos_sq θσ
    rw [hcosθσ, div_pow] at this
    linarith
  have hq2 : Real.sin θ₁ ^ 2 = 1 - (1 + 1 / Real.log x) ^ 2 / T ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ₁
    rw [hcosθ₁, div_pow] at this
    linarith
  have hsqrt : Real.sqrt (1 - (1 + 1 / Real.log x) ^ 2 / T ^ 2) = Real.sin θ₁ := by
    rw [← hq2, Real.sqrt_sq hsθ₁0.le]
  have ht₁0 : 0 ≤ t₁ := mul_nonneg hT0.le hsθσ0
  have ht₁sq : t₁ ^ 2 = T ^ 2 - σ ^ 2 := by
    rw [ht₁, mul_pow, hp2]
    field_simp
  have hσsq : σ ^ 2 < 1 := by nlinarith
  have ht₀₁ : Real.exp 2 ≤ t₁ := by
    have h1 : Real.exp 10 ^ 2 = Real.exp 2 ^ 2 * Real.exp 16 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    have h2 : 17 ≤ Real.exp 16 := by have := Real.add_one_le_exp 16; linarith
    have h3 : 1 ≤ Real.exp 2 ^ 2 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [this]
    have h4 : Real.exp 10 ^ 2 ≤ T ^ 2 := by gcongr
    have h5 : Real.exp 2 ^ 2 ≤ t₁ ^ 2 := by
      rw [ht₁sq]
      nlinarith only [h1, h2, h3, h4, hσsq]
    exact (pow_le_pow_iff_left₀ (Real.exp_pos 2).le ht₁0 two_ne_zero).1 h5
  have ht₁T : t₁ ≤ T := by
    rw [ht₁]
    nlinarith only [hsθσ1, hT0]
  have hTσ : Real.exp 2 ≤ T + σ := by linarith only [ht₀₁, ht₁T, hσ0]
  -- the chord beyond `t₀`
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
      ‖riemannZeta (σ + t * I)‖) volume (Real.exp 2) (T + σ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTσ]
    exact continuousOn_chord_bound_Q hQ hσ hσ1 hT0 (Real.exp_pos 2)
  have hIe2 : ∫ t in (Real.exp 2)..t₁, x ^ σ * (((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
      ‖riemannZeta (σ + t * I)‖) ≤ x ^ σ * ∫ t in (Real.exp 2)..(T + σ),
        ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta (σ + t * I)‖ := by
    rw [intervalIntegral.integral_const_mul]
    have ht₁σ : t₁ ≤ T + σ := by linarith only [ht₁T, hσ0]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
        ‖riemannZeta (σ + t * I)‖) volume (Real.exp 2) t₁ := hint.mono_set (by
      rw [uIcc_of_le ht₀₁, uIcc_of_le hTσ]
      exact Icc_subset_Icc le_rfl ht₁σ)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
        ‖riemannZeta (σ + t * I)‖) volume t₁ (T + σ) := hint.mono_set (by
      rw [uIcc_of_le ht₁σ, uIcc_of_le hTσ]
      exact Icc_subset_Icc ht₀₁ le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h3 : 0 ≤ ∫ t in t₁..(T + σ), ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
        ‖riemannZeta (σ + t * I)‖ := by
      apply intervalIntegral.integral_nonneg ht₁σ
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) (ht₀₁.trans ht.1)
      apply div_nonneg (div_nonneg _ (by positivity)) (norm_nonneg _)
      nlinarith only [ht.2, htpos, hT0, hσ0]
    have hxσ : 0 ≤ x ^ σ := (Real.rpow_pos_of_pos hx0 σ).le
    nlinarith only [h3, hxσ]
  have hIe1 : ∫ t in (0 : ℝ)..(Real.exp 2), x ^ σ * (16.34 * (1 / Real.sqrt (σ ^ 2 + t ^ 2) +
      Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2)) =
      x ^ σ * (16.34 * (Real.arsinh (Real.exp 2 / σ) +
        Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 * Real.exp 2)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_bound_e1 hσ0]
  -- the four blocks
  have hlog : Real.log (1 + Real.sin θ₁) - Real.log (Real.cos θ₁) ≤
      Real.log (2 * T / (1 + 1 / Real.log x)) := by
    rw [hcosθ₁]
    have h1 : Real.log (1 + Real.sin θ₁) ≤ Real.log 2 :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * T / (1 + 1 / Real.log x)) =
        Real.log 2 - Real.log ((1 + 1 / Real.log x) / T) := by
      rw [← Real.log_div (by norm_num) hc₁T0.ne']
      congr 1
      field_simp
    linarith
  have hblock1 := block1_le hx0.le hT0 hθ₁π2.le
    (by positivity : 0 ≤ (1 + 1 / Real.log x) * Real.log x) hlog hsθ₁1
  have hσsq : 1 - Real.sin θσ ≤ σ ^ 2 / T ^ 2 := by
    nlinarith only [hp2, mul_nonneg hsθσ0 (sub_nonneg.2 hsθσ1)]
  have hblock2 := block2_le (e := Real.exp 1) (x := x) (L := Real.log x)
    (by positivity) hT0 hσsq
  have hdiff : Real.sin θσ - Real.sin θ₁ ≤
      (1 + 1 / Real.log x) * ((1 + 1 / Real.log x) - σ) / (T ^ 2 * Real.sin θ₁) := by
    rw [le_div_iff₀ (by positivity)]
    have hT2p : T ^ 2 * (Real.sin θσ ^ 2 - Real.sin θ₁ ^ 2) =
        (1 + 1 / Real.log x) ^ 2 - σ ^ 2 := by
      rw [hp2, hq2]
      field_simp
      ring
    nlinarith only [hT2p, sq_nonneg ((Real.sin θσ - Real.sin θ₁) * T),
      sq_nonneg ((1 + 1 / Real.log x) - σ)]
  have hAB : 0 ≤ ((T + 2 * π) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
      max (max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
        Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) + S)) * x ^ σ)
        (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) := by
    apply mul_nonneg (by positivity)
    exact le_trans (by positivity) (le_max_right _ _)
  have hblock3 := block3_le (e := Real.exp 1) (x := x) (L := Real.log x) hAB (by positivity)
    hsqrt hsθ₁0 hT0 hdiff
  have hblock4 := block4_le (A := Real.arsinh (Real.exp 2 / σ))
    (R := Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2)) (T := T) (E := Real.exp 2) hIe2
  -- the contour estimate
  have hmain := mertens_le_integrals_Q h26 hC2 hcount hQ (N := N) (S := S) hx1 hσ hσ1 hN hS
    hc₁T hθ₁ hθσ ht₁ ht₀₁
  rw [MsigQ, integral_bound_b, integral_two_cos_mul, integral_two_cos_mul,
    integral_bound_a hT0 hθ₁π2 hθ₁0, hIe1, Real.sin_pi_div_two] at hmain
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * π)
  refine hmain.trans (le_trans (b := 2 * π * (4 * x / (3 * T) *
      (1 + (1 + 1 / Real.log x) * Real.log x *
      Real.log (2 * T / (1 + 1 / Real.log x)) / (π * T))) + 2 * π * (32 / (3 * π)) +
      2 * π * (Real.exp 1 * σ ^ 2 * ((1 + Real.log x) * x / T ^ 2)) +
      (2 * π * (Real.exp 1 * (2 * (1 + 1 / Real.log x) * ((1 + 1 / Real.log x) - σ) /
          (π * Real.sqrt (1 - (1 + 1 / Real.log x) ^ 2 / T ^ 2))) *
          ((1 + Real.log x) * x / T ^ 2)) +
        2 * π * (2 * (1 + 1 / Real.log x) * ((1 + 1 / Real.log x) - σ) /
          (π * Real.sqrt (1 - (1 + 1 / Real.log x) ^ 2 / T ^ 2)) / T ^ 2 *
          ((T + 2 * π) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
          max (max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
            Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) + S)) * x ^ σ)
            (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x))) +
      2 * π * (x ^ σ / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        ∫ t in (Real.exp 2)..(T + σ), ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
          ‖riemannZeta (σ + t * I)‖))) ?_ (le_of_eq ?_))
  · linarith only [hblock1, hblock2, hblock3, hblock4]
  · ring

/-- **Lemma 4.1 under QRH(7/8)**, from `ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3). -/
theorem lemma_4_1_qrh_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula) :
    lemma_4_1_qrh :=
  proof_lemma_4_1_Q (proof_proposition_2_6_pos hE2 hE3) Inputs.zetaRightOfOne

end QRH

end MertensNote
