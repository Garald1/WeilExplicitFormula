/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.ThreeLines
import MertensNote.Proofs.MoebiusBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Newman's contour (proof of Lemma 4.1)

`M(x) = (1/2πi) ∮_{|s| = T} G(s) (1/s + s/T²) ds` with `G(s) = ∑_{n ≤ x} μ(n) (x/n)^s`
(Cauchy's formula: `G(s)(1 + s²/T²)` is entire). On the circle `1/s + s/T² = 2 Re(s)/T²`.

On the arc `Re s ≥ σ` we write `G(s) = x^s/ζ(s) - (x^s/ζ(s) - G(s))`, and move the integral of
`x^s K(s)/ζ(s)` to the chord `Re s = σ`: both are `Φ(σ + it₁) - Φ(σ - it₁)` for a primitive `Φ`
of `x^s K(s)/ζ(s)` on a disc that contains the region `|s| ≤ T`, `Re s ≥ σ` and lies in
`Re s > 1/2`.

The circle is parametrized by `s = T e^{iθ}`, `-π ≤ θ ≤ π`; the arcs are cut at `θ = ±θ₁`,
`±θ_σ`, `±π/2`, where `T cos θ₁ = c₁` and `T cos θ_σ = σ`.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

/-! ## The kernel and Newman's identity -/

/-- Newman's kernel `K(s) = 1/s + s/T²`. -/
noncomputable def newmanK (T : ℝ) (s : ℂ) : ℂ := s⁻¹ + s / (T : ℂ) ^ 2

lemma circleMap_zero_re (T θ : ℝ) : (circleMap 0 T θ).re = T * Real.cos θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_re]

lemma circleMap_zero_im (T θ : ℝ) : (circleMap 0 T θ).im = T * Real.sin θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_im]

/-- On the circle, `1/s + s/T² = 2 Re(s)/T² = 2 cos θ/T`. -/
lemma newmanK_circleMap {T : ℝ} (hT : 0 < T) (θ : ℝ) :
    newmanK T (circleMap 0 T θ) = ((2 * Real.cos θ / T : ℝ) : ℂ) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have he : Complex.exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : Complex.cos (θ : ℂ) = (Complex.exp (θ * I) + (Complex.exp (θ * I))⁻¹) / 2 := by
    rw [Complex.cos, ← Complex.exp_neg, neg_mul]
  simp only [newmanK, circleMap, zero_add]
  push_cast
  rw [hcos]
  field_simp
  ring

lemma xG_zero (x : ℝ) : xG x 0 = mertens x := by
  simp [xG, mertens]

lemma differentiable_xG {x : ℝ} (hx : 0 < x) : Differentiable ℂ (xG x) := by
  intro s
  unfold xG
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hpos : (0 : ℝ) < x / n := div_pos hx (by exact_mod_cast hn1)
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.const_cpow differentiableAt_id
  left
  exact_mod_cast hpos.ne'

/-- **Newman's identity.** `∮_{|s| = T} G(s) (1/s + s/T²) ds = 2πi M(x)`. -/
lemma circleIntegral_xG_newmanK {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    (∮ s in C(0, T), xG x s * newmanK T s) = 2 * π * I * (mertens x : ℂ) := by
  have hd : Differentiable ℂ (fun s ↦ xG x s * (1 + s ^ 2 / (T : ℂ) ^ 2)) :=
    (differentiable_xG hx).mul (by fun_prop)
  have h1 := hd.differentiableOn.circleIntegral_sub_inv_smul (c := 0) (R := T) (w := 0)
    (Metric.mem_ball_self hT)
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [circleIntegral.integral_congr hT.le
    (g := fun s ↦ (s - 0)⁻¹ • (xG x s * (1 + s ^ 2 / (T : ℂ) ^ 2)))]
  · rw [h1]
    simp [xG_zero]
  · intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hs
      exact hT.ne' hs.symm
    simp only [newmanK, sub_zero, smul_eq_mul]
    field_simp

/-! ## The parametrization `s = T e^{iθ}`, `-π ≤ θ ≤ π` -/

/-- The integrand of `∮_{|s| = T} F(s) ds` in the variable `θ`. -/
noncomputable def cint (T : ℝ) (F : ℂ → ℂ) (θ : ℝ) : ℂ :=
  circleMap 0 T θ * I * F (circleMap 0 T θ)

lemma circleIntegral_eq_integral_cint (T : ℝ) (F : ℂ → ℂ) :
    (∮ s in C(0, T), F s) = ∫ θ in (-π)..π, cint T F θ := by
  have hper : Function.Periodic (cint T F) (2 * π) := by
    intro θ
    simp only [cint, (periodic_circleMap 0 T) θ]
  have h := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at h
  rw [circleIntegral]
  simp_rw [deriv_circleMap, smul_eq_mul]
  exact h

/-! ## Moving the arc `Re s ≥ σ` to the chord -/

/-- For `F` holomorphic on `Re s > a` (`0 ≤ a < σ < T`), the integral of `F` over the arc of
`|s| = T` with `Re s ≥ σ` equals its integral over the chord `Re s = σ`, `|t| ≤ T sin θ_σ`. -/
lemma arc_eq_chord {F : ℂ → ℂ} {a σ T : ℝ} (ha : 0 ≤ a) (haσ : a < σ) (hσT : σ < T)
    (hF : DifferentiableOn ℂ F {s | a < s.re}) :
    ∫ θ in (-Real.arccos (σ / T))..(Real.arccos (σ / T)), cint T F θ =
      ∫ t in (-(T * Real.sin (Real.arccos (σ / T))))..(T * Real.sin (Real.arccos (σ / T))),
        I * F (σ + t * I) := by
  set θσ := Real.arccos (σ / T) with hθσdef
  set t₁ := T * Real.sin θσ with ht₁def
  have hT : 0 < T := by linarith
  set σ₀ := (a + σ) / 2 with hσ₀def
  have hσ₀ : a < σ₀ := by rw [hσ₀def]; linarith
  have hσσ₀ : 0 < σ - σ₀ := by rw [hσ₀def]; linarith
  set c₀ := T ^ 2 / (σ - σ₀) + T + 1 with hc₀def
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₀' : T ^ 2 < 2 * c₀ * (σ - σ₀) := by
    have h1 : T ^ 2 / (σ - σ₀) * (σ - σ₀) = T ^ 2 := div_mul_cancel₀ _ hσσ₀.ne'
    have h2 : 0 < (T + 1) * (σ - σ₀) := by positivity
    have h3 : 0 < T ^ 2 := by positivity
    rw [hc₀def]
    nlinarith
  have hpos : 0 < c₀ - σ₀ := by
    have : T ^ 2 / (σ - σ₀) ≥ 0 := by positivity
    rw [hc₀def]
    linarith
  -- the disc
  have hball : Metric.ball (c₀ : ℂ) (c₀ - σ₀) ⊆ {s | a < s.re} := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have h1 := Complex.abs_re_le_norm (s - c₀)
    have h2 : (s - (c₀ : ℂ)).re = s.re - c₀ := by simp
    rw [h2] at h1
    show a < s.re
    have h3 : c₀ - s.re ≤ |s.re - c₀| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  obtain ⟨Φ, hΦ⟩ := (hF.mono hball).isExactOn_ball
  have hD : ∀ s : ℂ, σ ≤ s.re → s.re ^ 2 + s.im ^ 2 ≤ T ^ 2 →
      s ∈ Metric.ball (c₀ : ℂ) (c₀ - σ₀) := by
    intro s hs1 hs2
    rw [Metric.mem_ball, Complex.dist_eq]
    have h1 : ‖s - c₀‖ ^ 2 = (s.re - c₀) ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have h4 : (s.re - c₀) ^ 2 + s.im ^ 2 < (c₀ - σ₀) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs1 hc₀, sq_nonneg σ₀]
    exact lt_of_pow_lt_pow_left₀ 2 hpos.le (by rw [h1]; exact h4)
  have hσT1 : σ / T ≤ 1 := (div_le_one hT).2 hσT.le
  have hσT0 : -1 ≤ σ / T := by
    have : 0 ≤ σ / T := div_nonneg (by linarith) hT.le
    linarith
  have hθσ : 0 ≤ θσ := Real.arccos_nonneg _
  have hθσπ : θσ ≤ π := Real.arccos_le_pi _
  have hcosθσ : Real.cos θσ = σ / T := Real.cos_arccos hσT0 hσT1
  have hsinθσ : 0 ≤ Real.sin θσ := Real.sin_nonneg_of_nonneg_of_le_pi hθσ hθσπ
  have ht₁ : 0 ≤ t₁ := mul_nonneg hT.le hsinθσ
  have ht₁sq : σ ^ 2 + t₁ ^ 2 = T ^ 2 := by
    have := Real.sin_sq_add_cos_sq θσ
    rw [hcosθσ] at this
    rw [ht₁def]
    field_simp at this
    nlinarith
  -- the arc lies in the disc
  have hmem_arc : MapsTo (circleMap 0 T) (uIcc (-θσ) θσ) (Metric.ball (c₀ : ℂ) (c₀ - σ₀)) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    apply hD
    · rw [circleMap_zero_re]
      have habs : |θ| ≤ θσ := abs_le.2 ⟨hθ.1, hθ.2⟩
      have h1 : Real.cos θσ ≤ Real.cos θ := by
        rw [← Real.cos_abs θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hθσπ habs
      rw [hcosθσ] at h1
      calc σ = T * (σ / T) := by field_simp
        _ ≤ T * Real.cos θ := by gcongr
    · rw [circleMap_zero_re, circleMap_zero_im]
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
  -- the chord lies in the disc
  have hmem_chord : MapsTo (fun t : ℝ ↦ (σ : ℂ) + t * I) (uIcc (-t₁) t₁)
      (Metric.ball (c₀ : ℂ) (c₀ - σ₀)) := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    apply hD
    · simp
    · have h1 : t ^ 2 ≤ t₁ ^ 2 := by
        have : |t| ≤ t₁ := abs_le.2 ⟨ht.1, ht.2⟩
        nlinarith [abs_nonneg t, sq_abs t]
      simp
      linarith
  have hFc : ContinuousOn F (Metric.ball (c₀ : ℂ) (c₀ - σ₀)) := (hF.mono hball).continuousOn
  have harc : ∫ θ in (-θσ)..θσ, cint T F θ = Φ (circleMap 0 T θσ) - Φ (circleMap 0 T (-θσ)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ Φ (circleMap 0 T θ))
    · intro θ hθ
      have h1 := (hΦ _ (hmem_arc hθ)).comp θ (hasDerivAt_circleMap 0 T θ)
      exact h1.congr_deriv (by simp only [cint]; ring)
    · apply ContinuousOn.intervalIntegrable
      exact (((continuous_circleMap 0 T).continuousOn).mul continuousOn_const).mul
        (hFc.comp (continuous_circleMap 0 T).continuousOn hmem_arc)
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (σ : ℂ) + t * I) I t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (σ : ℂ)
    simpa using this
  have hchord : ∫ t in (-t₁)..t₁, I * F (σ + t * I) =
      Φ (σ + t₁ * I) - Φ (σ + ((-t₁ : ℝ) : ℂ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Φ (σ + t * I))
    · intro t ht
      have h1 := (hΦ _ (hmem_chord ht)).comp t (hγ t)
      exact h1.congr_deriv (by ring)
    · apply ContinuousOn.intervalIntegrable
      exact continuousOn_const.mul (hFc.comp (by fun_prop) hmem_chord)
  have he1 : circleMap 0 T θσ = σ + t₁ * I := by
    apply Complex.ext
    · rw [circleMap_zero_re, hcosθσ]
      simp
      field_simp
    · rw [circleMap_zero_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      rw [ht₁def]
      ring
  have he2 : circleMap 0 T (-θσ) = σ + ((-t₁ : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [circleMap_zero_re, Real.cos_neg, hcosθσ]
      simp
      field_simp
    · rw [circleMap_zero_im, Real.sin_neg]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      rw [ht₁def]
      ring
  rw [harc, hchord, he1, he2]

/-! ## Splitting the integrals -/

lemma integral_split_symm {f : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume (-b) b) :
    ∫ θ in (-b)..b, f θ = (∫ θ in (-b)..(-a), f θ) + (∫ θ in (-a)..a, f θ) + ∫ θ in a..b, f θ := by
  have hsub : ∀ c d, -b ≤ c → c ≤ d → d ≤ b → uIcc c d ⊆ uIcc (-b) b := by
    intro c d h1 h2 h3
    rw [uIcc_of_le h2, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc h1 h3
  have h1 : IntervalIntegrable f volume (-b) (-a) := hf.mono_set (hsub _ _ le_rfl (by linarith)
    (by linarith))
  have h2 : IntervalIntegrable f volume (-a) a := hf.mono_set (hsub _ _ (by linarith) (by linarith)
    hab)
  have h3 : IntervalIntegrable f volume a b := hf.mono_set (hsub _ _ (by linarith) hab le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- The two symmetric pieces `[-b, -a]` and `[a, b]`, bounded by one even majorant. -/
lemma norm_integral_symm_le {f : ℝ → ℂ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ θ ∈ Icc a b, ‖f θ‖ ≤ g θ ∧ ‖f (-θ)‖ ≤ g θ) (hg : IntervalIntegrable g volume a b) :
    ‖∫ θ in (-b)..(-a), f θ‖ + ‖∫ θ in a..b, f θ‖ ≤ 2 * ∫ θ in a..b, g θ := by
  have h1 : ∫ θ in (-b)..(-a), f θ = ∫ θ in a..b, f (-θ) :=
    (intervalIntegral.integral_comp_neg (f := f)).symm
  rw [h1]
  have h2 : ‖∫ θ in a..b, f (-θ)‖ ≤ ∫ θ in a..b, g θ :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun θ hθ ↦ (hf θ (Ioc_subset_Icc_self hθ)).2) hg
  have h3 : ‖∫ θ in a..b, f θ‖ ≤ ∫ θ in a..b, g θ :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun θ hθ ↦ (hf θ (Ioc_subset_Icc_self hθ)).1) hg
  linarith

/-! ## Norms on the circle -/

lemma norm_cint {T : ℝ} (hT : 0 < T) (F : ℂ → ℂ) (θ : ℝ) :
    ‖cint T F θ‖ = T * ‖F (circleMap 0 T θ)‖ := by
  simp only [cint, norm_mul, norm_circleMap_zero, Complex.norm_I, abs_of_pos hT, mul_one]

lemma norm_cint_newmanK {T : ℝ} (hT : 0 < T) (G : ℂ → ℂ) (θ : ℝ) :
    ‖cint T (fun s ↦ G s * newmanK T s) θ‖ = 2 * |Real.cos θ| * ‖G (circleMap 0 T θ)‖ := by
  rw [norm_cint hT, norm_mul, newmanK_circleMap hT, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos hT, abs_two]
  field_simp

lemma continuousOn_cint_newmanK {T : ℝ} (hT : 0 < T) {G : ℂ → ℂ} {S : Set ℝ}
    (hG : ∀ θ ∈ S, ContinuousAt G (circleMap 0 T θ)) :
    ContinuousOn (cint T (fun s ↦ G s * newmanK T s)) S := by
  intro θ hθ
  apply ContinuousAt.continuousWithinAt
  have hK : Continuous (fun θ ↦ newmanK T (circleMap 0 T θ)) := by
    have : (fun θ ↦ newmanK T (circleMap 0 T θ)) = fun θ ↦ ((2 * Real.cos θ / T : ℝ) : ℂ) :=
      funext (newmanK_circleMap hT)
    rw [this]
    fun_prop
  have h1 : ContinuousAt (fun θ ↦ G (circleMap 0 T θ)) θ :=
    ContinuousAt.comp (f := circleMap 0 T) (hG θ hθ) (continuous_circleMap 0 T).continuousAt
  unfold cint
  exact ((continuous_circleMap 0 T).continuousAt.mul continuousAt_const).mul
    (h1.mul hK.continuousAt)

/-! ## The bounds on the arcs -/

/-- Arc `Re s ≤ 0`: `|G(s)| ≤ (2/3) x/(1 + |u|) + 8/3`. -/
lemma norm_cint_xG_left (hcount : chi_count) {x T : ℝ} (hx : 1 ≤ x) (hT : 0 < T) {θ : ℝ}
    (hθ : Real.cos θ ≤ 0) :
    ‖cint T (fun s ↦ xG x s * newmanK T s) θ‖ ≤ 4 / 3 * (x / T) - 16 / 3 * Real.cos θ := by
  rw [norm_cint_newmanK hT]
  have hre : (circleMap 0 T θ).re ≤ 0 := by
    rw [circleMap_zero_re]
    exact mul_nonpos_of_nonneg_of_nonpos hT.le hθ
  have h := norm_xG_le_of_re_nonpos hcount hx hre
  rw [circleMap_zero_re, abs_mul, abs_of_pos hT] at h
  have hcos : |Real.cos θ| = -Real.cos θ := abs_of_nonpos hθ
  have hx0 : 0 ≤ x := by linarith
  have h1 : |Real.cos θ| / (1 + T * |Real.cos θ|) ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) hT]
    nlinarith [abs_nonneg (Real.cos θ)]
  calc 2 * |Real.cos θ| * ‖xG x (circleMap 0 T θ)‖
      ≤ 2 * |Real.cos θ| * (2 / 3 * x / (1 + T * |Real.cos θ|) + 8 / 3) := by gcongr
    _ = 4 / 3 * x * (|Real.cos θ| / (1 + T * |Real.cos θ|)) + 16 / 3 * |Real.cos θ| := by ring
    _ ≤ 4 / 3 * x * (1 / T) + 16 / 3 * |Real.cos θ| := by gcongr
    _ = 4 / 3 * (x / T) - 16 / 3 * Real.cos θ := by rw [hcos]; ring

/-- Arc `0 ≤ Re s ≤ σ`: `|G(s)| ≤ e x (1 + L)`. -/
lemma norm_cint_xG_mid {x T σ : ℝ} (hx : 1 < x) (hT : 0 < T) (hσ1 : σ ≤ 1) {θ : ℝ}
    (hθ0 : 0 ≤ Real.cos θ) (hθσ : T * Real.cos θ ≤ σ) :
    ‖cint T (fun s ↦ xG x s * newmanK T s) θ‖ ≤
      2 * Real.cos θ * (Real.exp 1 * x * (1 + Real.log x)) := by
  rw [norm_cint_newmanK hT, abs_of_nonneg hθ0]
  have hre : (circleMap 0 T θ).re ≤ 1 + 1 / Real.log x := by
    rw [circleMap_zero_re]
    have : 0 < 1 / Real.log x := by have := Real.log_pos hx; positivity
    linarith
  have h := norm_xG_le_of_re_le hx hre
  gcongr

lemma cint_sub_cint (T : ℝ) (G₁ G₂ : ℂ → ℂ) (θ : ℝ) :
    cint T (fun s ↦ G₁ s * newmanK T s) θ - cint T (fun s ↦ G₂ s * newmanK T s) θ =
      cint T (fun s ↦ (G₁ s - G₂ s) * newmanK T s) θ := by
  simp only [cint]
  ring

/-- Arc `σ ≤ Re s ≤ c₁`: the three-lines bound plus `|G(s)| ≤ e x (1 + L)`. -/
lemma norm_cint_diff_le_d (h22 : proposition_2_2) (h25 : lemma_2_5)
    (hC2 : Inputs.ZetaRightOfOne) (hRH : RiemannHypothesis) {x σ N S T : ℝ} (hx : 1 < x)
    (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hN : 1 < N) (hS : ∀ t, dirichletX N (σ - 1 / 2) t ≤ S)
    (hT : 0 < T) {θ : ℝ} (hθ1 : σ ≤ T * Real.cos θ) (hθ2 : T * Real.cos θ ≤ 1 + 1 / Real.log x) :
    ‖cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s) θ‖ ≤
      2 * Real.cos θ * (((T + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
        max (Msig N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) +
        Real.exp 1 * x * (1 + Real.log x)) := by
  have hcos0 : 0 ≤ Real.cos θ := (pos_of_mul_pos_right (by linarith) hT.le).le
  rw [norm_cint_newmanK hT, abs_of_nonneg hcos0]
  have hre1 : σ ≤ (circleMap 0 T θ).re := by rw [circleMap_zero_re]; exact hθ1
  have hre2 : (circleMap 0 T θ).re ≤ 1 + 1 / Real.log x := by rw [circleMap_zero_re]; exact hθ2
  have hnorm : ‖circleMap 0 T θ‖ ≤ T := by rw [norm_circleMap_zero, abs_of_pos hT]
  have h1 := norm_cpow_invZeta_le h22 h25 hC2 hRH hx hσ hσ1 hN hS hre1 hre2 hnorm
  have h2 := norm_xG_le_of_re_le hx hre2
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Arc `Re s ≥ c₁`: `|x^s/ζ(s) - G(s)| ≤ (2/3) x/(u - 1) + 8/3`, and
`u/(u - 1) ≤ 1 + c₁ L/u`. -/
lemma norm_cint_diff_le_a (hcount : chi_count) {x T : ℝ} (hx : 1 < x) (hT : 0 < T) {θ : ℝ}
    (hθ : 1 + 1 / Real.log x ≤ T * Real.cos θ) :
    ‖cint T (fun s ↦ ((x : ℂ) ^ s * invZeta s - xG x s) * newmanK T s) θ‖ ≤
      4 * x / (3 * T) * (1 + (1 + 1 / Real.log x) * Real.log x / (T * Real.cos θ)) +
        16 / 3 * Real.cos θ := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : 0 < 1 / Real.log x := by positivity
  have hu1 : 1 < T * Real.cos θ := by linarith
  have hcos0 : 0 < Real.cos θ := pos_of_mul_pos_right (by linarith) hT.le
  rw [norm_cint_newmanK hT, abs_of_pos hcos0]
  have hre : 1 < (circleMap 0 T θ).re := by rw [circleMap_zero_re]; exact hu1
  have hs1 : circleMap 0 T θ ≠ 1 := by
    intro h
    rw [h] at hre
    simp at hre
  rw [invZeta_of_ne hs1]
  have h := norm_xH_le hcount hx.le hre
  rw [circleMap_zero_re] at h
  have hkey : T * Real.cos θ / (T * Real.cos θ - 1) ≤
      1 + (1 + 1 / Real.log x) * Real.log x / (T * Real.cos θ) := by
    have hc : (1 + 1 / Real.log x) * Real.log x = Real.log x + 1 := by field_simp
    rw [hc]
    have hu0 : 0 < T * Real.cos θ := by linarith
    have hLu : Real.log x + 1 ≤ Real.log x * (T * Real.cos θ) := by
      have := mul_le_mul_of_nonneg_left hθ hL.le
      rw [mul_add, mul_one, mul_one_div_cancel hL.ne'] at this
      linarith
    rw [div_le_iff₀ (by linarith)]
    have h1 : (1 + (Real.log x + 1) / (T * Real.cos θ)) * (T * Real.cos θ - 1) =
        T * Real.cos θ - 1 + (Real.log x + 1) * (T * Real.cos θ - 1) / (T * Real.cos θ) := by
      field_simp
    have h2 : 1 ≤ (Real.log x + 1) * (T * Real.cos θ - 1) / (T * Real.cos θ) := by
      rw [le_div_iff₀ hu0]
      nlinarith
    linarith
  have hx0 : 0 ≤ x := by linarith
  calc 2 * Real.cos θ * ‖(x : ℂ) ^ circleMap 0 T θ * (riemannZeta (circleMap 0 T θ))⁻¹ -
        xG x (circleMap 0 T θ)‖
      ≤ 2 * Real.cos θ * (2 / 3 * x / (T * Real.cos θ - 1) + 8 / 3) := by gcongr
    _ = 4 * x / (3 * T) * (T * Real.cos θ / (T * Real.cos θ - 1)) + 16 / 3 * Real.cos θ := by
        field_simp
        ring
    _ ≤ 4 * x / (3 * T) * (1 + (1 + 1 / Real.log x) * Real.log x / (T * Real.cos θ)) +
        16 / 3 * Real.cos θ := by gcongr

/-! ## The bounds on the chord `Re s = σ` -/

lemma ne_one_of_re_lt_one {σ t : ℝ} (hσ1 : σ < 1) : (σ : ℂ) + t * I ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- Chord, `|t| ≤ t₀`: `|1/ζ| ≤ Z₀` (Lemma 2.5) and `|K(s)| ≤ 1/|s| + |s|/T²`. -/
lemma norm_chord_le_small (h25 : lemma_2_5) (hRH : RiemannHypothesis) {x σ T : ℝ} (hx : 0 < x)
    (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hT : 0 < T) {t : ℝ} (ht : |t| ≤ Real.exp 2) :
    ‖I * ((x : ℂ) ^ ((σ : ℂ) + t * I) * invZeta (σ + t * I) * newmanK T (σ + t * I))‖ ≤
      x ^ σ * (16.34 * (1 / Real.sqrt (σ ^ 2 + t ^ 2) +
        Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2)) := by
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, invZeta_of_ne (ne_one_of_re_lt_one hσ1),
    norm_inv]
  have hz := h25 hRH σ t hσ hσ1.le ht (Or.inl hσ1)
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

lemma norm_riemannZeta_neg (σ t : ℝ) :
    ‖riemannZeta (σ + ((-t : ℝ) : ℂ) * I)‖ = ‖riemannZeta (σ + t * I)‖ := by
  have : (σ : ℂ) + ((-t : ℝ) : ℂ) * I = (starRingEnd ℂ) ((σ : ℂ) + t * I) := by
    apply Complex.ext <;> simp
  rw [this, riemannZeta_conj, Complex.norm_conj]

/-- `|1/s + s/T²| ≤ ((T + σ)² - t²)/(T² |t|)` for `s = σ + it`, `σ ≥ 0`, `0 < |t| ≤ T`. -/
lemma norm_newmanK_le {σ T t : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T) (ht0 : t ≠ 0) (htT : |t| ≤ T) :
    ‖newmanK T (σ + t * I)‖ ≤ ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * |t|) := by
  have hs0 : (σ : ℂ) + t * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact ht0 this
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have heq : newmanK T (σ + t * I) =
      ((T : ℂ) ^ 2 + ((σ : ℂ) + t * I) ^ 2) / ((T : ℂ) ^ 2 * ((σ : ℂ) + t * I)) := by
    unfold newmanK
    field_simp
  have ht2 : t ^ 2 ≤ T ^ 2 := by
    have : |t| ^ 2 ≤ T ^ 2 := by gcongr
    rwa [sq_abs] at this
  have hR : 0 ≤ (T + σ) ^ 2 - t ^ 2 := by nlinarith
  have hnum : ‖(T : ℂ) ^ 2 + ((σ : ℂ) + t * I) ^ 2‖ ≤ (T + σ) ^ 2 - t ^ 2 := by
    have hsq : ‖(T : ℂ) ^ 2 + ((σ : ℂ) + t * I) ^ 2‖ ^ 2 =
        (T ^ 2 + σ ^ 2 - t ^ 2) ^ 2 + (2 * σ * t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
      ring
    have h1 : 0 ≤ σ * (T + σ) * (T ^ 2 - t ^ 2) :=
      mul_nonneg (mul_nonneg hσ (by linarith)) (by linarith)
    have h2 : 0 ≤ σ * T * σ ^ 2 := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
    rw [hsq]
    nlinarith
  have hden : |t| ≤ ‖(σ : ℂ) + t * I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + t * I)
    simpa using this
  have htpos : 0 < |t| := abs_pos.2 ht0
  rw [heq, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  apply div_le_div₀ hR hnum (by positivity)
  gcongr

/-- Chord, `0 < |t| ≤ T`. -/
lemma norm_chord_le_large {x σ T : ℝ} (hx : 0 < x) (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hT : 0 < T)
    {t : ℝ} (ht0 : t ≠ 0) (htT : |t| ≤ T) :
    ‖I * ((x : ℂ) ^ ((σ : ℂ) + t * I) * invZeta (σ + t * I) * newmanK T (σ + t * I))‖ ≤
      x ^ σ * (((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * |t|) / ‖riemannZeta (σ + |t| * I)‖) := by
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, invZeta_of_ne (ne_one_of_re_lt_one hσ1),
    norm_inv]
  have hz : ‖riemannZeta (σ + t * I)‖ = ‖riemannZeta (σ + |t| * I)‖ := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]
      exact (norm_riemannZeta_neg σ t).symm
  rw [hz]
  have hK := norm_newmanK_le (σ := σ) (by linarith) hT ht0 htT
  calc x ^ σ * ‖riemannZeta (σ + |t| * I)‖⁻¹ * ‖newmanK T (σ + t * I)‖
      ≤ x ^ σ * ‖riemannZeta (σ + |t| * I)‖⁻¹ * (((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * |t|)) := by
        gcongr
    _ = _ := by rw [div_eq_mul_inv _ ‖riemannZeta _‖]; ring

lemma continuousOn_chord_bound (hRH : RiemannHypothesis) {σ T a b : ℝ} (hσ : 1 / 2 < σ)
    (hσ1 : σ < 1) (hT : 0 < T) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) / ‖riemannZeta (σ + t * I)‖)
      (Icc a b) := by
  have hz : ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0 := fun t ↦
    riemannZeta_ne_zero_of_RH hRH (by simp; linarith)
  have hcont : Continuous (fun t : ℝ ↦ riemannZeta (σ + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ : ℂ) + t * I)
      (differentiableAt_riemannZeta (ne_one_of_re_lt_one hσ1)).continuousAt (by fun_prop)
  apply ContinuousOn.div
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have : 0 < t := lt_of_lt_of_le ha ht.1
    positivity
  · exact hcont.norm.continuousOn
  · intro t _
    exact norm_ne_zero_iff.2 (hz t)

/-! ## The integrals of the majorants -/

lemma integral_bound_b (x T : ℝ) :
    ∫ θ in (π / 2)..π, (4 / 3 * (x / T) - 16 / 3 * Real.cos θ) = 2 * π / 3 * (x / T) + 16 / 3 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((Real.continuous_cos.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_pi_div_two,
    smul_eq_mul]
  ring

lemma integral_two_cos_mul (a b E : ℝ) :
    ∫ θ in a..b, 2 * Real.cos θ * E = 2 * E * (Real.sin b - Real.sin a) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_cos]
  ring

lemma cos_pos_of_mem {θ₁ θ : ℝ} (hθ₁ : θ₁ < π / 2) (hθ : θ ∈ uIcc 0 θ₁) (hθ₁0 : 0 ≤ θ₁) :
    0 < Real.cos θ := by
  rw [uIcc_of_le hθ₁0] at hθ
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]

lemma intervalIntegrable_bound_a {x T c θ₁ : ℝ} (hT : 0 < T) (hθ₁ : θ₁ < π / 2)
    (hθ₁0 : 0 ≤ θ₁) :
    IntervalIntegrable (fun θ ↦ 4 * x / (3 * T) * (1 + c / (T * Real.cos θ)) +
      16 / 3 * Real.cos θ) volume 0 θ₁ := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.add
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro θ hθ
    exact (mul_pos hT (cos_pos_of_mem hθ₁ hθ hθ₁0)).ne'
  · fun_prop

lemma integral_bound_a {x T c θ₁ : ℝ} (hT : 0 < T) (hθ₁ : θ₁ < π / 2) (hθ₁0 : 0 ≤ θ₁) :
    ∫ θ in (0 : ℝ)..θ₁, (4 * x / (3 * T) * (1 + c / (T * Real.cos θ)) + 16 / 3 * Real.cos θ) =
      4 * x / (3 * T) * (θ₁ + c / T * (Real.log (1 + Real.sin θ₁) - Real.log (Real.cos θ₁))) +
        16 / 3 * Real.sin θ₁ := by
  have hsin : ∀ θ ∈ uIcc 0 θ₁, 0 < 1 + Real.sin θ := by
    intro θ hθ
    rw [uIcc_of_le hθ₁0] at hθ
    have := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    linarith
  have hderiv : ∀ θ ∈ uIcc 0 θ₁, HasDerivAt (fun θ ↦ 4 * x / (3 * T) *
      (θ + c / T * (Real.log (1 + Real.sin θ) - Real.log (Real.cos θ))) + 16 / 3 * Real.sin θ)
      (4 * x / (3 * T) * (1 + c / (T * Real.cos θ)) + 16 / 3 * Real.cos θ) θ := by
    intro θ hθ
    have hc0 := (cos_pos_of_mem hθ₁ hθ hθ₁0).ne'
    have hs0 := (hsin θ hθ).ne'
    have h1 : HasDerivAt (fun θ ↦ Real.log (1 + Real.sin θ)) (Real.cos θ / (1 + Real.sin θ)) θ :=
      ((Real.hasDerivAt_sin θ).const_add 1).log hs0
    have h2 : HasDerivAt (fun θ ↦ Real.log (Real.cos θ)) (-Real.sin θ / Real.cos θ) θ :=
      (Real.hasDerivAt_cos θ).log hc0
    have h3 := (((hasDerivAt_id θ).add ((h1.sub h2).const_mul (c / T))).const_mul
      (4 * x / (3 * T))).add ((Real.hasDerivAt_sin θ).const_mul (16 / 3))
    refine h3.congr_deriv ?_
    have key : Real.cos θ / (1 + Real.sin θ) - -Real.sin θ / Real.cos θ = 1 / Real.cos θ := by
      field_simp
      linear_combination Real.sin_sq_add_cos_sq θ
    rw [key]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_bound_a hT hθ₁ hθ₁0)]
  simp

lemma integral_bound_e1 {σ C : ℝ} (hσ : 0 < σ) (t₀ : ℝ) :
    ∫ t in (0 : ℝ)..t₀, (1 / Real.sqrt (σ ^ 2 + t ^ 2) + C) = Real.arsinh (t₀ / σ) + C * t₀ := by
  have hpos : ∀ t : ℝ, 0 < Real.sqrt (σ ^ 2 + t ^ 2) := fun t ↦ Real.sqrt_pos.2 (by positivity)
  have hderiv : ∀ t ∈ uIcc 0 t₀, HasDerivAt (fun t ↦ Real.arsinh (t / σ) + C * t)
      (1 / Real.sqrt (σ ^ 2 + t ^ 2) + C) t := by
    intro t _
    have h1 := (Real.hasDerivAt_arsinh (t / σ)).comp t ((hasDerivAt_id t).div_const σ)
    have h2 := (hasDerivAt_id t).const_mul C
    refine (h1.add h2).congr_deriv ?_
    have hkey : σ * Real.sqrt (1 + (t / σ) ^ 2) = Real.sqrt (σ ^ 2 + t ^ 2) := by
      rw [show σ ^ 2 + t ^ 2 = σ ^ 2 * (1 + (t / σ) ^ 2) by field_simp,
        Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
    have hq : 0 < Real.sqrt (1 + (t / σ) ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [← hkey]
    simp only [mul_one]
    field_simp
  have hint : IntervalIntegrable (fun t ↦ 1 / Real.sqrt (σ ^ 2 + t ^ 2) + C) volume 0 t₀ := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.div (by fun_prop) fun t ↦ (hpos t).ne').add continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-! ## Assembling the contour estimate -/

lemma norm_combo_le (P1 P2 Q1 Q2 R1 R2 U1 U2 V1 V2 W1 W2 : ℂ) :
    ‖P1 + (Q1 + ((W1 + (V1 + 0 + V2) + W2) - (R1 + (U1 + 0 + U2) + R2)) + Q2) + P2‖ ≤
      (‖P1‖ + ‖P2‖) + (‖Q1‖ + ‖Q2‖) + (‖R1‖ + ‖R2‖) + (‖U1‖ + ‖U2‖) + (‖V1‖ + ‖V2‖) +
        (‖W1‖ + ‖W2‖) := by
  have h : P1 + (Q1 + ((W1 + (V1 + 0 + V2) + W2) - (R1 + (U1 + 0 + U2) + R2)) + Q2) + P2 =
      ∑ i : Fin 12, ![P1, P2, Q1, Q2, -R1, -R2, -U1, -U2, V1, V2, W1, W2] i := by
    simp [Fin.sum_univ_succ]
    ring
  rw [h]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [Fin.sum_univ_succ, norm_neg]
  ring

/-- The contour estimate: `2π|M(x)|` is at most twice the sum of the integrals of the majorants
over `[π/2, π]`, `[θ_σ, π/2]`, `[θ₁, θ_σ]`, `[0, θ₁]` (arcs) and `[0, t₀]`, `[t₀, t₁]` (chord). -/
lemma mertens_le_integrals (h22 : proposition_2_2) (h25 : lemma_2_5)
    (hC2 : Inputs.ZetaRightOfOne) (hcount : chi_count) (hRH : RiemannHypothesis)
    {x σ T N S : ℝ} (hx : 1 < x) (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hN : 1 < N)
    (hS : ∀ t, dirichletX N (σ - 1 / 2) t ≤ S) (hc₁T : 1 + 1 / Real.log x < T)
    {θ₁ θσ t₁ : ℝ} (hθ₁ : θ₁ = Real.arccos ((1 + 1 / Real.log x) / T))
    (hθσ : θσ = Real.arccos (σ / T)) (ht₁ : t₁ = T * Real.sin θσ) (ht₀₁ : Real.exp 2 ≤ t₁) :
    2 * π * |mertens x| ≤
      2 * (∫ θ in (π / 2)..π, (4 / 3 * (x / T) - 16 / 3 * Real.cos θ)) +
      2 * (∫ θ in θσ..(π / 2), 2 * Real.cos θ * (Real.exp 1 * x * (1 + Real.log x))) +
      2 * (∫ θ in θ₁..θσ, 2 * Real.cos θ * (((T + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
        max (Msig N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) +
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
  have hinvZ : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ invZeta s := fun s hs ↦
    (differentiableOn_invZeta hRH).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hFd : DifferentiableOn ℂ F {s | 1 / 2 < s.re} := by
    intro s hs
    have hs' : (1 : ℝ) / 2 < s.re := hs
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
  have hchord := arc_eq_chord (a := 1 / 2) (σ := σ) (T := T) (F := F) (by norm_num) hσ hσT hFd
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
    (g := fun θ ↦ 2 * Real.cos θ * (((T + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
        max (Msig N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) +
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
      refine ⟨norm_cint_diff_le_d h22 h25 hC2 hRH hx hσ hσ1 hN hS hT h1 h2, ?_⟩
      have := norm_cint_diff_le_d h22 h25 hC2 hRH hx hσ hσ1 hN hS hT (θ := -θ)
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
      refine ⟨norm_chord_le_small h25 hRH hx0 hσ hσ1 hT h1, ?_⟩
      have := norm_chord_le_small h25 hRH hx0 hσ hσ1 hT (t := -t) (by rw [abs_neg]; exact h1)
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
      have h2 := norm_chord_le_large hx0 hσ hσ1 hT htpos.ne' h1
      rw [abs_of_pos htpos] at h2
      refine ⟨h2, ?_⟩
      have h3 := norm_chord_le_large hx0 hσ hσ1 hT (t := -t) (neg_ne_zero.2 htpos.ne')
        (by rw [abs_neg]; exact h1)
      rwa [abs_neg, abs_of_pos htpos, neg_sq] at h3)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht₀₁]
      exact continuousOn_const.mul (continuousOn_chord_bound hRH hσ hσ1 hT (Real.exp_pos 2)))
  -- conclusion
  have hnorm : ‖2 * π * I * (mertens x : ℂ)‖ = 2 * π * |mertens x| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hπ, Complex.norm_ofNat]
    ring
  rw [← hnorm, ← hNewman]
  refine (norm_combo_le _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith

/-! ## The final arithmetic -/

/-- Arcs `Re s ≤ 0` and `Re s ≥ c₁`. -/
lemma block1_le {x T θ₁ cL ℓ lam s : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hθ₁ : θ₁ ≤ π / 2)
    (hcL : 0 ≤ cL) (hℓ : ℓ ≤ lam) (hs : s ≤ 1) :
    2 * (2 * π / 3 * (x / T) + 16 / 3) + 2 * (4 * x / (3 * T) * (θ₁ + cL / T * ℓ) + 16 / 3 * s) ≤
      2 * π * (4 * x / (3 * T) * (1 + cL * lam / (π * T))) + 2 * π * (32 / (3 * π)) := by
  have hπ := Real.pi_pos
  have hu : 0 ≤ 4 * x / (3 * T) := by positivity
  have hv : 0 ≤ cL / T := by positivity
  have hA : θ₁ + cL / T * ℓ ≤ π / 2 + cL / T * lam := by
    have := mul_le_mul_of_nonneg_left hℓ hv
    linarith
  have hB := mul_le_mul_of_nonneg_left hA hu
  have hC : 2 * π * (4 * x / (3 * T) * (1 + cL * lam / (π * T))) =
      2 * π * (4 * x / (3 * T)) + 2 * (4 * x / (3 * T) * (cL / T * lam)) := by
    field_simp
  have hD : 2 * (2 * π / 3 * (x / T)) + 2 * (4 * x / (3 * T) * (π / 2)) =
      2 * π * (4 * x / (3 * T)) := by ring
  have hF : 2 * π * (32 / (3 * π)) = 64 / 3 := by field_simp; ring
  rw [hC, hF]
  nlinarith

/-- Arc `0 ≤ Re s ≤ σ`. -/
lemma block2_le {e x L σ T s : ℝ} (hE : 0 ≤ e * x * (1 + L)) (hT : 0 < T)
    (hs : 1 - s ≤ σ ^ 2 / T ^ 2) :
    2 * (2 * (e * x * (1 + L)) * (1 - s)) ≤ 2 * π * (e * σ ^ 2 * ((1 + L) * x / T ^ 2)) := by
  have hπ := Real.pi_gt_three
  have h1 := mul_le_mul_of_nonneg_left hs hE
  have h2 : 0 ≤ e * x * (1 + L) * (σ ^ 2 / T ^ 2) := mul_nonneg hE (by positivity)
  have h3 : 2 * π * (e * σ ^ 2 * ((1 + L) * x / T ^ 2)) =
      2 * π * (e * x * (1 + L) * (σ ^ 2 / T ^ 2)) := by ring
  rw [h3]
  nlinarith

/-- Arc `σ ≤ Re s ≤ c₁`. -/
lemma block3_le {e x L A Bm c σ T p q sq : ℝ} (hAB : 0 ≤ A * Bm) (hE : 0 ≤ e * x * (1 + L))
    (hsq : sq = q) (hq : 0 < q) (hT : 0 < T) (hdiff : p - q ≤ c * (c - σ) / (T ^ 2 * q)) :
    2 * (2 * (A * Bm + e * x * (1 + L)) * (p - q)) ≤
      2 * π * (e * (2 * c * (c - σ) / (π * sq)) * ((1 + L) * x / T ^ 2)) +
      2 * π * (2 * c * (c - σ) / (π * sq) / T ^ 2 * A * Bm) := by
  have hπ := Real.pi_pos
  subst hsq
  have hB0 : 0 ≤ A * Bm + e * x * (1 + L) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hdiff hB0
  have h2 : 2 * π * (e * (2 * c * (c - σ) / (π * sq)) * ((1 + L) * x / T ^ 2)) +
      2 * π * (2 * c * (c - σ) / (π * sq) / T ^ 2 * A * Bm) =
      4 * ((A * Bm + e * x * (1 + L)) * (c * (c - σ) / (T ^ 2 * sq))) := by
    field_simp
    ring
  rw [h2]
  linarith

/-- The chord. -/
lemma block4_le {X A R T E I₁ I₂ : ℝ} (hI : I₁ ≤ X * I₂) :
    2 * (X * (16.34 * (A + R / T ^ 2 * E))) + 2 * I₁ ≤
      2 * π * (X / π * (16.34 * A + 16.34 * E * R / T ^ 2 + I₂)) := by
  have hπ := Real.pi_pos
  have h1 : 2 * π * (X / π * (16.34 * A + 16.34 * E * R / T ^ 2 + I₂)) =
      2 * (X * (16.34 * (A + R / T ^ 2 * E))) + 2 * (X * I₂) := by
    field_simp
  rw [h1]
  linarith

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1**, from Proposition 2.2, Lemma 2.5 and C2. -/
theorem proof_lemma_4_1 (h22 : proposition_2_2) (h25 : lemma_2_5)
    (hC2 : Inputs.ZetaRightOfOne) : lemma_4_1 := by
  have hcount := proof_chi_count
  intro hRH x σ T N S hx hσ hσ' hT hN hS
  dsimp only
  have hx1 : 1 < x := exp_one_lt_of hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hL : 0 < Real.log x := by linarith
  have hσ1 : σ < 1 := by linarith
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
      nlinarith only [h1, h2, h3, h4, hσ', hσ0]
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
    exact continuousOn_chord_bound hRH hσ hσ1 hT0 (Real.exp_pos 2)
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
  have hAB : 0 ≤ ((T + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
      max (max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
        Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) + S)) * x ^ σ)
        (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) := by
    apply mul_nonneg (by positivity)
    exact le_trans (by positivity) (le_max_right _ _)
  have hblock3 := block3_le (e := Real.exp 1) (x := x) (L := Real.log x) hAB (by positivity)
    hsqrt hsθ₁0 hT0 hdiff
  have hblock4 := block4_le (A := Real.arsinh (Real.exp 2 / σ))
    (R := Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2)) (T := T) (E := Real.exp 2) hIe2
  -- the contour estimate
  have hmain := mertens_le_integrals h22 h25 hC2 hcount hRH (N := N) (S := S) hx1 hσ hσ1 hN hS
    hc₁T hθ₁ hθσ ht₁ ht₀₁
  rw [Msig, integral_bound_b, integral_two_cos_mul, integral_two_cos_mul,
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
          ((T + 2 * π) / (2 * π)) ^ kappa N (σ - 1 / 2) *
          max (max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappa N (σ - 1 / 2) *
            Real.exp (remainderR N (σ - 1 / 2) (Real.exp 2) + S)) * x ^ σ)
            (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x))) +
      2 * π * (x ^ σ / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T ^ 2 +
        ∫ t in (Real.exp 2)..(T + σ), ((T + σ) ^ 2 - t ^ 2) / (T ^ 2 * t) /
          ‖riemannZeta (σ + t * I)‖))) ?_ (le_of_eq ?_))
  · linarith only [hblock1, hblock2, hblock3, hblock4]
  · ring

end MertensNote
