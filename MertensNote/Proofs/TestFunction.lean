/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Inputs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Support

/-!
# Lipschitz test functions for the explicit formula (E3)

Copies of `WeilExplicitFormula.abs_exp_sub_exp_le`, `eVariationOn_univ_le_of_eq_zero`,
`MonotoneOn.eVariationOn_le_of_mapsTo` and `IsTestFunction.of_lipschitzWith` from this
repository's `WeilExplicitFormula` library, for the node's form `Inputs.IsTestFunctionNode`. That
library cannot be imported here: its `eVariationOn_smul_le` clashes with Mathlib's, in
`Mathlib.Analysis.BoundedVariation`.
-/

open Real MeasureTheory Filter Topology Set

namespace MertensNote

/-- A monotone function with values in `[m, M]` has variation at most `M - m` on any set. -/
theorem monotoneOn_eVariationOn_le {f : ℝ → ℝ} {s : Set ℝ} (hf : MonotoneOn f s)
    {m M : ℝ} (hm : ∀ x ∈ s, m ≤ f x) (hM : ∀ x ∈ s, f x ≤ M) :
    eVariationOn f s ≤ ENNReal.ofReal (M - m) := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc
    (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) =
        ∑ i ∈ Finset.range n, ENNReal.ofReal (f (u (i + 1)) - f (u i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, Real.dist_eq, abs_of_nonneg]
      exact sub_nonneg_of_le (hf (us i) (us (i + 1)) (hu (Nat.le_succ _)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (f (u (i + 1)) - f (u i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i _
      exact sub_nonneg_of_le (hf (us i) (us (i + 1)) (hu (Nat.le_succ _)))
    _ = ENNReal.ofReal (f (u n) - f (u 0)) := by rw [Finset.sum_range_sub fun i ↦ f (u i)]
    _ ≤ ENNReal.ofReal (M - m) :=
      ENNReal.ofReal_le_ofReal (sub_le_sub (hM _ (us n)) (hm _ (us 0)))


theorem abs_exp_sub_exp_le {u v c : ℝ} (hu : u ≤ c) (hv : v ≤ c) :
    |Real.exp u - Real.exp v| ≤ Real.exp c * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]
    exact this hv hu (not_le.1 huv).le
  rw [abs_of_nonpos (by linarith [Real.exp_le_exp.2 huv]), abs_of_nonpos (by linarith)]
  have h1 : 1 - Real.exp (u - v) ≤ v - u := by linarith [Real.add_one_le_exp (u - v)]
  have h2 : Real.exp u = Real.exp v * Real.exp (u - v) := by rw [← Real.exp_add]; ring_nf
  calc -(Real.exp u - Real.exp v) = Real.exp v * (1 - Real.exp (u - v)) := by rw [h2]; ring
    _ ≤ Real.exp v * (v - u) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
    _ ≤ Real.exp c * (v - u) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hv) (by linarith)
    _ = Real.exp c * -(u - v) := by ring

/-- A function vanishing for `|x| ≥ R` has the same variation on `ℝ` as on `[-R, R]`. -/
theorem eVariationOn_univ_le_of_eq_zero {G : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ x, R ≤ |x| → G x = 0) : eVariationOn G univ ≤ eVariationOn G (Icc (-R) R) := by
  set φ : ℝ → ℝ := fun x ↦ max (-R) (min R x) with hφ
  have hGφ : G ∘ φ = G := by
    funext x
    simp only [Function.comp, hφ]
    rcases le_total x (-R) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h,
        hG (-R) (by rw [abs_neg, abs_of_nonneg hR]),
        hG x (by rw [abs_of_nonpos (by linarith)]; linarith)]
    · rcases le_total x R with h' | h'
      · rw [min_eq_right h', max_eq_right h]
      · rw [min_eq_left h', max_eq_right (by linarith), hG R (by rw [abs_of_nonneg hR]),
          hG x (by rw [abs_of_nonneg (by linarith)]; linarith)]
  calc eVariationOn G univ = eVariationOn (G ∘ φ) univ := by rw [hGφ]
    _ ≤ eVariationOn G (Icc (-R) R) :=
        eVariationOn.comp_le_of_monotoneOn G φ
          (fun x _ y _ hxy ↦ max_le_max le_rfl (min_le_min le_rfl hxy))
          (fun x _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)

/-- Continuous, Lipschitz, compactly supported functions satisfy the hypotheses of E3 for every
`δ₀ > 0`. A copy of `WeilExplicitFormula.IsTestFunction.of_lipschitzWith`, for the node's form. -/
theorem isTestFunctionNode_of_lipschitzWith {F : ℝ → ℂ} {δ₀ : ℝ} {K : NNReal}
    (hL : LipschitzWith K F) (hc : HasCompactSupport F) (hδ₀ : 0 < δ₀) :
    Inputs.IsTestFunctionNode F δ₀ := by
  set a := (1 + 2 * δ₀) * π with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨R, hR0, hR⟩ := hc.exists_pos_le_norm
  have hR' : ∀ x : ℝ, R ≤ |x| → F x = 0 := fun x hx ↦ hR x (by rwa [Real.norm_eq_abs])
  obtain ⟨M, hM⟩ := hL.continuous.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hWc : Continuous fun x ↦ (Real.exp (a * |x|) : ℂ) * F x :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul hL.continuous
  refine ⟨hδ₀, hWc.integrable_of_hasCompactSupport hc.mul_left, ?_, ?_, ?_⟩
  · -- bounded variation
    set C : ℝ := Real.exp (a * R) * K + M * (a * Real.exp (a * R)) with hC
    have hC0 : 0 ≤ C := by positivity
    have hlip : LipschitzOnWith C.toNNReal (fun x ↦ (Real.exp (a * |x|) : ℂ) * F x)
        (Icc (-R) R) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.coe_toNNReal _ hC0]
      have hxR : |x| ≤ R := abs_le.2 hx
      have hyR : |y| ≤ R := abs_le.2 hy
      have he : |Real.exp (a * |x|) - Real.exp (a * |y|)| ≤ a * Real.exp (a * R) * |x - y| := by
        calc |Real.exp (a * |x|) - Real.exp (a * |y|)|
            ≤ Real.exp (a * R) * abs (a * |x| - a * |y|) :=
              abs_exp_sub_exp_le (mul_le_mul_of_nonneg_left hxR ha0)
                (mul_le_mul_of_nonneg_left hyR ha0)
          _ = Real.exp (a * R) * (a * abs (|x| - |y|)) := by
              rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
          _ ≤ Real.exp (a * R) * (a * |x - y|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x y) ha0)
                (Real.exp_pos _).le
          _ = a * Real.exp (a * R) * |x - y| := by ring
      have hex : Real.exp (a * |x|) ≤ Real.exp (a * R) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxR ha0)
      have hFL : ‖F x - F y‖ ≤ K * |x - y| := by
        have := hL.norm_sub_le x y
        rwa [Real.norm_eq_abs] at this
      rw [dist_eq_norm, Real.dist_eq]
      calc ‖(Real.exp (a * |x|) : ℂ) * F x - (Real.exp (a * |y|) : ℂ) * F y‖
          = ‖(Real.exp (a * |x|) : ℂ) * (F x - F y) +
              ((Real.exp (a * |x|) - Real.exp (a * |y|) : ℝ) : ℂ) * F y‖ := by
            congr 1
            push_cast
            ring
        _ ≤ Real.exp (a * |x|) * ‖F x - F y‖ +
              |Real.exp (a * |x|) - Real.exp (a * |y|)| * ‖F y‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (a * R) * (K * |x - y|) + (a * Real.exp (a * R) * |x - y|) * M := by
            gcongr
            exact hM y
        _ = C * |x - y| := by rw [hC]; ring
    have h2 := hlip.comp_eVariationOn_le (g := id) (s := Icc (-R) R) (mapsTo_id _)
    have h3 : eVariationOn (id : ℝ → ℝ) (Icc (-R) R) ≤ ENNReal.ofReal (R - -R) :=
      monotoneOn_eVariationOn_le monotoneOn_id (fun x hx ↦ hx.1) (fun x hx ↦ hx.2)
    have hvar := eVariationOn_univ_le_of_eq_zero (G := fun x ↦ (Real.exp (a * |x|) : ℂ) * F x)
      hR0.le (fun x hx ↦ by simp only [hR' x hx, mul_zero])
    unfold BoundedVariationOn
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (hvar.trans (h2.trans (by gcongr)))
  · -- normalized
    intro x
    have h := hL.continuous.tendsto x
    rw [leftLim_eq_of_tendsto (h.mono_left nhdsWithin_le_nhds),
      rightLim_eq_of_tendsto (h.mono_left nhdsWithin_le_nhds)]
    ring
  · -- `F(x) + F(-x) - 2F(0) = O(x)`
    refine Asymptotics.IsBigO.of_bound (2 * K) (Eventually.of_forall fun x ↦ ?_)
    have h1 := hL.norm_sub_le x 0
    have h2 := hL.norm_sub_le (-x) 0
    calc ‖F x + F (-x) - 2 * F 0‖ = ‖(F x - F 0) + (F (-x) - F 0)‖ := by congr 1; ring
      _ ≤ ‖F x - F 0‖ + ‖F (-x) - F 0‖ := norm_add_le _ _
      _ ≤ K * ‖x - 0‖ + K * ‖-x - 0‖ := add_le_add h1 h2
      _ = 2 * K * ‖x‖ := by rw [sub_zero, sub_zero, norm_neg]; ring

end MertensNote
