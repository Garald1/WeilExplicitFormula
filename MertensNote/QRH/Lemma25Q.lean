/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Lemma25
import MertensNote.QRH.Statement

/-!
# Lemma 2.5 under QRH(7/8)

`|ζ(σ + it)| ≥ 50/817 = 1/16.34` for `7/8 < σ ≤ 1`, `|t| ≤ e²`, `σ + it ≠ 1`, under QRH(7/8). The
proof is that of `lemma_2_5_holds` (`MertensNote/Proofs/Lemma25.lean`) on the rectangle
`(7/8, 1) × (-7.39, 7.39)`: under QRH(7/8), `1/ζ` is holomorphic inside, and by the maximum modulus
principle it is enough to bound `|ζ|` from below on the boundary. The right side and the top are
the segments already checked there (`σ = 1`, and `t = 7.39` for `1/2 ≤ σ ≤ 1`); the left side,
`σ = 7/8`, `0 ≤ t ≤ 7.39`, is checked here by interval arithmetic, with 14 boxes, evaluated by the
kernel. As before, the absence of zeros on that segment is part of what the check proves. (The note
proves this lemma under QRH(θ) from (2.4) and the classical values of `∑_ρ Re(1/ρ)`; the check by
interval arithmetic is the route used in Lean for Lemma 2.5.)
-/

namespace MertensNote

namespace QRH

open ZetaLean ZetaLean.ComplexInterval MertensNote.ZetaBox MertensNote.Lemma25 Complex
  ComplexConjugate Filter Topology Set

set_option maxRecDepth 100000 in
/-- `σ = 7/8`, `0 ≤ t ≤ 7.39`. -/
theorem cert_left78 : checkSeg (vbox (7 / 8)) 0 (739 / 100)
    [739/6400, 739/3200, 2217/6400, 739/1280, 6651/6400, 2217/1600, 5173/3200, 12563/6400,
      8129/3200, 2217/640, 28821/6400, 36211/6400, 45079/6400] = true := by
  decide +kernel

theorem zeta_lower_left78 {z : ℂ} (hre : z.re = 7 / 8) (h0 : 0 ≤ z.im) (h1 : z.im ≤ 739 / 100) :
    50 / 817 ≤ ‖riemannZeta z‖ := by
  have h := checkSeg_sound (vbox (7 / 8)) (fun x => (((7 / 8 : ℚ) : ℝ) : ℂ) + x * I)
    (fun a c x h1 h2 => vbox_contains _ a c x h1 h2) _ 0 (739 / 100) cert_left78 z.im
    (by push_cast; linarith) (by push_cast; linarith)
  have e : (((7 / 8 : ℚ) : ℝ) : ℂ) + z.im * I = z := by
    apply Complex.ext <;> simp [hre]
  rw [e] at h
  exact zeta_lower_of_P (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    (by rw [abs_of_nonneg h0]; exact h1) h.1 h.2

/-- `|ζ| ≥ 50/817` on the upper half of the boundary of the rectangle, except at the pole. -/
theorem zeta_lower_boundary_upper78 {z : ℂ} (hz1 : z ≠ 1) (h0 : 0 ≤ z.im)
    (hz : (z.re = 7 / 8 ∧ z.im ≤ 739 / 100) ∨ (z.re = 1 ∧ z.im ≤ 739 / 100) ∨
      (7 / 8 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 739 / 100)) : 50 / 817 ≤ ‖riemannZeta z‖ := by
  rcases hz with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre1, hre2, him⟩
  · exact zeta_lower_left78 hre h0 him
  · have hne : z.im ≠ 0 := by
      intro h; apply hz1; apply Complex.ext <;> simp [hre, h]
    rcases le_or_gt (1 / 4) z.im with h4 | h4
    · exact zeta_lower_right hre h4 him
    · exact zeta_lower_near_one hre hne (by rw [abs_of_nonneg h0]; exact h4.le)
  · exact zeta_lower_top him (by linarith) hre2

/-- `|ζ| ≥ 50/817` on the boundary of the rectangle, except at the pole. -/
theorem zeta_lower_boundary78 {z : ℂ} (hz1 : z ≠ 1)
    (hz : (z.re = 7 / 8 ∧ |z.im| ≤ 739 / 100) ∨ (z.re = 1 ∧ |z.im| ≤ 739 / 100) ∨
      (7 / 8 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| = 739 / 100)) : 50 / 817 ≤ ‖riemannZeta z‖ := by
  rcases le_total 0 z.im with h0 | h0
  · rw [abs_of_nonneg h0] at hz
    exact zeta_lower_boundary_upper78 hz1 h0 hz
  · rw [abs_of_nonpos h0] at hz
    have h' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    have hc1 : conj z ≠ 1 := by
      intro h; apply hz1; rw [← Complex.conj_conj z, h, map_one]
    have := zeta_lower_boundary_upper78 hc1 h' (by
      simp only [Complex.conj_re, Complex.conj_im]
      exact hz)
    rwa [riemannZeta_conj, Complex.norm_conj] at this

/-! ### The maximum modulus principle -/

/-- The open rectangle `(7/8, 1) × (-7.39, 7.39)`. -/
def rect78 : Set ℂ := Ioo (7 / 8 : ℝ) 1 ×ℂ Ioo (-(739 / 100 : ℝ)) (739 / 100)

theorem closure_rect78 :
    closure rect78 = Icc (7 / 8 : ℝ) 1 ×ℂ Icc (-(739 / 100 : ℝ)) (739 / 100) := by
  rw [rect78, closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]

theorem frontier_rect78 :
    frontier rect78 = Icc (7 / 8 : ℝ) 1 ×ℂ {-(739 / 100 : ℝ), 739 / 100} ∪
      {7 / 8, 1} ×ℂ Icc (-(739 / 100 : ℝ)) (739 / 100) := by
  rw [rect78, frontier_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    frontier_Ioo (by norm_num), frontier_Ioo (by norm_num)]

theorem norm_invZeta_le78 (hQ : QuasiRH (7 / 8)) {z : ℂ} (hz : z ∈ closure rect78) :
    ‖Lemma25.invZeta z‖ ≤ 817 / 50 := by
  have hnz : ∀ w ∈ closure rect78, w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hw hw1
    rw [closure_rect78, Complex.mem_reProdIm] at hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    rcases eq_or_lt_of_le h1 with h | h
    · have := zeta_lower_boundary78 hw1 (Or.inl ⟨h.symm, abs_le.mpr ⟨h3, h4⟩⟩)
      intro h0
      rw [h0, norm_zero] at this
      norm_num at this
    · exact hQ w h
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := rect78)
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)) ⟨?_, ?_⟩ ?_ hz
  · intro w hw
    have hw' := hw
    rw [rect78, Complex.mem_reProdIm] at hw'
    have hw1 : w ≠ 1 := by
      intro h; rw [h] at hw'; simp at hw'
    have hd : DifferentiableAt ℂ (fun s => (riemannZeta s)⁻¹) w :=
      (differentiableAt_riemannZeta hw1).inv (hnz w (subset_closure hw) hw1)
    exact (hd.congr_of_eventuallyEq (invZeta_eventuallyEq hw1)).differentiableWithinAt
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      exact (continuousAt_update_same.mpr tendsto_inv_zeta_one).continuousWithinAt
    · have hc : ContinuousAt (fun s => (riemannZeta s)⁻¹) w :=
        (differentiableAt_riemannZeta hw1).continuousAt.inv₀ (hnz w hw hw1)
      exact (hc.congr (invZeta_eventuallyEq hw1).symm).continuousWithinAt
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      norm_num [Lemma25.invZeta]
    · rw [frontier_rect78] at hw
      have hlow : 50 / 817 ≤ ‖riemannZeta w‖ := by
        refine zeta_lower_boundary78 hw1 ?_
        rcases hw with hw | hw <;> rw [Complex.mem_reProdIm] at hw
        · obtain ⟨⟨h1, h2⟩, h3⟩ := hw
          right; right
          refine ⟨h1, h2, ?_⟩
          rcases h3 with h3 | h3
          · rw [h3]; norm_num
          · rw [Set.mem_singleton_iff] at h3
            rw [h3]; norm_num
        · obtain ⟨h1, h2, h3⟩ := hw
          rcases h1 with h1 | h1
          · left; exact ⟨h1, abs_le.mpr ⟨h2, h3⟩⟩
          · rw [Set.mem_singleton_iff] at h1
            right; left; exact ⟨h1, abs_le.mpr ⟨h2, h3⟩⟩
      simp only [Lemma25.invZeta, Function.update_of_ne hw1]
      rw [norm_inv]
      calc ‖riemannZeta w‖⁻¹ ≤ (50 / 817)⁻¹ := inv_anti₀ (by norm_num) hlow
        _ = 817 / 50 := by norm_num

/-- **Lemma 2.5 under QRH(7/8).** -/
theorem lemma_2_5_qrh_holds : lemma_2_5_qrh := by
  intro hQ σ t hσ hσ1 ht hne
  have hT : Real.exp 2 ≤ 739 / 100 := by
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  set z : ℂ := σ + t * Complex.I with hz
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hz1 : z ≠ 1 := by
    intro h
    rcases hne with h' | h'
    · have : z.re = 1 := by rw [h]; simp
      linarith
    · have : z.im = 0 := by rw [h]; simp
      exact h' (hzim ▸ this)
  have hmem : z ∈ closure rect78 := by
    rw [closure_rect78, Complex.mem_reProdIm, hzre, hzim]
    exact ⟨⟨hσ.le, hσ1⟩, abs_le.mp (ht.trans hT)⟩
  have hle := norm_invZeta_le78 hQ hmem
  simp only [Lemma25.invZeta, Function.update_of_ne hz1, norm_inv] at hle
  rw [one_div]
  calc ‖riemannZeta z‖⁻¹ ≤ 817 / 50 := hle
    _ = 16.34 := by norm_num

end QRH

end MertensNote
