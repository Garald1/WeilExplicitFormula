/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Statement
import MertensNote.Proofs.Ineq26Proof

/-!
# The zeros under QRH(7/8)

* `riemannHypothesis_quasiRH`: RH implies QRH(7/8).
* `zetaOrder_one_sub_conj`: in the critical strip, `ζ` vanishes to the same order at `s` and at
  `1 - s̄`. The proof is that of `WeilExplicitFormula/Xi.lean` and `ZetaBounds.lean`
  (`analyticOrderAt_riemannXi`, `analyticOrderAt_riemannZeta_one_sub`, …), copied here because that
  library cannot be imported; conjugation is Mathlib's `riemannZeta_conj`.
* `zeroInvol`: the involution `ρ ↦ 1 - ρ̄` of the non-trivial zeros, which preserves `zetaOrder`.
* Under QRH(7/8), every non-trivial zero has `1/8 ≤ Re ρ ≤ 7/8`.
-/

open Real Complex Filter Topology Set MertensNote.ZetaVocab
open scoped ComplexConjugate

noncomputable section

namespace MertensNote

namespace QRH

/-! ## RH implies QRH(7/8) -/

theorem riemannHypothesis_quasiRH (hRH : RiemannHypothesis) : QuasiRH (7 / 8) := by
  intro s hs
  exact riemannZeta_ne_zero_of_RH hRH (by linarith)

/-! ## `ξ`, and the symmetry of the orders of vanishing (copied from `WeilExplicitFormula`) -/

/-- Riemann's `ξ(s) = ½ s (s-1) π^{-s/2} Γ(s/2) ζ(s)`, written with Mathlib's entire
`completedRiemannZeta₀`. -/
def riemannXi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  simp only [riemannXi, completedRiemannZeta₀_one_sub]
  ring

theorem riemannXi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  rw [riemannXi, completedRiemannZeta_eq]
  field_simp
  ring

theorem ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := fun h ↦ by
  rw [h, zero_re] at hs
  exact lt_irrefl 0 hs

theorem ne_one_of_re_lt_one {s : ℂ} (hs : s.re < 1) : s ≠ 1 := fun h ↦ by
  rw [h, one_re] at hs
  exact lt_irrefl 1 hs

theorem riemannXi_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s := by
  have hΓ := Gammaℝ_ne_zero_of_re_pos hs
  rw [riemannXi_eq_completed (ne_zero_of_re_pos hs) hs1,
    riemannZeta_def_of_ne_zero (ne_zero_of_re_pos hs)]
  field_simp

theorem differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ (π : ℂ) ^ (-u / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma (u / 2)) s := by
    refine (differentiableAt_Gamma _ fun m h ↦ ?_).comp s (f := fun u : ℂ ↦ u / 2) (by fun_prop)
    have := congrArg re h
    simp only [div_ofNat_re, neg_re, natCast_re] at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h3 : Gammaℝ = fun u ↦ (π : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2) := funext Gammaℝ_def
  rw [h3]
  exact h1.mul h2

theorem riemannXi_eventuallyEq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannXi =ᶠ[𝓝 s] fun u ↦ u * (u - 1) / 2 * Gammaℝ u * riemannZeta u := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs,
    isOpen_ne.mem_nhds hs1] with u hu hu1
  exact riemannXi_eq hu hu1

theorem analyticOrderAt_riemannXi {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderAt riemannXi s = analyticOrderAt riemannZeta s := by
  have hs1' := ne_one_of_re_lt_one hs1
  have hopen : IsOpen {u : ℂ | 0 < u.re ∧ u ≠ 1} :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ne
  have hA : AnalyticAt ℂ (fun u ↦ u * (u - 1) / 2 * Gammaℝ u) s := by
    refine DifferentiableOn.analyticAt (s := {u : ℂ | 0 < u.re ∧ u ≠ 1}) (fun u hu ↦ ?_)
      (hopen.mem_nhds ⟨hs, hs1'⟩)
    exact ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ u * (u - 1) / 2) u).mul
      (differentiableAt_Gammaℝ hu.1)).differentiableWithinAt
  have hZ : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1'
  have hA0 : s * (s - 1) / 2 * Gammaℝ s ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (ne_zero_of_re_pos hs) (sub_ne_zero.2 hs1'))
      two_ne_zero) (Gammaℝ_ne_zero_of_re_pos hs)
  rw [analyticOrderAt_congr (riemannXi_eventuallyEq hs hs1')]
  change analyticOrderAt ((fun u ↦ u * (u - 1) / 2 * Gammaℝ u) * riemannZeta) s = _
  rw [analyticOrderAt_mul hA hZ, hA.analyticOrderAt_eq_zero.2 hA0, zero_add]

/-- The order of vanishing of `ζ` at `s̄` is that at `s` (`s ≠ 1`). -/
theorem analyticOrderAt_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta (conj s) = analyticOrderAt riemannZeta s := by
  have hs' : conj s ≠ 1 := by
    intro h
    apply hs
    have := congrArg conj h
    simpa using this
  have hev : ∀ {P : ℂ → Prop}, (∀ᶠ u in 𝓝 s, P u) → ∀ᶠ w in 𝓝 (conj s), P (conj w) :=
    fun {P} h ↦ by
      have := (Complex.continuous_conj.tendsto (conj s)).eventually (p := P)
      rw [conj_conj] at this
      exact this h
  have hzeq : ∀ w, riemannZeta w = conj (riemannZeta (conj w)) := fun w ↦ by
    rw [riemannZeta_conj, conj_conj]
  have hZs : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs
  have hZs' : AnalyticAt ℂ riemannZeta (conj s) := analyticOn_riemannZeta (conj s) hs'
  cases hn : analyticOrderAt riemannZeta s with
  | top =>
    rw [analyticOrderAt_eq_top] at hn ⊢
    filter_upwards [hev hn] with w hw
    rw [hzeq w, hw, map_zero]
  | coe n =>
    obtain ⟨g, hga, hg0, hfg⟩ := hZs.analyticOrderAt_eq_natCast.1 hn
    rw [hZs'.analyticOrderAt_eq_natCast]
    refine ⟨conj ∘ g ∘ conj, ?_, ?_, ?_⟩
    · rw [analyticAt_iff_eventually_differentiableAt] at hga ⊢
      filter_upwards [hev hga] with w hw
      have := hw.hasDerivAt.conj_conj
      rw [conj_conj] at this
      exact this.differentiableAt
    · simpa only [Function.comp, conj_conj, ne_eq, map_eq_zero] using hg0
    · filter_upwards [hev hfg] with w hw
      rw [hzeq w, hw, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj]
      rfl

/-- In the critical strip, `ζ` vanishes to the same order at `s` and at `1 - s`. -/
theorem analyticOrderAt_riemannZeta_one_sub {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt riemannZeta (1 - s) = analyticOrderAt riemannZeta s := by
  have h0' : 0 < (1 - s).re := by simp; linarith
  have h1' : (1 - s).re < 1 := by simp; linarith
  rw [← analyticOrderAt_riemannXi h0' h1', ← analyticOrderAt_riemannXi h0 h1]
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s := by fun_prop
  have hg' : deriv (fun z : ℂ ↦ 1 - z) s ≠ 0 := by
    rw [((hasDerivAt_id' s).const_sub (1 : ℂ)).deriv]
    norm_num
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannXi) hg hg'
  have hcomp : riemannXi ∘ (fun z : ℂ ↦ 1 - z) = riemannXi :=
    funext fun z ↦ riemannXi_one_sub z
  rw [hcomp] at h
  exact h.symm

/-- In the critical strip, `ζ` vanishes to the same order at `s` and at `1 - s̄`. -/
theorem analyticOrderAt_riemannZeta_one_sub_conj {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt riemannZeta (1 - conj s) = analyticOrderAt riemannZeta s := by
  rw [analyticOrderAt_riemannZeta_one_sub (by simpa using h0) (by simpa using h1),
    analyticOrderAt_riemannZeta_conj (ne_one_of_re_lt_one h1)]

theorem riemannZeta_one_sub_conj_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - conj s) = 0 ↔ riemannZeta s = 0 := by
  have hs1 := ne_one_of_re_lt_one h1
  have hs1' : 1 - conj s ≠ 1 := ne_one_of_re_lt_one (by simp; linarith)
  have e1 := (analyticOn_riemannZeta s hs1).analyticOrderAt_eq_zero
  have e2 := (analyticOn_riemannZeta (1 - conj s) hs1').analyticOrderAt_eq_zero
  rw [analyticOrderAt_riemannZeta_one_sub_conj h0 h1] at e2
  exact not_iff_not.mp (e2.symm.trans e1)

theorem zetaOrder_one_sub_conj {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    zetaOrder (1 - conj s) = zetaOrder s := by
  have hs1 := ne_one_of_re_lt_one h1
  have hs1' : 1 - conj s ≠ 1 := ne_one_of_re_lt_one (by simp; linarith)
  rw [zetaOrder_eq_analyticOrderNatAt hs1, zetaOrder_eq_analyticOrderNatAt hs1']
  unfold analyticOrderNatAt
  rw [analyticOrderAt_riemannZeta_one_sub_conj h0 h1]

/-! ## The involution `ρ ↦ 1 - ρ̄` of the non-trivial zeros -/

theorem one_sub_conj_mem {ρ : ℂ} (h : ρ ∈ zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ) :
    1 - conj ρ ∈ zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ := by
  obtain ⟨⟨h0, h1⟩, -, hz⟩ := h
  refine ⟨⟨by simp; linarith, by simp; linarith⟩, Set.mem_univ _, ?_⟩
  exact (riemannZeta_one_sub_conj_eq_zero_iff h0 h1).2 hz

/-- The involution `ρ ↦ 1 - ρ̄` of the non-trivial zeros. -/
def zeroInvol : NTZero ≃ NTZero where
  toFun ρ := ⟨1 - conj (ρ : ℂ), one_sub_conj_mem ρ.2⟩
  invFun ρ := ⟨1 - conj (ρ : ℂ), one_sub_conj_mem ρ.2⟩
  left_inv ρ := by ext1; simp
  right_inv ρ := by ext1; simp

@[simp] theorem zeroInvol_coe (ρ : NTZero) : ((zeroInvol ρ : NTZero) : ℂ) = 1 - conj (ρ : ℂ) :=
  rfl

theorem zetaOrder_zeroInvol (ρ : NTZero) :
    zetaOrder ((zeroInvol ρ : NTZero) : ℂ) = zetaOrder (ρ : ℂ) := by
  obtain ⟨⟨h0, h1⟩, -, -⟩ := ρ.2
  rw [zeroInvol_coe, zetaOrder_one_sub_conj h0 h1]

/-! ## The zeros under QRH(7/8) -/

theorem re_le_of_quasiRH (hQ : QuasiRH (7 / 8)) (ρ : NTZero) : (ρ : ℂ).re ≤ 7 / 8 := by
  by_contra h
  exact hQ ρ (not_le.1 h) ρ.2.2.2

theorem le_re_of_quasiRH (hQ : QuasiRH (7 / 8)) (ρ : NTZero) : 1 / 8 ≤ (ρ : ℂ).re := by
  have h := re_le_of_quasiRH hQ (zeroInvol ρ)
  rw [zeroInvol_coe] at h
  simp at h
  linarith

theorem zetaOrder_nonneg' (ρ : NTZero) : (0 : ℝ) ≤ zetaOrder (ρ : ℂ) := by
  exact_mod_cast zetaOrder_nonneg (ne_one_of_mem ρ.2)

end QRH

end MertensNote
