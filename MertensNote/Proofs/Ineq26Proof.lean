/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Ineq26Terms
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# (2.6) from the explicit formula

E3 applied to `F(x) = e^{2πitx} m̂(x)`, under RH:
* the partial sums `∑_{|γ| ≤ T} m_ρ Φ(ρ)` have real part `∑_{|γ| ≤ T} m_ρ m(t - γ)`, which is at
  least `∑_{|γ| ≤ T} m_ρ g(t - γ)` since `w ≥ 0`; these tend to the sum of (2.4) (dominated
  convergence for sums), so the real part of the right side of E3 is at least the right side of
  (2.4);
* the right side of E3 is computed in `Ineq26Terms`;
* the terms of (2.4) in `log|s(s - 1)|`, `log π` and `log|Γ(s/2)|` cancel those of `g` in
  `2 Re m(t + i/2)` and in the `Γ`-terms, which leaves (2.6).

`zetaOrder_eq` and `zetaZeroesIn_finite` are copied from `WeilExplicitFormula/Contour.lean` (that
library cannot be imported here).
-/

open Real MeasureTheory Filter Topology Set MertensNote.ZetaVocab
open Complex (I)

namespace MertensNote

/-! ## The zeros -/

/-- The order of `ζ` at `ρ ≠ 1` is its analytic order (as in `WeilExplicitFormula.zetaOrder_eq`). -/
lemma zetaOrder_eq_analyticOrderNatAt {ρ : ℂ} (hρ : ρ ≠ 1) :
    zetaOrder ρ = analyticOrderNatAt riemannZeta ρ := by
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ
  unfold zetaOrder analyticOrderNatAt
  rw [hA.meromorphicOrderAt_eq]
  cases analyticOrderAt riemannZeta ρ with
  | top => simp
  | coe n =>
    simp only [ENat.map_natCast, ENat.toNat_natCast]
    rw [WithTop.untopD_coe]

lemma zetaOrder_nonneg {ρ : ℂ} (hρ : ρ ≠ 1) : 0 ≤ zetaOrder ρ := by
  rw [zetaOrder_eq_analyticOrderNatAt hρ]
  exact Nat.cast_nonneg _

/-- The zeros in a bounded rectangle are finitely many (as in
`WeilExplicitFormula.zetaZeroesIn_finite`). -/
lemma zetaZeroesIn_finite {I J : Set ℝ} {a b c d : ℝ} (hI : I ⊆ Icc a b) (hJ : J ⊆ Icc c d) :
    (zetaZeroesIn I J).Finite := by
  have hK : IsCompact (Icc a b ×ℂ Icc c d) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
      (Metric.isBounded_Icc a b |>.reProdIm (Metric.isBounded_Icc c d))
  refine hK.inter_riemannZetaZeros_finite.subset ?_
  rintro s ⟨hsI, hsJ, hs0⟩
  exact ⟨Complex.mem_reProdIm.2 ⟨hI hsI, hJ hsJ⟩, mem_riemannZetaZeros.2 hs0⟩

lemma ne_one_of_mem {J : Set ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZeroesIn (Ioo 0 1) J) : ρ ≠ 1 := by
  rintro rfl
  have h := hρ.1
  simp at h

/-- Under RH, `Φ(ρ) = m(t - γ)` at a nontrivial zero `ρ = 1/2 + iγ`. -/
lemma Phi_testF_of_zero {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : ρ ∈ zetaZeroesIn (Ioo 0 1) univ) :
    Inputs.Phi (testF N δ δ' t) ρ = (mR N δ δ' (t - ρ.im) : ℂ) := by
  have hre : ρ.re = 1 / 2 := re_eq_half_of_RH hRH ⟨ρ, hρ⟩
  have hz : (t : ℂ) + I * (ρ - 1 / 2) = ((t - ρ.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hre]
    ring
  rw [Phi_testF hN hδ hδδ' (fun a ha ↦ ?_), hz, mfun_ofReal hN hδ hδδ']
  rw [hz]
  have ha0 : 0 < a := hδ.trans_le ha.1
  exact_mod_cast (by positivity : (0 : ℝ) < a ^ 2 + (t - ρ.im) ^ 2).ne'

/-- `∑_{|γ| ≤ T} m_ρ g(t - γ) ≤ Re ∑_{|γ| ≤ T} m_ρ Φ(ρ)`. -/
lemma gsum_le_re_zetaZeroesSum {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hRH : RiemannHypothesis) (t T : ℝ) :
    ∑' ρ : zetaZeroesIn (Ioo 0 1) (Icc (-T) T),
        (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im) ≤
      (zetaZeroesSum (Ioo 0 1) (Icc (-T) T) (Inputs.Phi (testF N δ δ' t))).re := by
  have hfin : (zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T)).Finite :=
    zetaZeroesIn_finite Ioo_subset_Icc_self subset_rfl
  have := hfin.to_subtype
  unfold zetaZeroesSum
  rw [Complex.re_tsum Summable.of_finite]
  refine Summable.tsum_le_tsum (fun ρ ↦ ?_) Summable.of_finite Summable.of_finite
  have hρ : (ρ : ℂ) ∈ zetaZeroesIn (Ioo 0 1) univ := ⟨ρ.2.1, mem_univ _, ρ.2.2.2⟩
  have hord : (0 : ℝ) ≤ (zetaOrder (ρ : ℂ) : ℝ) := by
    exact_mod_cast zetaOrder_nonneg (ne_one_of_mem hρ)
  rw [Phi_testF_of_zero hN hδ hδδ' hRH hρ, Complex.re_ofReal_mul, Complex.intCast_re]
  have hw := wR_nonneg (N := N) hδ hδδ' (t - (ρ : ℂ).im)
  unfold mR
  nlinarith [mul_nonneg hord hw]

/-- The partial sums `∑_{|γ| ≤ T} m_ρ g(t - γ)` tend to the sum of (2.4). -/
lemma tendsto_gsum {δ δ' t Z : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hZ : HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im)) Z) :
    Tendsto (fun T : ℝ ↦ ∑' ρ : zetaZeroesIn (Ioo 0 1) (Icc (-T) T),
      (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im)) atTop (𝓝 Z) := by
  set f : ℂ → ℝ := fun ρ ↦ (zetaOrder ρ : ℝ) * gfun δ δ' (t - ρ.im) with hf
  have hZ' : HasSum ((zetaZeroesIn (Ioo 0 1) univ).indicator f) Z :=
    (hasSum_subtype_iff_indicator (f := f) (s := zetaZeroesIn (Ioo 0 1) univ)).1 hZ
  have hf0 : ∀ ρ ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) univ, 0 ≤ f ρ := fun ρ hρ ↦
    mul_nonneg (by exact_mod_cast zetaOrder_nonneg (ne_one_of_mem hρ)) (gfun_nonneg hδ hδδ' _)
  have hT : ∀ T : ℝ, ∑' ρ : zetaZeroesIn (Ioo 0 1) (Icc (-T) T),
      (zetaOrder (ρ : ℂ) : ℝ) * gfun δ δ' (t - (ρ : ℂ).im) =
      ∑' z, (zetaZeroesIn (Ioo 0 1) (Icc (-T) T)).indicator f z :=
    fun T ↦ tsum_subtype (zetaZeroesIn (Ioo 0 1) (Icc (-T) T)) f
  simp_rw [hT]
  rw [← hZ'.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := (zetaZeroesIn (Ioo 0 1) univ).indicator f)
    hZ'.summable (fun z ↦ ?_) (Eventually.of_forall fun T z ↦ ?_)
  · by_cases hz : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) univ
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |z.im|] with T hT
      have hzT : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T) := ⟨hz.1, abs_le.1 hT, hz.2.2⟩
      rw [indicator_of_mem hz, indicator_of_mem hzT]
    · have hzT : ∀ T : ℝ, z ∉ zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T) :=
        fun T h ↦ hz ⟨h.1, mem_univ _, h.2.2⟩
      simp only [indicator_of_notMem hz, indicator_of_notMem (hzT _)]
      exact tendsto_const_nhds
  · by_cases hzT : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) (Icc (-T) T)
    · have hz : z ∈ zetaZeroesIn (Ioo (0 : ℝ) 1) univ := ⟨hzT.1, mem_univ _, hzT.2.2⟩
      rw [indicator_of_mem hzT, indicator_of_mem hz, Real.norm_of_nonneg (hf0 z hz)]
    · rw [indicator_of_notMem hzT, norm_zero]
      exact indicator_nonneg hf0 z

/-! ## (2.6) -/

/-- **(2.6)** from E3 (`WeilExplicitFormula.v1`), (2.4), A1, A2 and B1. -/
theorem proof_ineq_2_6 (hE3 : Inputs.WeilExplicitFormula) (h24 : identity_2_4)
    (hA1 : Inputs.GaussIntegral) (hA2 : Inputs.PoissonIntegralDigamma)
    (hB1 : Inputs.FourierPoissonKernel) : ineq_2_6 := by
  intro hRH N δ δ' t hN hδ hδδ' ht
  have hπ := Real.pi_pos
  have hle : δ ≤ δ' := hδδ'.le
  have hδ' : 0 < δ' := hδ.trans hδδ'
  -- (2.4)
  have hne : ∀ a : ℝ, (1 / 2 + a + t * I : ℂ) ≠ 1 := fun a h ↦ by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hZ := h24 hRH δ δ' t hδ hδδ' (hne δ) (hne δ')
  -- E3, and the zeros
  have hlim := hE3 (testF N δ δ' t) 1 (isTestFunctionNode_testF hN hδ hle)
  have hZle := le_of_tendsto_of_tendsto' (tendsto_gsum hδ hle hZ)
    ((Complex.continuous_re.tendsto _).comp hlim) (gsum_le_re_zetaZeroesSum hN hδ hle hRH t)
  -- the right side of E3
  have hΦ := congrArg Complex.re (Phi_testF_zero_add_one hN hδ hle ht.ne')
  rw [Complex.add_re, Complex.ofReal_re] at hΦ
  have hΓ := re_gamma_terms N δ δ' t
  rw [Complex.add_re] at hΓ
  have hB : ((∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (testF N δ δ' t (-(Real.log n / (2 * Real.pi))) +
          testF N δ δ' t (Real.log n / (2 * Real.pi)))) / (2 * Real.pi)).re =
      ∑ n ∈ Finset.range ⌈N⌉₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        weightIfin N δ δ' n * Real.cos (t * Real.log n) := by
    rw [prime_sum_testF hN hδ hle t, show (2 * (Real.pi : ℂ)) = ((2 * π : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp
  unfold Inputs.rhsNode at hZle
  simp only [Complex.add_re, Complex.sub_re] at hZle
  -- `2 Re m(t + i/2)`
  have hz : ∀ a ∈ Icc δ δ', (a : ℂ) ^ 2 + (t + I / 2) ^ 2 ≠ 0 := fun a _ ↦ sq_add_ne_zero ht.ne'
  have hmre : (mfun N δ δ' (t + I / 2)).re =
      (gC δ δ' (t + I / 2)).re + (wfun N δ δ' (t + I / 2)).re := by
    rw [mfun_eq_add hN hδ hle hz, Complex.add_re]
  have hg := two_re_gC hle hz
  rw [norm_sq_add, norm_sq_add] at hg
  -- the `Γ`-terms
  have hint := integral_mR_digamma hA1 hA2 hB1 hN hδ hle t
  obtain ⟨hgi, hgv⟩ := integral_gfun_digamma hA2 hδ hle t
  have hwi := integrable_mul_digamma hA2 hδ (measurable_wR (N := N) hle) (wR_nonneg hδ hle)
    (wR_le hN hδ hle) t
  have hsplit : 1 / (2 * π) *
      ∫ u, mR N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) =
      1 / (2 * π) *
        (∫ u, gfun δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π)) +
      1 / (2 * π) *
        ∫ u, wR N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) := by
    rw [← mul_add, ← integral_add hgi hwi]
    congr 2
    funext u
    unfold mR
    ring
  have key : 1 / (2 * π) *
      ∫ u, mR N δ δ' (t - u) * ((Complex.digamma (1 / 4 + I * u / 2)).re - Real.log π) =
      ((Complex.digamma (1 / 4)).re - Real.log π) * hatm N δ δ' 0 / (2 * π) +
        2 * ∫ x in Ioi 0,
          gaussK x * (hatm N δ δ' 0 - Real.cos (2 * π * t * x) * hatm N δ δ' x) := by
    rw [hint]
    field_simp
    ring
  -- the logarithms of (2.4)
  have hs0 : ∀ a : ℝ, ‖(1 / 2 + a + t * I : ℂ) * (1 / 2 + a + t * I - 1)‖ ≠ 0 := fun a ↦ by
    rw [← norm_sq_add]
    exact norm_ne_zero_iff.2 (sq_add_ne_zero ht.ne')
  have hG0 : ∀ a : ℝ, 0 < a → ‖Complex.Gamma ((1 / 2 + a + t * I) / 2)‖ ≠ 0 := fun a ha ↦ by
    refine norm_ne_zero_iff.2 (Complex.Gamma_ne_zero_of_re_pos ?_)
    simp
    linarith
  rw [Real.log_div (hs0 δ) (hs0 δ'), Real.log_div (hG0 δ hδ) (hG0 δ' hδ')] at hZle
  simp_rw [wfun_ofReal, Complex.ofReal_re]
  linarith

end MertensNote
