/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Identity
import MertensNote.QRH.Sech

/-!
# The majorant of Proposition 2.6 and its test function

The note: for `a > η` let `M̃_a` be the entire function whose Fourier transform is
`(M̂_{a-η} + M̂_{a+η})/2` divided by `cosh(2πηξ)`, and `m = ∫ M̃_a da` over `a ∈ [δ + η, δ' + η]`.
Integrating first over `a` (and substituting `a ∓ η`), the Fourier transform of `m` is
`m̃̂(ξ) = (m̂_δ(ξ) + m̂_δ̄(ξ))/2 · sech(2πηξ)`, `δ̄ = δ + 2η`, where `m̂_δ = hatm N δ δ'` is that of
the proof of Proposition 2.2. Here `η = 3/8`, and `m̃` is *defined* by its Fourier integral
(`mfunQ`); it is entire, since `m̃̂` has compact support.

This file: `m̃̂` (`hatmQ`), the test function `F(x) = e^{2πitx} m̃̂(x)` (`testFQ`) of E3 and its
properties, `Φ(s) = m̃(t + i(s - 1/2))` (`Phi_testFQ`), `Φ(0) + Φ(1) = 2 Re m̃(t + i/2)`, the sum
over primes (with `a*_n` for finite `δ'`), and the real part of the `Γ`-terms in terms of `m̃̂`.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

noncomputable section

namespace MertensNote

namespace QRH

/-! ## `sech`: bounds and a Lipschitz constant -/

lemma abs_sechQ_sub_le (x y : ℝ) : |sechQ x - sechQ y| ≤ 3 * π / 4 * |x - y| := by
  have hπ := Real.pi_pos
  have hd : ∀ u : ℝ, HasDerivAt sechQ
      (-(Real.sinh (3 * π / 4 * u) * (3 * π / 4)) / Real.cosh (3 * π / 4 * u) ^ 2) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.cosh (3 * π / 4 * u))
        (Real.sinh (3 * π / 4 * u) * (3 * π / 4)) u := by
      have := ((hasDerivAt_id u).const_mul (3 * π / 4)).cosh
      simpa using this
    have h2 := (hasDerivAt_const u (1 : ℝ)).div h1 (Real.cosh_pos (3 * π / 4 * u)).ne'
    have e : sechQ = fun u : ℝ ↦ 1 / Real.cosh (3 * π / 4 * u) := rfl
    rw [e]
    convert h2 using 1 <;> first | rfl | (funext v; simp only [Pi.div_apply]) | ring
  have hL : LipschitzWith (3 * π / 4).toNNReal sechQ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun u ↦ (hd u).differentiableAt)
    intro u
    rw [(hd u).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
      Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π / 4),
      abs_of_pos (by positivity : (0 : ℝ) < Real.cosh (3 * π / 4 * u) ^ 2)]
    have hc := Real.cosh_pos (3 * π / 4 * u)
    have hc1 := Real.one_le_cosh (3 * π / 4 * u)
    have hs : |Real.sinh (3 * π / 4 * u)| ≤ Real.cosh (3 * π / 4 * u) := by
      rw [abs_le]
      constructor
      · have := Real.cosh_add_sinh (3 * π / 4 * u)
        have := Real.exp_pos (3 * π / 4 * u)
        nlinarith [Real.cosh_sub_sinh (3 * π / 4 * u), Real.exp_pos (-(3 * π / 4 * u))]
      · nlinarith [Real.cosh_sub_sinh (3 * π / 4 * u), Real.exp_pos (-(3 * π / 4 * u))]
    rw [div_le_iff₀ (by positivity)]
    have : |Real.sinh (3 * π / 4 * u)| ≤ Real.cosh (3 * π / 4 * u) ^ 2 := by nlinarith
    nlinarith
  have := hL.dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at this

lemma abs_sechQ_le (ξ : ℝ) : |sechQ ξ| ≤ 1 := by
  rw [abs_of_pos (sechQ_pos ξ)]
  exact sechQ_le_one ξ

lemma sechQ_neg (ξ : ℝ) : sechQ (-ξ) = sechQ ξ := by
  unfold sechQ
  rw [mul_neg, Real.cosh_neg]

/-! ## `m̃̂` -/

/-- `m̃̂(ξ) = (m̂_δ(ξ) + m̂_δ̄(ξ))/2 · sech(3πξ/4)`, with `m̂_δ = hatm N δ δ'` and
`m̂_δ̄ = hatm N (δ + 3/4) (δ' + 3/4)`. -/
def hatmQ (N δ δ' ξ : ℝ) : ℝ :=
  (hatm N δ δ' ξ + hatm N (δ + 3 / 4) (δ' + 3 / 4) ξ) / 2 * sechQ ξ

lemma hatmQ_eq_zero {N δ δ' ξ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (hξ : Real.log N / (2 * π) ≤ |ξ|) : hatmQ N δ δ' ξ = 0 := by
  unfold hatmQ
  rw [hatm_eq_zero hN hδ hδδ' hξ, hatm_eq_zero hN (by linarith) (by linarith) hξ]
  ring

lemma hatmQ_neg (N δ δ' ξ : ℝ) : hatmQ N δ δ' (-ξ) = hatmQ N δ δ' ξ := by
  unfold hatmQ
  rw [hatm_neg, hatm_neg, sechQ_neg]

/-- The Lipschitz constant and the bound of `(m̂_δ + m̂_δ̄)/2`. -/
def lipH (N δ δ' : ℝ) : ℝ :=
  ((δ' - δ) * (2 * π * δ' * π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2)) +
    (δ' - δ) * (2 * π * (δ' + 3 / 4) * π *
      (1 + 1 / Real.sinh ((δ + 3 / 4) * Real.log N / 2) ^ 2))) / 2

def bndH (N δ δ' : ℝ) : ℝ :=
  ((δ' - δ) * (π * (1 + 1 / Real.sinh (δ * Real.log N / 2) ^ 2)) +
    (δ' - δ) * (π * (1 + 1 / Real.sinh ((δ + 3 / 4) * Real.log N / 2) ^ 2))) / 2

lemma abs_H_sub_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x y : ℝ) :
    |(hatm N δ δ' x + hatm N (δ + 3 / 4) (δ' + 3 / 4) x) / 2 -
      (hatm N δ δ' y + hatm N (δ + 3 / 4) (δ' + 3 / 4) y) / 2| ≤ lipH N δ δ' * |x - y| := by
  have h1 := abs_hatm_sub_le (x := x) (y := y) hN hδ hδδ'
  have h2 := abs_hatm_sub_le (x := x) (y := y) hN (δ := δ + 3 / 4) (δ' := δ' + 3 / 4)
    (by linarith) (by linarith)
  rw [show δ' + 3 / 4 - (δ + 3 / 4) = δ' - δ by ring] at h2
  unfold lipH
  rw [show (hatm N δ δ' x + hatm N (δ + 3 / 4) (δ' + 3 / 4) x) / 2 -
      (hatm N δ δ' y + hatm N (δ + 3 / 4) (δ' + 3 / 4) y) / 2 =
    ((hatm N δ δ' x - hatm N δ δ' y) +
      (hatm N (δ + 3 / 4) (δ' + 3 / 4) x - hatm N (δ + 3 / 4) (δ' + 3 / 4) y)) / 2 by ring,
    abs_div, abs_two]
  have := abs_add_le (hatm N δ δ' x - hatm N δ δ' y)
    (hatm N (δ + 3 / 4) (δ' + 3 / 4) x - hatm N (δ + 3 / 4) (δ' + 3 / 4) y)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg (x - y)]

lemma abs_H_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    |(hatm N δ δ' ξ + hatm N (δ + 3 / 4) (δ' + 3 / 4) ξ) / 2| ≤ bndH N δ δ' := by
  have h1 := abs_hatm_le (ξ := ξ) hN hδ hδδ'
  have h2 := abs_hatm_le (ξ := ξ) hN (δ := δ + 3 / 4) (δ' := δ' + 3 / 4) (by linarith)
    (by linarith)
  rw [show δ' + 3 / 4 - (δ + 3 / 4) = δ' - δ by ring] at h2
  unfold bndH
  rw [abs_div, abs_two, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma bndH_nonneg {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') : 0 ≤ bndH N δ δ' :=
  (abs_nonneg _).trans (abs_H_le hN hδ hδδ' 0)

lemma lipH_nonneg {N δ δ' : ℝ} (hδδ' : δ ≤ δ') (hδ : 0 < δ) : 0 ≤ lipH N δ δ' := by
  unfold lipH
  have := Real.pi_pos
  have : 0 ≤ δ' - δ := by linarith
  have : 0 ≤ δ' := by linarith
  positivity

lemma abs_hatmQ_sub_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (x y : ℝ) :
    |hatmQ N δ δ' x - hatmQ N δ δ' y| ≤ (lipH N δ δ' + bndH N δ δ' * (3 * π / 4)) * |x - y| := by
  set Hx := (hatm N δ δ' x + hatm N (δ + 3 / 4) (δ' + 3 / 4) x) / 2
  set Hy := (hatm N δ δ' y + hatm N (δ + 3 / 4) (δ' + 3 / 4) y) / 2
  have h1 := abs_H_sub_le hN hδ hδδ' x y
  have h2 := abs_H_le hN hδ hδδ' y
  have h3 := abs_sechQ_sub_le x y
  have h4 := abs_sechQ_le x
  unfold hatmQ
  rw [show Hx * sechQ x - Hy * sechQ y = (Hx - Hy) * sechQ x + Hy * (sechQ x - sechQ y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hB := bndH_nonneg hN hδ hδδ'
  have hL := lipH_nonneg (N := N) hδδ' hδ
  calc |Hx - Hy| * |sechQ x| + |Hy| * |sechQ x - sechQ y|
      ≤ lipH N δ δ' * |x - y| * 1 + bndH N δ δ' * (3 * π / 4 * |x - y|) :=
        add_le_add (mul_le_mul h1 h4 (abs_nonneg _) (mul_nonneg hL (abs_nonneg _)))
          (mul_le_mul h2 h3 (abs_nonneg _) hB)
    _ = _ := by ring

lemma abs_hatmQ_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (ξ : ℝ) :
    |hatmQ N δ δ' ξ| ≤ bndH N δ δ' := by
  unfold hatmQ
  rw [abs_mul]
  calc |(hatm N δ δ' ξ + hatm N (δ + 3 / 4) (δ' + 3 / 4) ξ) / 2| * |sechQ ξ|
      ≤ bndH N δ δ' * 1 :=
        mul_le_mul (abs_H_le hN hδ hδδ' ξ) (abs_sechQ_le ξ) (abs_nonneg _)
          (bndH_nonneg hN hδ hδδ')
    _ = _ := mul_one _

lemma continuous_hatmQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Continuous (hatmQ N δ δ') := by
  have hL : LipschitzWith (lipH N δ δ' + bndH N δ δ' * (3 * π / 4)).toNNReal (hatmQ N δ δ') := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by
      have := lipH_nonneg (N := N) hδδ' hδ
      have := bndH_nonneg hN hδ hδδ'
      have := Real.pi_pos
      positivity)]
    exact abs_hatmQ_sub_le hN hδ hδδ' x y
  exact hL.continuous

/-! ## The test function -/

/-- The test function `F(x) = e^{2πitx} m̃̂(x)`. -/
def testFQ (N δ δ' t x : ℝ) : ℂ := Complex.exp (2 * π * I * t * x) * hatmQ N δ δ' x

lemma lipschitzWith_testFQ {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    ∃ K : NNReal, LipschitzWith K (testFQ N δ δ' t) := by
  set Km := lipH N δ δ' + bndH N δ δ' * (3 * π / 4)
  set B := bndH N δ δ'
  have hB : 0 ≤ B := bndH_nonneg hN hδ hδδ'
  have hKm : 0 ≤ Km := by
    have := lipH_nonneg (N := N) hδδ' hδ
    have := Real.pi_pos
    positivity
  refine ⟨(Km + B * (2 * π * |t|)).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
  have he : ‖Complex.exp (2 * π * I * t * x) - Complex.exp (2 * π * I * t * y)‖ ≤
      2 * π * |t| * |x - y| := by
    have := (lipschitzWith_exp_mul t).dist_le_mul x y
    rwa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at this
  have hh := abs_hatmQ_sub_le hN hδ hδδ' x y
  have hb := abs_hatmQ_le hN hδ hδδ' y
  have hn : ‖Complex.exp (2 * π * I * t * x)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  unfold testFQ
  calc ‖Complex.exp (2 * π * I * t * x) * hatmQ N δ δ' x -
        Complex.exp (2 * π * I * t * y) * hatmQ N δ δ' y‖
      = ‖Complex.exp (2 * π * I * t * x) * ((hatmQ N δ δ' x - hatmQ N δ δ' y : ℝ) : ℂ) +
          (Complex.exp (2 * π * I * t * x) - Complex.exp (2 * π * I * t * y)) *
            (hatmQ N δ δ' y : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ ‖Complex.exp (2 * π * I * t * x)‖ * |hatmQ N δ δ' x - hatmQ N δ δ' y| +
          ‖Complex.exp (2 * π * I * t * x) - Complex.exp (2 * π * I * t * y)‖ *
            |hatmQ N δ δ' y| := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 1 * (Km * |x - y|) + 2 * π * |t| * |x - y| * B := by
        rw [hn]
        gcongr
    _ = (Km + B * (2 * π * |t|)) * |x - y| := by ring

lemma hasCompactSupport_testFQ {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    HasCompactSupport (testFQ N δ δ' t) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log N / (2 * π)))
    (b := Real.log N / (2 * π))) fun x hx ↦ ?_
  have hx' : Real.log N / (2 * π) ≤ |x| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by have := Real.log_pos hN; have := Real.pi_pos; nlinarith [
        (by positivity : (0 : ℝ) ≤ Real.log N / (2 * π))])]
      linarith
    · rw [abs_of_pos (by have := Real.log_pos hN; have := Real.pi_pos; nlinarith [
        (by positivity : (0 : ℝ) ≤ Real.log N / (2 * π))])]
      exact h.le
  unfold testFQ
  rw [hatmQ_eq_zero hN hδ hδδ' hx', Complex.ofReal_zero, mul_zero]

lemma isTestFunctionNode_testFQ {N δ δ' t : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    Inputs.IsTestFunctionNode (testFQ N δ δ' t) 1 := by
  obtain ⟨K, hK⟩ := lipschitzWith_testFQ (t := t) hN hδ hδδ'
  exact isTestFunctionNode_of_lipschitzWith hK (hasCompactSupport_testFQ hN hδ hδδ') one_pos

/-! ## `m̃` and `Φ` -/

/-- `m̃(z) = ∫ m̃̂(ξ) e^{2πiξz} dξ`, an entire function. -/
def mfunQ (N δ δ' : ℝ) (z : ℂ) : ℂ :=
  ∫ ξ : ℝ, (hatmQ N δ δ' ξ : ℂ) * Complex.exp (2 * π * I * ξ * z)

/-- `Φ(s) = m̃(t + i(s - 1/2))`. -/
lemma Phi_testFQ (N δ δ' t : ℝ) (s : ℂ) :
    Inputs.Phi (testFQ N δ δ' t) s = mfunQ N δ δ' (t + I * (s - 1 / 2)) := by
  unfold Inputs.Phi mfunQ testFQ
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have : Complex.exp (2 * π * I * t * x) * Complex.exp (-(s - 1 / 2) * (2 * π * x)) =
      Complex.exp (2 * π * I * x * (t + I * (s - 1 / 2))) := by
    rw [← Complex.exp_add]
    congr 1
    linear_combination (-(2 * π * x * (s - 1 / 2))) * Complex.I_sq
  dsimp only
  rw [show Complex.exp (2 * π * I * t * x) * (hatmQ N δ δ' x : ℂ) *
      Complex.exp (-(s - 1 / 2) * (2 * π * x)) = (hatmQ N δ δ' x : ℂ) *
      (Complex.exp (2 * π * I * t * x) * Complex.exp (-(s - 1 / 2) * (2 * π * x))) by ring, this]

lemma mfunQ_conj (N δ δ' : ℝ) (z : ℂ) :
    mfunQ N δ δ' ((starRingEnd ℂ) z) = (starRingEnd ℂ) (mfunQ N δ δ' z) := by
  unfold mfunQ
  rw [← integral_conj, ← integral_neg_eq_self (fun ξ : ℝ ↦ (hatmQ N δ δ' ξ : ℂ) *
    Complex.exp (2 * π * I * ξ * (starRingEnd ℂ) z))]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [hatmQ_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_ofNat, Complex.conj_I]
  push_cast
  ring

/-- `Φ(0) + Φ(1) = 2 Re m̃(t + i/2)`. -/
lemma Phi_testFQ_zero_add_one (N δ δ' t : ℝ) :
    Inputs.Phi (testFQ N δ δ' t) 0 + Inputs.Phi (testFQ N δ δ' t) 1 =
      ((2 * (mfunQ N δ δ' (t + I / 2)).re : ℝ) : ℂ) := by
  rw [Phi_testFQ, Phi_testFQ]
  have hc : (t : ℂ) + I * (0 - 1 / 2) = (starRingEnd ℂ) (t + I / 2) := by
    rw [map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hc, mfunQ_conj, show (t : ℂ) + I * (1 - 1 / 2) = t + I / 2 by ring, add_comm,
    Complex.add_conj]

/-! ## The sum over primes -/

lemma sechQ_log (n : ℕ) (hn : 1 ≤ n) :
    sechQ (Real.log n / (2 * π)) = 2 / ((n : ℝ) ^ (3 / 8 : ℝ) + (n : ℝ) ^ (-(3 / 8) : ℝ)) := by
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sechQ
  rw [show 3 * π / 4 * (Real.log n / (2 * π)) = 3 / 8 * Real.log n by field_simp; ring,
    Real.cosh_eq, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
  rw [show Real.log n * (3 / 8) = 3 / 8 * Real.log n by ring,
    show Real.log n * -(3 / 8) = -(3 / 8 * Real.log n) by ring]
  field_simp

lemma hatmQ_log {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {n : ℕ} (hn : 1 ≤ n)
    (hnN : (n : ℝ) < N) :
    hatmQ N δ δ' (Real.log n / (2 * π)) =
      π * (weightIfin N δ δ' n + weightIfin N (δ + 3 / 4) (δ' + 3 / 4) n) /
        ((n : ℝ) ^ (3 / 8 : ℝ) + (n : ℝ) ^ (-(3 / 8) : ℝ)) := by
  unfold hatmQ
  rw [hatm_log hN hδ hδδ' hn hnN, hatm_log hN (by linarith) (by linarith) hn hnN, sechQ_log n hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (3 / 8 : ℝ) + (n : ℝ) ^ (-(3 / 8) : ℝ) := by positivity
  field_simp

lemma testFQ_neg_add (N δ δ' t x : ℝ) :
    testFQ N δ δ' t (-x) + testFQ N δ δ' t x =
      ((2 * Real.cos (2 * π * t * x) * hatmQ N δ δ' x : ℝ) : ℂ) := by
  unfold testFQ
  rw [hatmQ_neg]
  push_cast
  rw [Complex.cos, show (2 * π * I * t * (-x) : ℂ) = -(2 * π * t * x) * I by ring,
    show (2 * π * I * t * x : ℂ) = (2 * π * t * x) * I by ring]
  ring

/-- The coefficient of the sum over primes for finite `δ'`:
`Λ(n) (I_n^{(δ')}(δ) + I_n^{(δ' + 3/4)}(δ + 3/4)) / (n^{7/8} + n^{1/8})`. -/
def coeffAQfin (N δ δ' : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n *
      (weightIfin N δ δ' n + weightIfin N (δ + 3 / 4) (δ' + 3 / 4) n) /
    ((n : ℝ) ^ (7 / 8 : ℝ) + (n : ℝ) ^ (1 / 8 : ℝ))

lemma sqrt_mul_rpow (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt n * ((n : ℝ) ^ (3 / 8 : ℝ) + (n : ℝ) ^ (-(3 / 8) : ℝ)) =
      (n : ℝ) ^ (7 / 8 : ℝ) + (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, mul_add, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
  norm_num

/-- The sum over primes of E3 for `F`: `2π ∑_{n<N} a*_n(δ') cos(t log n)`. -/
lemma prime_sum_testFQ {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') (t : ℝ) :
    (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (testFQ N δ δ' t (-(Real.log n / (2 * Real.pi))) +
          testFQ N δ δ' t (Real.log n / (2 * Real.pi)))) =
      ((2 * π * ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQfin N δ δ' n * Real.cos (t * Real.log n) : ℝ) :
        ℂ) := by
  have hπ := Real.pi_pos
  have hterm : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (testFQ N δ δ' t (-(Real.log n / (2 * Real.pi))) +
          testFQ N δ δ' t (Real.log n / (2 * Real.pi))) =
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (2 * Real.cos (t * Real.log n) * hatmQ N δ δ' (Real.log n / (2 * π))) : ℝ) : ℂ) := by
    intro n
    have e : 2 * π * t * (Real.log n / (2 * π)) = t * Real.log n := by
      field_simp
    rw [testFQ_neg_add, e, ← Complex.ofReal_mul]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range ⌈N⌉₊) ?_, ← Complex.ofReal_sum]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp [coeffAQfin]
    · rw [hatmQ_log hN hδ hδδ' hn1 (Nat.lt_ceil.1 (Finset.mem_range.1 hn))]
      unfold coeffAQfin
      rw [← sqrt_mul_rpow n hn1]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
      have hp : 0 < (n : ℝ) ^ (3 / 8 : ℝ) + (n : ℝ) ^ (-(3 / 8) : ℝ) := by positivity
      field_simp
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hNn : N ≤ n := Nat.ceil_le.1 hn
    have hξ : Real.log N / (2 * π) ≤ |Real.log n / (2 * π)| := by
      rw [abs_of_nonneg (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ n); positivity)]
      gcongr
    rw [hatmQ_eq_zero hN hδ hδδ' hξ]
    simp

/-! ## The `Γ`-terms of E3 for `F`, in terms of `m̃̂` -/

lemma testFQ_zero (N δ δ' t : ℝ) : testFQ N δ δ' t 0 = hatmQ N δ δ' 0 := by
  simp [testFQ]

/-- The real part of the `Γ`-terms of E3 for `F`. -/
lemma re_gamma_terms_Q (N δ δ' t : ℝ) :
    ((Complex.digamma (1 / 4) - (Real.log Real.pi : ℂ)) * testFQ N δ δ' t 0 / (2 * Real.pi) +
      ∫ x in Ioi (0 : ℝ),
        ((Real.exp (-(Real.pi * x)) / (1 - Real.exp (-(4 * Real.pi * x))) : ℝ) : ℂ) *
          (2 * testFQ N δ δ' t 0 - testFQ N δ δ' t x - testFQ N δ δ' t (-x))).re =
      ((Complex.digamma (1 / 4)).re - Real.log π) * hatmQ N δ δ' 0 / (2 * π) +
        2 * ∫ x in Ioi 0,
          gaussK x * (hatmQ N δ δ' 0 - Real.cos (2 * π * t * x) * hatmQ N δ δ' x) := by
  have e : ∀ x : ℝ,
      ((Real.exp (-(Real.pi * x)) / (1 - Real.exp (-(4 * Real.pi * x))) : ℝ) : ℂ) *
        (2 * testFQ N δ δ' t 0 - testFQ N δ δ' t x - testFQ N δ δ' t (-x)) =
      ((2 * (gaussK x * (hatmQ N δ δ' 0 - Real.cos (2 * π * t * x) * hatmQ N δ δ' x)) : ℝ) :
        ℂ) := by
    intro x
    rw [show 2 * testFQ N δ δ' t 0 - testFQ N δ δ' t x - testFQ N δ δ' t (-x) =
      2 * testFQ N δ δ' t 0 - (testFQ N δ δ' t (-x) + testFQ N δ δ' t x) by ring, testFQ_neg_add,
      testFQ_zero]
    unfold gaussK
    push_cast
    ring
  simp_rw [e]
  rw [integral_complex_ofReal, integral_const_mul, Complex.add_re, Complex.ofReal_re, testFQ_zero,
    show (2 * (Real.pi : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  congr 1
  simp [Complex.mul_re]

end QRH

end MertensNote
