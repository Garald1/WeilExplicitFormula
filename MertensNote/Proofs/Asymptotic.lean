/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Elementary
import MertensNote.Proofs.PartialSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 4.2: `max_t X(t) ≤ ∑_{n<N} a_n` and the bound for `∑_{n<N} a_n`

We follow the note. With `f(y) = y^{-1/2} I(y)`, `a_n = Λ(n) f(n)`, and Lemma 3.4 (iii) (in the form
`sum_mul_le_of_antitoneOn`, at `Y = 2`, plus the term `n = 2`) gives
`∑_{n<N} a_n ≤ c₀ (2 f(2) + ∫_2^N f)`. Lemma 3.4 (ii) bounds `2 f(2)`. For `∫_2^N f` the
`a`-integral defining `I(y)` is split at `a = 1/4`: the part `a ≤ 1/4` is integrated first in `y`
(Fubini on `[2, N] × [δ, 1/4]`), the part `a ≥ 1/4` is bounded pointwise in `y`.

Notation: `A = log y`, `B = log N`, and `gI A B a = (e^{-Aa} - e^{(A-2B)a})/(1 - e^{-Ba})²` is the
integrand of `I(y)` written with exponentials.
-/

open Finset Real MeasureTheory Set

namespace MertensNote

/-- The integrand of `I(y)` for `y = e^A` and `N = e^B`. -/
noncomputable def gI (A B a : ℝ) : ℝ :=
  (Real.exp (-A * a) - Real.exp ((A - 2 * B) * a)) / (1 - Real.exp (-B * a)) ^ 2

lemma weightI_eq_gI {N δ y : ℝ} (hN : 0 < N) (hy : 0 < y) :
    weightI N δ y = ∫ a in Ioi δ, gI (Real.log y) (Real.log N) a := by
  unfold weightI gI
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  simp only [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hN]
  rw [← Real.exp_add]
  ring_nf

lemma gI_nonneg {A B a : ℝ} (hAB : A ≤ B) (ha : 0 ≤ a) : 0 ≤ gI A B a := by
  unfold gI
  apply div_nonneg _ (sq_nonneg _)
  have : Real.exp ((A - 2 * B) * a) ≤ Real.exp (-A * a) := Real.exp_le_exp.2 (by nlinarith)
  linarith

lemma one_sub_exp_pos {B a : ℝ} (hB : 0 < B) (ha : 0 < a) : 0 < 1 - Real.exp (-B * a) := by
  have : Real.exp (-B * a) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  linarith

lemma gI_le {A B a a₀ : ℝ} (hB : 0 < B) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) :
    gI A B a ≤ Real.exp (-A * a) / (1 - Real.exp (-B * a₀)) ^ 2 := by
  have h0 : 0 < 1 - Real.exp (-B * a₀) := one_sub_exp_pos hB ha₀
  have hden : (1 - Real.exp (-B * a₀)) ^ 2 ≤ (1 - Real.exp (-B * a)) ^ 2 := by
    have : Real.exp (-B * a) ≤ Real.exp (-B * a₀) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  unfold gI
  calc (Real.exp (-A * a) - Real.exp ((A - 2 * B) * a)) / (1 - Real.exp (-B * a)) ^ 2
      ≤ Real.exp (-A * a) / (1 - Real.exp (-B * a)) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos ((A - 2 * B) * a)]) (sq_nonneg _)
    _ ≤ Real.exp (-A * a) / (1 - Real.exp (-B * a₀)) ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden

lemma integrableOn_gI {A B a₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B) (ha₀ : 0 < a₀) :
    IntegrableOn (gI A B) (Ioi a₀) := by
  refine Integrable.mono'
    ((exp_neg_integrableOn_Ioi a₀ hA).div_const ((1 - Real.exp (-B * a₀)) ^ 2)) ?_ ?_
  · exact (by unfold gI; fun_prop : Measurable (gI A B)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gI_nonneg hAB (ha₀.le.trans (le_of_lt ha)))]
    exact gI_le hB ha₀ (le_of_lt ha)

/-- For `a ≥ 1/4`: `∫_{1/4}^∞ g ≤ e^{-A/4}/(A (1 - e^{-B/4})²)`. -/
lemma integral_gI_Ioi_quarter_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B) :
    ∫ a in Ioi (1 / 4 : ℝ), gI A B a ≤
      Real.exp (-A * (1 / 4)) / (A * (1 - Real.exp (-B * (1 / 4))) ^ 2) := by
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  calc ∫ a in Ioi (1 / 4 : ℝ), gI A B a
      ≤ ∫ a in Ioi (1 / 4 : ℝ), Real.exp (-A * a) / (1 - Real.exp (-B * (1 / 4))) ^ 2 := by
        refine integral_mono_of_nonneg ?_
          ((exp_neg_integrableOn_Ioi _ hA).div_const _) ?_
        · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦
            gI_nonneg hAB (hq.le.trans (le_of_lt ha))
        · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦
            gI_le hB hq (le_of_lt ha)
    _ = Real.exp (-A * (1 / 4)) / (A * (1 - Real.exp (-B * (1 / 4))) ^ 2) := by
        rw [integral_div, integral_exp_mul_Ioi (by linarith) (1 / 4)]
        have := one_sub_exp_pos hB hq
        field_simp

/-! ### The integral in `y`, for fixed `a ≤ 1/4` -/

/-- The Fubini integrand `G(y, a) = y^{-1/2} g(log y, a)`. -/
noncomputable def Gfub (N y a : ℝ) : ℝ := y ^ (-(1 / 2 : ℝ)) * gI (Real.log y) (Real.log N) a

/-- The algebra behind `(32/3) a N^{1/2-a}`: with `X = N^{1/2-a}`, `Z = 2^{1/2-a}` and
`W = N^{-2a} 2^{1/2+a} ≤ Z`. -/
lemma alg_bound {a X Z W : ℝ} (ha : 0 < a) (ha4 : a ≤ 1 / 4) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hWZ : W ≤ Z) : (X - Z) / (1 / 2 - a) - (X - W) / (1 / 2 + a) ≤ 32 / 3 * (a * X) := by
  have hp : 0 < 1 / 2 - a := by linarith
  have hq : 0 < 1 / 2 + a := by linarith
  rw [div_sub_div _ _ hp.ne' hq.ne', div_le_iff₀ (mul_pos hp hq)]
  have h1 : (1 / 2 - a) * W ≤ (1 / 2 - a) * Z := mul_le_mul_of_nonneg_left hWZ hp.le
  have h2 : 0 ≤ a * Z := mul_nonneg ha.le hZ
  have h3 : 0 ≤ a * X * ((1 / 2 - a) * (1 / 2 + a) - 3 / 16) :=
    mul_nonneg (mul_nonneg ha.le hX) (by nlinarith)
  nlinarith

/-- `∫_2^N y^{-1/2} g(log y, a) dy ≤ (32/3) √N a e^{-Ba}/(1 - e^{-Ba})²` for `0 < a ≤ 1/4`. -/
lemma integral_y_le {N a : ℝ} (hN : 2 ≤ N) (ha : 0 < a) (ha4 : a ≤ 1 / 4) :
    ∫ y in (2 : ℝ)..N, Gfub N y a ≤
      32 / 3 * Real.sqrt N *
        (a * Real.exp (-Real.log N * a) / (1 - Real.exp (-Real.log N * a)) ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hB0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hD0 : 0 < (1 - Real.exp (-Real.log N * a)) ^ 2 := by
    have := one_sub_exp_pos hB0 ha
    positivity
  have hpt : EqOn (fun y ↦ Gfub N y a) (fun y ↦ (y ^ (-(1 / 2 : ℝ) - a) -
      Real.exp (-2 * Real.log N * a) * y ^ (-(1 / 2 : ℝ) + a)) /
        (1 - Real.exp (-Real.log N * a)) ^ 2) (uIcc 2 N) := by
    intro y hy
    rw [uIcc_of_le hN] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    simp only [Gfub, gI, Real.rpow_def_of_pos hy0]
    rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  have hexp : (-(1 / 2 : ℝ) - a + 1) = 1 / 2 - a := by ring
  have hexp' : (-(1 / 2 : ℝ) + a + 1) = 1 / 2 + a := by ring
  have e1 : N ^ (1 / 2 - a) = Real.exp (Real.log N * (1 / 2 - a)) := Real.rpow_def_of_pos hN0 _
  have e3 : Real.exp (-2 * Real.log N * a) * N ^ (1 / 2 + a) =
      Real.exp (Real.log N * (1 / 2 - a)) := by
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
    ring_nf
  have e4 : Real.exp (-2 * Real.log N * a) * (2 : ℝ) ^ (1 / 2 + a) ≤ (2 : ℝ) ^ (1 / 2 - a) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    exact Real.exp_le_exp.2 (by nlinarith)
  have e5 : Real.sqrt N * Real.exp (-Real.log N * a) = Real.exp (Real.log N * (1 / 2 - a)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN0, ← Real.exp_add]
    ring_nf
  have hR : 32 / 3 * Real.sqrt N *
      (a * Real.exp (-Real.log N * a) / (1 - Real.exp (-Real.log N * a)) ^ 2) =
      32 / 3 * (a * Real.exp (Real.log N * (1 / 2 - a))) /
        (1 - Real.exp (-Real.log N * a)) ^ 2 := by
    rw [← e5]
    ring
  rw [hR]
  apply div_le_div_of_nonneg_right _ hD0.le
  rw [hexp, hexp', mul_div_assoc', mul_sub, e3, e1]
  exact alg_bound ha ha4 (Real.exp_pos _).le (by positivity) e4

/-! ### The integral in `a` -/

/-- `α(N^{-a})` as a function of `a`, for `B = log N`:
`Hα(a) = B a e^{-Ba}/(1 - e^{-Ba}) - log(1 - e^{-Ba})`. -/
noncomputable def Halpha (B a : ℝ) : ℝ :=
  B * a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) - Real.log (1 - Real.exp (-B * a))

lemma Halpha_nonneg {B a : ℝ} (hB : 0 < B) (ha : 0 < a) : 0 ≤ Halpha B a := by
  have h1 := one_sub_exp_pos hB ha
  have h2 : Real.log (1 - Real.exp (-B * a)) ≤ 0 :=
    Real.log_nonpos h1.le (by linarith [Real.exp_pos (-B * a)])
  have h3 : 0 ≤ B * a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) := by positivity
  unfold Halpha
  linarith

lemma hasDerivAt_Halpha {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    HasDerivAt (fun x ↦ -Halpha B x / B ^ 2)
      (a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) ^ 2) a := by
  have h1 := one_sub_exp_pos hB ha
  have hE : HasDerivAt (fun x ↦ Real.exp (-B * x)) (Real.exp (-B * a) * -B) a := by
    simpa using ((hasDerivAt_id a).const_mul (-B)).exp
  have hden : HasDerivAt (fun x ↦ 1 - Real.exp (-B * x)) (-(Real.exp (-B * a) * -B)) a :=
    (hasDerivAt_const a (1 : ℝ)).sub hE |>.congr_deriv (by ring)
  have hnum : HasDerivAt (fun x ↦ B * x * Real.exp (-B * x))
      (B * 1 * Real.exp (-B * a) + B * a * (Real.exp (-B * a) * -B)) a :=
    ((hasDerivAt_id a).const_mul B).mul hE
  have h := ((hnum.div hden h1.ne').sub (hden.log h1.ne')).neg.div_const (B ^ 2)
  unfold Halpha
  have hB' : B ≠ 0 := hB.ne'
  have h1' : 1 - Real.exp (-B * a) ≠ 0 := h1.ne'
  convert h using 1
  all_goals first
    | rfl
    | (field_simp; ring)

lemma continuousOn_aIntegrand {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ContinuousOn (fun a ↦ a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) ^ 2) (Ici δ) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha ↦ ?_
  exact pow_ne_zero _ (one_sub_exp_pos hB (hδ.trans_le ha)).ne'

/-- `∫_δ^{1/4} a e^{-Ba}/(1 - e^{-Ba})² da ≤ α(N^{-δ})/B²`. -/
lemma integral_a_le {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∫ a in δ..(1 / 4 : ℝ), a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) ^ 2 ≤
      Halpha B δ / B ^ 2 := by
  have hderiv : ∀ x ∈ uIcc δ (1 / 4 : ℝ), HasDerivAt (fun x ↦ -Halpha B x / B ^ 2)
      (x * Real.exp (-B * x) / (1 - Real.exp (-B * x)) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hδ4] at hx
    exact hasDerivAt_Halpha hB (hδ.trans_le hx.1)
  have hint : IntervalIntegrable
      (fun a ↦ a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) ^ 2) volume δ (1 / 4) := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_aIntegrand hB hδ).mono ?_)
    rw [uIcc_of_le hδ4]
    exact Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have := Halpha_nonneg hB (by norm_num : (0 : ℝ) < 1 / 4)
  have hB2 : 0 < B ^ 2 := by positivity
  rw [neg_div, neg_div, sub_neg_eq_add, ← sub_eq_neg_add, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hB2.le

lemma Halpha_eq {N δ : ℝ} (hN : 0 < N) :
    Halpha (Real.log N) δ = N ^ (-δ) / (1 - N ^ (-δ)) * Real.log (1 / N ^ (-δ)) +
      Real.log (1 / (1 - N ^ (-δ))) := by
  have hu : N ^ (-δ) = Real.exp (-Real.log N * δ) := by
    rw [Real.rpow_def_of_pos hN]
    ring_nf
  rw [hu, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_exp]
  unfold Halpha
  ring

/-! ### The tail `a ≥ 1/4` -/

lemma integral_tail_le {N C : ℝ} (hC : 0 ≤ C) :
    ∫ y in (2 : ℝ)..N, y ^ (-(3 / 4 : ℝ)) / C ≤ 4 * N ^ (1 / 4 : ℝ) / C := by
  rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by norm_num))]
  have e : (-(3 / 4 : ℝ) + 1) = 1 / 4 := by norm_num
  rw [e]
  apply div_le_div_of_nonneg_right _ hC
  have h2 : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have : (N ^ (1 / 4 : ℝ) - 2 ^ (1 / 4 : ℝ)) / (1 / 4) = 4 * N ^ (1 / 4 : ℝ) - 4 * 2 ^ (1 / 4 : ℝ) := by
    ring
  rw [this]
  linarith

/-! ### Lemma 4.2 -/

/-- `f(y) = y^{-1/2} I(y)`, so that `a_n = Λ(n) f(n)`. -/
noncomputable def fI (N δ y : ℝ) : ℝ := y ^ (-(1 / 2 : ℝ)) * weightI N δ y

lemma coeffA_eq (N δ : ℝ) (n : ℕ) : coeffA N δ n = ArithmeticFunction.vonMangoldt n * fI N δ n := by
  simp only [coeffA, fI, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  ring

lemma psi_two : Chebyshev.psi 2 = Real.log 2 := by
  rw [Chebyshev.psi, Nat.floor_ofNat, show Finset.Ioc 0 2 = {1, 2} by decide,
    Finset.sum_pair (by norm_num), ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp

/-- **Lemma 4.2**, from Rosser and Schoenfeld's `ψ(x) < 1.03883 x`. -/
theorem proof_lemma_4_2 (hRS : Inputs.PsiBoundRS62) : lemma_4_2 := by
  intro N δ hN4 hδ hδ4
  have hN0 : 0 < N := by linarith
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hN1 : 1 < N := by linarith
  have hB0 : 0 < Real.log N := Real.log_pos hN1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `I ≥ 0` on `(0, N]` and `I(N) = 0`
  have hI_nonneg : ∀ y, 0 < y → y ≤ N → 0 ≤ weightI N δ y := by
    intro y hy hyN
    rw [weightI_eq_gI hN0 hy]
    exact setIntegral_nonneg measurableSet_Ioi fun a ha ↦
      gI_nonneg (Real.log_le_log hy hyN) (hδ.le.trans (le_of_lt ha))
  have hI_N : weightI N δ N = 0 := by
    rw [weightI_eq_gI hN0 hN0]
    have : ∀ a, gI (Real.log N) (Real.log N) a = 0 := fun a ↦ by
      unfold gI
      ring_nf
    simp [this]
  have hII := proof_lemma_3_4_ii N δ hN1 hδ
  have hI_anti : AntitoneOn (weightI N δ) (Icc 2 N) := by
    intro y₁ hy₁ y₂ hy₂ h12
    rcases eq_or_lt_of_le hy₂.2 with h | h
    · rw [h, hI_N]
      exact hI_nonneg y₁ (by linarith [hy₁.1]) hy₁.2
    · exact hII.2 ⟨hy₁.1, lt_of_le_of_lt h12 h⟩ ⟨hy₂.1, h⟩ h12
  have hf_anti : AntitoneOn (fI N δ) (Icc 2 N) := by
    intro y₁ hy₁ y₂ hy₂ h12
    have h1 : 0 < y₁ := by linarith [hy₁.1]
    have hpow : y₂ ^ (-(1 / 2 : ℝ)) ≤ y₁ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1 h12 (by norm_num)
    have hI2 : 0 ≤ weightI N δ y₂ := hI_nonneg y₂ (by linarith [hy₂.1]) hy₂.2
    have hp1 : 0 ≤ y₁ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h1.le _
    calc fI N δ y₂ ≤ y₁ ^ (-(1 / 2 : ℝ)) * weightI N δ y₂ := mul_le_mul_of_nonneg_right hpow hI2
      _ ≤ fI N δ y₁ := mul_le_mul_of_nonneg_left (hI_anti hy₁ hy₂ h12) hp1
  have hfN : fI N δ N = 0 := by simp [fI, hI_N]
  have hcoeff_nonneg : ∀ n ∈ Finset.range ⌈N⌉₊, 0 ≤ coeffA N δ n := by
    intro n hn
    have hnN : (n : ℝ) < N := Nat.lt_ceil.1 (Finset.mem_range.1 hn)
    unfold coeffA
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
        (hI_nonneg n (by exact_mod_cast hpos) hnN.le)
  constructor
  · -- `X(t) ≤ ∑ a_n`, since `a_n ≥ 0`
    intro t
    have h : ∀ n ∈ Finset.range ⌈N⌉₊,
        -coeffA N δ n ≤ coeffA N δ n * Real.cos (t * Real.log n) := by
      intro n hn
      have := Real.neg_one_le_cos (t * Real.log n)
      nlinarith [hcoeff_nonneg n hn]
    have hs := Finset.sum_le_sum h
    rw [Finset.sum_neg_distrib] at hs
    unfold dirichletX
    linarith
  -- the bound for `∑ a_n`
  -- (a) `∑_{n<N} a_n = log 2 · f(2) + ∑_{2<n<N} Λ(n) f(n)`
  have hceil : 3 ≤ ⌈N⌉₊ := by
    have : (3 : ℝ) ≤ ⌈N⌉₊ := by linarith [Nat.le_ceil N]
    exact_mod_cast this
  have hsum : ∑ n ∈ Finset.range ⌈N⌉₊, coeffA N δ n = Real.log 2 * fI N δ 2 +
      ∑ n ∈ Finset.Ioo 2 ⌈N⌉₊, ArithmeticFunction.vonMangoldt n * fI N δ n := by
    simp only [coeffA_eq]
    rw [← Finset.sum_range_add_sum_Ico _ hceil,
      show Finset.Ico 3 ⌈N⌉₊ = Finset.Ioo 2 ⌈N⌉₊ from Finset.Ico_add_one_left_eq_Ioo 2 _]
    simp [Finset.sum_range_succ, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  -- (b) Lemma 3.4 (iii) at `Y = 2`
  have hpsi : ∀ y ∈ Icc (2 : ℝ) N,
      cumSum (fun n ↦ ArithmeticFunction.vonMangoldt n) y ≤ 1.03883 * y := by
    intro y hy
    rw [cumSum_vonMangoldt]
    exact (hRS y (by linarith [hy.1])).le
  have hmain := sum_mul_le_of_antitoneOn (a := fun n ↦ ArithmeticFunction.vonMangoldt n)
    (by norm_num : (0 : ℝ) ≤ 1.03883) (by norm_num : (0 : ℝ) ≤ 2) hN2 hf_anti hfN hpsi
  rw [cumSum_vonMangoldt, Nat.floor_ofNat, psi_two] at hmain
  -- (c) `2 f(2) ≤ √2/((1 - u)² log 2)`, by Lemma 3.4 (ii)
  have hu1 : N ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  have hden : 0 < (1 - N ^ (-δ)) ^ 2 * Real.log 2 := by
    have : 0 < 1 - N ^ (-δ) := by linarith
    positivity
  have hf2 : 2 * fI N δ 2 ≤ Real.sqrt 2 / ((1 - N ^ (-δ)) ^ 2 * Real.log 2) := by
    have hb := hII.1 2 le_rfl (by linarith)
    have h2δ : (2 : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hsq : 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num)]
      have hh : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have hpos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      field_simp
      linarith
    calc 2 * fI N δ 2 = Real.sqrt 2 * weightI N δ 2 := by rw [fI, ← hsq]; ring
      _ ≤ Real.sqrt 2 * (2 ^ (-δ) / ((1 - N ^ (-δ)) ^ 2 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 * (1 / ((1 - N ^ (-δ)) ^ 2 * Real.log 2)) := by
          gcongr
      _ = Real.sqrt 2 / ((1 - N ^ (-δ)) ^ 2 * Real.log 2) := by ring
  -- (d) `∫_2^N f`
  have hC0 : 0 < (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2 := by
    have := one_sub_exp_pos hB0 (by norm_num : (0 : ℝ) < 1 / 4)
    positivity
  have hGcont : ContinuousOn (Function.uncurry (Gfub N)) (Icc 2 N ×ˢ Icc δ (1 / 4)) := by
    have hfst : ∀ p ∈ Icc (2 : ℝ) N ×ˢ Icc δ (1 / 4), 0 < p.1 := fun p hp ↦ by
      linarith [hp.1.1]
    have hsnd : ∀ p ∈ Icc (2 : ℝ) N ×ˢ Icc δ (1 / 4), 0 < p.2 := fun p hp ↦ by
      linarith [hp.2.1]
    have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.1) (Icc 2 N ×ˢ Icc δ (1 / 4)) :=
      continuousOn_fst.log fun p hp ↦ (hfst p hp).ne'
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(1 / 2 : ℝ))) (Icc 2 N ×ˢ Icc δ (1 / 4)) :=
      continuousOn_fst.rpow_const fun p hp ↦ Or.inl (hfst p hp).ne'
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-Real.log p.1 * p.2) -
        Real.exp ((Real.log p.1 - 2 * Real.log N) * p.2)) (Icc 2 N ×ˢ Icc δ (1 / 4)) :=
      ((hlog.neg.mul continuousOn_snd).rexp).sub
        (((hlog.sub continuousOn_const).mul continuousOn_snd).rexp)
    have hdenc : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - Real.exp (-Real.log N * p.2)) ^ 2)
        (Icc 2 N ×ˢ Icc δ (1 / 4)) := by fun_prop
    exact hpow.mul (hnum.div hdenc fun p hp ↦ pow_ne_zero _ (one_sub_exp_pos hB0 (hsnd p hp)).ne')
  have hGint : IntegrableOn (Function.uncurry (Gfub N)) (uIoc 2 N ×ˢ uIoc δ (1 / 4)) := by
    refine (hGcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le hN2, uIoc_of_le hδ4]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hMint : IntervalIntegrable (fun y ↦ ∫ a in δ..(1 / 4 : ℝ), Gfub N y a) volume 2 N := by
    have h2 : Integrable (Function.uncurry (Gfub N))
        ((volume.restrict (uIoc 2 N)).prod (volume.restrict (uIoc δ (1 / 4)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hGint
    have hfun : (fun y ↦ ∫ a in δ..(1 / 4 : ℝ), Gfub N y a) =
        fun y ↦ ∫ a, Function.uncurry (Gfub N) (y, a) ∂(volume.restrict (uIoc δ (1 / 4))) := by
      funext y
      rw [intervalIntegral.integral_of_le hδ4, uIoc_of_le hδ4]
      rfl
    rw [intervalIntegrable_iff, hfun]
    exact h2.integral_prod_left
  have hEint : IntervalIntegrable (fun y ↦ y ^ (-(3 / 4 : ℝ)) /
      (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2)) volume 2 N :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).div_const _
  have hpt : ∀ y ∈ Icc (2 : ℝ) N, fI N δ y ≤ (∫ a in δ..(1 / 4 : ℝ), Gfub N y a) +
      y ^ (-(3 / 4 : ℝ)) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hA : 0 < Real.log y := Real.log_pos (by linarith [hy.1])
    have hAB : Real.log y ≤ Real.log N := Real.log_le_log hy0 hy.2
    have hA2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy.1
    have hint := integrableOn_gI hA hB0 hAB hδ
    have hsplit : weightI N δ y = (∫ a in Ioc δ (1 / 4), gI (Real.log y) (Real.log N) a) +
        ∫ a in Ioi (1 / 4 : ℝ), gI (Real.log y) (Real.log N) a := by
      rw [weightI_eq_gI hN0 hy0, ← Ioc_union_Ioi_eq_Ioi hδ4]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hδ4))
    have hM : (∫ a in δ..(1 / 4 : ℝ), Gfub N y a) =
        y ^ (-(1 / 2 : ℝ)) * ∫ a in Ioc δ (1 / 4), gI (Real.log y) (Real.log N) a := by
      rw [intervalIntegral.integral_of_le hδ4]
      exact integral_const_mul _ _
    have hJ2 := integral_gI_Ioi_quarter_le hA hB0 hAB
    have hpow : y ^ (-(1 / 2 : ℝ)) * Real.exp (-Real.log y * (1 / 4)) = y ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hy0, ← Real.exp_add]
      ring_nf
    have hp0 : 0 ≤ y ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy0.le _
    have htail : y ^ (-(1 / 2 : ℝ)) * ∫ a in Ioi (1 / 4 : ℝ), gI (Real.log y) (Real.log N) a ≤
        y ^ (-(3 / 4 : ℝ)) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2) := by
      calc y ^ (-(1 / 2 : ℝ)) * ∫ a in Ioi (1 / 4 : ℝ), gI (Real.log y) (Real.log N) a
          ≤ y ^ (-(1 / 2 : ℝ)) * (Real.exp (-Real.log y * (1 / 4)) /
              (Real.log y * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2)) :=
            mul_le_mul_of_nonneg_left hJ2 hp0
        _ = y ^ (-(3 / 4 : ℝ)) / (Real.log y * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2) := by
            rw [← hpow]
            ring
        _ ≤ y ^ (-(3 / 4 : ℝ)) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2) := by
            apply div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) (by positivity)
            exact mul_le_mul_of_nonneg_right hA2 hC0.le
    rw [fI, hsplit, mul_add, hM]
    linarith
  have hfint : IntervalIntegrable (fI N δ) volume 2 N :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hN2]; exact hf_anti)
  have hI1 := intervalIntegral.integral_mono_on hN2 hfint (hMint.add hEint) hpt
  rw [intervalIntegral.integral_add hMint hEint,
    intervalIntegral_intervalIntegral_swap hGint] at hI1
  have hIa : ∫ a in δ..(1 / 4 : ℝ), ∫ y in (2 : ℝ)..N, Gfub N y a ≤
      ∫ a in δ..(1 / 4 : ℝ), 32 / 3 * Real.sqrt N *
        (a * Real.exp (-Real.log N * a) / (1 - Real.exp (-Real.log N * a)) ^ 2) := by
    rw [intervalIntegral.integral_of_le hδ4, intervalIntegral.integral_of_le hδ4]
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦ ?_
      refine intervalIntegral.integral_nonneg hN2 fun y hy ↦ ?_
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
        (gI_nonneg (Real.log_le_log (by linarith [hy.1]) hy.2) (hδ.le.trans ha.1.le))
    · exact (((continuousOn_aIntegrand hB0 hδ).mono Icc_subset_Ici_self).const_smul
        (32 / 3 * Real.sqrt N)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦
        integral_y_le hN2 (hδ.trans ha.1) ha.2
  rw [intervalIntegral.integral_const_mul] at hIa
  have hα := integral_a_le hB0 hδ hδ4
  have htail := integral_tail_le (N := N) (mul_pos hlog2 hC0).le
  -- (e) assembly
  have hint_f : ∫ y in (2 : ℝ)..N, fI N δ y ≤
      32 / 3 * Real.sqrt N * (Halpha (Real.log N) δ / Real.log N ^ 2) +
        4 * N ^ (1 / 4 : ℝ) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2) := by
    have hsN : 0 ≤ 32 / 3 * Real.sqrt N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hα hsN]
  have hq : N ^ (-(1 / 4) : ℝ) = Real.exp (-Real.log N * (1 / 4)) := by
    rw [Real.rpow_def_of_pos hN0]
    ring_nf
  rw [hsum]
  rw [Halpha_eq hN0] at hint_f
  rw [hq]
  have hfin : Real.log 2 * fI N δ 2 +
      ∑ n ∈ Finset.Ioo 2 ⌈N⌉₊, ArithmeticFunction.vonMangoldt n * fI N δ n ≤
      1.03883 * (2 * fI N δ 2 + ∫ y in (2 : ℝ)..N, fI N δ y) := by
    linarith
  refine hfin.trans ?_
  have hc : (0 : ℝ) ≤ 1.03883 := by norm_num
  apply mul_le_mul_of_nonneg_left _ hc
  have e4 : 4 * N ^ (1 / 4 : ℝ) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2) =
      4 / Real.log 2 * (N ^ (1 / 4 : ℝ) / (1 - Real.exp (-Real.log N * (1 / 4))) ^ 2) := by
    field_simp
  have e32 : 32 / 3 * Real.sqrt N * ((N ^ (-δ) / (1 - N ^ (-δ)) * Real.log (1 / N ^ (-δ)) +
      Real.log (1 / (1 - N ^ (-δ)))) / Real.log N ^ 2) =
      32 / 3 * (N ^ (-δ) / (1 - N ^ (-δ)) * Real.log (1 / N ^ (-δ)) +
        Real.log (1 / (1 - N ^ (-δ)))) * Real.sqrt N / Real.log N ^ 2 := by
    ring
  rw [e4, e32] at hint_f
  linarith

end MertensNote
