/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.ThreeLinesQ
import MertensNote.Proofs.Asymptotic

/-!
# The bound for `∑_{n<N} a*_n` under QRH(7/8) (the end of §4.2 of the note)

The note: "In place of Lemma 4.2 we use
`∑_{n<N} a*_n ≤ c₀(2f(2) + (512/3) α(u) N^{1/8}/D² + (16/log 2) N^{1/16}/(1 - N^{-1/16})² + 1.5)`,
`f(y) = (I(y, δ) + I(y, δ̄))/(y^{7/8} + y^{1/8})`, which is proved in the same way: the integral over
`a` is split at `1/16` instead of `1/4`, and the term with `δ̄` contributes at most
`(1 - N^{-δ̄})^{-2} ∫_2^∞ y^{-13/8} dy/log 2 ≤ 1.5`."

Here: `a*_n = Λ(n) f(n)` (`coeffAQ_eq`), and Lemma 3.4 (iii) at `Y = 2` gives
`∑_{n<N} a*_n ≤ c₀ (2 f(2) + ∫_2^N f)`. Then `2 f(2) ≤ (√2/2)(I(2, δ) + I(2, δ̄))` (as
`2^{7/8} + 2^{1/8} ≥ 2√2`), with Lemma 3.4 (ii) for both; and `∫_2^N f ≤ ∫_2^N y^{-7/8} I(y, δ) dy +
∫_2^N y^{-7/8} I(y, δ̄) dy`. The first is as in Lemma 4.2, with the split at `1/16`; the second is at
most `(8/5) 2^{-5/8}/(log 2 (1 - ū)²) ≤ 1.5/(1 - ū)²`, `ū = N^{-δ̄}`. The statement keeps the factor
`(1 - ū)^{-2}` (the note's `1.5` assumes `N` large).
-/

open Finset Real MeasureTheory Set

namespace MertensNote

/-- For `a ≥ 1/16`: `∫_{1/16}^∞ g ≤ e^{-A/16}/(A (1 - e^{-B/16})²)`. -/
lemma integral_gI_Ioi_sixteenth_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B) :
    ∫ a in Ioi (1 / 16 : ℝ), gI A B a ≤
      Real.exp (-A * (1 / 16)) / (A * (1 - Real.exp (-B * (1 / 16))) ^ 2) := by
  have hq : (0 : ℝ) < 1 / 16 := by norm_num
  calc ∫ a in Ioi (1 / 16 : ℝ), gI A B a
      ≤ ∫ a in Ioi (1 / 16 : ℝ), Real.exp (-A * a) / (1 - Real.exp (-B * (1 / 16))) ^ 2 := by
        refine integral_mono_of_nonneg ?_
          ((exp_neg_integrableOn_Ioi _ hA).div_const _) ?_
        · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦
            gI_nonneg hAB (hq.le.trans (le_of_lt ha))
        · exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦
            gI_le hB hq (le_of_lt ha)
    _ = Real.exp (-A * (1 / 16)) / (A * (1 - Real.exp (-B * (1 / 16))) ^ 2) := by
        rw [integral_div, integral_exp_mul_Ioi (by linarith) (1 / 16)]
        have := one_sub_exp_pos hB hq
        field_simp

/-- The Fubini integrand `y^{-7/8} g(log y, a)`. -/
noncomputable def GfubQ (N y a : ℝ) : ℝ := y ^ (-(7 / 8 : ℝ)) * gI (Real.log y) (Real.log N) a

/-- The algebra behind `(512/3) a N^{1/8-a}`: with `X = N^{1/8-a}`, `Z = 2^{1/8-a}` and
`W = N^{-2a} 2^{1/8+a} ≤ Z`. -/
lemma alg_boundQ {a X Z W : ℝ} (ha : 0 < a) (ha4 : a ≤ 1 / 16) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hWZ : W ≤ Z) : (X - Z) / (1 / 8 - a) - (X - W) / (1 / 8 + a) ≤ 512 / 3 * (a * X) := by
  have hp : 0 < 1 / 8 - a := by linarith
  have hq : 0 < 1 / 8 + a := by linarith
  rw [div_sub_div _ _ hp.ne' hq.ne', div_le_iff₀ (mul_pos hp hq)]
  have h1 : (1 / 8 - a) * W ≤ (1 / 8 - a) * Z := mul_le_mul_of_nonneg_left hWZ hp.le
  have h2 : 0 ≤ a * Z := mul_nonneg ha.le hZ
  have h3 : 0 ≤ a * X * ((1 / 8 - a) * (1 / 8 + a) - 3 / 256) :=
    mul_nonneg (mul_nonneg ha.le hX) (by nlinarith)
  nlinarith

/-- `∫_2^N y^{-7/8} g(log y, a) dy ≤ (512/3) N^{1/8} a e^{-Ba}/(1 - e^{-Ba})²` for `0 < a ≤ 1/16`. -/
lemma integral_y_leQ {N a : ℝ} (hN : 2 ≤ N) (ha : 0 < a) (ha4 : a ≤ 1 / 16) :
    ∫ y in (2 : ℝ)..N, GfubQ N y a ≤
      512 / 3 * N ^ (1 / 8 : ℝ) *
        (a * Real.exp (-Real.log N * a) / (1 - Real.exp (-Real.log N * a)) ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hB0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hD0 : 0 < (1 - Real.exp (-Real.log N * a)) ^ 2 := by
    have := one_sub_exp_pos hB0 ha
    positivity
  have hpt : EqOn (fun y ↦ GfubQ N y a) (fun y ↦ (y ^ (-(7 / 8 : ℝ) - a) -
      Real.exp (-2 * Real.log N * a) * y ^ (-(7 / 8 : ℝ) + a)) /
        (1 - Real.exp (-Real.log N * a)) ^ 2) (uIcc 2 N) := by
    intro y hy
    rw [uIcc_of_le hN] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    simp only [GfubQ, gI, Real.rpow_def_of_pos hy0]
    rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  have hexp : (-(7 / 8 : ℝ) - a + 1) = 1 / 8 - a := by ring
  have hexp' : (-(7 / 8 : ℝ) + a + 1) = 1 / 8 + a := by ring
  have e1 : N ^ (1 / 8 - a) = Real.exp (Real.log N * (1 / 8 - a)) := Real.rpow_def_of_pos hN0 _
  have e3 : Real.exp (-2 * Real.log N * a) * N ^ (1 / 8 + a) =
      Real.exp (Real.log N * (1 / 8 - a)) := by
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
    ring_nf
  have e4 : Real.exp (-2 * Real.log N * a) * (2 : ℝ) ^ (1 / 8 + a) ≤ (2 : ℝ) ^ (1 / 8 - a) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    exact Real.exp_le_exp.2 (by nlinarith)
  have e5 : N ^ (1 / 8 : ℝ) * Real.exp (-Real.log N * a) = Real.exp (Real.log N * (1 / 8 - a)) := by
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
    ring_nf
  have hR : 512 / 3 * N ^ (1 / 8 : ℝ) *
      (a * Real.exp (-Real.log N * a) / (1 - Real.exp (-Real.log N * a)) ^ 2) =
      512 / 3 * (a * Real.exp (Real.log N * (1 / 8 - a))) /
        (1 - Real.exp (-Real.log N * a)) ^ 2 := by
    rw [← e5]
    ring
  rw [hR]
  apply div_le_div_of_nonneg_right _ hD0.le
  rw [hexp, hexp', mul_div_assoc', mul_sub, e3, e1]
  exact alg_boundQ ha ha4 (Real.exp_pos _).le (by positivity) e4

/-- `∫_δ^{1/16} a e^{-Ba}/(1 - e^{-Ba})² da ≤ α(N^{-δ})/B²`. -/
lemma integral_a_leQ {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 16) :
    ∫ a in δ..(1 / 16 : ℝ), a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) ^ 2 ≤
      Halpha B δ / B ^ 2 := by
  have hderiv : ∀ x ∈ uIcc δ (1 / 16 : ℝ), HasDerivAt (fun x ↦ -Halpha B x / B ^ 2)
      (x * Real.exp (-B * x) / (1 - Real.exp (-B * x)) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hδ4] at hx
    exact hasDerivAt_Halpha hB (hδ.trans_le hx.1)
  have hint : IntervalIntegrable
      (fun a ↦ a * Real.exp (-B * a) / (1 - Real.exp (-B * a)) ^ 2) volume δ (1 / 16) := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_aIntegrand hB hδ).mono ?_)
    rw [uIcc_of_le hδ4]
    exact Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have := Halpha_nonneg hB (by norm_num : (0 : ℝ) < 1 / 16)
  have hB2 : 0 < B ^ 2 := by positivity
  rw [neg_div, neg_div, sub_neg_eq_add, ← sub_eq_neg_add, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hB2.le

/-- `∫_2^N y^{-15/16}/C ≤ 16 N^{1/16}/C`. -/
lemma integral_tail_leQ {N C : ℝ} (hC : 0 ≤ C) :
    ∫ y in (2 : ℝ)..N, y ^ (-(15 / 16 : ℝ)) / C ≤ 16 * N ^ (1 / 16 : ℝ) / C := by
  rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by norm_num))]
  have e : (-(15 / 16 : ℝ) + 1) = 1 / 16 := by norm_num
  rw [e]
  apply div_le_div_of_nonneg_right _ hC
  have h2 : 0 ≤ (2 : ℝ) ^ (1 / 16 : ℝ) := by positivity
  have : (N ^ (1 / 16 : ℝ) - 2 ^ (1 / 16 : ℝ)) / (1 / 16) =
      16 * N ^ (1 / 16 : ℝ) - 16 * 2 ^ (1 / 16 : ℝ) := by
    ring
  rw [this]
  linarith

/-- `∫_2^N y^{-13/8} dy ≤ (8/5) 2^{-5/8}`. -/
lemma integral_rpow_13_8_le {N : ℝ} (hN : 2 ≤ N) :
    ∫ y in (2 : ℝ)..N, y ^ (-(13 / 8 : ℝ)) ≤ 8 / 5 * (2 : ℝ) ^ (-(5 / 8 : ℝ)) := by
  rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
    rw [Set.mem_uIcc] at h
    rcases h with h | h <;> linarith [h.1, h.2]⟩)]
  have e : (-(13 / 8 : ℝ) + 1) = -(5 / 8) := by norm_num
  rw [e]
  have hN0 : 0 ≤ N ^ (-(5 / 8 : ℝ)) := by positivity
  have : (N ^ (-(5 / 8 : ℝ)) - 2 ^ (-(5 / 8 : ℝ))) / (-(5 / 8)) =
      8 / 5 * 2 ^ (-(5 / 8 : ℝ)) - 8 / 5 * N ^ (-(5 / 8 : ℝ)) := by ring
  rw [this]
  linarith

/-- `2^{-5/8} ≤ 0.6485`. -/
lemma two_rpow_neg_five_eighths_le : (2 : ℝ) ^ (-(5 / 8 : ℝ)) ≤ 0.6485 := by
  have h0 : 0 ≤ (2 : ℝ) ^ (-(5 / 8 : ℝ)) := by positivity
  have h8 : ((2 : ℝ) ^ (-(5 / 8 : ℝ))) ^ (8 : ℕ) = 1 / 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra h
  push Not at h
  have : (0.6485 : ℝ) ^ 8 < ((2 : ℝ) ^ (-(5 / 8 : ℝ))) ^ 8 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [h8] at this
  norm_num at this

/-- `2^{7/8} + 2^{1/8} ≥ 2√2`. -/
lemma two_sqrt_two_le : 2 * Real.sqrt 2 ≤ (2 : ℝ) ^ (7 / 8 : ℝ) + (2 : ℝ) ^ (1 / 8 : ℝ) := by
  have ha : 0 ≤ (2 : ℝ) ^ (7 / 8 : ℝ) := by positivity
  have hb : 0 ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := by positivity
  have hab : (2 : ℝ) ^ (7 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sq_nonneg ((2 : ℝ) ^ (7 / 8 : ℝ) - (2 : ℝ) ^ (1 / 8 : ℝ))]

/-- `f(y) = (I(y, δ) + I(y, δ̄))/(y^{7/8} + y^{1/8})`, so that `a*_n = Λ(n) f(n)`. -/
noncomputable def fIQ (N δ y : ℝ) : ℝ :=
  (weightI N δ y + weightI N (δ + 3 / 4) y) / (y ^ (7 / 8 : ℝ) + y ^ (1 / 8 : ℝ))

lemma coeffAQ_eq (N δ : ℝ) (n : ℕ) :
    coeffAQ N δ n = ArithmeticFunction.vonMangoldt n * fIQ N δ n := by
  simp only [coeffAQ, fIQ]
  ring

/-- **The bound for `∑_{n<N} a*_n`** (the note, end of §4.2), from Rosser and Schoenfeld's
`ψ(x) < 1.03883 x`: with `u = N^{-δ}`, `ū = N^{-(δ + 3/4)}` and
`α(u) = (u/(1 - u)) log(1/u) + log(1/(1 - u))`, for `N ≥ 4` and `0 < δ ≤ 1/16`, `max X* ≤ ∑ a*_n` and
`∑_{n<N} a*_n ≤ c₀((√2/2)(1/(1 - u)² + 1/(1 - ū)²)/log 2 + (512/3) α(u) N^{1/8}/log² N
  + (16/log 2) N^{1/16}/(1 - N^{-1/16})² + 1.5/(1 - ū)²)`. -/
theorem sum_coeffAQ_le (hRS : Inputs.PsiBoundRS62) {N δ : ℝ} (hN4 : 4 ≤ N) (hδ : 0 < δ)
    (hδ4 : δ ≤ 1 / 16) :
    (∀ t : ℝ, dirichletXQ N δ t ≤ ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N δ n) ∧
    ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N δ n ≤
      1.03883 * (Real.sqrt 2 / 2 / Real.log 2 *
          (1 / (1 - N ^ (-δ)) ^ 2 + 1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) +
        512 / 3 * (N ^ (-δ) / (1 - N ^ (-δ)) * Real.log (1 / N ^ (-δ)) +
          Real.log (1 / (1 - N ^ (-δ)))) * N ^ (1 / 8 : ℝ) / Real.log N ^ 2 +
        16 / Real.log 2 * (N ^ (1 / 16 : ℝ) / (1 - N ^ (-(1 / 16) : ℝ)) ^ 2) +
        1.5 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hN1 : 1 < N := by linarith
  have hB0 : 0 < Real.log N := Real.log_pos hN1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ' : 0 < δ + 3 / 4 := by linarith
  -- `I ≥ 0` on `(0, N]`, `I(N) = 0`, for both `δ` and `δ̄`
  have hI_nonneg : ∀ d : ℝ, 0 < d → ∀ y, 0 < y → y ≤ N → 0 ≤ weightI N d y := by
    intro d hd y hy hyN
    rw [weightI_eq_gI hN0 hy]
    exact setIntegral_nonneg measurableSet_Ioi fun a ha ↦
      gI_nonneg (Real.log_le_log hy hyN) (hd.le.trans (le_of_lt ha))
  have hI_N : ∀ d : ℝ, weightI N d N = 0 := by
    intro d
    rw [weightI_eq_gI hN0 hN0]
    have : ∀ a, gI (Real.log N) (Real.log N) a = 0 := fun a ↦ by
      unfold gI
      ring_nf
    simp [this]
  have hI_anti : ∀ d : ℝ, 0 < d → AntitoneOn (weightI N d) (Icc 2 N) := by
    intro d hd y₁ hy₁ y₂ hy₂ h12
    rcases eq_or_lt_of_le hy₂.2 with h | h
    · rw [h, hI_N]
      exact hI_nonneg d hd y₁ (by linarith [hy₁.1]) hy₁.2
    · exact (proof_lemma_3_4_ii N d hN1 hd).2 ⟨hy₁.1, lt_of_le_of_lt h12 h⟩ ⟨hy₂.1, h⟩ h12
  have hden_pos : ∀ y : ℝ, 0 < y → 0 < y ^ (7 / 8 : ℝ) + y ^ (1 / 8 : ℝ) := fun y hy ↦ by positivity
  have hf_anti : AntitoneOn (fIQ N δ) (Icc 2 N) := by
    intro y₁ hy₁ y₂ hy₂ h12
    have h1 : 0 < y₁ := by linarith [hy₁.1]
    have h2 : 0 < y₂ := by linarith [hy₂.1]
    have hnum : weightI N δ y₂ + weightI N (δ + 3 / 4) y₂ ≤
        weightI N δ y₁ + weightI N (δ + 3 / 4) y₁ :=
      add_le_add (hI_anti δ hδ hy₁ hy₂ h12) (hI_anti _ hδ' hy₁ hy₂ h12)
    have hnum0 : 0 ≤ weightI N δ y₂ + weightI N (δ + 3 / 4) y₂ :=
      add_nonneg (hI_nonneg δ hδ y₂ h2 hy₂.2) (hI_nonneg _ hδ' y₂ h2 hy₂.2)
    have hden : y₁ ^ (7 / 8 : ℝ) + y₁ ^ (1 / 8 : ℝ) ≤ y₂ ^ (7 / 8 : ℝ) + y₂ ^ (1 / 8 : ℝ) :=
      add_le_add (Real.rpow_le_rpow h1.le h12 (by norm_num))
        (Real.rpow_le_rpow h1.le h12 (by norm_num))
    unfold fIQ
    calc (weightI N δ y₂ + weightI N (δ + 3 / 4) y₂) / (y₂ ^ (7 / 8 : ℝ) + y₂ ^ (1 / 8 : ℝ))
        ≤ (weightI N δ y₂ + weightI N (δ + 3 / 4) y₂) /
            (y₁ ^ (7 / 8 : ℝ) + y₁ ^ (1 / 8 : ℝ)) :=
          div_le_div_of_nonneg_left hnum0 (hden_pos y₁ h1) hden
      _ ≤ _ := div_le_div_of_nonneg_right hnum (hden_pos y₁ h1).le
  have hfN : fIQ N δ N = 0 := by simp [fIQ, hI_N]
  have hcoeff_nonneg : ∀ n ∈ Finset.range ⌈N⌉₊, 0 ≤ coeffAQ N δ n := by
    intro n hn
    have hnN : (n : ℝ) < N := Nat.lt_ceil.1 (Finset.mem_range.1 hn)
    exact QRH.coeffAQ_nonneg hN0 hδ hnN.le
  constructor
  · -- `X*(t) ≤ ∑ a*_n`, since `a*_n ≥ 0`
    intro t
    have h : ∀ n ∈ Finset.range ⌈N⌉₊,
        -coeffAQ N δ n ≤ coeffAQ N δ n * Real.cos (t * Real.log n) := by
      intro n hn
      have := Real.neg_one_le_cos (t * Real.log n)
      nlinarith [hcoeff_nonneg n hn]
    have hs := Finset.sum_le_sum h
    rw [Finset.sum_neg_distrib] at hs
    unfold dirichletXQ
    linarith
  -- (a) `∑_{n<N} a*_n = log 2 · f(2) + ∑_{2<n<N} Λ(n) f(n)`
  have hceil : 3 ≤ ⌈N⌉₊ := by
    have : (3 : ℝ) ≤ ⌈N⌉₊ := by linarith [Nat.le_ceil N]
    exact_mod_cast this
  have hsum : ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N δ n = Real.log 2 * fIQ N δ 2 +
      ∑ n ∈ Finset.Ioo 2 ⌈N⌉₊, ArithmeticFunction.vonMangoldt n * fIQ N δ n := by
    simp only [coeffAQ_eq]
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
  -- (c) `2 f(2) ≤ (√2/2)(1/(1 - u)² + 1/(1 - ū)²)/log 2`, by Lemma 3.4 (ii)
  have hu1 : ∀ d : ℝ, 0 < d → N ^ (-d) < 1 := fun d hd ↦
    Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  have hI2 : ∀ d : ℝ, 0 < d → weightI N d 2 ≤ 1 / ((1 - N ^ (-d)) ^ 2 * Real.log 2) := by
    intro d hd
    have hb := (proof_lemma_3_4_ii N d hN1 hd).1 2 le_rfl (by linarith)
    have h2δ : (2 : ℝ) ^ (-d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hden : 0 < (1 - N ^ (-d)) ^ 2 * Real.log 2 := by
      have : 0 < 1 - N ^ (-d) := by linarith [hu1 d hd]
      positivity
    calc weightI N d 2 ≤ 2 ^ (-d) / ((1 - N ^ (-d)) ^ 2 * Real.log 2) := hb
      _ ≤ 1 / ((1 - N ^ (-d)) ^ 2 * Real.log 2) := div_le_div_of_nonneg_right h2δ hden.le
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hf2 : 2 * fIQ N δ 2 ≤ Real.sqrt 2 / 2 / Real.log 2 *
      (1 / (1 - N ^ (-δ)) ^ 2 + 1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) := by
    have hnum0 : 0 ≤ weightI N δ 2 + weightI N (δ + 3 / 4) 2 :=
      add_nonneg (hI_nonneg δ hδ 2 (by norm_num) hN2) (hI_nonneg _ hδ' 2 (by norm_num) hN2)
    have hden := two_sqrt_two_le
    have e : Real.sqrt 2 / 2 / Real.log 2 *
        (1 / (1 - N ^ (-δ)) ^ 2 + 1 / (1 - N ^ (-(δ + 3 / 4))) ^ 2) =
        Real.sqrt 2 / 2 * (1 / ((1 - N ^ (-δ)) ^ 2 * Real.log 2) +
          1 / ((1 - N ^ (-(δ + 3 / 4))) ^ 2 * Real.log 2)) := by
      field_simp
    rw [e]
    calc 2 * fIQ N δ 2 = 2 * (weightI N δ 2 + weightI N (δ + 3 / 4) 2) /
          ((2 : ℝ) ^ (7 / 8 : ℝ) + (2 : ℝ) ^ (1 / 8 : ℝ)) := by
          unfold fIQ; ring
      _ ≤ 2 * (weightI N δ 2 + weightI N (δ + 3 / 4) 2) / (2 * Real.sqrt 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = Real.sqrt 2 / 2 * (weightI N δ 2 + weightI N (δ + 3 / 4) 2) := by
          field_simp
          rw [Real.sq_sqrt (by norm_num)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hI2 δ hδ) (hI2 _ hδ')) (by positivity)
  -- (d) `∫_2^N f ≤ ∫_2^N y^{-7/8} I(y, δ) dy + ∫_2^N y^{-7/8} I(y, δ̄) dy`
  have hfint : IntervalIntegrable (fIQ N δ) volume 2 N :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hN2]; exact hf_anti)
  have hantiP : ∀ d : ℝ, 0 < d → AntitoneOn (fun y ↦ y ^ (-(7 / 8 : ℝ)) * weightI N d y) (Icc 2 N) := by
    intro d hd y₁ hy₁ y₂ hy₂ h12
    have h1 : 0 < y₁ := by linarith [hy₁.1]
    have hpow : y₂ ^ (-(7 / 8 : ℝ)) ≤ y₁ ^ (-(7 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1 h12 (by norm_num)
    have hI2' : 0 ≤ weightI N d y₂ := hI_nonneg d hd y₂ (by linarith [hy₂.1]) hy₂.2
    have hp1 : 0 ≤ y₁ ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg h1.le _
    calc y₂ ^ (-(7 / 8 : ℝ)) * weightI N d y₂ ≤ y₁ ^ (-(7 / 8 : ℝ)) * weightI N d y₂ :=
          mul_le_mul_of_nonneg_right hpow hI2'
      _ ≤ y₁ ^ (-(7 / 8 : ℝ)) * weightI N d y₁ :=
          mul_le_mul_of_nonneg_left (hI_anti d hd hy₁ hy₂ h12) hp1
  have hPint : ∀ d : ℝ, 0 < d →
      IntervalIntegrable (fun y ↦ y ^ (-(7 / 8 : ℝ)) * weightI N d y) volume 2 N := fun d hd ↦
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hN2]; exact hantiP d hd)
  have hsplitf : ∫ y in (2 : ℝ)..N, fIQ N δ y ≤
      (∫ y in (2 : ℝ)..N, y ^ (-(7 / 8 : ℝ)) * weightI N δ y) +
        ∫ y in (2 : ℝ)..N, y ^ (-(7 / 8 : ℝ)) * weightI N (δ + 3 / 4) y := by
    rw [← intervalIntegral.integral_add (hPint δ hδ) (hPint _ hδ')]
    refine intervalIntegral.integral_mono_on hN2 hfint ((hPint δ hδ).add (hPint _ hδ'))
      fun y hy ↦ ?_
    have hy0 : 0 < y := by linarith [hy.1]
    have hnum0 : 0 ≤ weightI N δ y + weightI N (δ + 3 / 4) y :=
      add_nonneg (hI_nonneg δ hδ y hy0 hy.2) (hI_nonneg _ hδ' y hy0 hy.2)
    have h78 : y ^ (7 / 8 : ℝ) ≤ y ^ (7 / 8 : ℝ) + y ^ (1 / 8 : ℝ) := by
      have : 0 ≤ y ^ (1 / 8 : ℝ) := by positivity
      linarith
    have hinv : y ^ (-(7 / 8 : ℝ)) = 1 / y ^ (7 / 8 : ℝ) := by
      rw [Real.rpow_neg hy0.le, one_div]
    unfold fIQ
    rw [hinv]
    calc (weightI N δ y + weightI N (δ + 3 / 4) y) / (y ^ (7 / 8 : ℝ) + y ^ (1 / 8 : ℝ))
        ≤ (weightI N δ y + weightI N (δ + 3 / 4) y) / y ^ (7 / 8 : ℝ) :=
          div_le_div_of_nonneg_left hnum0 (by positivity) h78
      _ = 1 / y ^ (7 / 8 : ℝ) * weightI N δ y + 1 / y ^ (7 / 8 : ℝ) * weightI N (δ + 3 / 4) y := by
          ring
  -- (e) the `δ̄` term
  have hbar : ∫ y in (2 : ℝ)..N, y ^ (-(7 / 8 : ℝ)) * weightI N (δ + 3 / 4) y ≤
      1.5 / (1 - N ^ (-(δ + 3 / 4))) ^ 2 := by
    have hu' : 0 < 1 - N ^ (-(δ + 3 / 4)) := by linarith [hu1 _ hδ']
    set C := (1 - N ^ (-(δ + 3 / 4))) ^ 2 * Real.log 2 with hC
    have hC0 : 0 < C := by positivity
    have hpt : ∀ y ∈ Icc (2 : ℝ) N, y ^ (-(7 / 8 : ℝ)) * weightI N (δ + 3 / 4) y ≤
        y ^ (-(13 / 8 : ℝ)) / C := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hy1 : 1 ≤ y := by linarith [hy.1]
      rcases eq_or_lt_of_le hy.2 with h | h
      · rw [h, hI_N, mul_zero]
        positivity
      have hb := (proof_lemma_3_4_ii N _ hN1 hδ').1 y hy.1 h
      have hl : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy.1
      have hp : y ^ (-(δ + 3 / 4)) ≤ y ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
      have hden : C ≤ (1 - N ^ (-(δ + 3 / 4))) ^ 2 * Real.log y :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      have hp0 : 0 ≤ y ^ (-(7 / 8 : ℝ)) := by positivity
      calc y ^ (-(7 / 8 : ℝ)) * weightI N (δ + 3 / 4) y
          ≤ y ^ (-(7 / 8 : ℝ)) * (y ^ (-(δ + 3 / 4)) /
              ((1 - N ^ (-(δ + 3 / 4))) ^ 2 * Real.log y)) := mul_le_mul_of_nonneg_left hb hp0
        _ ≤ y ^ (-(7 / 8 : ℝ)) * (y ^ (-(3 / 4 : ℝ)) / C) := by
            refine mul_le_mul_of_nonneg_left ?_ hp0
            exact div_le_div₀ (by positivity) hp hC0 hden
        _ = y ^ (-(13 / 8 : ℝ)) / C := by
            rw [mul_div_assoc', ← Real.rpow_add hy0]
            norm_num
    have hint2 : IntervalIntegrable (fun y ↦ y ^ (-(13 / 8 : ℝ)) / C) volume 2 N := by
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [uIcc_of_le hN2] at hy
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hy.1]))).div_const
        _).continuousWithinAt
    have h1 := intervalIntegral.integral_mono_on hN2 (hPint _ hδ') hint2 hpt
    rw [intervalIntegral.integral_div] at h1
    have h2 := integral_rpow_13_8_le hN2
    have h3 := two_rpow_neg_five_eighths_le
    have hl2 := Real.log_two_gt_d9
    calc ∫ y in (2 : ℝ)..N, y ^ (-(7 / 8 : ℝ)) * weightI N (δ + 3 / 4) y
        ≤ (∫ y in (2 : ℝ)..N, y ^ (-(13 / 8 : ℝ))) / C := h1
      _ ≤ 8 / 5 * 0.6485 / C := div_le_div_of_nonneg_right (by nlinarith) hC0.le
      _ ≤ 1.5 / (1 - N ^ (-(δ + 3 / 4))) ^ 2 := by
          rw [hC, div_le_div_iff₀ hC0 (by positivity)]
          have : (0 : ℝ) < (1 - N ^ (-(δ + 3 / 4))) ^ 2 := by positivity
          nlinarith
  -- (f) the `δ` term, as in Lemma 4.2 with the split at `1/16`
  have hC0 : 0 < (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2 := by
    have := one_sub_exp_pos hB0 (by norm_num : (0 : ℝ) < 1 / 16)
    positivity
  have hGcont : ContinuousOn (Function.uncurry (GfubQ N)) (Icc 2 N ×ˢ Icc δ (1 / 16)) := by
    have hfst : ∀ p ∈ Icc (2 : ℝ) N ×ˢ Icc δ (1 / 16), 0 < p.1 := fun p hp ↦ by
      linarith [hp.1.1]
    have hsnd : ∀ p ∈ Icc (2 : ℝ) N ×ˢ Icc δ (1 / 16), 0 < p.2 := fun p hp ↦ by
      linarith [hp.2.1]
    have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.1) (Icc 2 N ×ˢ Icc δ (1 / 16)) :=
      continuousOn_fst.log fun p hp ↦ (hfst p hp).ne'
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(7 / 8 : ℝ))) (Icc 2 N ×ˢ Icc δ (1 / 16)) :=
      continuousOn_fst.rpow_const fun p hp ↦ Or.inl (hfst p hp).ne'
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-Real.log p.1 * p.2) -
        Real.exp ((Real.log p.1 - 2 * Real.log N) * p.2)) (Icc 2 N ×ˢ Icc δ (1 / 16)) :=
      ((hlog.neg.mul continuousOn_snd).rexp).sub
        (((hlog.sub continuousOn_const).mul continuousOn_snd).rexp)
    have hdenc : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - Real.exp (-Real.log N * p.2)) ^ 2)
        (Icc 2 N ×ˢ Icc δ (1 / 16)) := by fun_prop
    exact hpow.mul (hnum.div hdenc fun p hp ↦ pow_ne_zero _ (one_sub_exp_pos hB0 (hsnd p hp)).ne')
  have hGint : IntegrableOn (Function.uncurry (GfubQ N)) (uIoc 2 N ×ˢ uIoc δ (1 / 16)) := by
    refine (hGcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    rw [uIoc_of_le hN2, uIoc_of_le hδ4]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hMint : IntervalIntegrable (fun y ↦ ∫ a in δ..(1 / 16 : ℝ), GfubQ N y a) volume 2 N := by
    have h2 : Integrable (Function.uncurry (GfubQ N))
        ((volume.restrict (uIoc 2 N)).prod (volume.restrict (uIoc δ (1 / 16)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hGint
    have hfun : (fun y ↦ ∫ a in δ..(1 / 16 : ℝ), GfubQ N y a) =
        fun y ↦ ∫ a, Function.uncurry (GfubQ N) (y, a) ∂(volume.restrict (uIoc δ (1 / 16))) := by
      funext y
      rw [intervalIntegral.integral_of_le hδ4, uIoc_of_le hδ4]
      rfl
    rw [intervalIntegrable_iff, hfun]
    exact h2.integral_prod_left
  have hEint : IntervalIntegrable (fun y ↦ y ^ (-(15 / 16 : ℝ)) /
      (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2)) volume 2 N :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).div_const _
  have hpt : ∀ y ∈ Icc (2 : ℝ) N, y ^ (-(7 / 8 : ℝ)) * weightI N δ y ≤
      (∫ a in δ..(1 / 16 : ℝ), GfubQ N y a) +
        y ^ (-(15 / 16 : ℝ)) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hA : 0 < Real.log y := Real.log_pos (by linarith [hy.1])
    have hAB : Real.log y ≤ Real.log N := Real.log_le_log hy0 hy.2
    have hA2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy.1
    have hint := integrableOn_gI hA hB0 hAB hδ
    have hsplit : weightI N δ y = (∫ a in Ioc δ (1 / 16), gI (Real.log y) (Real.log N) a) +
        ∫ a in Ioi (1 / 16 : ℝ), gI (Real.log y) (Real.log N) a := by
      rw [weightI_eq_gI hN0 hy0, ← Ioc_union_Ioi_eq_Ioi hδ4]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hδ4))
    have hM : (∫ a in δ..(1 / 16 : ℝ), GfubQ N y a) =
        y ^ (-(7 / 8 : ℝ)) * ∫ a in Ioc δ (1 / 16), gI (Real.log y) (Real.log N) a := by
      rw [intervalIntegral.integral_of_le hδ4]
      exact integral_const_mul _ _
    have hJ2 := integral_gI_Ioi_sixteenth_le hA hB0 hAB
    have hpow : y ^ (-(7 / 8 : ℝ)) * Real.exp (-Real.log y * (1 / 16)) = y ^ (-(15 / 16 : ℝ)) := by
      rw [Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hy0, ← Real.exp_add]
      ring_nf
    have hp0 : 0 ≤ y ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg hy0.le _
    have htail : y ^ (-(7 / 8 : ℝ)) * ∫ a in Ioi (1 / 16 : ℝ), gI (Real.log y) (Real.log N) a ≤
        y ^ (-(15 / 16 : ℝ)) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2) := by
      calc y ^ (-(7 / 8 : ℝ)) * ∫ a in Ioi (1 / 16 : ℝ), gI (Real.log y) (Real.log N) a
          ≤ y ^ (-(7 / 8 : ℝ)) * (Real.exp (-Real.log y * (1 / 16)) /
              (Real.log y * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2)) :=
            mul_le_mul_of_nonneg_left hJ2 hp0
        _ = y ^ (-(15 / 16 : ℝ)) /
              (Real.log y * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2) := by
            rw [← hpow]
            ring
        _ ≤ y ^ (-(15 / 16 : ℝ)) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2) := by
            apply div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) (by positivity)
            exact mul_le_mul_of_nonneg_right hA2 hC0.le
    rw [hsplit, mul_add, hM]
    linarith
  have hI1 := intervalIntegral.integral_mono_on hN2 (hPint δ hδ) (hMint.add hEint) hpt
  rw [intervalIntegral.integral_add hMint hEint,
    intervalIntegral_intervalIntegral_swap hGint] at hI1
  have hIa : ∫ a in δ..(1 / 16 : ℝ), ∫ y in (2 : ℝ)..N, GfubQ N y a ≤
      ∫ a in δ..(1 / 16 : ℝ), 512 / 3 * N ^ (1 / 8 : ℝ) *
        (a * Real.exp (-Real.log N * a) / (1 - Real.exp (-Real.log N * a)) ^ 2) := by
    rw [intervalIntegral.integral_of_le hδ4, intervalIntegral.integral_of_le hδ4]
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦ ?_
      refine intervalIntegral.integral_nonneg hN2 fun y hy ↦ ?_
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
        (gI_nonneg (Real.log_le_log (by linarith [hy.1]) hy.2) (hδ.le.trans ha.1.le))
    · exact (((continuousOn_aIntegrand hB0 hδ).mono Icc_subset_Ici_self).const_smul
        (512 / 3 * N ^ (1 / 8 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun a ha ↦
        integral_y_leQ hN2 (hδ.trans ha.1) ha.2
  rw [intervalIntegral.integral_const_mul] at hIa
  have hα := integral_a_leQ hB0 hδ hδ4
  have htail := integral_tail_leQ (N := N) (mul_pos hlog2 hC0).le
  have hint_f : ∫ y in (2 : ℝ)..N, y ^ (-(7 / 8 : ℝ)) * weightI N δ y ≤
      512 / 3 * N ^ (1 / 8 : ℝ) * (Halpha (Real.log N) δ / Real.log N ^ 2) +
        16 * N ^ (1 / 16 : ℝ) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2) := by
    have hsN : 0 ≤ 512 / 3 * N ^ (1 / 8 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hα hsN]
  have hq : N ^ (-(1 / 16) : ℝ) = Real.exp (-Real.log N * (1 / 16)) := by
    rw [Real.rpow_def_of_pos hN0]
    ring_nf
  -- (g) assembly
  rw [hsum]
  rw [Halpha_eq hN0] at hint_f
  rw [hq]
  have hfin : Real.log 2 * fIQ N δ 2 +
      ∑ n ∈ Finset.Ioo 2 ⌈N⌉₊, ArithmeticFunction.vonMangoldt n * fIQ N δ n ≤
      1.03883 * (2 * fIQ N δ 2 + ∫ y in (2 : ℝ)..N, fIQ N δ y) := by
    linarith
  refine hfin.trans ?_
  have hc : (0 : ℝ) ≤ 1.03883 := by norm_num
  apply mul_le_mul_of_nonneg_left _ hc
  have e4 : 16 * N ^ (1 / 16 : ℝ) / (Real.log 2 * (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2) =
      16 / Real.log 2 * (N ^ (1 / 16 : ℝ) / (1 - Real.exp (-Real.log N * (1 / 16))) ^ 2) := by
    field_simp
  have e512 : 512 / 3 * N ^ (1 / 8 : ℝ) * ((N ^ (-δ) / (1 - N ^ (-δ)) * Real.log (1 / N ^ (-δ)) +
      Real.log (1 / (1 - N ^ (-δ)))) / Real.log N ^ 2) =
      512 / 3 * (N ^ (-δ) / (1 - N ^ (-δ)) * Real.log (1 / N ^ (-δ)) +
        Real.log (1 / (1 - N ^ (-δ)))) * N ^ (1 / 8 : ℝ) / Real.log N ^ 2 := by
    ring
  rw [e4, e512] at hint_f
  linarith

end MertensNote
