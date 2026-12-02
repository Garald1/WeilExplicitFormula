/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Exponential

/-!
# The trapezoidal rule for `e^{λY}`, `Y` a cosine polynomial

The mean of a cosine polynomial of degree `D` over `[0, 2π]` is its mean over the `n` nodes
`2πi/n` once `n > D` (`IsCosPoly.trapezoid`). For `e^{λY}`, with `Y` of degree `d`: `e^{λY}` minus
its Taylor polynomial `P_K(λY)` of degree `K` is at most `2X^{K+1}/(K+1)!` when
`|λY| ≤ X ≤ (K+2)/2`, and `P_K(λY)` has degree `Kd`; so for `n > Kd`,
`(1/2π)∫_0^{2π} e^{λY} ≤ (1/n)∑_{i<n} P_K(λY(2πi/n)) + 2X^{K+1}/(K+1)!` (`mean_exp_le`).

This takes the place of the note's aliasing bound for the trapezoidal rule, which needs the Fourier
series of `e^{λY}`.

Also here, for the evaluation of the right side: `|cos(ja) - cos(jb)| ≤ j²|cos a - cos b|`
(`abs_cos_nat_mul_sub_le`), `|P_K(u) - P_K(v)| ≤ e^R |u - v|` for `|u|, |v| ≤ R` (`abs_pol_sub_le`),
and the symmetry of the nodes, `∑_{i<2m} F(πi/m) = 2∑_{i≤m} F(πi/m) - F(0) - F(π)` for `F` with
`F(2π - θ) = F(θ)` (`sum_nodes_symm`).
-/

namespace MertensNote.Trapezoid

open Real Finset

/-- `f` is a cosine polynomial of degree at most `D`. -/
def IsCosPoly (D : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, ∀ θ, f θ = ∑ k ∈ range (D + 1), c k * Real.cos (k * θ)

namespace IsCosPoly

lemma mono {D E : ℕ} {f : ℝ → ℝ} (h : D ≤ E) (hf : IsCosPoly D f) : IsCosPoly E f := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun k ↦ if k ≤ D then c k else 0, fun θ ↦ ?_⟩
  rw [hc θ]
  have hsub : range (D + 1) ⊆ range (E + 1) := range_subset_range.mpr (by omega)
  rw [← sum_subset hsub (fun k hk hk' ↦ by
    simp only [mem_range, not_lt] at hk hk'
    simp [show ¬ k ≤ D by omega])]
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [mem_range] at hk
  simp [show k ≤ D by omega]

lemma const (D : ℕ) (a : ℝ) : IsCosPoly D fun _ ↦ a := by
  refine ⟨fun k ↦ if k = 0 then a else 0, fun θ ↦ ?_⟩
  rw [sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
  simp

lemma cos {D k : ℕ} (hk : k ≤ D) : IsCosPoly D fun θ ↦ Real.cos (k * θ) := by
  refine ⟨fun i ↦ if i = k then 1 else 0, fun θ ↦ ?_⟩
  rw [sum_eq_single k (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
  simp

lemma add {D : ℕ} {f g : ℝ → ℝ} (hf : IsCosPoly D f) (hg : IsCosPoly D g) :
    IsCosPoly D fun θ ↦ f θ + g θ := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  exact ⟨fun k ↦ c k + c' k, fun θ ↦ by
    show f θ + g θ = _
    rw [hc θ, hc' θ, ← sum_add_distrib]; simp only [add_mul]⟩

lemma smul {D : ℕ} {f : ℝ → ℝ} (a : ℝ) (hf : IsCosPoly D f) : IsCosPoly D fun θ ↦ a * f θ := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun k ↦ a * c k, fun θ ↦ by
    show a * f θ = _
    rw [hc θ, mul_sum]; simp only [mul_assoc]⟩

lemma sum {D : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IsCosPoly D (f i)) :
    IsCosPoly D fun θ ↦ ∑ i ∈ s, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const D 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact add (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- `cos(aθ) cos(bθ) = (cos((a+b)θ) + cos(|a-b|θ))/2`. -/
lemma cos_mul_cos {D a b : ℕ} (h : a + b ≤ D) :
    IsCosPoly D fun θ ↦ Real.cos (a * θ) * Real.cos (b * θ) := by
  have e : ∀ θ : ℝ, Real.cos (a * θ) * Real.cos (b * θ) =
      1 / 2 * Real.cos (((a + b : ℕ) : ℝ) * θ) +
        1 / 2 * Real.cos (((max a b - min a b : ℕ) : ℝ) * θ) := by
    intro θ
    have h1 : Real.cos ((((max a b - min a b : ℕ) : ℝ)) * θ) = Real.cos (a * θ - b * θ) := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab, min_eq_left hab, Nat.cast_sub hab, ← Real.cos_neg]; ring_nf
      · rw [max_eq_left hab, min_eq_right hab, Nat.cast_sub hab]; ring_nf
    rw [h1, Real.cos_sub]
    push_cast
    rw [add_mul, Real.cos_add]
    ring
  have hd : max a b - min a b ≤ D := by omega
  simp only [e]
  exact add (smul _ (IsCosPoly.cos h)) (smul _ (IsCosPoly.cos hd))

lemma mul {D E : ℕ} {f g : ℝ → ℝ} (hf : IsCosPoly D f) (hg : IsCosPoly E g) :
    IsCosPoly (D + E) fun θ ↦ f θ * g θ := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  have e : (fun θ ↦ f θ * g θ) = fun θ ↦ ∑ a ∈ range (D + 1), ∑ b ∈ range (E + 1),
      (c a * c' b) * (Real.cos (a * θ) * Real.cos (b * θ)) := by
    funext θ
    rw [hc θ, hc' θ, sum_mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    ring
  rw [e]
  refine sum _ fun a ha ↦ sum _ fun b hb ↦ smul _ (cos_mul_cos ?_)
  simp only [mem_range] at ha hb
  omega

lemma pow {D : ℕ} {f : ℝ → ℝ} (hf : IsCosPoly D f) : ∀ m : ℕ, IsCosPoly (m * D) fun θ ↦ f θ ^ m
  | 0 => by simpa using const 0 1
  | m + 1 => by
    have := mul (pow hf m) hf
    simp only [← pow_succ] at this
    rwa [show m * D + D = (m + 1) * D by ring] at this

/-! ### Exactness of the trapezoidal rule -/

lemma integral_cos_nat_mul {k : ℕ} (hk : k ≠ 0) : ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hk', integral_cos, mul_zero,
    Real.sin_zero, sub_zero]
  have : (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π := by push_cast; ring
  rw [this, Real.sin_nat_mul_pi, smul_zero]

lemma sum_cos_nodes {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ∑ i ∈ range n, Real.cos (k * (2 * π * i / n)) = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set ω : ℂ := Complex.exp (2 * π * Complex.I * k / n) with hω
  have hωn : ω ^ n = 1 := by
    rw [hω, ← Complex.exp_nat_mul]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (n : ℂ) * (2 * π * Complex.I * k / n) = k * (2 * π * Complex.I) := by
      field_simp
    rw [this]
    exact Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩
  have hω1 : ω ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have h2 : (k : ℂ) = m * n := by
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (2 * π * Complex.I) * ((k : ℂ) / n - m) = 0 := by
        rw [mul_sub, show (2 * π * Complex.I) * ((k : ℂ) / n) = 2 * π * Complex.I * k / n by ring,
          hm]
        ring
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hπ
      · have : (k : ℂ) / n = m := sub_eq_zero.mp h
        rw [div_eq_iff hn'] at this
        exact this
    have h3 : (k : ℤ) = m * n := by exact_mod_cast h2
    have h4 : 0 < m := by
      by_contra hneg; push Not at hneg
      have : (k : ℤ) ≤ 0 := by rw [h3]; exact mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
      omega
    have : (n : ℤ) ≤ k := by rw [h3]; nlinarith
    omega
  have hgeom : ∑ i ∈ range n, ω ^ i = 0 := by
    rw [geom_sum_eq hω1, hωn, sub_self, zero_div]
  have hre : ∀ i : ℕ, (ω ^ i).re = Real.cos (k * (2 * π * i / n)) := by
    intro i
    rw [hω, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (2 * π * Complex.I * k / n) = ((k * (2 * π * i / n) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, mul_one,
      add_zero]
  have := congrArg Complex.re hgeom
  rw [Complex.re_sum] at this
  simpa [hre] using this

/-- **Exactness.** For a cosine polynomial of degree `D < n`, the mean over `[0, 2π]` is the mean over
the `n` nodes `2πi/n`. -/
theorem trapezoid {D n : ℕ} {f : ℝ → ℝ} (hf : IsCosPoly D f) (hD : D < n) :
    ∫ θ in (0 : ℝ)..2 * π, f θ = 2 * π / n * ∑ i ∈ range n, f (2 * π * i / n) := by
  obtain ⟨c, hc⟩ := hf
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [hc]
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦
    (Continuous.intervalIntegrable (by fun_prop) _ _))]
  rw [sum_eq_single 0 (fun k _ hk ↦ by
      rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul hk, mul_zero])
    (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
  rw [sum_comm, sum_eq_single 0 (fun k hk hk0 ↦ by
      rw [← mul_sum, sum_cos_nodes (Nat.pos_of_ne_zero hk0) (by simp at hk; omega), mul_zero])
    (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, sum_const, card_range, nsmul_eq_mul]
  field_simp

end IsCosPoly

/-! ### Taylor's remainder for `exp` -/

/-- `|e^x - ∑_{m ≤ K} x^m/m!| ≤ 2X^{K+1}/(K+1)!` for `|x| ≤ X ≤ (K+2)/2`. -/
lemma abs_exp_sub_taylor_le {x X : ℝ} {K : ℕ} (hx : |x| ≤ X) (hX : X ≤ (K + 2) / 2) :
    |Real.exp x - ∑ m ∈ range (K + 1), x ^ m / m.factorial| ≤ 2 * X ^ (K + 1) / (K + 1).factorial := by
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := K + 1) (by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    push_cast; linarith)
  have e : Complex.exp (x : ℂ) - ∑ m ∈ range (K + 1), (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp x - ∑ m ∈ range (K + 1), x ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hb
  refine hb.trans ?_
  have h0 : 0 ≤ |x| := abs_nonneg x
  have : |x| ^ (K + 1) ≤ X ^ (K + 1) := pow_le_pow_left₀ h0 hx _
  rw [div_mul_eq_mul_div, mul_comm]
  gcongr

/-! ### The bound -/

/-- **The trapezoidal rule for `e^{λY}`.** -/
theorem mean_exp_le {Y : ℝ → ℝ} {d K n : ℕ} {lam X : ℝ} (hY : IsCosPoly d Y) (hc : Continuous Y)
    (hX : ∀ θ, |lam * Y θ| ≤ X) (hXK : X ≤ (K + 2) / 2) (hn : K * d < n) :
    1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Y θ) ≤
      1 / n * ∑ i ∈ range n, ∑ m ∈ range (K + 1), (lam * Y (2 * π * i / n)) ^ m / m.factorial +
        2 * X ^ (K + 1) / (K + 1).factorial := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi := Real.pi_pos
  set ε := 2 * X ^ (K + 1) / (K + 1).factorial with hε
  set Pol : ℝ → ℝ := fun θ ↦ ∑ m ∈ range (K + 1), (lam * Y θ) ^ m / m.factorial with hPol
  have hP : IsCosPoly (K * d) Pol := by
    refine IsCosPoly.sum _ fun m hm ↦ ?_
    have h1 := (IsCosPoly.smul lam hY).pow m
    have h2 : m * d ≤ K * d := Nat.mul_le_mul_right d (by simp at hm; omega)
    have := (h1.mono h2).smul (1 / (m.factorial : ℝ))
    refine (show (fun θ ↦ 1 / (m.factorial : ℝ) * (lam * Y θ) ^ m) =
      fun θ ↦ (lam * Y θ) ^ m / m.factorial from ?_) ▸ this
    funext θ; ring
  have hR : ∀ θ, |Real.exp (lam * Y θ) - Pol θ| ≤ ε := fun θ ↦ abs_exp_sub_taylor_le (hX θ) hXK
  have hPc : Continuous Pol := by rw [hPol]; fun_prop
  have hEc : Continuous fun θ ↦ Real.exp (lam * Y θ) := by fun_prop
  have hI : ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Y θ) ≤
      (∫ θ in (0 : ℝ)..2 * π, Pol θ) + 2 * π * ε := by
    have : ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Y θ) ≤ ∫ θ in (0 : ℝ)..2 * π, (Pol θ + ε) :=
      intervalIntegral.integral_mono_on (by positivity) (hEc.intervalIntegrable _ _)
        ((hPc.add continuous_const).intervalIntegrable _ _) fun θ _ ↦ by
          have := hR θ; rw [abs_le] at this; linarith
    rw [intervalIntegral.integral_add (hPc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  have hT := IsCosPoly.trapezoid hP hn
  rw [hT] at hI
  have e1 : 1 / (2 * π) * (2 * π / n * ∑ i ∈ range n, Pol (2 * π * i / n) + 2 * π * ε) =
      1 / n * ∑ i ∈ range n, Pol (2 * π * i / n) + ε := by
    field_simp
  calc 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Y θ)
      ≤ 1 / (2 * π) * (2 * π / n * ∑ i ∈ range n, Pol (2 * π * i / n) + 2 * π * ε) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 1 / n * ∑ i ∈ range n, Pol (2 * π * i / n) + ε := e1

/-! ### Tools for evaluating the bound -/

/-- `|sin(js)| ≤ j|sin s|`. -/
lemma abs_sin_nat_mul_le (j : ℕ) (s : ℝ) : |Real.sin (j * s)| ≤ j * |Real.sin s| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : ((j + 1 : ℕ) : ℝ) * s = j * s + s := by push_cast; ring
    rw [e, Real.sin_add]
    calc |Real.sin (j * s) * Real.cos s + Real.cos (j * s) * Real.sin s|
        ≤ |Real.sin (j * s)| * |Real.cos s| + |Real.cos (j * s)| * |Real.sin s| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |Real.sin (j * s)| * 1 + 1 * |Real.sin s| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ j * |Real.sin s| + |Real.sin s| := by linarith
      _ = ((j + 1 : ℕ) : ℝ) * |Real.sin s| := by push_cast; ring

/-- `|cos(ja) - cos(jb)| ≤ j²|cos a - cos b|` (Markov's inequality for Chebyshev polynomials). -/
lemma abs_cos_nat_mul_sub_le (j : ℕ) (a b : ℝ) :
    |Real.cos (j * a) - Real.cos (j * b)| ≤ (j : ℝ) ^ 2 * |Real.cos a - Real.cos b| := by
  rw [Real.cos_sub_cos, Real.cos_sub_cos]
  have e1 : (j * a + j * b) / 2 = j * ((a + b) / 2) := by ring
  have e2 : (j * a - j * b) / 2 = j * ((a - b) / 2) := by ring
  rw [e1, e2, abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 := abs_sin_nat_mul_le j ((a + b) / 2)
  have h2 := abs_sin_nat_mul_le j ((a - b) / 2)
  calc |(-2 : ℝ)| * |Real.sin (j * ((a + b) / 2))| * |Real.sin (j * ((a - b) / 2))|
      ≤ |(-2 : ℝ)| * (j * |Real.sin ((a + b) / 2)|) * (j * |Real.sin ((a - b) / 2)|) := by
        gcongr
    _ = (j : ℝ) ^ 2 * (|(-2 : ℝ)| * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|) := by ring

/-- `|P_K(u) - P_K(v)| ≤ e^R |u - v|` for `|u|, |v| ≤ R`, `P_K` Taylor's polynomial for `exp`. -/
lemma abs_pol_sub_le (K : ℕ) {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |∑ m ∈ range (K + 1), u ^ m / m.factorial - ∑ m ∈ range (K + 1), v ^ m / m.factorial| ≤
      Real.exp R * |u - v| := by
  have hR : 0 ≤ R := (abs_nonneg u).trans hu
  have hmax : max |u| |v| ≤ R := max_le hu hv
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ m ∈ range (K + 1), |u ^ m / m.factorial - v ^ m / m.factorial| ≤
      |u - v| * (m * R ^ (m - 1) / m.factorial) := by
    intro m _
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [← sub_div, abs_div, abs_of_pos hf, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hf.le
    calc |u ^ m - v ^ m| ≤ |u - v| * m * max |u| |v| ^ (m - 1) := abs_pow_sub_pow_le u v m
      _ ≤ |u - v| * m * R ^ (m - 1) := by gcongr
      _ = |u - v| * (m * R ^ (m - 1)) := by ring
  have hsum : ∑ m ∈ range (K + 1), (m : ℝ) * R ^ (m - 1) / m.factorial ≤ Real.exp R := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    calc ∑ i ∈ range K, ((i + 1 : ℕ) : ℝ) * R ^ (i + 1 - 1) / (i + 1).factorial
        = ∑ i ∈ range K, R ^ i / i.factorial := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hf : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
          rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
          field_simp
      _ ≤ Real.exp R := Real.sum_le_exp_of_nonneg hR K
  calc |∑ m ∈ range (K + 1), (u ^ m / m.factorial - v ^ m / m.factorial)|
      ≤ ∑ m ∈ range (K + 1), |u ^ m / m.factorial - v ^ m / m.factorial| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range (K + 1), |u - v| * (m * R ^ (m - 1) / m.factorial) := Finset.sum_le_sum hterm
    _ = |u - v| * ∑ m ∈ range (K + 1), (m : ℝ) * R ^ (m - 1) / m.factorial := by
        rw [Finset.mul_sum]
    _ ≤ |u - v| * Real.exp R := by gcongr
    _ = Real.exp R * |u - v| := mul_comm _ _

/-- **The symmetry of the nodes**: `∑_{i<2m} F(2πi/2m) = 2∑_{i≤m} F(2πi/2m) - F(0) - F(π)` if
`F(2π - θ) = F(θ)`. -/
lemma sum_nodes_symm {F : ℝ → ℝ} (hF : ∀ θ, F (2 * π - θ) = F θ) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ range (2 * m), F (2 * π * i / (2 * m : ℕ)) =
      2 * ∑ i ∈ range (m + 1), F (2 * π * i / (2 * m : ℕ)) - F 0 - F π := by
  set G : ℕ → ℝ := fun i ↦ F (2 * π * i / (2 * m : ℕ)) with hG
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hG0 : G 0 = F 0 := by simp [hG]
  have hGm : G m = F π := by
    simp only [hG]; congr 1; push_cast; field_simp
  have hrefl : ∀ i, i < m → G (m + i) = G (m - i) := by
    intro i hi
    have e : 2 * π * ((m + i : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) =
        2 * π - 2 * π * ((m - i : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hi.le]; field_simp; ring
    simp only [hG]; rw [e, hF]
  show ∑ i ∈ range (2 * m), G i = 2 * ∑ i ∈ range (m + 1), G i - F 0 - F π
  rw [show 2 * m = m + m by ring, Finset.sum_range_add]
  have h2 : ∑ i ∈ range m, G (m + i) = ∑ i ∈ range (m + 1), G i - G 0 := by
    rw [Finset.sum_congr rfl fun i hi ↦ hrefl i (Finset.mem_range.mp hi)]
    have := Finset.sum_range_reflect (fun i ↦ G (i + 1)) m
    rw [Finset.sum_range_succ' G, ← this]
    have e : ∀ i ∈ range m, G (m - 1 - i + 1) = G (m - i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      congr 1; omega
    rw [Finset.sum_congr rfl e]; ring
  rw [h2, Finset.sum_range_succ, hG0, hGm]
  ring

end MertensNote.Trapezoid
