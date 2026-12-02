/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact

/-!
# Upper bounds for `max_θ -∑_j b_j cos(jθ)`

`Y(θ) = -∑_{j ∈ s} b_j cos(jθ)` (`trigY`) is the shape of the model's `Y_p` (§3.1). We bound its
maximum in three ways:

* `trigY_le_sum_abs`: `Y ≤ ∑ |b_j|` (one harmonic: `max Y = b_1` for `b_1 ≥ 0`);
* `trigY_le_sub`, `trigY_le_quad`: the first two harmonics exactly (`b_1 - b_2` if `b_1 ≥ 4b_2 ≥ 0`,
  else `b_2 + b_1²/(8b_2)`), the others by `∑_{j ≥ 3} |b_j|`;
* `trigY_le_of_nodes`: the maximum over the nodes `θ_i = 2 arctan(i/q)` and `π - θ_i`,
  `0 ≤ i ≤ q`, plus `∑_j |b_j| ((j/q)²/2 + (j/q)³/4)`. At a maximizer `θ*` the derivative vanishes,
  and some node lies within `1/q` of `θ*` (half-angle substitution: `arctan` is `1`-Lipschitz).
  The cosines at the nodes are rational: `cos(j θ_i) = T_j((q² - i²)/(q² + i²))` (`cheb`) and
  `cos(j(π - θ_i)) = (-1)^j cos(jθ_i)`, and `chebPair` computes `T_j` on integers.
-/

namespace MertensNote.TrigMax

open Real Finset

/-- `Y(θ) = -∑_{j ∈ s} b_j cos(jθ)`. -/
noncomputable def trigY (s : Finset ℕ) (b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  -∑ j ∈ s, b j * Real.cos (j * θ)

theorem trigY_le_sum_abs (s : Finset ℕ) (b : ℕ → ℝ) (θ : ℝ) : trigY s b θ ≤ ∑ j ∈ s, |b j| := by
  unfold trigY
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := Real.abs_cos_le_one (j * θ)
  calc -(b j * Real.cos (j * θ)) ≤ |b j * Real.cos (j * θ)| := neg_le_abs _
    _ = |b j| * |Real.cos (j * θ)| := abs_mul _ _
    _ ≤ |b j| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |b j| := mul_one _

private lemma Icc_one_eq {h : ℕ} (hh : 2 ≤ h) :
    Finset.Icc 1 h = insert 1 (insert 2 (Finset.Icc 3 h)) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma trigY_split (b : ℕ → ℝ) {h : ℕ} (hh : 2 ≤ h) (θ : ℝ) :
    trigY (Finset.Icc 1 h) b θ =
      (-(b 1 * Real.cos θ) - b 2 * Real.cos (2 * θ)) + trigY (Finset.Icc 3 h) b θ := by
  unfold trigY
  rw [Icc_one_eq hh, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  push_cast
  ring_nf

/-- Two harmonics, `b_1 ≥ 4b_2 ≥ 0`: the maximum is at `θ = π`. -/
theorem trigY_le_sub (b : ℕ → ℝ) {h : ℕ} (hh : 2 ≤ h) (hb2 : 0 ≤ b 2) (h4 : 4 * b 2 ≤ b 1)
    (θ : ℝ) : trigY (Finset.Icc 1 h) b θ ≤ b 1 - b 2 + ∑ j ∈ Finset.Icc 3 h, |b j| := by
  rw [trigY_split b hh]
  have hr := trigY_le_sum_abs (Finset.Icc 3 h) b θ
  have hc1 := Real.neg_one_le_cos θ
  have hc2 := Real.cos_le_one θ
  have key : -(b 1 * Real.cos θ) - b 2 * Real.cos (2 * θ) ≤ b 1 - b 2 := by
    rw [Real.cos_two_mul]
    have h1 : 0 ≤ 1 + Real.cos θ := by linarith
    have h2 : 0 ≤ b 1 - 2 * b 2 * (1 - Real.cos θ) := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  linarith

/-- Two harmonics, `b_2 > 0`: the unconstrained maximum of the quadratic in `cos θ`. -/
theorem trigY_le_quad (b : ℕ → ℝ) {h : ℕ} (hh : 2 ≤ h) (hb2 : 0 < b 2) (θ : ℝ) :
    trigY (Finset.Icc 1 h) b θ ≤ b 2 + b 1 ^ 2 / (8 * b 2) + ∑ j ∈ Finset.Icc 3 h, |b j| := by
  rw [trigY_split b hh]
  have hr := trigY_le_sum_abs (Finset.Icc 3 h) b θ
  have key : -(b 1 * Real.cos θ) - b 2 * Real.cos (2 * θ) ≤ b 2 + b 1 ^ 2 / (8 * b 2) := by
    rw [Real.cos_two_mul]
    have e : b 2 + b 1 ^ 2 / (8 * b 2) - (-(b 1 * Real.cos θ) - b 2 * (2 * Real.cos θ ^ 2 - 1)) =
        2 * b 2 * (Real.cos θ + b 1 / (4 * b 2)) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ 2 * b 2 * (Real.cos θ + b 1 / (4 * b 2)) ^ 2 := by positivity
    linarith
  linarith

/-! ### The node bound -/

lemma trigY_periodic (s : Finset ℕ) (b : ℕ → ℝ) : Function.Periodic (trigY s b) (2 * π) := by
  intro θ
  unfold trigY
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (j : ℝ) * (θ + 2 * π) = j * θ + j * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]

lemma trigY_neg (s : Finset ℕ) (b : ℕ → ℝ) (θ : ℝ) : trigY s b (-θ) = trigY s b θ := by
  simp only [trigY, mul_neg, Real.cos_neg]

lemma continuous_trigY (s : Finset ℕ) (b : ℕ → ℝ) : Continuous (trigY s b) := by
  unfold trigY
  fun_prop

lemma hasDerivAt_trigY (s : Finset ℕ) (b : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (trigY s b) (∑ j ∈ s, b j * (j * Real.sin (j * θ))) θ := by
  have h : ∀ j ∈ s, HasDerivAt (fun x ↦ b j * Real.cos (j * x))
      (b j * (-Real.sin (j * θ) * ((j : ℝ) * 1))) θ := fun j _ ↦
    (((hasDerivAt_id θ).const_mul (j : ℝ)).cos).const_mul (b j)
  have h2 := (HasDerivAt.fun_sum h).fun_neg
  change HasDerivAt (fun θ ↦ -∑ j ∈ s, b j * Real.cos (j * θ)) _ θ
  refine h2.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `Y` attains its maximum over `ℝ` in `[0, π]`. -/
lemma exists_max (s : Finset ℕ) (b : ℕ → ℝ) :
    ∃ θs ∈ Set.Icc 0 π, ∀ θ, trigY s b θ ≤ trigY s b θs := by
  obtain ⟨θs, hθs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 pi_pos.le)
    (continuous_trigY s b).continuousOn
  refine ⟨θs, hθs, fun θ ↦ ?_⟩
  obtain ⟨r, hr, hY⟩ := (trigY_periodic s b).exists_mem_Ico₀ two_pi_pos θ
  rw [hY]
  by_cases h : r ≤ π
  · exact isMaxOn_iff.mp hmax r ⟨hr.1, h⟩
  · have e : trigY s b r = trigY s b (2 * π - r) := by
      rw [← trigY_neg s b r, ← (trigY_periodic s b) (-r), show -r + 2 * π = 2 * π - r by ring]
    rw [e]
    exact isMaxOn_iff.mp hmax _ ⟨by linarith [hr.2], by linarith⟩

lemma abs_sin_sub_self_le {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - x| ≤ |x| ^ 3 / 4 := by
  have h := Real.sin_bound hx
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) hx (by norm_num)
  have e : Real.sin x - x = (Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6 := by ring
  rw [e]
  calc |(Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6|
      ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := abs_sub _ _
    _ ≤ |x| ^ 5 / 100 + |x| ^ 3 / 6 := by
        rw [abs_div, abs_pow]; norm_num; linarith
    _ ≤ |x| ^ 3 / 4 := by nlinarith [pow_nonneg (abs_nonneg x) 3]

/-- Second-order bound at a critical point. -/
lemma trigY_sub_le (s : Finset ℕ) (b : ℕ → ℝ) (θs : ℝ)
    (hd : ∑ j ∈ s, b j * (j * Real.sin (j * θs)) = 0) (σ : ℝ)
    (hσ : ∀ j ∈ s, |(j : ℝ) * σ| ≤ 1) :
    trigY s b θs - trigY s b (θs + σ) ≤
      ∑ j ∈ s, |b j| * (((j : ℝ) * σ) ^ 2 / 2 + |(j : ℝ) * σ| ^ 3 / 4) := by
  have e : trigY s b θs - trigY s b (θs + σ) =
      ∑ j ∈ s, (b j * Real.cos (j * θs) * (Real.cos (j * σ) - 1) -
        b j * Real.sin (j * θs) * (Real.sin (j * σ) - j * σ)) -
      σ * ∑ j ∈ s, b j * (j * Real.sin (j * θs)) := by
    rw [Finset.mul_sum]
    unfold trigY
    rw [← Finset.sum_sub_distrib, neg_sub_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, Real.cos_add]
    ring
  rw [e, hd, mul_zero, sub_zero]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  set x := (j : ℝ) * σ
  have hx := hσ j hj
  have hC : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hC1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hS := abs_sin_sub_self_le hx
  have hc := Real.abs_cos_le_one (j * θs)
  have hs := Real.abs_sin_le_one (j * θs)
  have hb := abs_nonneg (b j)
  have h1 : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
    rw [abs_of_nonpos (by linarith)]; linarith
  calc b j * Real.cos (j * θs) * (Real.cos x - 1) - b j * Real.sin (j * θs) * (Real.sin x - x)
      ≤ |b j * Real.cos (j * θs) * (Real.cos x - 1) - b j * Real.sin (j * θs) * (Real.sin x - x)| :=
        le_abs_self _
    _ ≤ |b j * Real.cos (j * θs) * (Real.cos x - 1)| + |b j * Real.sin (j * θs) * (Real.sin x - x)| :=
        abs_sub _ _
    _ = |b j| * |Real.cos (j * θs)| * |Real.cos x - 1| +
          |b j| * |Real.sin (j * θs)| * |Real.sin x - x| := by
        simp only [abs_mul]
    _ ≤ |b j| * 1 * (x ^ 2 / 2) + |b j| * 1 * (|x| ^ 3 / 4) := by
        gcongr
    _ = |b j| * (x ^ 2 / 2 + |x| ^ 3 / 4) := by ring

/-- `arctan` is `1`-Lipschitz. -/
lemma abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have hm : Monotone (fun x ↦ x - Real.arctan x) := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun x ↦ 1 - 1 / (1 + x ^ 2))
      (fun x ↦ (hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)) fun x ↦ ?_
    have : 0 < 1 + x ^ 2 := by positivity
    show (0 : ℝ) ≤ 1 - 1 / (1 + x ^ 2)
    rw [sub_nonneg, div_le_one this]
    nlinarith
  rcases le_total x y with h | h
  · have h1 := hm h
    have h2 := Real.arctan_strictMono.monotone h
    simp only at h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := hm h
    have h2 := Real.arctan_strictMono.monotone h
    simp only at h1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Every `θ ∈ [0, π/2]` is within `1/q` of a node `2 arctan(i/q)`, `0 ≤ i ≤ q`. -/
lemma exists_node {q : ℕ} (hq : 0 < q) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    ∃ i ≤ q, |θ - 2 * Real.arctan (i / q)| ≤ 1 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  set t := Real.tan (θ / 2) with ht
  have ht0 : 0 ≤ t := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by
    rw [ht, ← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hθ : θ = 2 * Real.arctan t := by
    rw [ht, Real.arctan_tan (by linarith) (by linarith)]; ring
  set i := ⌊(q : ℝ) * t + 1 / 2⌋₊ with hi
  have hqt : 0 ≤ (q : ℝ) * t + 1 / 2 := by positivity
  have hi1 : (i : ℝ) ≤ q * t + 1 / 2 := Nat.floor_le hqt
  have hi2 : (q : ℝ) * t + 1 / 2 < i + 1 := Nat.lt_floor_add_one _
  have hiq : i ≤ q := by
    have : i < q + 1 := by
      rw [hi, Nat.floor_lt hqt]; push_cast; nlinarith
    omega
  refine ⟨i, hiq, ?_⟩
  have hti : |t - i / q| ≤ 1 / (2 * q) := by
    rw [abs_le]
    constructor
    · rw [show t - i / q = (q * t - i) / q by field_simp]
      rw [le_div_iff₀ hq']
      have : -(1 / (2 * (q : ℝ))) * q = -(1 / 2) := by field_simp
      linarith
    · rw [show t - i / q = (q * t - i) / q by field_simp]
      rw [div_le_iff₀ hq']
      have : 1 / (2 * (q : ℝ)) * q = 1 / 2 := by field_simp
      linarith
  rw [hθ, ← mul_sub, abs_mul, abs_two]
  calc 2 * |Real.arctan t - Real.arctan (i / q)| ≤ 2 * |t - i / q| :=
        mul_le_mul_of_nonneg_left (abs_arctan_sub_le _ _) (by norm_num)
    _ ≤ 2 * (1 / (2 * q)) := by gcongr
    _ = 1 / q := by field_simp

/-- **The node bound.** If `Y ≤ M` at the nodes `2 arctan(i/q)` and `π - 2 arctan(i/q)`,
`0 ≤ i ≤ q`, and `j ≤ q` for `j ∈ s`, then `Y ≤ M + ∑_j |b_j| ((j/q)²/2 + (j/q)³/4)` everywhere. -/
theorem trigY_le_of_nodes (s : Finset ℕ) (b : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (hs : ∀ j ∈ s, j ≤ q) {M : ℝ}
    (hM : ∀ i ≤ q, trigY s b (2 * Real.arctan (i / q)) ≤ M ∧
      trigY s b (π - 2 * Real.arctan (i / q)) ≤ M) (θ : ℝ) :
    trigY s b θ ≤ M + ∑ j ∈ s, |b j| * (((j : ℝ) / q) ^ 2 / 2 + ((j : ℝ) / q) ^ 3 / 4) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨θs, hθs, hmax⟩ := exists_max s b
  have hd : ∑ j ∈ s, b j * (j * Real.sin (j * θs)) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero
      (IsMaxOn.isLocalMax (isMaxOn_univ_iff.2 hmax) Filter.univ_mem) (hasDerivAt_trigY s b θs)
  obtain ⟨ν, hνM, hν⟩ : ∃ ν, trigY s b ν ≤ M ∧ |θs - ν| ≤ 1 / q := by
    by_cases h : θs ≤ π / 2
    · obtain ⟨i, hi, hθ⟩ := exists_node hq hθs.1 h
      exact ⟨_, (hM i hi).1, hθ⟩
    · obtain ⟨i, hi, hθ⟩ := exists_node hq (θ := π - θs) (by linarith [hθs.2]) (by linarith)
      refine ⟨π - 2 * Real.arctan (i / q), (hM i hi).2, ?_⟩
      rw [show θs - (π - 2 * Real.arctan (i / q)) = -(π - θs - 2 * Real.arctan (i / q)) by ring,
        abs_neg]
      exact hθ
  set σ := ν - θs with hσdef
  have hσ : |σ| ≤ 1 / q := by rw [hσdef, abs_sub_comm]; exact hν
  have hjσ : ∀ j ∈ s, |(j : ℝ) * σ| ≤ (j : ℝ) / q := fun j _ ↦ by
    rw [abs_mul, Nat.abs_cast]
    calc (j : ℝ) * |σ| ≤ j * (1 / q) := by gcongr
      _ = j / q := by ring
  have hjσ1 : ∀ j ∈ s, |(j : ℝ) * σ| ≤ 1 := fun j hj ↦ by
    refine (hjσ j hj).trans ?_
    rw [div_le_one hq']
    exact_mod_cast hs j hj
  have ht := trigY_sub_le s b θs hd σ hjσ1
  rw [show θs + σ = ν by rw [hσdef]; ring] at ht
  have hsum : ∑ j ∈ s, |b j| * (((j : ℝ) * σ) ^ 2 / 2 + |(j : ℝ) * σ| ^ 3 / 4) ≤
      ∑ j ∈ s, |b j| * (((j : ℝ) / q) ^ 2 / 2 + ((j : ℝ) / q) ^ 3 / 4) := by
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := hjσ j hj
    have h0 := abs_nonneg ((j : ℝ) * σ)
    have e : ((j : ℝ) * σ) ^ 2 = |(j : ℝ) * σ| ^ 2 := (sq_abs _).symm
    rw [e]
    have : |(j : ℝ) * σ| ^ 2 ≤ ((j : ℝ) / q) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have : |(j : ℝ) * σ| ^ 3 ≤ ((j : ℝ) / q) ^ 3 := pow_le_pow_left₀ h0 h1 3
    linarith
  calc trigY s b θ ≤ trigY s b θs := hmax θ
    _ ≤ trigY s b ν + ∑ j ∈ s, |b j| * (((j : ℝ) * σ) ^ 2 / 2 + |(j : ℝ) * σ| ^ 3 / 4) := by
        linarith
    _ ≤ _ := add_le_add hνM hsum

/-! ### Cosines at the nodes -/

/-- Chebyshev polynomials of the first kind, by their recurrence. -/
noncomputable def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, c => c
  | n + 2, c => 2 * c * cheb (n + 1) c - cheb n c

theorem cos_nat_mul_eq_cheb (x : ℝ) : ∀ n : ℕ, Real.cos (n * x) = cheb n (Real.cos x) := by
  have key : ∀ n : ℕ, Real.cos (n * x) = cheb n (Real.cos x) ∧
      Real.cos ((n + 1 : ℕ) * x) = cheb (n + 1) (Real.cos x) := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := Real.cos_add_cos (x := ((n + 2 : ℕ) : ℝ) * x) (y := (n : ℝ) * x)
      rw [show (((n + 2 : ℕ) : ℝ) * x + n * x) / 2 = ((n + 1 : ℕ) : ℝ) * x by push_cast; ring,
        show (((n + 2 : ℕ) : ℝ) * x - n * x) / 2 = x by push_cast; ring] at e
      rw [show n + 1 + 1 = n + 2 by ring, cheb, ← ih.1, ← ih.2]
      linarith
  exact fun n ↦ (key n).1

theorem cos_two_mul_arctan (x : ℝ) : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- The node cosines are rational: `cos(2 arctan(i/q)) = (q² - i²)/(q² + i²)`. -/
theorem cos_node (q i : ℕ) (hq : 0 < q) :
    Real.cos (2 * Real.arctan (i / q)) = ((q : ℝ) ^ 2 - i ^ 2) / ((q : ℝ) ^ 2 + i ^ 2) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [cos_two_mul_arctan]
  field_simp

theorem cos_nat_mul_pi_sub' (j : ℕ) (x : ℝ) :
    Real.cos (j * (π - x)) = (-1) ^ j * Real.cos (j * x) := by
  rw [mul_sub, Real.cos_nat_mul_pi_sub]

/-- Chebyshev values on integers: `chebPair a D2 n = (U_n, U_{n+1})` with `U_0 = 1`, `U_1 = a`,
`U_{n+2} = 2a U_{n+1} - D2 U_n`; with `D2 = D²`, `U_n = D^n T_n(a/D)` (`chebPair_spec`). -/
def chebPair (a D2 : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, a)
  | n + 1 => ((chebPair a D2 n).2, 2 * a * (chebPair a D2 n).2 - D2 * (chebPair a D2 n).1)

theorem chebPair_spec (a D : ℤ) (hD : D ≠ 0) : ∀ n : ℕ,
    ((chebPair a (D ^ 2) n).1 : ℝ) = (D : ℝ) ^ n * cheb n ((a : ℝ) / D) ∧
    ((chebPair a (D ^ 2) n).2 : ℝ) = (D : ℝ) ^ (n + 1) * cheb (n + 1) ((a : ℝ) / D) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  intro n
  induction n with
  | zero => simp [chebPair, cheb]; field_simp
  | succ n ih =>
    refine ⟨by rw [chebPair]; exact ih.2, ?_⟩
    rw [chebPair]
    push_cast
    rw [ih.1, ih.2, show n + 1 + 1 = n + 2 by ring, cheb]
    field_simp
    ring

end MertensNote.TrigMax
