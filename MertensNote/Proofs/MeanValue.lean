/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Model
import MertensNote.Hilbert.MV
import MertensNote.Proofs.Subgaussian
import MertensNote.Proofs.Asymptotic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Lemma 3.2: the mean value theorem with an explicit error term

The proof follows the note.

* `dirichletX_eq_modelX`: `X(t)` is the value of `X` at `θ_p = t log p`.
* `pow_eq_sum_words`: `(X + c)^i` and `(c - X̃)^i` are expanded over words of length `i` in the
  letters `1, e^{±ijθ_p}`; a word contributes a multiple of the character `χ_e(θ) = e^{i⟨e, θ⟩}`
  for its exponent vector `e ∈ ℤ^{π(N)}`. `chat` and `dhat` are the coefficients `ĉ(e)` and `d(e)`
  of the note.
* `expect_norm_sq_sum_char` (Parseval's identity): the characters are orthonormal for the model's
  law, so `E(X + c)^{2i} = ∑_e ĉ(e)²` and `E(X̃ - c)^{2i} = ∑_e d(e)²`.
* `chat_sq_mul_sqrt_le`: `ĉ(e)² h(e)^{1/2} ≤ d(e)²`, since every coefficient of `c - X` is
  non-negative and a word `w` has `h(e(w)) ≤ ∏ n_l` (`height_wordExpo_le`).
* `gap`: `|log r_e - log r_{e'}| ≥ 1/(2√(h(e)h(e')))` for `e ≠ e'` (unique factorization).
* `integral_interval_le`: the bound for an interval `[t₁, t₁ + ℓ]`, from the mean value theorem D2
  (`MertensNote.Inputs.meanValueMV`, proved in `MertensNote.Hilbert.MV` from the ported weighted
  Hilbert inequality).
* `setIntegral_mul_le_of_antitoneOn`: the passage from intervals to a non-increasing weight, by the
  layer-cake formula.

Departures from the note: `ω` is defined on `[t₁, ∞)` (for `t₂ < ∞`, extend it by `0`); and the
bound `h(e) ≤ N^i` is used for every `e` that occurs in the expansion, not only where `ĉ(e) ≠ 0`.
-/

open Real MeasureTheory ProbabilityTheory
open Complex (I)

namespace MertensNote

/-- **`X(t)` is the value of `X` at `θ_p = t log p`.** -/
theorem dirichletX_eq_modelX (N δ t : ℝ) :
    dirichletX N δ t = modelX N δ (fun p ↦ t * Real.log p) := by
  classical
  unfold dirichletX modelX modelY
  rw [Finset.sum_neg_distrib]
  congr 1
  -- only prime powers contribute
  rw [← Finset.sum_filter_of_ne (p := IsPrimePow) fun n _ hn ↦ by
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0
      apply hn
      simp [coeffA, h0]
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ ↦ (x.1 : ℕ) ^ x.2) ?_ ?_ ?_ ?_
  · -- `p^j` is a prime power below `N`
    rintro ⟨⟨p, hp⟩, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, powersBelow,
      Finset.mem_filter, Finset.mem_range] at hx
    simp only [primesBelow, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_ceil.2 (by push_cast; exact hx.2.2), ?_⟩
    exact hp.2.isPrimePow.pow (by omega)
  · -- injectivity
    rintro ⟨⟨p, hp⟩, j⟩ hx ⟨⟨q, hq⟩, k⟩ hy h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, powersBelow,
      Finset.mem_filter, Finset.mem_range] at hx hy
    have hp' : p.Prime := (Finset.mem_filter.1 hp).2
    have hq' : q.Prime := (Finset.mem_filter.1 hq).2
    have hj : j ≠ 0 := by omega
    have hk : k ≠ 0 := by omega
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj' hp' hq' hj hk h
    rfl
  · -- surjectivity
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hn.2
    have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have hmem : p ∈ primesBelow N := by
      simp only [primesBelow, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp⟩
    refine ⟨⟨⟨p, hmem⟩, k⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, powersBelow,
      Finset.mem_filter, Finset.mem_range]
    have hlt : k < p ^ k := Nat.lt_pow_self hp.one_lt
    refine ⟨by omega, by omega, ?_⟩
    have := Nat.lt_ceil.1 hn.1
    push_cast at this
    exact this
  · -- the terms agree
    rintro ⟨⟨p, hp⟩, j⟩ _
    simp only [Nat.cast_pow, Real.log_pow]
    congr 2
    ring

/-! ## Exponent vectors, frequencies and heights

For `e = (e_p)_{p<N} ∈ ℤ^{π(N)}` put `r_e = ∏ p^{e_p}`, with numerator `numer e` and denominator
`denom e`, frequency `freq e = log r_e`, and `height e = h(e) = numer e · denom e = ∏ p^{|e_p|}`. -/

section Heights

variable {N : ℝ}

lemma prime_of_mem_primesBelow (p : primesBelow N) : (p : ℕ).Prime :=
  (Finset.mem_filter.1 p.2).2

lemma pow_pos_of_mem_primesBelow (p : primesBelow N) (k : ℕ) : 0 < (p : ℕ) ^ k :=
  pow_pos (prime_of_mem_primesBelow p).pos k

/-- `⟨e, θ⟩ = ∑_p e_p θ_p`. -/
noncomputable def pairing (e : primesBelow N → ℤ) (θ : primesBelow N → ℝ) : ℝ :=
  ∑ p, (e p : ℝ) * θ p

/-- `log r_e = ∑_p e_p log p`. -/
noncomputable def freq (e : primesBelow N → ℤ) : ℝ := ∑ p, (e p : ℝ) * Real.log (p : ℕ)

/-- The numerator of `r_e`. -/
noncomputable def numer (e : primesBelow N → ℤ) : ℕ := ∏ p : primesBelow N, (p : ℕ) ^ (e p).toNat

/-- The denominator of `r_e`. -/
noncomputable def denom (e : primesBelow N → ℤ) : ℕ := ∏ p : primesBelow N, (p : ℕ) ^ (-e p).toNat

/-- `h(e)`, the product of the numerator and the denominator of `r_e`. -/
noncomputable def height (e : primesBelow N → ℤ) : ℕ :=
  ∏ p : primesBelow N, (p : ℕ) ^ (e p).natAbs

lemma numer_pos (e : primesBelow N → ℤ) : 0 < numer e :=
  Finset.prod_pos fun p _ ↦ pow_pos_of_mem_primesBelow p _

lemma denom_pos (e : primesBelow N → ℤ) : 0 < denom e :=
  Finset.prod_pos fun p _ ↦ pow_pos_of_mem_primesBelow p _

lemma height_pos (e : primesBelow N → ℤ) : 0 < height e :=
  Finset.prod_pos fun p _ ↦ pow_pos_of_mem_primesBelow p _

lemma height_eq_numer_mul_denom (e : primesBelow N → ℤ) : height e = numer e * denom e := by
  unfold height numer denom
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← pow_add, Int.toNat_add_toNat_neg_eq_natAbs]

lemma freq_eq (e : primesBelow N → ℤ) :
    freq e = Real.log (numer e) - Real.log (denom e) := by
  unfold freq numer denom
  push_cast
  rw [Real.log_prod fun p _ ↦ (pow_pos (by exact_mod_cast (prime_of_mem_primesBelow p).pos) _).ne',
    Real.log_prod fun p _ ↦ (pow_pos (by exact_mod_cast (prime_of_mem_primesBelow p).pos) _).ne',
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.log_pow, Real.log_pow, ← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (e p)).symm

lemma factorization_prod_pow (f : primesBelow N → ℕ) (p : primesBelow N) :
    (∏ q : primesBelow N, (q : ℕ) ^ f q).factorization p = f p := by
  classical
  rw [Nat.factorization_prod fun q _ ↦ (pow_pos_of_mem_primesBelow q _).ne',
    Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · simp [Nat.factorization_pow, (prime_of_mem_primesBelow p).factorization]
  · intro q _ hq
    have hq' : (q : ℕ) ≠ p := fun h ↦ hq (Subtype.ext h)
    simp [Nat.factorization_pow, (prime_of_mem_primesBelow q).factorization, hq']
  · simp

/-- Unique factorization: if `e ≠ e'` then `r_e ≠ r_{e'}`. -/
lemma numer_mul_denom_ne {e e' : primesBelow N → ℤ} (h : e ≠ e') :
    numer e * denom e' ≠ numer e' * denom e := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  intro heq
  have := congrArg (fun n ↦ n.factorization p) heq
  simp only [Nat.factorization_mul (numer_pos _).ne' (denom_pos _).ne', Finsupp.add_apply] at this
  unfold numer denom at this
  rw [factorization_prod_pow, factorization_prod_pow, factorization_prod_pow,
    factorization_prod_pow] at this
  exact hp (by omega)

/-- For integers `1 ≤ m < M`, `log M - log m ≥ 1/(m+1) ≥ 1/(2√(Mm))`. -/
lemma log_gap {m M : ℕ} (hm : 0 < m) (hmM : m < M) :
    1 / (2 * Real.sqrt (M * m)) ≤ Real.log M - Real.log m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM' : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
  have h1 : Real.log (m + 1) - Real.log m ≤ Real.log M - Real.log m := by
    gcongr
  have h2 : 1 / ((m : ℝ) + 1) ≤ Real.log (m + 1) - Real.log m := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.one_sub_inv_le_log_of_pos (x := ((m : ℝ) + 1) / m) (by positivity)
    convert this using 1
    field_simp
    ring
  have h3 : 1 / (2 * Real.sqrt (M * m)) ≤ 1 / ((m : ℝ) + 1) := by
    have : (m : ℝ) ≤ Real.sqrt (M * m) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- **The gap.** If `e ≠ e'` then `|log r_e - log r_{e'}| ≥ 1/(2√(h(e)h(e')))`. -/
lemma gap {e e' : primesBelow N → ℤ} (h : e ≠ e') :
    1 / (2 * Real.sqrt (height e * height e')) ≤ |freq e - freq e'| := by
  have hM : numer e * denom e' ≠ numer e' * denom e := numer_mul_denom_ne h
  have hpos₁ : 0 < numer e * denom e' := Nat.mul_pos (numer_pos _) (denom_pos _)
  have hpos₂ : 0 < numer e' * denom e := Nat.mul_pos (numer_pos _) (denom_pos _)
  have hprod : (height e : ℝ) * height e' =
      ((numer e * denom e' : ℕ) : ℝ) * ((numer e' * denom e : ℕ) : ℝ) := by
    rw [height_eq_numer_mul_denom, height_eq_numer_mul_denom]
    push_cast
    ring
  have hfreq : freq e - freq e' =
      Real.log ((numer e * denom e' : ℕ) : ℝ) - Real.log ((numer e' * denom e : ℕ) : ℝ) := by
    rw [freq_eq, freq_eq]
    push_cast
    rw [Real.log_mul (by exact_mod_cast (numer_pos e).ne') (by exact_mod_cast (denom_pos e').ne'),
      Real.log_mul (by exact_mod_cast (numer_pos e').ne') (by exact_mod_cast (denom_pos e).ne')]
    ring
  rcases lt_or_gt_of_ne hM with hlt | hlt
  · have := log_gap hpos₁ hlt
    rw [hfreq, abs_sub_comm, abs_of_nonneg (le_trans (by positivity) this), hprod,
      mul_comm ((numer e * denom e' : ℕ) : ℝ)]
    exact this
  · have := log_gap hpos₂ hlt
    rw [hfreq, abs_of_nonneg (le_trans (by positivity) this), hprod]
    exact this

lemma height_zero : height (0 : primesBelow N → ℤ) = 1 := by
  simp [height]

lemma height_add_le (e e' : primesBelow N → ℤ) : height (e + e') ≤ height e * height e' := by
  unfold height
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p _ ↦ ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (prime_of_mem_primesBelow p).pos (Int.natAbs_add_le _ _)

lemma height_sum_le {ι : Type*} (s : Finset ι) (E : ι → primesBelow N → ℤ) :
    height (∑ k ∈ s, E k) ≤ ∏ k ∈ s, height (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (height_add_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma pairing_add (e e' : primesBelow N → ℤ) (θ : primesBelow N → ℝ) :
    pairing (e + e') θ = pairing e θ + pairing e' θ := by
  simp only [pairing, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma pairing_sub (e e' : primesBelow N → ℤ) (θ : primesBelow N → ℝ) :
    pairing (e - e') θ = pairing e θ - pairing e' θ := by
  simp only [pairing, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

lemma pairing_sum {ι : Type*} (s : Finset ι) (E : ι → primesBelow N → ℤ) (θ : primesBelow N → ℝ) :
    pairing (∑ k ∈ s, E k) θ = ∑ k ∈ s, pairing (E k) θ := by
  simp only [pairing, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma pairing_single (p : primesBelow N) (m : ℤ) (θ : primesBelow N → ℝ) :
    pairing (Pi.single p m) θ = m * θ p := by
  classical
  unfold pairing
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq]) (by simp)]
  simp

lemma pairing_log (e : primesBelow N → ℤ) (t : ℝ) :
    pairing e (fun p ↦ t * Real.log (p : ℕ)) = t * freq e := by
  simp only [pairing, freq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

end Heights

/-! ## The expansion into characters

`c₀ + ∑_{p, j} 2κ_{p,j} cos(jθ_p) = ∑_ℓ κ_ℓ χ_ℓ(θ)`, where `ℓ` runs over the letters: the
constant `1` and the characters `e^{±ijθ_p}`; the `i`-th power is the sum over words of length
`i`, a word `w` contributing `(∏_k κ_{w_k}) e^{i⟨e(w), θ⟩}` with `e(w) = ∑_k e(w_k)`. -/

section Expansion

variable {N : ℝ}

/-- The letters: `none` is the constant term and `some ⟨⟨p, j⟩, b⟩` is `e^{ijθ_p}` (if `b`) or
`e^{-ijθ_p}` (if not). -/
abbrev Letter (N : ℝ) := Option ((Σ p : primesBelow N, powersBelow N p) × Bool)

/-- The exponent vector of a letter. -/
noncomputable def Letter.expo : Letter N → primesBelow N → ℤ
  | none => 0
  | some ⟨⟨p, j⟩, b⟩ => Pi.single p (if b then ((j : ℕ) : ℤ) else -((j : ℕ) : ℤ))

/-- The coefficient of a letter, for the constant term `c₀` and the coefficients `κ p j`. -/
noncomputable def Letter.coef (c₀ : ℝ) (κ : primesBelow N → ℕ → ℝ) : Letter N → ℝ
  | none => c₀
  | some ⟨⟨p, j⟩, _⟩ => κ p j

/-- `p^j` for the letters `e^{±ijθ_p}`, and `1` for the constant term. -/
noncomputable def Letter.size : Letter N → ℕ
  | none => 1
  | some ⟨⟨p, j⟩, _⟩ => (p : ℕ) ^ (j : ℕ)

lemma Letter.height_expo (ℓ : Letter N) : height ℓ.expo = ℓ.size := by
  classical
  rcases ℓ with _ | ⟨⟨p, j⟩, b⟩
  · simp [Letter.expo, Letter.size, height_zero]
  · simp only [Letter.expo, Letter.size, height]
    rw [Finset.prod_eq_single p (fun q _ hq ↦ by simp [hq]) (by simp)]
    cases b <;> simp

lemma Letter.size_le (hN : 1 ≤ N) (ℓ : Letter N) : (ℓ.size : ℝ) ≤ N := by
  rcases ℓ with _ | ⟨⟨p, ⟨j, hj⟩⟩, b⟩
  · simpa [Letter.size] using hN
  · simp only [Letter.size]
    push_cast
    exact (Finset.mem_filter.1 hj).2.2.le

lemma pairing_zero (θ : primesBelow N → ℝ) : pairing (0 : primesBelow N → ℤ) θ = 0 := by
  simp [pairing]

/-- The sum over the letters. -/
lemma sum_letter (c₀ : ℝ) (κ : primesBelow N → ℕ → ℝ) (θ : primesBelow N → ℝ) :
    ∑ ℓ : Letter N, (ℓ.coef c₀ κ : ℂ) * Complex.exp (pairing ℓ.expo θ * I) =
      ((c₀ + ∑ p : primesBelow N, ∑ j ∈ powersBelow N p, 2 * κ p j * Real.cos (j * θ p) : ℝ) :
        ℂ) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_sigma]
  push_cast
  congr 1
  · simp [Letter.coef, Letter.expo, pairing_zero]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_coe_sort (powersBelow N p)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fintype.sum_bool, Letter.coef, Letter.expo, pairing_single, ite_true,
      Bool.false_eq_true, ite_false]
    rw [Complex.cos]
    push_cast
    ring_nf

/-- The exponent vector `e(w) = ∑_k e(w_k)` of a word. -/
noncomputable def wordExpo {i : ℕ} (w : Fin i → Letter N) : primesBelow N → ℤ :=
  ∑ k, (w k).expo

/-- The `i`-th power as a sum over words. -/
lemma pow_eq_sum_words (c₀ : ℝ) (κ : primesBelow N → ℕ → ℝ) (θ : primesBelow N → ℝ) (i : ℕ) :
    (((c₀ + ∑ p : primesBelow N, ∑ j ∈ powersBelow N p, 2 * κ p j * Real.cos (j * θ p)) ^ i :
        ℝ) : ℂ) =
      ∑ w : Fin i → Letter N, ((∏ k, (w k).coef c₀ κ : ℝ) : ℂ) *
        Complex.exp (pairing (wordExpo w) θ * I) := by
  classical
  rw [Complex.ofReal_pow, ← sum_letter, ← Fin.prod_const, Finset.prod_univ_sum,
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, wordExpo, pairing_sum]
  push_cast
  rw [Finset.sum_mul]

lemma height_wordExpo_le {i : ℕ} (w : Fin i → Letter N) :
    height (wordExpo w) ≤ ∏ k, (w k).size := by
  unfold wordExpo
  exact (height_sum_le _ _).trans (le_of_eq (Finset.prod_congr rfl fun k _ ↦ Letter.height_expo _))

lemma height_wordExpo_le_pow (hN : 1 ≤ N) {i : ℕ} (w : Fin i → Letter N) :
    (height (wordExpo w) : ℝ) ≤ N ^ i := by
  calc (height (wordExpo w) : ℝ) ≤ ∏ k, ((w k).size : ℝ) := by
        exact_mod_cast height_wordExpo_le w
    _ ≤ ∏ _k : Fin i, N := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun k _ ↦ Letter.size_le hN (w k)
    _ = N ^ i := Fin.prod_const i N

end Expansion

/-! ## Parseval's identity on the torus -/

section Parseval

variable {N : ℝ}

lemma integral_uniform_complex (g : ℝ → ℂ) :
    ∫ θ, g θ ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..2 * π, g θ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioc, sub_zero,
    intervalIntegral.integral_of_le (by positivity), ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  ring

lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp (k * θ * I) = if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have h0 : ∀ θ : ℝ, (k : ℂ) * θ * I = (k * I) * θ := fun θ ↦ by ring
    simp_rw [h0]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * I * ((2 * π : ℝ) : ℂ) = k * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

/-- `E e^{i⟨e, θ⟩} = 1` if `e = 0`, and `0` otherwise. -/
lemma integral_char (e : primesBelow N → ℤ) :
    ∫ θ, Complex.exp (pairing e θ * I) ∂modelMeasure N = if e = 0 then 1 else 0 := by
  classical
  have h1 : (fun θ : primesBelow N → ℝ ↦ Complex.exp (pairing e θ * I)) =
      fun θ ↦ ∏ p, (fun (p : primesBelow N) (x : ℝ) ↦ Complex.exp ((e p : ℤ) * x * I)) p (θ p) := by
    funext θ
    rw [← Complex.exp_sum]
    congr 1
    simp only [pairing]
    push_cast
    rw [Finset.sum_mul]
  rw [h1]
  unfold modelMeasure
  refine (integral_fintype_prod_eq_prod (𝕜 := ℂ) (E := fun _ : primesBelow N ↦ ℝ)
    (μ := fun _ : primesBelow N ↦ volume[|Set.Ioc (0 : ℝ) (2 * π)])
    (fun p (x : ℝ) ↦ Complex.exp ((e p : ℤ) * x * I))).trans ?_
  have h2 : ∀ p : primesBelow N, ∫ x, Complex.exp ((e p : ℤ) * x * I)
      ∂(volume[|Set.Ioc (0 : ℝ) (2 * π)]) = if e p = 0 then 1 else 0 := by
    intro p
    rw [integral_uniform_complex, integral_exp_int_mul_I]
    split_ifs
    · push_cast
      field_simp
    · simp
  simp only [h2]
  rw [Fintype.prod_boole]
  by_cases he : e = 0
  · subst he
    simp
  · simp only [he, ↓reduceIte, ite_eq_right_iff]
    intro h
    exact absurd (funext h) he

lemma integrable_char (e : primesBelow N → ℤ) (a : ℂ) :
    Integrable (fun θ ↦ a * Complex.exp (pairing e θ * I)) (modelMeasure N) := by
  refine Integrable.const_mul ?_ a
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun θ ↦ ?_)
  · exact Continuous.aestronglyMeasurable (by unfold pairing; fun_prop)
  · rw [Complex.norm_exp_ofReal_mul_I]

/-- **Parseval's identity** for a sum of characters with real coefficients: the characters
`e^{i⟨e, θ⟩}` are orthonormal, so `E|∑_w u_w e^{i⟨E_w, θ⟩}|² = ∑_e (∑_{E_w = e} u_w)²`. -/
lemma expect_norm_sq_sum_char {ι : Type*} [Fintype ι] (u : ι → ℝ) (E : ι → primesBelow N → ℤ) :
    expect N (fun θ ↦ ‖∑ w, (u w : ℂ) * Complex.exp (pairing (E w) θ * I)‖ ^ 2) =
      ∑ e ∈ Finset.univ.image E, (∑ w ∈ Finset.univ.filter (fun w ↦ E w = e), u w) ^ 2 := by
  classical
  have hpt : ∀ θ, ((‖∑ w, (u w : ℂ) * Complex.exp (pairing (E w) θ * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ w, ∑ w', ((u w * u w' : ℝ) : ℂ) * Complex.exp (pairing (E w - E w') θ * I) := by
    intro θ
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, pairing_sub]
    calc (u w : ℂ) * Complex.exp (pairing (E w) θ * I) *
          ((u w' : ℂ) * Complex.exp (pairing (E w') θ * -I))
        = (u w : ℂ) * u w' * (Complex.exp (pairing (E w) θ * I) *
            Complex.exp (pairing (E w') θ * -I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
  have hint : ((expect N (fun θ ↦ ‖∑ w, (u w : ℂ) * Complex.exp (pairing (E w) θ * I)‖ ^ 2) : ℝ) :
      ℂ) = ∑ w, ∑ w', ((u w * u w' : ℝ) : ℂ) * (if E w - E w' = 0 then 1 else 0) := by
    unfold expect
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun w _ ↦ integrable_finsetSum _ fun w' _ ↦ integrable_char _ _]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [integral_finsetSum _ fun w' _ ↦ integrable_char _ _]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [integral_const_mul, integral_char]
  have hreg : ∑ w, ∑ w', u w * u w' * (if E w - E w' = 0 then 1 else 0) =
      ∑ e ∈ Finset.univ.image E, (∑ w ∈ Finset.univ.filter (fun w ↦ E w = e), u w) ^ 2 := by
    have h1 : ∀ w, ∑ w', u w * u w' * (if E w - E w' = 0 then 1 else 0) =
        u w * ∑ w' ∈ Finset.univ.filter (fun w' ↦ E w' = E w), u w' := by
      intro w
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases h : E w' = E w
      · simp [h]
      · have h' : E w - E w' ≠ 0 := fun h' ↦ h (sub_eq_zero.1 h').symm
        simp [h, h']
    simp_rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image E) (g := E)
      (fun w _ ↦ Finset.mem_image_of_mem E (Finset.mem_univ w))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [(Finset.mem_filter.1 hw).2]
  have hfin : ((expect N (fun θ ↦ ‖∑ w, (u w : ℂ) * Complex.exp (pairing (E w) θ * I)‖ ^ 2) : ℝ) :
      ℂ) = ((∑ e ∈ Finset.univ.image E, (∑ w ∈ Finset.univ.filter (fun w ↦ E w = e), u w) ^ 2 :
        ℝ) : ℂ) := by
    rw [hint, ← hreg]
    push_cast
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
    split_ifs <;> simp
  exact_mod_cast hfin

end Parseval

/-! ## The bound for an interval

`(X + c)^i = ∑_e ĉ(e) χ_e` and `(c - X̃)^i = ∑_e d(e) χ_e`, with `|ĉ(e)| h(e)^{1/4} ≤ d(e)` and
`h(e) ≤ N^i` for every `e` that occurs; with the gap and the mean value theorem D2 this gives
`∫_{t₁}^{t₁+ℓ} (X(t) + c)^{2i} dt ≤ ℓ E(X + c)^{2i} + 6π N^{i/2} E(X̃ - c)^{2i}`. -/

section Interval

variable {N δ c : ℝ}

/-- The coefficients of `X + c`: `-a_{p^j}/2` at `e^{±ijθ_p}`. -/
noncomputable def kapX (N δ : ℝ) (p : primesBelow N) (j : ℕ) : ℝ :=
  -(coeffA N δ ((p : ℕ) ^ j) / 2)

/-- The coefficients of `c - X̃`: `p^{j/4} a_{p^j}/2` at `e^{±ijθ_p}`. -/
noncomputable def kapZ (N δ : ℝ) (p : primesBelow N) (j : ℕ) : ℝ :=
  ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffA N δ ((p : ℕ) ^ j) / 2

/-- The exponent vectors that occur in the expansion of an `i`-th power. -/
noncomputable def supp (N : ℝ) (i : ℕ) : Finset (primesBelow N → ℤ) :=
  Finset.univ.image (wordExpo (N := N) (i := i))

/-- `ĉ(e)`, the coefficient of `χ_e` in `(X + c)^i`. -/
noncomputable def chat (N δ c : ℝ) (i : ℕ) (e : primesBelow N → ℤ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e), ∏ k, (w k).coef c (kapX N δ)

/-- `d(e)`, the coefficient of `χ_e` in `(c - X̃)^i`. -/
noncomputable def dhat (N δ c : ℝ) (i : ℕ) (e : primesBelow N → ℤ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e), ∏ k, (w k).coef c (kapZ N δ)

lemma modelX_add_eq (N δ c : ℝ) (θ : primesBelow N → ℝ) :
    modelX N δ θ + c =
      c + ∑ p : primesBelow N, ∑ j ∈ powersBelow N p, 2 * kapX N δ p j * Real.cos (j * θ p) := by
  unfold modelX modelY kapX
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma sub_modelXt_eq (N δ c : ℝ) (θ : primesBelow N → ℝ) :
    c - modelXt N δ θ =
      c + ∑ p : primesBelow N, ∑ j ∈ powersBelow N p, 2 * kapZ N δ p j * Real.cos (j * θ p) := by
  unfold modelXt kapZ
  rw [sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma coeffA_nonneg (hN : 0 < N) (hδ : 0 < δ) {n : ℕ} (hn : (n : ℝ) ≤ N) :
    0 ≤ coeffA N δ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [coeffA]
  unfold coeffA
  refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) ?_
  rw [weightI_eq_gI hN (by exact_mod_cast hn0)]
  exact setIntegral_nonneg measurableSet_Ioi fun a ha ↦
    gI_nonneg (Real.log_le_log (by exact_mod_cast hn0) hn) (hδ.trans ha).le

lemma Letter.abs_coef_mul_size (hN : 0 < N) (hδ : 0 < δ) (hc : 0 ≤ c) (ℓ : Letter N) :
    |ℓ.coef c (kapX N δ)| * (ℓ.size : ℝ) ^ (1 / 4 : ℝ) = ℓ.coef c (kapZ N δ) := by
  rcases ℓ with _ | ⟨⟨p, ⟨j, hj⟩⟩, b⟩
  · simp [Letter.coef, Letter.size, abs_of_nonneg hc]
  · simp only [Letter.coef, Letter.size, kapX, kapZ]
    have ha : 0 ≤ coeffA N δ ((p : ℕ) ^ j) :=
      coeffA_nonneg hN hδ (by push_cast; exact (Finset.mem_filter.1 hj).2.2.le)
    rw [abs_neg, abs_of_nonneg (by positivity)]
    push_cast
    ring

/-- `|∏ κ_{w_k}| h(e(w))^{1/4} ≤ ∏ κ'_{w_k}`: the coefficient of a word in `(c - X̃)^i` dominates
that in `(X + c)^i` times `h^{1/4}`. -/
lemma word_bound (hN : 1 < N) (hδ : 0 < δ) (hc : 0 ≤ c) {i : ℕ} (w : Fin i → Letter N) :
    |∏ k, (w k).coef c (kapX N δ)| * (height (wordExpo w) : ℝ) ^ (1 / 4 : ℝ) ≤
      ∏ k, (w k).coef c (kapZ N δ) := by
  calc |∏ k, (w k).coef c (kapX N δ)| * (height (wordExpo w) : ℝ) ^ (1 / 4 : ℝ)
      ≤ |∏ k, (w k).coef c (kapX N δ)| * (∏ k, ((w k).size : ℝ)) ^ (1 / 4 : ℝ) := by
        gcongr
        exact_mod_cast height_wordExpo_le w
    _ = ∏ k, (|(w k).coef c (kapX N δ)| * ((w k).size : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Finset.abs_prod, ← Real.finsetProd_rpow _ _ (fun k _ ↦ by positivity),
          ← Finset.prod_mul_distrib]
    _ = _ := Finset.prod_congr rfl fun k _ ↦ Letter.abs_coef_mul_size (by linarith) hδ hc _

/-- `ĉ(e)² h(e)^{1/2} ≤ d(e)²`. -/
lemma chat_sq_mul_sqrt_le (hN : 1 < N) (hδ : 0 < δ) (hc : 0 ≤ c) (i : ℕ)
    (e : primesBelow N → ℤ) :
    chat N δ c i e ^ 2 * Real.sqrt (height e) ≤ dhat N δ c i e ^ 2 := by
  have hh : (0 : ℝ) ≤ height e := by positivity
  have key : |chat N δ c i e| * (height e : ℝ) ^ (1 / 4 : ℝ) ≤ dhat N δ c i e := by
    unfold chat dhat
    calc |∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e),
            ∏ k, (w k).coef c (kapX N δ)| * (height e : ℝ) ^ (1 / 4 : ℝ)
        ≤ (∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e),
            |∏ k, (w k).coef c (kapX N δ)|) * (height e : ℝ) ^ (1 / 4 : ℝ) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e),
            |∏ k, (w k).coef c (kapX N δ)| * (height (wordExpo w) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [(Finset.mem_filter.1 hw).2]
      _ ≤ _ := Finset.sum_le_sum fun w _ ↦ word_bound hN hδ hc w
  calc chat N δ c i e ^ 2 * Real.sqrt (height e)
      = (|chat N δ c i e| * (height e : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs, show ((height e : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (height e) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh]
          norm_num]
    _ ≤ dhat N δ c i e ^ 2 := pow_le_pow_left₀ (by positivity) key 2

lemma height_le_of_mem_supp (hN : 1 < N) {i : ℕ} {e : primesBelow N → ℤ} (he : e ∈ supp N i) :
    (height e : ℝ) ≤ N ^ i := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 he
  exact height_wordExpo_le_pow hN.le w

/-- `E(X + c)^{2i} = ∑_e ĉ(e)²` (Parseval). -/
lemma expect_modelX_pow (N δ c : ℝ) (i : ℕ) :
    expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) = ∑ e ∈ supp N i, chat N δ c i e ^ 2 := by
  unfold supp chat
  rw [← expect_norm_sq_sum_char]
  congr 1
  funext θ
  rw [← pow_eq_sum_words, ← modelX_add_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul,
    mul_comm]

/-- `E(X̃ - c)^{2i} = ∑_e d(e)²` (Parseval). -/
lemma expect_modelXt_pow (N δ c : ℝ) (i : ℕ) :
    expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) = ∑ e ∈ supp N i, dhat N δ c i e ^ 2 := by
  unfold supp dhat
  rw [← expect_norm_sq_sum_char]
  congr 1
  funext θ
  rw [← pow_eq_sum_words, ← sub_modelXt_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul,
    mul_comm i 2, pow_mul, pow_mul]
  congr 1
  ring

/-- `(X(t) + c)^i = ∑_e ĉ(e) r_e^{it}`. -/
lemma dirichletX_pow_eq (N δ c t : ℝ) (i : ℕ) :
    (((dirichletX N δ t + c) ^ i : ℝ) : ℂ) =
      ∑ e ∈ supp N i, (chat N δ c i e : ℂ) * Complex.exp (I * freq e * t) := by
  classical
  rw [dirichletX_eq_modelX, modelX_add_eq, pow_eq_sum_words]
  unfold supp chat
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image wordExpo)
    (g := wordExpo) (fun w _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ w))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [(Finset.mem_filter.1 hw).2, pairing_log]
  congr 2
  push_cast
  ring

/-- **Lemma 3.2 for an interval** `[t₁, t₁ + ℓ]` (the proof up to its last step). -/
theorem integral_interval_le (hN : 1 < N) (hδ : 0 < δ) (i : ℕ) (hc : 0 ≤ c) (t₁ ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) :
    ∫ t in t₁..t₁ + ℓ, (dirichletX N δ t + c) ^ (2 * i) ≤
      ℓ * expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) +
        6 * π * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) := by
  have hNi : 0 < N ^ ((i : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsqrt : Real.sqrt (N ^ i) = N ^ ((i : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    ring_nf
  have hpos : ∀ e ∈ supp N i, 0 < 1 / (2 * Real.sqrt (height e) * N ^ ((i : ℝ) / 2)) := by
    intro e _
    have : 0 < Real.sqrt (height e) := Real.sqrt_pos.2 (by exact_mod_cast height_pos e)
    positivity
  have hsep : ∀ r ∈ supp N i, ∀ q ∈ supp N i, r ≠ q →
      1 / (2 * Real.sqrt (height r) * N ^ ((i : ℝ) / 2)) ≤ |freq r - freq q| := by
    intro r _ q hq hrq
    refine le_trans ?_ (gap hrq)
    have h1 : 0 < Real.sqrt ((height r : ℝ) * height q) :=
      Real.sqrt_pos.2 (by have := height_pos r; have := height_pos q; positivity)
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [Real.sqrt_mul (by positivity), mul_assoc]
    gcongr
    rw [← hsqrt]
    exact Real.sqrt_le_sqrt (height_le_of_mem_supp hN hq)
  have hD := Inputs.meanValueMV (supp N i) freq
    (fun e ↦ 1 / (2 * Real.sqrt (height e) * N ^ ((i : ℝ) / 2))) (fun e ↦ (chat N δ c i e : ℂ))
    hpos hsep t₁ ℓ hℓ
  have hint : ∀ t : ℝ, ‖∑ r ∈ supp N i, (chat N δ c i r : ℂ) * Complex.exp (I * freq r * t)‖ ^ 2 =
      (dirichletX N δ t + c) ^ (2 * i) := by
    intro t
    rw [← dirichletX_pow_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm]
  simp_rw [hint] at hD
  have hnorm : ∀ e, ‖(chat N δ c i e : ℂ)‖ ^ 2 = chat N δ c i e ^ 2 := fun e ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm] at hD
  have h2 : ∑ r ∈ supp N i, chat N δ c i r ^ 2 / (1 / (2 * Real.sqrt (height r) *
      N ^ ((i : ℝ) / 2))) ≤
      2 * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) := by
    rw [expect_modelXt_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [div_eq_mul_inv, one_div, inv_inv]
    calc chat N δ c i e ^ 2 * (2 * Real.sqrt (height e) * N ^ ((i : ℝ) / 2))
        = 2 * N ^ ((i : ℝ) / 2) * (chat N δ c i e ^ 2 * Real.sqrt (height e)) := by ring
      _ ≤ 2 * N ^ ((i : ℝ) / 2) * dhat N δ c i e ^ 2 :=
          mul_le_mul_of_nonneg_left (chat_sq_mul_sqrt_le hN hδ hc i e) (by positivity)
  rw [← expect_modelX_pow] at hD
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * π)
  nlinarith [h3, hD]

end Interval

/-! ## From intervals to non-increasing weights -/

section LayerCake

/-- **The last step of the proof of Lemma 3.2.** If `∫_{t₁}^{t₁+ℓ} F ≤ ℓα + β` for every `ℓ ≥ 0`,
then `∫_{t ≥ t₁} ωF ≤ α ∫_{t ≥ t₁} ω + β ω(t₁)` for every non-increasing integrable `ω ≥ 0`: write
`ω(t) = ∫_0^{ω(t₁)} 1_{ω(t) > y} dy`, where `{t ≥ t₁ : ω(t) > y}` is an interval with left endpoint
`t₁` (the layer-cake formula, for the measure `F(t) dt` and for `dt`). -/
lemma setIntegral_mul_le_of_antitoneOn {F ω : ℝ → ℝ} {t₁ α β : ℝ} (hFc : Continuous F)
    (hF0 : ∀ t, 0 ≤ F t) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hFint : ∀ ℓ, 0 ≤ ℓ → ∫ t in t₁..t₁ + ℓ, F t ≤ ℓ * α + β)
    (hω : AntitoneOn ω (Set.Ici t₁)) (hω0 : ∀ t ∈ Set.Ici t₁, 0 ≤ ω t)
    (hωi : IntegrableOn ω (Set.Ici t₁)) (hωF : IntegrableOn (fun t ↦ ω t * F t) (Set.Ici t₁)) :
    ∫ t in Set.Ici t₁, ω t * F t ≤ (∫ t in Set.Ici t₁, ω t) * α + ω t₁ * β := by
  have hω0ae : 0 ≤ᵐ[volume.restrict (Set.Ici t₁)] ω :=
    (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ hω0 t ht
  have hac : (volume.restrict (Set.Ici t₁)).withDensity (fun t ↦ ENNReal.ofReal (F t)) ≪
      volume.restrict (Set.Ici t₁) := withDensity_absolutelyContinuous _ _
  have hΩ0 : 0 ≤ ∫ t in Set.Ici t₁, ω t := setIntegral_nonneg measurableSet_Ici hω0
  have hωt₁ : 0 ≤ ω t₁ := hω0 t₁ (Set.mem_Ici.2 le_rfl)
  -- the integral as a lintegral against `F(t) dt`
  have hA : ∫ t in Set.Ici t₁, ω t * F t =
      (∫⁻ t, ENNReal.ofReal (ω t) ∂((volume.restrict (Set.Ici t₁)).withDensity
        (fun t ↦ ENNReal.ofReal (F t)))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ici).mono
      fun t ht ↦ mul_nonneg (hω0 t ht) (hF0 t)) hωF.aestronglyMeasurable]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul₀ hFc.measurable.ennreal_ofReal.aemeasurable
      hωi.aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_)
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (hω0 t ht), mul_comm]
  -- layer cake for `F(t) dt`
  have hB : ∫⁻ t, ENNReal.ofReal (ω t) ∂((volume.restrict (Set.Ici t₁)).withDensity
        (fun t ↦ ENNReal.ofReal (F t))) =
      ∫⁻ y in Set.Ioi 0, ((volume.restrict (Set.Ici t₁)).withDensity
        (fun t ↦ ENNReal.ofReal (F t))) {t | y < ω t} :=
    lintegral_eq_lintegral_meas_lt _ (hac.ae_le hω0ae) (hωi.aemeasurable.mono_ac hac)
  -- each layer
  have hstep : ∀ y ∈ Set.Ioi (0 : ℝ), ((volume.restrict (Set.Ici t₁)).withDensity
        (fun t ↦ ENNReal.ofReal (F t))) {t | y < ω t} ≤
      volume.restrict (Set.Ici t₁) {t | y < ω t} * ENNReal.ofReal α +
        (Set.Iio (ω t₁)).indicator (fun _ ↦ ENNReal.ofReal β) y := by
    intro y hy
    have hν : ((volume.restrict (Set.Ici t₁)).withDensity
        (fun t ↦ ENNReal.ofReal (F t))) {t | y < ω t} =
        ∫⁻ t in {t | y < ω t} ∩ Set.Ici t₁, ENNReal.ofReal (F t) := by
      rw [withDensity_apply', Measure.restrict_restrict' measurableSet_Ici]
    have hμ : volume.restrict (Set.Ici t₁) {t | y < ω t} = volume ({t | y < ω t} ∩ Set.Ici t₁) :=
      Measure.restrict_apply' measurableSet_Ici
    rcases le_or_gt (ω t₁) y with hy1 | hy1
    · have hempty : {t | y < ω t} ∩ Set.Ici t₁ = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]
        intro hyt ht
        have hyt' : y < ω t := hyt
        linarith [hω (Set.mem_Ici.2 le_rfl) ht ht]
      rw [hν, hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hy1), hν, hμ]
      have hy0 : ENNReal.ofReal y ≠ 0 := by simpa using hy
      have hfin : volume ({t | y < ω t} ∩ Set.Ici t₁) ≠ ⊤ := by
        rw [← hμ]
        refine ne_top_of_le_ne_top ?_ (measure_mono (μ := volume.restrict (Set.Ici t₁))
          (s := {t | y < ω t}) (t := {t | ENNReal.ofReal y ≤ ENNReal.ofReal (ω t)})
          fun t ht ↦ ENNReal.ofReal_le_ofReal (le_of_lt ht))
        refine ne_top_of_le_ne_top ?_ (meas_ge_le_lintegral_div hωi.aemeasurable.ennreal_ofReal hy0
          ENNReal.ofReal_ne_top)
        exact (ENNReal.div_lt_top hωi.lintegral_lt_top.ne hy0).ne
      have hsub : {t | y < ω t} ∩ Set.Ici t₁ ⊆
          Set.Icc t₁ (t₁ + (volume ({t | y < ω t} ∩ Set.Ici t₁)).toReal) := by
        intro t ht
        refine ⟨ht.2, ?_⟩
        have hIcc : Set.Icc t₁ t ⊆ {t | y < ω t} ∩ Set.Ici t₁ := fun s hs ↦
          ⟨lt_of_lt_of_le ht.1 (hω hs.1 ht.2 hs.2), hs.1⟩
        have h1 := measure_mono (μ := volume) hIcc
        rw [Real.volume_Icc] at h1
        have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
        linarith
      calc ∫⁻ t in {t | y < ω t} ∩ Set.Ici t₁, ENNReal.ofReal (F t)
          ≤ ∫⁻ t in Set.Icc t₁ (t₁ + (volume ({t | y < ω t} ∩ Set.Ici t₁)).toReal),
              ENNReal.ofReal (F t) := lintegral_mono_set hsub
        _ = ENNReal.ofReal (∫ t in t₁..t₁ + (volume ({t | y < ω t} ∩ Set.Ici t₁)).toReal, F t) := by
            rw [intervalIntegral.integral_of_le (by linarith [ENNReal.toReal_nonneg (a :=
              volume ({t | y < ω t} ∩ Set.Ici t₁))]), ← integral_Icc_eq_integral_Ioc,
              ofReal_integral_eq_lintegral_ofReal hFc.integrableOn_Icc
                (ae_of_all _ fun t ↦ hF0 t)]
        _ ≤ ENNReal.ofReal ((volume ({t | y < ω t} ∩ Set.Ici t₁)).toReal * α + β) :=
            ENNReal.ofReal_le_ofReal (hFint _ ENNReal.toReal_nonneg)
        _ = volume ({t | y < ω t} ∩ Set.Ici t₁) * ENNReal.ofReal α + ENNReal.ofReal β := by
            rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hα) hβ,
              ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  -- integrate over the layers
  have hD : ∫⁻ y in Set.Ioi 0, ((volume.restrict (Set.Ici t₁)).withDensity
        (fun t ↦ ENNReal.ofReal (F t))) {t | y < ω t} ≤
      (∫⁻ t, ENNReal.ofReal (ω t) ∂(volume.restrict (Set.Ici t₁))) * ENNReal.ofReal α +
        ENNReal.ofReal β * ENNReal.ofReal (ω t₁) := by
    calc ∫⁻ y in Set.Ioi 0, ((volume.restrict (Set.Ici t₁)).withDensity
          (fun t ↦ ENNReal.ofReal (F t))) {t | y < ω t}
        ≤ ∫⁻ y in Set.Ioi 0, (volume.restrict (Set.Ici t₁) {t | y < ω t} * ENNReal.ofReal α +
            (Set.Iio (ω t₁)).indicator (fun _ ↦ ENNReal.ofReal β) y) :=
          setLIntegral_mono' measurableSet_Ioi hstep
      _ = (∫⁻ y in Set.Ioi 0, volume.restrict (Set.Ici t₁) {t | y < ω t}) * ENNReal.ofReal α +
            ∫⁻ y in Set.Ioi 0, (Set.Iio (ω t₁)).indicator (fun _ ↦ ENNReal.ofReal β) y := by
          rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio),
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by
          rw [← lintegral_eq_lintegral_meas_lt _ hω0ae hωi.aemeasurable,
            lintegral_indicator measurableSet_Iio, setLIntegral_const,
            Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  have hΩ : ∫⁻ t, ENNReal.ofReal (ω t) ∂(volume.restrict (Set.Ici t₁)) =
      ENNReal.ofReal (∫ t in Set.Ici t₁, ω t) :=
    (ofReal_integral_eq_lintegral_ofReal hωi hω0ae).symm
  rw [hA, hB]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hD.trans (le_of_eq ?_))
  rw [hΩ, ← ENNReal.ofReal_mul hΩ0, ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end LayerCake

/-! ## Lemma 3.2 -/

/-- **Lemma 3.2.** -/
theorem proof_lemma_3_2 : lemma_3_2 := by
  intro N δ hN hδ i c t₁ ω hc hω hω0 hωi
  have hXb : ∀ t, |dirichletX N δ t + c| ≤ ∑ n ∈ Finset.range ⌈N⌉₊, |coeffA N δ n| + c := by
    intro t
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hc]
    gcongr
    unfold dirichletX
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hFc : Continuous fun t ↦ (dirichletX N δ t + c) ^ (2 * i) := by
    unfold dirichletX
    fun_prop
  have hF0 : ∀ t, 0 ≤ (dirichletX N δ t + c) ^ (2 * i) := fun t ↦ by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hωF : IntegrableOn (fun t ↦ ω t * (dirichletX N δ t + c) ^ (2 * i)) (Set.Ici t₁) := by
    refine hωi.mul_bdd (c := (∑ n ∈ Finset.range ⌈N⌉₊, |coeffA N δ n| + c) ^ (2 * i))
      hFc.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXb t) _
  refine ⟨hωF, ?_⟩
  have hα : 0 ≤ expect N (fun θ ↦ (modelX N δ θ + c) ^ (2 * i)) :=
    integral_nonneg fun θ ↦ by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
  have hβ' : 0 ≤ expect N (fun θ ↦ (modelXt N δ θ - c) ^ (2 * i)) :=
    integral_nonneg fun θ ↦ by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
  have hNi : 0 < N ^ ((i : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have := setIntegral_mul_le_of_antitoneOn hFc hF0 hα (by positivity)
    (fun ℓ hℓ ↦ integral_interval_le hN hδ i hc t₁ ℓ hℓ) hω hω0 hωi hωF
  exact this.trans (le_of_eq (by ring))

end MertensNote
