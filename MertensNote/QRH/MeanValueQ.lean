/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.ModelQ
import MertensNote.QRH.ThreeLinesQ
import MertensNote.Proofs.MeanValue

/-!
# Lemma 3.2 for the coefficients `a*_n` of Proposition 2.6

The proof of `MertensNote/Proofs/MeanValue.lean`, with `a*_n` in place of `a_n`: it uses only that
the coefficients are non-negative (`coeffAQ_nonneg`) and supported on the prime powers `n < N`.
The parts that do not involve the coefficients (exponent vectors, heights, the gap, Parseval's
identity, the layer-cake step) are those of `MeanValue.lean`.
-/

open Real MeasureTheory ProbabilityTheory
open Complex (I)

namespace MertensNote

open QRH (coeffAQ_nonneg)

/-- **`X*(t)` is the value of `X*` at `θ_p = t log p`.** -/
theorem dirichletXQ_eq_modelXQ (N δ t : ℝ) :
    dirichletXQ N δ t = modelXQ N δ (fun p ↦ t * Real.log p) := by
  classical
  unfold dirichletXQ modelXQ modelYQ
  rw [Finset.sum_neg_distrib]
  congr 1
  -- only prime powers contribute
  rw [← Finset.sum_filter_of_ne (p := IsPrimePow) fun n _ hn ↦ by
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0
      apply hn
      simp [coeffAQ, h0]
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

/-! ## The bound for an interval

`(X + c)^i = ∑_e ĉ(e) χ_e` and `(c - X̃)^i = ∑_e d(e) χ_e`, with `|ĉ(e)| h(e)^{1/4} ≤ d(e)` and
`h(e) ≤ N^i` for every `e` that occurs; with the gap and the mean value theorem D2 this gives
`∫_{t₁}^{t₁+ℓ} (X(t) + c)^{2i} dt ≤ ℓ E(X + c)^{2i} + 6π N^{i/2} E(X̃ - c)^{2i}`. -/

section Interval

variable {N δ c : ℝ}

/-- The coefficients of `X + c`: `-a_{p^j}/2` at `e^{±ijθ_p}`. -/
noncomputable def kapXQ (N δ : ℝ) (p : primesBelow N) (j : ℕ) : ℝ :=
  -(coeffAQ N δ ((p : ℕ) ^ j) / 2)

/-- The coefficients of `c - X̃`: `p^{j/4} a_{p^j}/2` at `e^{±ijθ_p}`. -/
noncomputable def kapZQ (N δ : ℝ) (p : primesBelow N) (j : ℕ) : ℝ :=
  ((p : ℝ) ^ j) ^ (1 / 4 : ℝ) * coeffAQ N δ ((p : ℕ) ^ j) / 2

/-- `ĉ(e)`, the coefficient of `χ_e` in `(X + c)^i`. -/
noncomputable def chatQ (N δ c : ℝ) (i : ℕ) (e : primesBelow N → ℤ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e), ∏ k, (w k).coef c (kapXQ N δ)

/-- `d(e)`, the coefficient of `χ_e` in `(c - X̃)^i`. -/
noncomputable def dhatQ (N δ c : ℝ) (i : ℕ) (e : primesBelow N → ℤ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e), ∏ k, (w k).coef c (kapZQ N δ)

lemma modelXQ_add_eq (N δ c : ℝ) (θ : primesBelow N → ℝ) :
    modelXQ N δ θ + c =
      c + ∑ p : primesBelow N, ∑ j ∈ powersBelow N p, 2 * kapXQ N δ p j * Real.cos (j * θ p) := by
  unfold modelXQ modelYQ kapXQ
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma sub_modelXtQ_eq (N δ c : ℝ) (θ : primesBelow N → ℝ) :
    c - modelXtQ N δ θ =
      c + ∑ p : primesBelow N, ∑ j ∈ powersBelow N p, 2 * kapZQ N δ p j * Real.cos (j * θ p) := by
  unfold modelXtQ kapZQ
  rw [sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma Letter.abs_coef_mul_sizeQ (hN : 0 < N) (hδ : 0 < δ) (hc : 0 ≤ c) (ℓ : Letter N) :
    |ℓ.coef c (kapXQ N δ)| * (ℓ.size : ℝ) ^ (1 / 4 : ℝ) = ℓ.coef c (kapZQ N δ) := by
  rcases ℓ with _ | ⟨⟨p, ⟨j, hj⟩⟩, b⟩
  · simp [Letter.coef, Letter.size, abs_of_nonneg hc]
  · simp only [Letter.coef, Letter.size, kapXQ, kapZQ]
    have ha : 0 ≤ coeffAQ N δ ((p : ℕ) ^ j) :=
      coeffAQ_nonneg hN hδ (by push_cast; exact (Finset.mem_filter.1 hj).2.2.le)
    rw [abs_neg, abs_of_nonneg (by positivity)]
    push_cast
    ring

/-- `|∏ κ_{w_k}| h(e(w))^{1/4} ≤ ∏ κ'_{w_k}`: the coefficient of a word in `(c - X̃)^i` dominates
that in `(X + c)^i` times `h^{1/4}`. -/
lemma word_boundQ (hN : 1 < N) (hδ : 0 < δ) (hc : 0 ≤ c) {i : ℕ} (w : Fin i → Letter N) :
    |∏ k, (w k).coef c (kapXQ N δ)| * (height (wordExpo w) : ℝ) ^ (1 / 4 : ℝ) ≤
      ∏ k, (w k).coef c (kapZQ N δ) := by
  calc |∏ k, (w k).coef c (kapXQ N δ)| * (height (wordExpo w) : ℝ) ^ (1 / 4 : ℝ)
      ≤ |∏ k, (w k).coef c (kapXQ N δ)| * (∏ k, ((w k).size : ℝ)) ^ (1 / 4 : ℝ) := by
        gcongr
        exact_mod_cast height_wordExpo_le w
    _ = ∏ k, (|(w k).coef c (kapXQ N δ)| * ((w k).size : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [Finset.abs_prod, ← Real.finsetProd_rpow _ _ (fun k _ ↦ by positivity),
          ← Finset.prod_mul_distrib]
    _ = _ := Finset.prod_congr rfl fun k _ ↦ Letter.abs_coef_mul_sizeQ (by linarith) hδ hc _

/-- `ĉ(e)² h(e)^{1/2} ≤ d(e)²`. -/
lemma chatQ_sq_mul_sqrt_le (hN : 1 < N) (hδ : 0 < δ) (hc : 0 ≤ c) (i : ℕ)
    (e : primesBelow N → ℤ) :
    chatQ N δ c i e ^ 2 * Real.sqrt (height e) ≤ dhatQ N δ c i e ^ 2 := by
  have hh : (0 : ℝ) ≤ height e := by positivity
  have key : |chatQ N δ c i e| * (height e : ℝ) ^ (1 / 4 : ℝ) ≤ dhatQ N δ c i e := by
    unfold chatQ dhatQ
    calc |∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e),
            ∏ k, (w k).coef c (kapXQ N δ)| * (height e : ℝ) ^ (1 / 4 : ℝ)
        ≤ (∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e),
            |∏ k, (w k).coef c (kapXQ N δ)|) * (height e : ℝ) ^ (1 / 4 : ℝ) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w ∈ Finset.univ.filter (fun w : Fin i → Letter N ↦ wordExpo w = e),
            |∏ k, (w k).coef c (kapXQ N δ)| * (height (wordExpo w) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [(Finset.mem_filter.1 hw).2]
      _ ≤ _ := Finset.sum_le_sum fun w _ ↦ word_boundQ hN hδ hc w
  calc chatQ N δ c i e ^ 2 * Real.sqrt (height e)
      = (|chatQ N δ c i e| * (height e : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs, show ((height e : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (height e) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh]
          norm_num]
    _ ≤ dhatQ N δ c i e ^ 2 := pow_le_pow_left₀ (by positivity) key 2

/-- `E(X + c)^{2i} = ∑_e ĉ(e)²` (Parseval). -/
lemma expect_modelXQ_pow (N δ c : ℝ) (i : ℕ) :
    expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) = ∑ e ∈ supp N i, chatQ N δ c i e ^ 2 := by
  unfold supp chatQ
  rw [← expect_norm_sq_sum_char]
  congr 1
  funext θ
  rw [← pow_eq_sum_words, ← modelXQ_add_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul,
    mul_comm]

/-- `E(X̃ - c)^{2i} = ∑_e d(e)²` (Parseval). -/
lemma expect_modelXtQ_pow (N δ c : ℝ) (i : ℕ) :
    expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) = ∑ e ∈ supp N i, dhatQ N δ c i e ^ 2 := by
  unfold supp dhatQ
  rw [← expect_norm_sq_sum_char]
  congr 1
  funext θ
  rw [← pow_eq_sum_words, ← sub_modelXtQ_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul,
    mul_comm i 2, pow_mul, pow_mul]
  congr 1
  ring

/-- `(X(t) + c)^i = ∑_e ĉ(e) r_e^{it}`. -/
lemma dirichletXQ_pow_eq (N δ c t : ℝ) (i : ℕ) :
    (((dirichletXQ N δ t + c) ^ i : ℝ) : ℂ) =
      ∑ e ∈ supp N i, (chatQ N δ c i e : ℂ) * Complex.exp (I * freq e * t) := by
  classical
  rw [dirichletXQ_eq_modelXQ, modelXQ_add_eq, pow_eq_sum_words]
  unfold supp chatQ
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
theorem integral_interval_le_Q (hN : 1 < N) (hδ : 0 < δ) (i : ℕ) (hc : 0 ≤ c) (t₁ ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) :
    ∫ t in t₁..t₁ + ℓ, (dirichletXQ N δ t + c) ^ (2 * i) ≤
      ℓ * expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) +
        6 * π * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) := by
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
    (fun e ↦ 1 / (2 * Real.sqrt (height e) * N ^ ((i : ℝ) / 2))) (fun e ↦ (chatQ N δ c i e : ℂ))
    hpos hsep t₁ ℓ hℓ
  have hint : ∀ t : ℝ, ‖∑ r ∈ supp N i, (chatQ N δ c i r : ℂ) * Complex.exp (I * freq r * t)‖ ^ 2 =
      (dirichletXQ N δ t + c) ^ (2 * i) := by
    intro t
    rw [← dirichletXQ_pow_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm]
  simp_rw [hint] at hD
  have hnorm : ∀ e, ‖(chatQ N δ c i e : ℂ)‖ ^ 2 = chatQ N δ c i e ^ 2 := fun e ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm] at hD
  have h2 : ∑ r ∈ supp N i, chatQ N δ c i r ^ 2 / (1 / (2 * Real.sqrt (height r) *
      N ^ ((i : ℝ) / 2))) ≤
      2 * N ^ ((i : ℝ) / 2) * expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) := by
    rw [expect_modelXtQ_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [div_eq_mul_inv, one_div, inv_inv]
    calc chatQ N δ c i e ^ 2 * (2 * Real.sqrt (height e) * N ^ ((i : ℝ) / 2))
        = 2 * N ^ ((i : ℝ) / 2) * (chatQ N δ c i e ^ 2 * Real.sqrt (height e)) := by ring
      _ ≤ 2 * N ^ ((i : ℝ) / 2) * dhatQ N δ c i e ^ 2 :=
          mul_le_mul_of_nonneg_left (chatQ_sq_mul_sqrt_le hN hδ hc i e) (by positivity)
  rw [← expect_modelXQ_pow] at hD
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * π)
  nlinarith [h3, hD]

end Interval

/-! ## Lemma 3.2 -/

/-- **Lemma 3.2.** -/
theorem proof_lemma_3_2_qrh : lemma_3_2_qrh := by
  intro N δ hN hδ i c t₁ ω hc hω hω0 hωi
  have hXb : ∀ t, |dirichletXQ N δ t + c| ≤ ∑ n ∈ Finset.range ⌈N⌉₊, |coeffAQ N δ n| + c := by
    intro t
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hc]
    gcongr
    unfold dirichletXQ
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hFc : Continuous fun t ↦ (dirichletXQ N δ t + c) ^ (2 * i) := by
    unfold dirichletXQ
    fun_prop
  have hF0 : ∀ t, 0 ≤ (dirichletXQ N δ t + c) ^ (2 * i) := fun t ↦ by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hωF : IntegrableOn (fun t ↦ ω t * (dirichletXQ N δ t + c) ^ (2 * i)) (Set.Ici t₁) := by
    refine hωi.mul_bdd (c := (∑ n ∈ Finset.range ⌈N⌉₊, |coeffAQ N δ n| + c) ^ (2 * i))
      hFc.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXb t) _
  refine ⟨hωF, ?_⟩
  have hα : 0 ≤ expect N (fun θ ↦ (modelXQ N δ θ + c) ^ (2 * i)) :=
    integral_nonneg fun θ ↦ by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
  have hβ' : 0 ≤ expect N (fun θ ↦ (modelXtQ N δ θ - c) ^ (2 * i)) :=
    integral_nonneg fun θ ↦ by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
  have hNi : 0 < N ^ ((i : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have := setIntegral_mul_le_of_antitoneOn hFc hF0 hα (by positivity)
    (fun ℓ hℓ ↦ integral_interval_le_Q hN hδ i hc t₁ ℓ hℓ) hω hω0 hωi hωF
  exact this.trans (le_of_eq (by ring))

end MertensNote
