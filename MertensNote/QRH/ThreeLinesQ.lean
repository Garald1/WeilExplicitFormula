/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Prop26
import MertensNote.QRH.Lemma25Q
import MertensNote.Proofs.Newman

/-!
# The bound for `1/ζ` near the circle under QRH(7/8) (proof of Lemma 4.1)

The three-lines bound of `MertensNote/Proofs/ThreeLines.lean`, with QRH(7/8), Proposition 2.6 (for
all `t > 0`, `proposition_2_6_pos`) and Lemma 2.5 under QRH(7/8) in place of RH, Proposition 2.2 and
Lemma 2.5: on the strip `σ ≤ Re s ≤ c₁`, `7/8 < σ < 1`, with `κ* = κ*(N, σ - 7/8)`,
`|x^s (2π/(s + 2π - σ))^{κ*}/ζ(s)| ≤ max(M*_σ x^σ, e c₁ L x)`. As in the note, the boundedness of
this function on the strip comes from Proposition 2.6 applied with `Re s - 7/8` in place of `δ`,
since `κ*`, the `J_β` and the `a*_n` decrease as `δ` increases.
-/

open Real MeasureTheory Filter Topology Set
open Complex (I)

namespace MertensNote

namespace QRH

/-- Under QRH(7/8), `invZeta` is holomorphic on `Re s > 7/8`. -/
lemma differentiableOn_invZeta_Q (hQ : QuasiRH (7 / 8)) :
    DifferentiableOn ℂ invZeta {s | 7 / 8 < s.re} := by
  have hne : ∀ s : ℂ, s ≠ 1 → 7 / 8 < s.re → DifferentiableAt ℂ invZeta s := by
    intro s hs1 hs
    have h : DifferentiableAt ℂ (fun s ↦ (riemannZeta s)⁻¹) s :=
      (differentiableAt_riemannZeta hs1).inv (hQ s hs)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact invZeta_of_ne hz
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · -- the removable singularity at `1`
    have hball : Metric.ball (1 : ℂ) (1 / 8) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
    have hd : DifferentiableOn ℂ invZeta (Metric.ball (1 : ℂ) (1 / 8)) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1
        ⟨fun z hz ↦ ?_, ?_⟩
      · have hz1 : z ≠ 1 := hz.2
        have hzre : 7 / 8 < z.re := by
          have h := hz.1
          rw [Metric.mem_ball, Complex.dist_eq] at h
          have := Complex.abs_re_le_norm (z - 1)
          rw [Complex.sub_re, Complex.one_re] at this
          linarith [abs_lt.1 (lt_of_le_of_lt this h)]
        exact (hne z hz1 hzre).differentiableWithinAt
      · unfold invZeta
        rw [continuousAt_update_same]
        exact tendsto_inv_riemannZeta_one
    exact (hd.differentiableAt hball).differentiableWithinAt
  · exact (hne s hs1 hs).differentiableWithinAt

/-! ## Monotonicity in `δ` -/

lemma kappaQ_nonneg {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) : 0 ≤ kappaQ N δ := by
  unfold kappaQ
  have := kappa_nonneg hN hδ
  have := kappa_nonneg hN (by linarith : 0 < δ + 3 / 4)
  positivity

lemma kappaQ_le_of_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    kappaQ N δ' ≤ kappaQ N δ := by
  unfold kappaQ
  have h1 := kappa_le_of_le hN hδ hδδ'
  have h2 := kappa_le_of_le hN (by linarith : 0 < δ + 3 / 4)
    (by linarith : δ + 3 / 4 ≤ δ' + 3 / 4)
  linarith

lemma weightI_nonneg' {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) {n : ℕ} (hn0 : 0 < n)
    (hn : (n : ℝ) ≤ N) : 0 ≤ weightI N δ n := by
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [weightI_eq_gI hN hn0']
  exact setIntegral_nonneg measurableSet_Ioi fun a ha ↦
    gI_nonneg (Real.log_le_log hn0' hn) (hδ.trans ha).le

lemma coeffAQ_nonneg {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) {n : ℕ} (hn : (n : ℝ) ≤ N) :
    0 ≤ coeffAQ N δ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [coeffAQ]
  have h1 := weightI_nonneg' hN hδ hn0 hn
  have h2 := weightI_nonneg' hN (by linarith : 0 < δ + 3 / 4) hn0 hn
  unfold coeffAQ
  exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (add_nonneg h1 h2))
    (by positivity)

lemma coeffAQ_le_of_le {N δ δ' : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hδδ' : δ ≤ δ') {n : ℕ}
    (hn : (n : ℝ) ≤ N) : coeffAQ N δ' n ≤ coeffAQ N δ n := by
  unfold coeffAQ
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n <;> simp
  · have hn1 : (1 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have h1 := weightI_le_of_le hN hδ hδδ' hn1 hn
    have h2 := weightI_le_of_le hN (by linarith : 0 < δ + 3 / 4)
      (by linarith : δ + 3 / 4 ≤ δ' + 3 / 4) hn1 hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) ArithmeticFunction.vonMangoldt_nonneg

lemma dirichletXQ_le_sum_abs (N δ t : ℝ) :
    dirichletXQ N δ t ≤ ∑ n ∈ Finset.range ⌈N⌉₊, |coeffAQ N δ n| := by
  unfold dirichletXQ
  refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ ↦ ?_))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- `X*_δ(t) ≤ ∑_{n<N} a*_n(δ₀)` for `δ ≥ δ₀ > 0`. -/
lemma dirichletXQ_le_of_le {N δ₀ δ : ℝ} (hN : 1 < N) (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ δ) (t : ℝ) :
    dirichletXQ N δ t ≤ ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N δ₀ n := by
  refine (dirichletXQ_le_sum_abs N δ t).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hnN : (n : ℝ) ≤ N := (Nat.lt_ceil.1 (Finset.mem_range.1 hn)).le
  rw [abs_of_nonneg (coeffAQ_nonneg (by linarith) (lt_of_lt_of_le hδ₀ hδ) hnN)]
  exact coeffAQ_le_of_le hN hδ₀ hδ hnN

/-- `R*_δ(t) ≤ R*_{δ₀}(t)` for `δ ≥ δ₀ > 0` and `t > 0`. -/
lemma remainderRQ_le_of_le {N δ₀ δ : ℝ} (hN : 1 < N) (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ δ) {t : ℝ}
    (ht : 0 < t) : remainderRQ N δ t ≤ remainderRQ N δ₀ t := by
  unfold remainderRQ
  have h1 := weightJ_le_of_le hN hδ₀ hδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := weightJ_le_of_le hN hδ₀ hδ (by norm_num : (0 : ℝ) ≤ 1)
  have h3 := weightJ_le_of_le hN (by linarith : 0 < δ₀ + 3 / 4)
    (by linarith : δ₀ + 3 / 4 ≤ δ + 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h4 := weightJ_le_of_le hN (by linarith : 0 < δ₀ + 3 / 4)
    (by linarith : δ₀ + 3 / 4 ≤ δ + 3 / 4) (by norm_num : (0 : ℝ) ≤ 1)
  have h5 := kappaQ_le_of_le hN hδ₀ hδ
  have hs : 0 < Real.sqrt (2 * t + 1) := Real.sqrt_pos.2 (by linarith)
  have hc : 0 ≤ 4 * Real.cosh (Real.log N / 16) ^ 2 := by positivity
  have hA : weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 + 0.675 * kappaQ N δ ≤
      weightJ N δ₀ (1 / 2) / 2 + weightJ N (δ₀ + 3 / 4) (1 / 2) / 2 + 0.675 * kappaQ N δ₀ := by
    linarith
  have hB : weightJ N δ 1 + weightJ N (δ + 3 / 4) 1 ≤ weightJ N δ₀ 1 + weightJ N (δ₀ + 3 / 4) 1 := by
    linarith
  gcongr

/-- `R*` is decreasing on `(0, ∞)`. -/
lemma remainderRQ_antitoneOn {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    AntitoneOn (remainderRQ N δ) (Set.Ioi 0) := by
  intro a ha b _ hab
  have ha' : 0 < a := ha
  unfold remainderRQ
  have hJ1 := weightJ_nonneg N hδ.le (1 / 2)
  have hJ2 := weightJ_nonneg N (by linarith : (0 : ℝ) ≤ δ + 3 / 4) (1 / 2)
  have hJ3 := weightJ_nonneg N hδ.le 1
  have hJ4 := weightJ_nonneg N (by linarith : (0 : ℝ) ≤ δ + 3 / 4) 1
  have hk := kappaQ_nonneg hN hδ
  have h1 : (weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 + 0.675 * kappaQ N δ) /
      Real.sqrt (2 * b + 1) ≤
      (weightJ N δ (1 / 2) / 2 + weightJ N (δ + 3 / 4) (1 / 2) / 2 + 0.675 * kappaQ N δ) /
      Real.sqrt (2 * a + 1) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have h2 : 4 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
      b ^ 2 ≤ 4 * Real.cosh (Real.log N / 16) ^ 2 * (weightJ N δ 1 + weightJ N (δ + 3 / 4) 1) /
      a ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha'.le hab 2)
  linarith

/-- Proposition 2.6 (for `t > 0`), exponentiated. -/
lemma inv_norm_zeta_le_Q (h26 : proposition_2_6_pos) (hQ : QuasiRH (7 / 8)) {N δ : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) :
    1 / ‖riemannZeta (7 / 8 + δ + t * I)‖ ≤
      ((t + 1 / 2) / (2 * π)) ^ kappaQ N δ * Real.exp (remainderRQ N δ t) *
        Real.exp (dirichletXQ N δ t) := by
  have h := h26 hQ N δ hN hδ t ht
  have hpos : 0 < (t + 1 / 2) / (2 * π) := by positivity
  rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add, mul_comm (Real.log _)]
  rcases (one_div_nonneg.2 (norm_nonneg (riemannZeta (7 / 8 + δ + t * I)))).eq_or_lt with
    h0 | h0
  · rw [← h0]
    exact (Real.exp_pos _).le
  · calc 1 / ‖riemannZeta (7 / 8 + δ + t * I)‖
        = Real.exp (Real.log (1 / ‖riemannZeta (7 / 8 + δ + t * I)‖)) := (Real.exp_log h0).symm
      _ ≤ _ := Real.exp_le_exp.2 h

/-! ## The bound on the strip -/

lemma inv_norm_zeta_le_abs_Q (h26 : proposition_2_6_pos) (hQ : QuasiRH (7 / 8)) {N δ t : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (ht : t ≠ 0) :
    1 / ‖riemannZeta (7 / 8 + δ + t * I)‖ ≤
      ((|t| + 1 / 2) / (2 * π)) ^ kappaQ N δ * Real.exp (remainderRQ N δ |t|) *
        Real.exp (dirichletXQ N δ |t|) := by
  have h := inv_norm_zeta_le_Q h26 hQ hN hδ (abs_pos.2 ht)
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact h
  · have hconj : riemannZeta (7 / 8 + δ + t * I) =
        (starRingEnd ℂ) (riemannZeta (7 / 8 + δ + |t| * I)) := by
      rw [← riemannZeta_conj]
      congr 1
      have h78 : (starRingEnd ℂ) (7 / 8 : ℂ) = 7 / 8 := by
        rw [map_div₀, map_ofNat, map_ofNat]
      rw [map_add, map_add, map_mul, h78, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I, abs_of_neg h0]
      push_cast
      ring
    rw [hconj, Complex.norm_conj]
    exact h


lemma differentiableAt_fStrip_Q (hQ : QuasiRH (7 / 8)) {x σ κ : ℝ} (hx : 0 < x)
    (hσ : 7 / 8 < σ) {s : ℂ} (hs : σ ≤ s.re) : DifferentiableAt ℂ (fStrip x σ κ) s := by
  have hw := ne_zero_of_re hs
  have hbase : (2 * π : ℂ) / (s + 2 * π - σ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : 0 < (s + 2 * π - σ).re := by simp; linarith [Real.pi_pos]
    have hn : 0 < Complex.normSq (s + 2 * π - σ) := Complex.normSq_pos.2 hw
    rw [Complex.div_re]
    have h1 : (2 * π : ℂ).re = 2 * π := by simp
    have h2 : (2 * π : ℂ).im = 0 := by simp
    rw [h1, h2, zero_mul, zero_div, add_zero]
    positivity
  have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  have hd : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * π : ℂ) / (s + 2 * π - σ)) s :=
    (differentiableAt_const _).div ((differentiableAt_id.add_const _).sub_const _) hw
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * π : ℂ) / (s + 2 * π - σ)) ^ (κ : ℂ)) s :=
    hd.cpow_const hbase
  have h3 : DifferentiableAt ℂ invZeta s :=
    (differentiableOn_invZeta_Q hQ).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show 7 / 8 < s.re by linarith))
  exact (h1.mul h2).mul h3

/-- `M_σ = max(Z₀, (1 + 1/(2t₀))^κ exp(R(t₀) + S))`, with `Z₀ = 16.34` and `t₀ = e²`. -/
noncomputable def MsigQ (N σ S : ℝ) : ℝ :=
  max 16.34 ((1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
    Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) + S))

/-- The bound on the line `Re s = σ`: Lemma 2.5 (under QRH) for `|t| ≤ t₀`, Proposition 2.6 beyond. -/
lemma norm_fStrip_le_left_Q (h26 : proposition_2_6_pos) (hQ : QuasiRH (7 / 8))
    {x σ N S : ℝ} (hx : 0 < x) (hσ : 7 / 8 < σ) (hσ1 : σ < 1) (hN : 1 < N)
    (hS : ∀ t, dirichletXQ N (σ - 7 / 8) t ≤ S) (t : ℝ) :
    ‖fStrip x σ (kappaQ N (σ - 7 / 8)) (σ + t * I)‖ ≤ MsigQ N σ S * x ^ σ := by
  have hδ : 0 < σ - 7 / 8 := by linarith
  have hκ : 0 ≤ kappaQ N (σ - 7 / 8) := kappaQ_nonneg hN hδ
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have hs1 : (σ : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [norm_fStrip hx hre.ge, invZeta_of_ne hs1, norm_inv, hre]
  have hw : (σ : ℂ) + t * I + 2 * π - σ = (2 * π : ℂ) + t * I := by ring
  rw [hw]
  have hxσ : 0 < x ^ σ := Real.rpow_pos_of_pos hx σ
  have h2πw := two_pi_le_norm_add t
  have hM0 : (16.34 : ℝ) ≤ MsigQ N σ S := le_max_left _ _
  have hM1 : (1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
      Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) + S) ≤ MsigQ N σ S := le_max_right _ _
  rcases le_or_gt |t| (Real.exp 2) with ht | ht
  · have h := lemma_2_5_qrh_holds hQ σ t hσ hσ1.le ht (Or.inl hσ1)
    rw [one_div] at h
    have h1 : (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappaQ N (σ - 7 / 8) ≤ 1 :=
      Real.rpow_le_one (by positivity)
        ((div_le_one (lt_of_lt_of_le (by positivity) h2πw)).2 h2πw) hκ
    calc x ^ σ * (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappaQ N (σ - 7 / 8) *
          ‖riemannZeta (σ + t * I)‖⁻¹
        ≤ x ^ σ * 1 * 16.34 := by gcongr
      _ ≤ MsigQ N σ S * x ^ σ := by nlinarith
  · have ht0 : t ≠ 0 := by
      intro h
      rw [h, abs_zero] at ht
      linarith [Real.exp_pos 2]
    have h := inv_norm_zeta_le_abs_Q h26 hQ hN hδ ht0
    have heq : (7 / 8 : ℂ) + ((σ - 7 / 8 : ℝ) : ℂ) + t * I = σ + t * I := by push_cast; ring
    rw [heq, one_div] at h
    have hR : remainderRQ N (σ - 7 / 8) |t| ≤ remainderRQ N (σ - 7 / 8) (Real.exp 2) :=
      remainderRQ_antitoneOn hN hδ (Real.exp_pos 2) (lt_trans (Real.exp_pos 2) ht) ht.le
    have hX : dirichletXQ N (σ - 7 / 8) |t| ≤ S := hS |t|
    have hprod := rpow_mul_rpow_le hκ ht.le (abs_le_norm_two_pi_add t)
    calc x ^ σ * (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappaQ N (σ - 7 / 8) *
          ‖riemannZeta (σ + t * I)‖⁻¹
        ≤ x ^ σ * (2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappaQ N (σ - 7 / 8) *
          (((|t| + 1 / 2) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
            Real.exp (remainderRQ N (σ - 7 / 8) |t|) * Real.exp (dirichletXQ N (σ - 7 / 8) |t|)) := by
          gcongr
      _ = x ^ σ * ((2 * π / ‖(2 * π : ℂ) + t * I‖) ^ kappaQ N (σ - 7 / 8) *
            ((|t| + 1 / 2) / (2 * π)) ^ kappaQ N (σ - 7 / 8)) *
            Real.exp (remainderRQ N (σ - 7 / 8) |t| + dirichletXQ N (σ - 7 / 8) |t|) := by
          rw [Real.exp_add]; ring
      _ ≤ x ^ σ * (1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
            Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) + S) := by
          gcongr
      _ = x ^ σ * ((1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
            Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) + S)) := by ring
      _ ≤ x ^ σ * MsigQ N σ S := by gcongr
      _ = MsigQ N σ S * x ^ σ := by ring

/-- `f` is bounded on the strip `σ ≤ Re s ≤ c`, `|Im s| ≥ t₀` (Proposition 2.6 with `Re s - 7/8`
in place of `δ`). -/
lemma fStrip_bounded_Q (h26 : proposition_2_6_pos) (hQ : QuasiRH (7 / 8)) {x σ c N : ℝ} (hx : 1 < x)
    (hσ : 7 / 8 < σ) (hN : 1 < N) :
    ∃ C₀, ∀ s : ℂ, σ ≤ s.re → s.re ≤ c → Real.exp 2 ≤ |s.im| →
      ‖fStrip x σ (kappaQ N (σ - 7 / 8)) s‖ ≤ C₀ := by
  have hδ : 0 < σ - 7 / 8 := by linarith
  have hκ : 0 ≤ kappaQ N (σ - 7 / 8) := kappaQ_nonneg hN hδ
  refine ⟨x ^ c * (1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
    Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) +
      ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N (σ - 7 / 8) n), ?_⟩
  intro s hs1 hs2 ht
  have hδδ' : σ - 7 / 8 ≤ s.re - 7 / 8 := by linarith
  have hδ' : 0 < s.re - 7 / 8 := by linarith
  have hpos : 0 < |s.im| := lt_of_lt_of_le (Real.exp_pos 2) ht
  have ht0 : s.im ≠ 0 := abs_pos.1 hpos
  have hsne1 : s ≠ 1 := by
    rintro rfl
    simp at ht0
  rw [norm_fStrip (by linarith) hs1, invZeta_of_ne hsne1, norm_inv]
  have h := inv_norm_zeta_le_abs_Q h26 hQ hN hδ' ht0
  have hs_eq : (7 / 8 : ℂ) + ((s.re - 7 / 8 : ℝ) : ℂ) + s.im * I = s := by
    apply Complex.ext <;> simp
  rw [hs_eq, one_div] at h
  have hxs : x ^ s.re ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le hx.le hs2
  have hκ' : kappaQ N (s.re - 7 / 8) ≤ kappaQ N (σ - 7 / 8) := kappaQ_le_of_le hN hδ hδδ'
  have hbase : 1 ≤ (|s.im| + 1 / 2) / (2 * π) := by
    rw [one_le_div (by positivity)]
    have : 2 * π < Real.exp 2 := by
      have h1 := Real.add_one_le_exp 2
      have h2 := Real.pi_lt_d2
      have h3 : (7.3 : ℝ) < Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h4]; nlinarith
      linarith
    linarith
  have h1 : ((|s.im| + 1 / 2) / (2 * π)) ^ kappaQ N (s.re - 7 / 8) ≤
      ((|s.im| + 1 / 2) / (2 * π)) ^ kappaQ N (σ - 7 / 8) :=
    Real.rpow_le_rpow_of_exponent_le hbase hκ'
  have hR : remainderRQ N (s.re - 7 / 8) |s.im| ≤ remainderRQ N (σ - 7 / 8) (Real.exp 2) :=
    (remainderRQ_le_of_le hN hδ hδδ' hpos).trans
      (remainderRQ_antitoneOn hN hδ (Real.exp_pos 2) hpos ht)
  have hX : dirichletXQ N (s.re - 7 / 8) |s.im| ≤ ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N (σ - 7 / 8) n :=
    dirichletXQ_le_of_le hN hδ hδδ' |s.im|
  have hw : |s.im| ≤ ‖s + 2 * π - σ‖ := by
    have := Complex.abs_im_le_norm (s + 2 * π - σ)
    simpa using this
  have hprod := rpow_mul_rpow_le hκ ht hw
  have hxpos : 0 < x ^ s.re := Real.rpow_pos_of_pos (by linarith) _
  calc x ^ s.re * (2 * π / ‖s + 2 * π - σ‖) ^ kappaQ N (σ - 7 / 8) * ‖riemannZeta s‖⁻¹
      ≤ x ^ s.re * (2 * π / ‖s + 2 * π - σ‖) ^ kappaQ N (σ - 7 / 8) *
        (((|s.im| + 1 / 2) / (2 * π)) ^ kappaQ N (s.re - 7 / 8) *
          Real.exp (remainderRQ N (s.re - 7 / 8) |s.im|) *
          Real.exp (dirichletXQ N (s.re - 7 / 8) |s.im|)) := by gcongr
    _ ≤ x ^ s.re * (2 * π / ‖s + 2 * π - σ‖) ^ kappaQ N (σ - 7 / 8) *
        (((|s.im| + 1 / 2) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
          Real.exp (remainderRQ N (s.re - 7 / 8) |s.im|) *
          Real.exp (dirichletXQ N (s.re - 7 / 8) |s.im|)) := by gcongr
    _ = x ^ s.re * ((2 * π / ‖s + 2 * π - σ‖) ^ kappaQ N (σ - 7 / 8) *
          ((|s.im| + 1 / 2) / (2 * π)) ^ kappaQ N (σ - 7 / 8)) *
        Real.exp (remainderRQ N (s.re - 7 / 8) |s.im| + dirichletXQ N (s.re - 7 / 8) |s.im|) := by
        rw [Real.exp_add]; ring
    _ ≤ x ^ c * (1 + 1 / (2 * Real.exp 2)) ^ kappaQ N (σ - 7 / 8) *
        Real.exp (remainderRQ N (σ - 7 / 8) (Real.exp 2) +
          ∑ n ∈ Finset.range ⌈N⌉₊, coeffAQ N (σ - 7 / 8) n) := by gcongr

/-- **Three lines.** On the strip `σ ≤ Re s ≤ c₁`, `|f(s)| ≤ max(M_σ x^σ, e c₁ L x)`. -/
lemma norm_fStrip_le_strip_Q (h26 : proposition_2_6_pos)
    (hC2 : Inputs.ZetaRightOfOne) (hQ : QuasiRH (7 / 8)) {x σ N S : ℝ} (hx : 1 < x)
    (hσ : 7 / 8 < σ) (hσ1 : σ < 1) (hN : 1 < N) (hS : ∀ t, dirichletXQ N (σ - 7 / 8) t ≤ S)
    {s : ℂ} (hs1 : σ ≤ s.re) (hs2 : s.re ≤ 1 + 1 / Real.log x) :
    ‖fStrip x σ (kappaQ N (σ - 7 / 8)) s‖ ≤
      max (MsigQ N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : 0 < 1 / Real.log x := by positivity
  have hc : σ < 1 + 1 / Real.log x := by linarith
  have hκ : 0 ≤ kappaQ N (σ - 7 / 8) := kappaQ_nonneg hN (by linarith)
  apply PhragmenLindelof.vertical_strip (a := σ) (b := 1 + 1 / Real.log x)
  · apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re, closure_Ioo hc.ne]
    intro z hz
    exact (differentiableAt_fStrip_Q hQ (by linarith) hσ hz.1).differentiableWithinAt
  · obtain ⟨C₀, hC₀⟩ := fStrip_bounded_Q h26 hQ (c := 1 + 1 / Real.log x) hx hσ hN
    refine ⟨0, by have : 0 < 1 + 1 / Real.log x - σ := by linarith
                  positivity, 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound C₀ ?_
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.preimage_mem_comap (Filter.Ici_mem_atTop (Real.exp 2))] with z hz hzS
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact hC₀ z hzS.1.le hzS.2.le hz
  · intro z hz
    have hz' : z = (σ : ℂ) + (z.im : ℂ) * I := by
      rw [← hz]
      exact (Complex.re_add_im z).symm
    rw [hz']
    exact (norm_fStrip_le_left_Q h26 hQ (by linarith) hσ hσ1 hN hS z.im).trans
      (le_max_left _ _)
  · intro z hz
    exact (norm_fStrip_le_right hC2 hx hκ hσ1.le hz).trans (le_max_right _ _)
  · exact hs1
  · exact hs2

/-- The bound used on the arc `σ ≤ Re s ≤ c₁` of the circle `|s| = T`:
`|x^s/ζ(s)| ≤ ((T + 2π)/2π)^κ max(M_σ x^σ, e c₁ L x)`. -/
lemma norm_cpow_invZeta_le_Q (h26 : proposition_2_6_pos)
    (hC2 : Inputs.ZetaRightOfOne) (hQ : QuasiRH (7 / 8)) {x σ N S T : ℝ} (hx : 1 < x)
    (hσ : 7 / 8 < σ) (hσ1 : σ < 1) (hN : 1 < N) (hS : ∀ t, dirichletXQ N (σ - 7 / 8) t ≤ S)
    {s : ℂ} (hs1 : σ ≤ s.re) (hs2 : s.re ≤ 1 + 1 / Real.log x) (hsT : ‖s‖ ≤ T) :
    ‖(x : ℂ) ^ s * invZeta s‖ ≤ ((T + 2 * π) / (2 * π)) ^ kappaQ N (σ - 7 / 8) *
      max (MsigQ N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hκ : 0 ≤ kappaQ N (σ - 7 / 8) := kappaQ_nonneg hN (by linarith)
  have h := norm_fStrip_le_strip_Q h26 hC2 hQ hx hσ hσ1 hN hS hs1 hs2
  rw [norm_fStrip (by linarith) hs1] at h
  set C := max (MsigQ N σ S * x ^ σ) (Real.exp 1 * (1 + 1 / Real.log x) * Real.log x * x)
  set κ := kappaQ N (σ - 7 / 8)
  set w := ‖s + 2 * π - σ‖
  have hw0 : 2 * π ≤ w := two_pi_le_norm hs1
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw0
  have hwT : w ≤ T + 2 * π := by
    have h1 : s + 2 * π - σ = s + ((2 * π - σ : ℝ) : ℂ) := by push_cast; ring
    have h2 : ‖((2 * π - σ : ℝ) : ℂ)‖ = 2 * π - σ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.pi_gt_three])]
    calc w = ‖s + ((2 * π - σ : ℝ) : ℂ)‖ := by rw [← h1]
      _ ≤ ‖s‖ + ‖((2 * π - σ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ T + 2 * π := by rw [h2]; linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  have hk : (2 * π / w) ^ κ * (w / (2 * π)) ^ κ = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, mul_comm (2 * π) w,
      div_self (by positivity), Real.one_rpow]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  calc x ^ s.re * ‖invZeta s‖
      = x ^ s.re * (2 * π / w) ^ κ * ‖invZeta s‖ * (w / (2 * π)) ^ κ := by
        rw [mul_right_comm _ _ ‖invZeta s‖, mul_assoc _ ((2 * π / w) ^ κ), hk, mul_one]
    _ ≤ C * (w / (2 * π)) ^ κ := by gcongr
    _ ≤ C * ((T + 2 * π) / (2 * π)) ^ κ := by gcongr
    _ = ((T + 2 * π) / (2 * π)) ^ κ * C := by ring

end QRH

end MertensNote
