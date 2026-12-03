/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SmallL
import MertensNote.Proofs.BigPrimes

/-!
# Bounds for the primes `p ≥ 1000` in `v_j` and in `σ̃`

For a pair `(N, δ)` (`Pair.okL`), `bigV j = (1/2) ∑_{p ≥ 1000, p^j < N} a_{p^j}²` and
`bigW j = (1/2) ∑_{p ≥ 1000, p^j < N} a_{p^j}² p^{j/2}` are bounded through `BigPrimes.bigSum_le`
(Lemma 3.4 (iii) with `θ`, from a point `Y = e^{s_Y} ∈ [997, 1009)`), with `θ(Y) ≥ thl` (from the
certificates of the primes `p < 1000`, `SmallL.theta_ge`):

* `j = 1`: the integrals `∫_Y^N (log y) I(y)² y^{-β}`, `β = 1, 1/2`, are bounded by chords of
  `s ↦ I(e^s)²` between nodes `s_Y = s₀ < ⋯ < s_m = log N` (`SRS.Node`, checked by `SRS.nodeOk`),
  in segments as in `SRS.Cert`: `pieceV` (exact for the chord) and `pieceW` (with `log y ≤ s_{i+1}`).
* `2 ≤ j`, `j s_Y < log N`: `I(y^j) ≤ I(Y^j)` and the closed forms of `∫ (log y) y^{-β}`.
* `j s_Y ≥ log N`: there are no terms.

`BigCert.sound` gives `bigV j ≤ vb_j` and `bigW j ≤ wb_j` for all `j ≥ 1` (`vb_j = wb_j = 0` past the
end of the lists).
-/

namespace MertensNote.ModelL

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.SRS Finset

/-- The primes `p ≥ 1000` with `p^j < N`. -/
noncomputable def bigSet (N : ℝ) (j : ℕ) : Finset ℕ :=
  (range ⌈N⌉₊).filter fun p ↦ p.Prime ∧ 1000 ≤ p ∧ j ∈ powersBelow N p

/-- `(1/2) ∑_{p ≥ 1000, p^j < N} a_{p^j}²`. -/
noncomputable def bigV (N δ : ℝ) (j : ℕ) : ℝ :=
  1 / 2 * ∑ p ∈ bigSet N j, coeffA N δ (p ^ j) ^ 2

/-- `(1/2) ∑_{p ≥ 1000, p^j < N} a_{p^j}² p^{j/2}`. -/
noncomputable def bigW (N δ : ℝ) (j : ℕ) : ℝ :=
  1 / 2 * ∑ p ∈ bigSet N j, coeffA N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ)

/-- `a_{p^j}² = (log p)² I(p^j)² p^{-j}`. -/
lemma coeffA_sq_eq {N δ : ℝ} {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    coeffA N δ (p ^ j) ^ 2 =
      Real.log p ^ 2 * weightI N δ ((p : ℝ) ^ j) ^ 2 * (p : ℝ) ^ (-(j : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpj : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  rw [coeffA, ArithmeticFunction.vonMangoldt_apply_pow hj,
    ArithmeticFunction.vonMangoldt_apply_prime hp, Real.rpow_neg hp0.le, Real.rpow_natCast]
  push_cast
  rw [mul_pow, div_pow, Real.sq_sqrt hpj.le]
  field_simp

/-- `a_{p^j}² p^{j/2} = (log p)² I(p^j)² p^{-j/2}`. -/
lemma coeffA_sq_mul_eq {N δ : ℝ} {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    coeffA N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) =
      Real.log p ^ 2 * weightI N δ ((p : ℝ) ^ j) ^ 2 * (p : ℝ) ^ (-((j : ℝ) / 2)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : (p : ℝ) ^ (-(j : ℝ)) * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-((j : ℝ) / 2)) := by
    rw [← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
    congr 1
    ring
  rw [coeffA_sq_eq hp hj, mul_assoc, e]

/-! ### The nodes for `j = 1` -/

/-- `(b - a)(C_a (b + 2a) + C_b (2b + a))/6` in fixed point, `C = c²`. -/
def pieceV (u v : Node) : ℕ :=
  mulHi P (v.s - u.s) (divNatHi (mulHi P (mulHi P u.c u.c) (v.s + 2 * u.s) +
    mulHi P (mulHi P v.c v.c) (2 * v.s + u.s)) 6)

/-- `b (C_a (4D - 2E_a) + C_b (2E_b - 4D))` in fixed point, `C = c²`. -/
def pieceW (u v : Node) : ℕ :=
  mulHi P v.s (piece ⟨u.s, u.el, u.eh, mulHi P u.c u.c⟩ ⟨v.s, v.el, v.eh, mulHi P v.c v.c⟩)

def sumV : Node → List Node → ℕ
  | _, [] => 0
  | u, v :: rest => pieceV u v + sumV v rest

def sumW : Node → List Node → ℕ
  | _, [] => 0
  | u, v :: rest => pieceW u v + sumW v rest

lemma sumV_append (l₁ l₂ : List Node) :
    ∀ u, sumV u (l₁ ++ l₂) = sumV u l₁ + sumV (lastNode u l₁) l₂ := by
  induction l₁ with
  | nil => intro u; simp [sumV, lastNode]
  | cons v l ih => intro u; simp only [List.cons_append, sumV, lastNode, ih, add_assoc]

lemma sumW_append (l₁ l₂ : List Node) :
    ∀ u, sumW u (l₁ ++ l₂) = sumW u l₁ + sumW (lastNode u l₁) l₂ := by
  induction l₁ with
  | nil => intro u; simp [sumW, lastNode]
  | cons v l ih => intro u; simp only [List.cons_append, sumW, lastNode, ih, add_assoc]

/-- The fixed-point part of `SRS.piece_le`, for any `C_a`, `C_b`. -/
lemma piece_ge {u v : Node} (huv : u.s < v.s)
    (huel : fx P u.el ≤ Real.exp (fx P u.s / 2)) (hueh : Real.exp (fx P u.s / 2) ≤ fx P u.eh)
    (hvel : fx P v.el ≤ Real.exp (fx P v.s / 2)) (hveh : Real.exp (fx P v.s / 2) ≤ fx P v.eh)
    (Ca Cb : ℕ) :
    fx P Ca * (4 * ((Real.exp (fx P v.s / 2) - Real.exp (fx P u.s / 2)) / (fx P v.s - fx P u.s)) -
        2 * Real.exp (fx P u.s / 2)) +
      fx P Cb * (2 * Real.exp (fx P v.s / 2) -
        4 * ((Real.exp (fx P v.s / 2) - Real.exp (fx P u.s / 2)) / (fx P v.s - fx P u.s))) ≤
      fx P (piece ⟨u.s, u.el, u.eh, Ca⟩ ⟨v.s, v.el, v.eh, Cb⟩) := by
  set a := fx P u.s
  set b := fx P v.s
  have hab : a < b := fx_strictMono huv
  set Ea := Real.exp (a / 2)
  set Eb := Real.exp (b / 2)
  set D := (Eb - Ea) / (b - a) with hD
  have hEab : Ea ≤ Eb := Real.exp_le_exp.mpr (by linarith)
  have hh : fx P (v.s - u.s) = b - a := fx_sub_of_le huv.le
  have hh0 : 0 < v.s - u.s := Nat.sub_pos_of_lt huv
  have hDh : D ≤ fx P (divHi P (v.eh - u.el) (v.s - u.s)) :=
    le_divHi hh0 (by linarith) ((by linarith : Eb - Ea ≤ fx P v.eh - fx P u.el).trans
      (le_fx_sub _ _)) hh.le
  have hDl : fx P (divLo P (v.el - u.eh) (v.s - u.s)) ≤ D :=
    divLo_le (fx_sub_le hvel hueh hEab) hh.ge (by linarith)
  have hK1 : 4 * D - 2 * Ea ≤ fx P (4 * divHi P (v.eh - u.el) (v.s - u.s) - 2 * u.el) := by
    refine le_trans ?_ (le_fx_sub _ _)
    rw [fx_mul_nat, fx_mul_nat]
    push_cast
    linarith
  have hK2 : 2 * Eb - 4 * D ≤ fx P (2 * v.eh - 4 * divLo P (v.el - u.eh) (v.s - u.s)) := by
    refine le_trans ?_ (le_fx_sub _ _)
    rw [fx_mul_nat, fx_mul_nat]
    push_cast
    linarith
  have m : ∀ (c k : ℕ) (K : ℝ), K ≤ fx P k → fx P c * K ≤ fx P (mulHi P c k) := fun c k K hK ↦
    (mul_le_mul_of_nonneg_left hK (fx_nonneg _ _)).trans
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
  rw [piece, fx_add]
  exact add_le_add (m _ _ _ hK1) (m _ _ _ hK2)

/-- The facts about `s ↦ I(e^s)²` on `[e^a, e^b]` for checked nodes. -/
lemma sq_facts {pr : Pair} (hpr : pr.okL = true) (hlam : lamOk pr = true) {u v : Node}
    (hu : nodeOk pr u = true) (hv : nodeOk pr v = true) (huv : u.s < v.s) :
    ConvexOn ℝ (Set.Icc (fx P u.s) (fx P v.s)) (fun s ↦ weightI pr.N pr.δ (Real.exp s) ^ 2) ∧
      weightI pr.N pr.δ (Real.exp (fx P u.s)) ^ 2 ≤ fx P (mulHi P u.c u.c) ∧
      weightI pr.N pr.δ (Real.exp (fx P v.s)) ^ 2 ≤ fx P (mulHi P v.c v.c) ∧
      (∀ s ∈ Set.Icc (fx P u.s) (fx P v.s), 0 ≤ weightI pr.N pr.δ (Real.exp s) ^ 2) ∧
      AntitoneOn (fun y ↦ weightI pr.N pr.δ y ^ 2)
        (Set.Icc (Real.exp (fx P u.s)) (Real.exp (fx P v.s))) := by
  obtain ⟨hu0, -, -, -, huc⟩ := nodeOk_spec hpr hlam hu
  obtain ⟨-, hvle, -, -, hvc⟩ := nodeOk_spec hpr hlam hv
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  have hN0 : 0 < pr.N := by linarith
  have ha0 : 0 < fx P u.s := fx_pos hu0
  have hbN : fx P v.s ≤ Real.log pr.N := by rw [← Pair.fx_lam]; exact fx_mono hvle
  have hI0 : ∀ y, 0 < y → y ≤ pr.N → 0 ≤ weightI pr.N pr.δ y := fun y hy hyN ↦
    ConvexityLog.weightI_nonneg_le hN hδ hy hyN
  have hexpN : ∀ s ≤ fx P v.s, Real.exp s ≤ pr.N := fun s hs ↦
    (Real.exp_le_exp.mpr (hs.trans hbN)).trans_eq (Real.exp_log hN0)
  have hsq : ∀ {I c : ℝ} {C : ℕ}, 0 ≤ I → I ≤ fx P C → I ^ 2 ≤ fx P (mulHi P C C) := by
    intro I c C h0 h
    rw [sq]
    exact le_mulHi h0 h0 h h
  refine ⟨BigPrimes.convexOn_weightI_exp_sq hN hδ ha0 hbN,
    hsq (c := 0) (hI0 _ (Real.exp_pos _) (hexpN _ (fx_strictMono huv).le)) huc,
    hsq (c := 0) (hI0 _ (Real.exp_pos _) (hexpN _ le_rfl)) hvc,
    fun s hs ↦ sq_nonneg _, ?_⟩
  intro x hx y hy hxy
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr ha0).trans_le hx.1
  have hy1 : 1 < y := (Real.one_lt_exp_iff.mpr ha0).trans_le hy.1
  have hyN : y ≤ pr.N := hy.2.trans (hexpN _ le_rfl)
  exact pow_le_pow_left₀ (hI0 y (by linarith) hyN)
    (ConvexityLog.antitoneOn_weightI hN hδ ⟨hx1, hx.2.trans (hexpN _ le_rfl)⟩ ⟨hy1, hyN⟩ hxy) 2

/-- **One interval**, for `β = 1` and `β = 1/2`. -/
theorem pieces_le {pr : Pair} (hpr : pr.okL = true) (hlam : lamOk pr = true) {u v : Node}
    (hu : nodeOk pr u = true) (hv : nodeOk pr v = true) (huv : u.s < v.s) :
    ∫ y in Real.exp (fx P u.s)..Real.exp (fx P v.s),
        Real.log y * weightI pr.N pr.δ y ^ 2 * y ^ (-(1 : ℝ)) ≤ fx P (pieceV u v) ∧
      ∫ y in Real.exp (fx P u.s)..Real.exp (fx P v.s),
        Real.log y * weightI pr.N pr.δ y ^ 2 * y ^ (-(1 / 2 : ℝ)) ≤ fx P (pieceW u v) := by
  obtain ⟨hu0, -, huel, hueh, -⟩ := nodeOk_spec hpr hlam hu
  obtain ⟨-, -, hvel, hveh, -⟩ := nodeOk_spec hpr hlam hv
  obtain ⟨hconv, hca, hcb, hG0, hanti⟩ := sq_facts hpr hlam hu hv huv
  set a := fx P u.s with ha
  set b := fx P v.s with hb
  have ha0 : 0 < a := fx_pos hu0
  have hab : a < b := fx_strictMono huv
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab.le
  set G : ℝ → ℝ := fun s ↦ weightI pr.N pr.δ (Real.exp s) ^ 2 with hG
  have hpos : ∀ y ∈ Set.uIcc (Real.exp a) (Real.exp b), 0 < y := fun y hy ↦ by
    rw [Set.uIcc_of_le hab'] at hy; exact (Real.exp_pos a).trans_le hy.1
  have hGlog : ∀ y, 0 < y → G (Real.log y) = weightI pr.N pr.δ y ^ 2 := fun y hy ↦ by
    simp only [hG, Real.exp_log hy]
  -- integrability: an antitone function times a continuous one
  have hint : ∀ w : ℝ → ℝ, ContinuousOn w (Set.uIcc (Real.exp a) (Real.exp b)) →
      IntervalIntegrable (fun y ↦ Real.log y * weightI pr.N pr.δ y ^ 2 * w y) MeasureTheory.volume
        (Real.exp a) (Real.exp b) := by
    intro w hw
    have h := (AntitoneOn.intervalIntegrable (μ := MeasureTheory.volume)
      (by rw [Set.uIcc_of_le hab']; exact hanti)).continuousOn_mul
      (g := fun y ↦ Real.log y * w y)
      ((Real.continuousOn_log.mono fun y hy ↦ (hpos y hy).ne').mul hw)
    exact h.congr fun y _ ↦ by ring
  have hc1 : ContinuousOn (fun y : ℝ ↦ y ^ (-(1 : ℝ))) (Set.uIcc (Real.exp a) (Real.exp b)) :=
    fun y hy ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (hpos y hy).ne')).continuousWithinAt
  have hc2 : ContinuousOn (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) (Set.uIcc (Real.exp a) (Real.exp b)) :=
    fun y hy ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (hpos y hy).ne')).continuousWithinAt
  constructor
  · -- `β = 1`
    have e : ∀ y ∈ Set.uIcc (Real.exp a) (Real.exp b),
        Real.log y * weightI pr.N pr.δ y ^ 2 * y ^ (-(1 : ℝ)) = Real.log y * G (Real.log y) / y :=
      fun y hy ↦ by rw [hGlog y (hpos y hy), Real.rpow_neg_one]; ring
    rw [intervalIntegral.integral_congr e]
    have hint' := (hint _ hc1).congr fun y hy ↦ e y (Set.uIoc_subset_uIcc hy)
    refine (BigPrimes.integral_log_div_le ha0.le hab hconv hca hcb hint').trans ?_
    -- fixed point
    have h1 : fx P (mulHi P u.c u.c) * (b + 2 * a) ≤
        fx P (mulHi P (mulHi P u.c u.c) (v.s + 2 * u.s)) := by
      refine le_mulHi (fx_nonneg _ _) (by linarith) le_rfl (le_of_eq ?_)
      rw [fx_add, fx_mul_nat]; push_cast; ring
    have h2 : fx P (mulHi P v.c v.c) * (2 * b + a) ≤
        fx P (mulHi P (mulHi P v.c v.c) (2 * v.s + u.s)) := by
      refine le_mulHi (fx_nonneg _ _) (by linarith) le_rfl (le_of_eq ?_)
      rw [fx_add, fx_mul_nat]; push_cast; ring
    have h3 := fx_div_le_divNatHi (mulHi P (mulHi P u.c u.c) (v.s + 2 * u.s) +
      mulHi P (mulHi P v.c v.c) (2 * v.s + u.s)) 6 (by norm_num)
    rw [fx_add] at h3
    have hh : fx P (v.s - u.s) = b - a := fx_sub_of_le huv.le
    have h4 : (fx P (mulHi P u.c u.c) * (b + 2 * a) + fx P (mulHi P v.c v.c) * (2 * b + a)) / 6 ≤
        fx P (divNatHi (mulHi P (mulHi P u.c u.c) (v.s + 2 * u.s) +
          mulHi P (mulHi P v.c v.c) (2 * v.s + u.s)) 6) := by
      push_cast at h3
      linarith
    have h5 : 0 ≤ (fx P (mulHi P u.c u.c) * (b + 2 * a) +
        fx P (mulHi P v.c v.c) * (2 * b + a)) / 6 := by
      have h6 := mul_nonneg (fx_nonneg P (mulHi P u.c u.c)) (by linarith : 0 ≤ b + 2 * a)
      have h7 := mul_nonneg (fx_nonneg P (mulHi P v.c v.c)) (by linarith : 0 ≤ 2 * b + a)
      linarith
    calc (b - a) * (fx P (mulHi P u.c u.c) * (b + 2 * a) +
          fx P (mulHi P v.c v.c) * (2 * b + a)) / 6
        = (b - a) * ((fx P (mulHi P u.c u.c) * (b + 2 * a) +
            fx P (mulHi P v.c v.c) * (2 * b + a)) / 6) := by ring
      _ ≤ fx P (pieceV u v) := le_mulHi (by linarith) h5 hh.ge h4
  · -- `β = 1/2`
    have e : ∀ y ∈ Set.uIcc (Real.exp a) (Real.exp b),
        Real.log y * weightI pr.N pr.δ y ^ 2 * y ^ (-(1 / 2 : ℝ)) =
          Real.log y * G (Real.log y) / Real.sqrt y := fun y hy ↦ by
      rw [hGlog y (hpos y hy), Real.rpow_neg (hpos y hy).le, ← Real.sqrt_eq_rpow]; ring
    rw [intervalIntegral.integral_congr e]
    have hint' := (hint _ hc2).congr fun y hy ↦ e y (Set.uIoc_subset_uIcc hy)
    refine (BigPrimes.integral_log_sqrt_le ha0.le hab hconv hG0 hca hcb hint').trans ?_
    have hp := piece_ge huv huel hueh hvel hveh (mulHi P u.c u.c) (mulHi P v.c v.c)
    have hb0 : 0 ≤ b := by linarith
    rw [pieceW]
    calc b * _ ≤ b * fx P (piece ⟨u.s, u.el, u.eh, mulHi P u.c u.c⟩
          ⟨v.s, v.el, v.eh, mulHi P v.c v.c⟩) := mul_le_mul_of_nonneg_left hp hb0
      _ ≤ _ := le_mulHi hb0 (fx_nonneg _ _) le_rfl le_rfl

/-- The integrands are integrable on `[A, B] ⊆ (1, N]`. -/
lemma intInt {pr : Pair} (hpr : pr.okL = true) {A B β : ℝ} (hA : 1 < A) (hAB : A ≤ B)
    (hBN : B ≤ pr.N) :
    IntervalIntegrable (fun y ↦ Real.log y * weightI pr.N pr.δ y ^ 2 * y ^ (-β))
      MeasureTheory.volume A B := by
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  have hpos : ∀ y ∈ Set.uIcc A B, 0 < y := fun y hy ↦ by
    rw [Set.uIcc_of_le hAB] at hy; linarith [hy.1]
  have hanti : AntitoneOn (fun y ↦ weightI pr.N pr.δ y ^ 2) (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB]
    intro x hx y hy hxy
    exact pow_le_pow_left₀ (ConvexityLog.weightI_nonneg_le hN hδ (by linarith [hy.1])
      (hy.2.trans hBN)) (ConvexityLog.antitoneOn_weightI hN hδ ⟨by linarith [hx.1],
        hx.2.trans hBN⟩ ⟨by linarith [hy.1], hy.2.trans hBN⟩ hxy) 2
  have h := (AntitoneOn.intervalIntegrable (μ := MeasureTheory.volume) hanti).continuousOn_mul
    (g := fun y ↦ Real.log y * y ^ (-β))
    ((Real.continuousOn_log.mono fun y hy ↦ (hpos y hy).ne').mul
      fun y hy ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (hpos y hy).ne')).continuousWithinAt)
  exact h.congr fun y _ ↦ by ring

/-- **A walk**: the two integrals from `e^{s_u}` to `e^{s_w}`, `w` the last node. -/
theorem walkBig_sound {pr : Pair} (hpr : pr.okL = true) (hlam : lamOk pr = true)
    (l : List Node) : ∀ (u : Node), nodeOk pr u = true → walkOk pr u l = true →
      nodeOk pr (lastNode u l) = true ∧ u.s ≤ (lastNode u l).s ∧
      ∫ y in Real.exp (fx P u.s)..Real.exp (fx P (lastNode u l).s),
          Real.log y * weightI pr.N pr.δ y ^ 2 * y ^ (-(1 : ℝ)) ≤ fx P (sumV u l) ∧
      ∫ y in Real.exp (fx P u.s)..Real.exp (fx P (lastNode u l).s),
          Real.log y * weightI pr.N pr.δ y ^ 2 * y ^ (-(1 / 2 : ℝ)) ≤ fx P (sumW u l) := by
  have hN := Pair.one_lt_N_L hpr
  have hN0 : 0 < pr.N := by linarith
  induction l with
  | nil =>
    intro u hu _
    refine ⟨hu, le_rfl, ?_, ?_⟩ <;> simp [lastNode, sumV, sumW, fx]
  | cons v rest ih =>
    intro u hu hc
    simp only [walkOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨huv, hv⟩, hrest⟩ := hc
    obtain ⟨hw, hvw, hintV, hintW⟩ := ih v hv hrest
    obtain ⟨hu0, -, -, -, -⟩ := nodeOk_spec hpr hlam hu
    obtain ⟨-, hwle, -, -, -⟩ := nodeOk_spec hpr hlam hw
    obtain ⟨hpV, hpW⟩ := pieces_le hpr hlam hu hv huv
    simp only [lastNode, sumV, sumW]
    refine ⟨hw, huv.le.trans hvw, ?_, ?_⟩
    all_goals
      have hea : 1 < Real.exp (fx P u.s) := Real.one_lt_exp_iff.mpr (fx_pos hu0)
      have hab : Real.exp (fx P u.s) ≤ Real.exp (fx P v.s) :=
        Real.exp_le_exp.mpr (fx_strictMono huv).le
      have hbw : Real.exp (fx P v.s) ≤ Real.exp (fx P (lastNode v rest).s) :=
        Real.exp_le_exp.mpr (fx_mono hvw)
      have hwN : Real.exp (fx P (lastNode v rest).s) ≤ pr.N := by
        rw [← Real.exp_log hN0, ← Pair.fx_lam]
        exact Real.exp_le_exp.mpr (fx_mono hwle)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intInt hpr hea hab (hbw.trans hwN)) (intInt hpr (hea.trans_le hab) hbw hwN), fx_add]
    · exact add_le_add hpV hintV
    · exact add_le_add hpW hintW

/-- Segments checked one at a time give the whole walk. -/
lemma segs_specBig (pr : Pair) (segs : List (List Node)) : ∀ (sv sw : List ℕ) (u : Node),
    sv.length = segs.length → sw.length = segs.length →
    (∀ i < segs.length, walkOk pr (lastNode u (segs.take i).flatten) (segs.getD i []) = true ∧
      sumV (lastNode u (segs.take i).flatten) (segs.getD i []) ≤ sv.getD i 0 ∧
      sumW (lastNode u (segs.take i).flatten) (segs.getD i []) ≤ sw.getD i 0) →
    walkOk pr u segs.flatten = true ∧ sumV u segs.flatten ≤ sv.sum ∧
      sumW u segs.flatten ≤ sw.sum := by
  induction segs with
  | nil =>
    intro sv sw u hv hw _
    rw [List.length_nil, List.length_eq_zero_iff] at hv hw
    subst hv hw
    simp [walkOk, sumV, sumW]
  | cons l ls ih =>
    intro sv sw u hv hw h
    cases sv with
    | nil => simp at hv
    | cons a as =>
      cases sw with
      | nil => simp at hw
      | cons b bs =>
        have h0 := h 0 (by simp)
        simp only [List.take_zero, List.flatten_nil, lastNode, List.getD_cons_zero] at h0
        have ih' := ih as bs (lastNode u l) (by simpa using hv) (by simpa using hw) fun i hi ↦ by
          have := h (i + 1) (by simp; omega)
          simpa [List.take_succ_cons, List.flatten_cons, lastNode_append] using this
        rw [List.flatten_cons, walkOk_append, sumV_append, sumW_append, List.sum_cons,
          List.sum_cons]
        simp only [Bool.and_eq_true]
        exact ⟨⟨h0.1, ih'.1⟩, add_le_add h0.2.1 ih'.2.1, add_le_add h0.2.2 ih'.2.2⟩

/-! ### The certificate -/

/-- A certificate for the primes `p ≥ 1000` of a pair: the node `s_Y` (`Y ∈ [997, 1009)`), the
other nodes in segments up to `log N`, bounds for the sums of the segments, a lower bound `thl`
for `θ(Y)` (given by the primes below `1000`), and the bounds `vb_j`, `wb_j`, `j = 1, …, J`. -/
structure BigCert where
  pr : Pair
  n0 : Node
  segs : List (List Node)
  sumsV : List ℕ
  sumsW : List ℕ
  thl : ℕ
  vb : List ℕ
  wb : List ℕ

namespace BigCert

/-- `x/2`, rounded up. -/
def halfHi (x : ℕ) : ℕ := (x + 1) / 2

lemma fx_half_le (x : ℕ) : fx P x / 2 ≤ fx P (halfHi x) := fx_div_le_divNatHi x 2 (by norm_num)

/-- `c₀ · 1009 - thl ≥ c₀ Y - θ(Y)`. -/
def cY (c : BigCert) : ℕ := mulHi P c0h (1009 * 2 ^ P) - c.thl

def start (c : BigCert) (i : ℕ) : Node := lastNode c.n0 (c.segs.take i).flatten

def segOk (c : BigCert) (i : ℕ) : Bool :=
  walkOk c.pr (c.start i) (c.segs.getD i []) &&
    sumV (c.start i) (c.segs.getD i []) ≤ c.sumsV.getD i 0 &&
    sumW (c.start i) (c.segs.getD i []) ≤ c.sumsW.getD i 0

/-- The bound for `v_1`: `(c₀ ∑ + cY (log Y) I(Y)² Y^{-1})/2`. -/
def vb1 (c : BigCert) : ℕ :=
  halfHi (mulHi P c0h c.sumsV.sum +
    mulHi P c.cY (mulHi P c.n0.s (mulHi P (mulHi P c.n0.c c.n0.c) (expHi (-(c.n0.s : ℤ))))))

/-- The bound for `W_1`: `(c₀ ∑ + cY (log Y) I(Y)² Y^{-1/2})/2`. -/
def wb1 (c : BigCert) : ℕ :=
  halfHi (mulHi P c0h c.sumsW.sum +
    mulHi P c.cY (mulHi P c.n0.s (mulHi P (mulHi P c.n0.c c.n0.c)
      (expHi (-((c.n0.s / 2 : ℕ) : ℤ))))))

/-- `I(Y^j)²`, from above. -/
def Cj (c : BigCert) (j : ℕ) : ℕ := mulHi P (c.pr.Ihi (j * c.n0.s)) (c.pr.Ihi (j * c.n0.s))

/-- `Y^{1-j}((j - 1) log Y + 1)/(j - 1)²`, from above. -/
def Mj (c : BigCert) (j : ℕ) : ℕ :=
  divNatHi (mulHi P (expHi (-(((j - 1) * c.n0.s : ℕ) : ℤ))) ((j - 1) * c.n0.s + 2 ^ P))
    ((j - 1) ^ 2)

/-- `∫_Y^{N^{1/j}} (log y) y^{-j/2} dy`, from above: `(log N/2)²/2` for `j = 2`, and
`Y^{1-j/2}((j/2 - 1) log Y + 1)/(j/2 - 1)²` for `j ≥ 3`. -/
def Kj (c : BigCert) (j : ℕ) : ℕ :=
  if j = 2 then halfHi (mulHi P (c.pr.lam / 2) (c.pr.lam / 2)) else
    divNatHi (4 * mulHi P (expHi (-(((j - 2) * (c.n0.s / 2) : ℕ) : ℤ)))
      ((j - 2) * (c.n0.s / 2) + 2 ^ P)) ((j - 2) ^ 2)

/-- The bound for `v_j`, `j ≥ 2`. -/
def vbj (c : BigCert) (j : ℕ) : ℕ :=
  halfHi (mulHi P (c.Cj j) (mulHi P c0h (c.Mj j) +
    mulHi P c.cY (mulHi P c.n0.s (expHi (-((j * c.n0.s : ℕ) : ℤ))))))

/-- The bound for `W_j`, `j ≥ 2`. -/
def wbj (c : BigCert) (j : ℕ) : ℕ :=
  halfHi (mulHi P (c.Cj j) (mulHi P c0h (c.Kj j) +
    mulHi P c.cY (mulHi P c.n0.s (expHi (-((j * (c.n0.s / 2) : ℕ) : ℤ))))))

/-- The checks for `j ≥ 2`. -/
def jOk (c : BigCert) (j : ℕ) : Bool :=
  c.pr.pointOk (j * c.n0.s) (j * c.n0.s) && c.vbj j ≤ c.vb.getD (j - 1) 0 &&
    c.wbj j ≤ c.wb.getD (j - 1) 0

/-- The checks other than those of the segments. -/
def checkTop (c : BigCert) : Bool :=
  c.pr.okL && lamOk c.pr && nodeOk c.pr c.n0 && c.n0.s < c.pr.lam &&
    997 * 2 ^ (2 * P) ≤ c.n0.el * c.n0.el && c.n0.eh * c.n0.eh < 1009 * 2 ^ (2 * P) &&
    (lastNode c.n0 c.segs.flatten).s == c.pr.lam &&
    c.sumsV.length == c.segs.length && c.sumsW.length == c.segs.length &&
    1 ≤ c.vb.length && c.wb.length == c.vb.length &&
    c.vb.length * c.n0.s < c.pr.lam && c.pr.lam ≤ (c.vb.length + 1) * c.n0.s &&
    c.vb1 ≤ c.vb.getD 0 0 && c.wb1 ≤ c.wb.getD 0 0 &&
    (List.range (c.vb.length - 1)).all fun i ↦ c.jOk (i + 2)

lemma nodeOk_even {pr : Pair} {nd : Node} (h : nodeOk pr nd = true) : nd.s % 2 = 0 := by
  simp only [nodeOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

/-- `e^{-fx z} ≤ expHi (-z)`. -/
lemma exp_neg_le (z : ℕ) : Real.exp (-fx P z) ≤ fx P (expHi (-(z : ℤ))) := by
  have h := expHi_spec (z := -(z : ℤ)) (by
    have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
    linarith [Int.natCast_nonneg z])
  rwa [fz_neg, fz_natCast] at h

/-- Closing a bound `X ≤ c₀ A + K B` in fixed point, with a factor `1/2`. -/
lemma half_bound {X A B K : ℝ} {a b k : ℕ} (hX : X ≤ 1.03883 * A + K * B) (hA : A ≤ fx P a)
    (hB0 : 0 ≤ B) (hB : B ≤ fx P b) (hK : K ≤ fx P k) :
    1 / 2 * X ≤ fx P (halfHi (mulHi P c0h a + mulHi P k b)) := by
  have h1 : 1.03883 * A ≤ fx P (mulHi P c0h a) := by
    calc 1.03883 * A ≤ 1.03883 * fx P a := mul_le_mul_of_nonneg_left hA (by norm_num)
      _ ≤ fx P c0h * fx P a := mul_le_mul_of_nonneg_right c0_le (fx_nonneg _ _)
      _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have h2 : K * B ≤ fx P (mulHi P k b) := by
    calc K * B ≤ fx P k * B := mul_le_mul_of_nonneg_right hK hB0
      _ ≤ fx P k * fx P b := mul_le_mul_of_nonneg_left hB (fx_nonneg _ _)
      _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have h3 := fx_half_le (mulHi P c0h a + mulHi P k b)
  rw [fx_add] at h3
  linarith

/-- The facts of `checkTop`. -/
lemma checkTop_spec {c : BigCert} (h : c.checkTop = true) :
    c.pr.okL = true ∧ lamOk c.pr = true ∧ nodeOk c.pr c.n0 = true ∧ c.n0.s < c.pr.lam ∧
      997 * 2 ^ (2 * P) ≤ c.n0.el * c.n0.el ∧ c.n0.eh * c.n0.eh < 1009 * 2 ^ (2 * P) ∧
      (lastNode c.n0 c.segs.flatten).s = c.pr.lam ∧ c.sumsV.length = c.segs.length ∧
      c.sumsW.length = c.segs.length ∧ 1 ≤ c.vb.length ∧ c.wb.length = c.vb.length ∧
      c.vb.length * c.n0.s < c.pr.lam ∧ c.pr.lam ≤ (c.vb.length + 1) * c.n0.s ∧
      c.vb1 ≤ c.vb.getD 0 0 ∧ c.wb1 ≤ c.wb.getD 0 0 ∧
      ∀ i < c.vb.length - 1, c.jOk (i + 2) = true := by
  simp only [checkTop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- `Y = e^{s_Y} ∈ [997, 1009)`. -/
lemma Y_mem {c : BigCert} (h : c.checkTop = true) :
    997 ≤ Real.exp (fx P c.n0.s) ∧ Real.exp (fx P c.n0.s) < 1009 := by
  obtain ⟨hpr, hlam, h0, -, hel, heh, -⟩ := checkTop_spec h
  obtain ⟨-, -, hl, hh, -⟩ := nodeOk_spec hpr hlam h0
  have e : Real.exp (fx P c.n0.s) = Real.exp (fx P c.n0.s / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hpow : (0 : ℝ) < 2 ^ P := by positivity
  have h2P : ((2 : ℝ) ^ (2 * P)) = (2 ^ P) ^ 2 := by rw [← pow_mul, mul_comm]
  constructor
  · have hcast : ((997 * 2 ^ (2 * P) : ℕ) : ℝ) ≤ ((c.n0.el * c.n0.el : ℕ) : ℝ) := by
      exact_mod_cast hel
    push_cast at hcast
    rw [h2P] at hcast
    have h1 : 997 ≤ fx P c.n0.el ^ 2 := by
      unfold fx; rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
    rw [e]
    have := pow_le_pow_left₀ (fx_nonneg _ _) hl 2
    linarith
  · have hcast : ((c.n0.eh * c.n0.eh : ℕ) : ℝ) < ((1009 * 2 ^ (2 * P) : ℕ) : ℝ) := by
      exact_mod_cast heh
    push_cast at hcast
    rw [h2P] at hcast
    have h1 : fx P c.n0.eh ^ 2 < 1009 := by
      unfold fx; rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
    rw [e]
    have := pow_le_pow_left₀ (Real.exp_pos _).le hh 2
    linarith

/-- `c₀ Y - θ(Y) ≤ cY`. -/
lemma cY_ge {c : BigCert} {Y : ℝ} (hY : Y < 1009) (hθ : fx P c.thl ≤ Chebyshev.theta Y) :
    1.03883 * Y - Chebyshev.theta Y ≤ fx P c.cY := by
  have h1 : 1.03883 * Y ≤ fx P (mulHi P c0h (1009 * 2 ^ P)) := by
    have h2 : fx P (1009 * 2 ^ P) = 1009 := by rw [fx_mul_nat, fx_two_pow]; norm_num
    calc 1.03883 * Y ≤ 1.03883 * 1009 := by linarith
      _ ≤ fx P c0h * fx P (1009 * 2 ^ P) := by
          rw [h2]; exact mul_le_mul_of_nonneg_right c0_le (by norm_num)
      _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have h3 := le_fx_sub (mulHi P c0h (1009 * 2 ^ P)) c.thl
  rw [cY]
  calc 1.03883 * Y - Chebyshev.theta Y ≤ fx P (mulHi P c0h (1009 * 2 ^ P)) - fx P c.thl :=
        sub_le_sub h1 hθ
    _ ≤ _ := h3

/-- The pairs `(p, j)` with `p ≥ 1000` and `j s_Y ≥ log N`: none. -/
lemma bigSet_empty {N : ℝ} {Y : ℝ} (hY : Y < 1009) (hY0 : 0 < Y) {j : ℕ} (hYj : N ≤ Y ^ j) :
    bigSet N j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [bigSet, Finset.mem_filter, powersBelow, Finset.mem_range] at hp
  obtain ⟨-, hpr, hp1000, -, hj, hpN⟩ := hp
  have hp1009 : 1009 ≤ p := by
    by_contra hc
    have h2 : p ≤ 1008 := by omega
    interval_cases p <;> norm_num at hpr
  have hYp : Y ^ j < (p : ℝ) ^ j := by
    have : Y < (p : ℝ) := by
      have : (1009 : ℝ) ≤ p := by exact_mod_cast hp1009
      linarith
    exact pow_lt_pow_left₀ this hY0.le (by omega)
  linarith

/-- **The Rosser–Schoenfeld bound** for `bigV` and `bigW`, at `Y` with `Y^j < N`. -/
lemma rs_bounds (hRS : Inputs.PsiBoundRS62) {N δ Y : ℝ} {j : ℕ} (hN : 1 < N) (hδ : 0 < δ)
    (hj : 1 ≤ j) (hY1 : 997 ≤ Y) (hY2 : Y < 1009) (hYj : Y ^ j < N) :
    bigV N δ j ≤ 1 / 2 * (1.03883 * (∫ y in Y..N ^ ((j : ℝ)⁻¹),
        Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-(j : ℝ))) +
      (1.03883 * Y - Chebyshev.theta Y) * (Real.log Y * weightI N δ (Y ^ j) ^ 2 * Y ^ (-(j : ℝ)))) ∧
    bigW N δ j ≤ 1 / 2 * (1.03883 * (∫ y in Y..N ^ ((j : ℝ)⁻¹),
        Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-((j : ℝ) / 2))) +
      (1.03883 * Y - Chebyshev.theta Y) *
        (Real.log Y * weightI N δ (Y ^ j) ^ 2 * Y ^ (-((j : ℝ) / 2)))) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · have h := BigPrimes.bigSum_le hRS (β := j) hN hδ hj (by linarith) hY1 hY2 hYj
    unfold bigV
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by norm_num)
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpr := (Finset.mem_filter.mp hp).2.1
    rw [coeffA_sq_eq hpr (by omega)]
  · have h := BigPrimes.bigSum_le hRS (β := (j : ℝ) / 2) hN hδ hj (by linarith) hY1 hY2 hYj
    unfold bigW
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by norm_num)
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpr := (Finset.mem_filter.mp hp).2.1
    rw [coeffA_sq_mul_eq hpr (by omega)]

/-- Closing the bound for `j ≥ 2`. -/
lemma close {Vv INT BD K I2 M Q : ℝ} {cj m k q : ℕ}
    (hV : Vv ≤ 1 / 2 * (1.03883 * INT + K * BD)) (hINT : INT ≤ I2 * M) (hBD : BD = I2 * Q)
    (hI2 : 0 ≤ I2) (hI2c : I2 ≤ fx P cj) (hM : M ≤ fx P m) (hQ0 : 0 ≤ Q) (hQ : Q ≤ fx P q)
    (hK : K ≤ fx P k) : Vv ≤ fx P (halfHi (mulHi P cj (mulHi P c0h m + mulHi P k q))) := by
  have hin : 1.03883 * M + K * Q ≤ fx P (mulHi P c0h m + mulHi P k q) := by
    rw [fx_add]
    have h1 : 1.03883 * M ≤ fx P (mulHi P c0h m) := by
      calc 1.03883 * M ≤ 1.03883 * fx P m := mul_le_mul_of_nonneg_left hM (by norm_num)
        _ ≤ fx P c0h * fx P m := mul_le_mul_of_nonneg_right c0_le (fx_nonneg _ _)
        _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    have h2 : K * Q ≤ fx P (mulHi P k q) := by
      calc K * Q ≤ fx P k * Q := mul_le_mul_of_nonneg_right hK hQ0
        _ ≤ fx P k * fx P q := mul_le_mul_of_nonneg_left hQ (fx_nonneg _ _)
        _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    linarith
  have h3 : 1.03883 * INT + K * BD ≤ I2 * (1.03883 * M + K * Q) := by
    rw [hBD]
    have := mul_le_mul_of_nonneg_left hINT (by norm_num : (0 : ℝ) ≤ 1.03883)
    nlinarith
  have h4 : I2 * (1.03883 * M + K * Q) ≤ fx P (mulHi P cj (mulHi P c0h m + mulHi P k q)) :=
    (mul_le_mul_of_nonneg_left hin hI2).trans
      ((mul_le_mul_of_nonneg_right hI2c (fx_nonneg _ _)).trans
        (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl))
  have h5 := fx_half_le (mulHi P cj (mulHi P c0h m + mulHi P k q))
  linarith

/-- `Y^x = e^{x s_Y}` for `Y = e^{s_Y}`. -/
lemma rpow_Y (s x : ℝ) : Real.exp s ^ x = Real.exp (s * x) := by
  rw [← Real.exp_mul]

/-- **Soundness**: `bigV j ≤ vb_j` and `bigW j ≤ wb_j` for every `j ≥ 1`. -/
theorem sound (hRS : Inputs.PsiBoundRS62) (c : BigCert) (htop : c.checkTop = true)
    (hseg : ∀ i < c.segs.length, c.segOk i = true)
    (hth : ∀ Y : ℝ, 997 ≤ Y → Y < 1009 → fx P c.thl ≤ Chebyshev.theta Y) {j : ℕ} (hj : 1 ≤ j) :
    bigV c.pr.N c.pr.δ j ≤ fx P (c.vb.getD (j - 1) 0) ∧
      bigW c.pr.N c.pr.δ j ≤ fx P (c.wb.getD (j - 1) 0) := by
  obtain ⟨hpr, hlam, h0, hlt, -, -, hlast, hlV, hlW, hJ1, hJw, hJlt, hJge, hv1, hw1, hjok⟩ :=
    checkTop_spec htop
  have hN := Pair.one_lt_N_L hpr
  have hδ := Pair.δ_pos_L hpr
  have hN0 : 0 < c.pr.N := by linarith
  obtain ⟨hs0, -, -, -, hcI⟩ := nodeOk_spec hpr hlam h0
  have heven := nodeOk_even h0
  obtain ⟨hY1, hY2⟩ := Y_mem htop
  set s := fx P c.n0.s with hsdef
  set Y := Real.exp s with hYdef
  have hY0 : 0 < Y := Real.exp_pos _
  have hs0' : 0 < s := fx_pos hs0
  have hY1' : 1 < Y := Real.one_lt_exp_iff.mpr hs0'
  have hK := cY_ge hY2 (hth Y hY1 hY2)
  have hYpow : ∀ j : ℕ, Y ^ j = Real.exp (j * s) := fun j ↦ by
    rw [hYdef, ← Real.exp_nat_mul]
  have hNexp : c.pr.N = Real.exp (fx P c.pr.lam) := by rw [Pair.fx_lam, Real.exp_log hN0]
  have hlogY : Real.log Y = s := Real.log_exp s
  have hIY0 : ∀ y, 0 < y → y ≤ c.pr.N → 0 ≤ weightI c.pr.N c.pr.δ y := fun y hy hyN ↦
    ConvexityLog.weightI_nonneg_le hN hδ hy hyN
  by_cases hjJ : j ≤ c.vb.length
  · have hYj : Y ^ j < c.pr.N := by
      rw [hYpow, hNexp, Real.exp_lt_exp, ← fx_mul_nat]
      exact fx_strictMono (lt_of_le_of_lt (Nat.mul_le_mul_right _ hjJ) hJlt)
    obtain ⟨hV, hW⟩ := rs_bounds hRS hN hδ hj hY1 hY2 hYj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · -- `j = 1`: the nodes
      have hj1 : j = 1 := by omega
      subst hj1
      simp only [Nat.cast_one, inv_one, Real.rpow_one, pow_one, Nat.sub_self] at hV hW hYj ⊢
      have hsegs := segs_specBig c.pr c.segs c.sumsV c.sumsW c.n0 hlV hlW fun i hi ↦ by
        have := hseg i hi
        simp only [segOk, start, Bool.and_eq_true] at this
        exact ⟨this.1.1, of_decide_eq_true this.1.2, of_decide_eq_true this.2⟩
      obtain ⟨-, -, hintV, hintW⟩ := walkBig_sound hpr hlam _ c.n0 h0 hsegs.1
      rw [hlast, ← hNexp] at hintV hintW
      have hIY := hIY0 Y hY0 hYj.le
      have hI2 : weightI c.pr.N c.pr.δ Y ^ 2 ≤ fx P (mulHi P c.n0.c c.n0.c) := by
        rw [sq]; exact le_mulHi hIY hIY hcI hcI
      have hB0 : ∀ x : ℝ, 0 ≤ Real.log Y * weightI c.pr.N c.pr.δ Y ^ 2 * Y ^ x := fun x ↦
        mul_nonneg (mul_nonneg (Real.log_nonneg hY1'.le) (sq_nonneg _)) (Real.rpow_nonneg hY0.le _)
      constructor
      · refine (hV.trans (half_bound (le_refl _) (hintV.trans (fx_mono hsegs.2.1))
          (hB0 _) ?_ hK)).trans (fx_mono hv1)
        rw [hlogY, hYdef, rpow_Y, show s * -1 = -s by ring, mul_assoc]
        refine le_mulHi hs0'.le (by positivity) le_rfl
          (le_mulHi (sq_nonneg _) (Real.exp_pos _).le hI2 ?_)
        exact exp_neg_le c.n0.s
      · refine (hW.trans (half_bound (le_refl _) (hintW.trans (fx_mono hsegs.2.2))
          (hB0 _) ?_ hK)).trans (fx_mono hw1)
        rw [hlogY, hYdef, rpow_Y, show s * -(1 / 2) = -(s / 2) by ring, mul_assoc]
        refine le_mulHi hs0'.le (by positivity) le_rfl
          (le_mulHi (sq_nonneg _) (Real.exp_pos _).le hI2 ?_)
        rw [hsdef, ← fx_half heven]
        exact exp_neg_le (c.n0.s / 2)
    · -- `j ≥ 2`: `I(y^j) ≤ I(Y^j)` and the closed forms
      have hj' : c.jOk j = true := by
        have := hjok (j - 2) (by omega)
        rwa [show j - 2 + 2 = j by omega] at this
      simp only [jOk, Bool.and_eq_true, decide_eq_true_eq] at hj'
      obtain ⟨⟨hpt, hvbj⟩, hwbj⟩ := hj'
      -- `I(Y^j) ≤ Ihi(j s_Y)`
      have hYj1 : 1 < Y ^ j := one_lt_pow₀ hY1' (by omega)
      have hlogYj : Real.log (Y ^ j) = fx P (j * c.n0.s) := by
        rw [Real.log_pow, hlogY, fx_mul_nat]
      have hIj := (Pair.I_mem_L hpr hYj1 hYj
        (by rw [hlogYj]; exact ⟨le_rfl, le_rfl⟩) hpt).2
      have hIj0 := hIY0 _ (by linarith) hYj.le
      have hC : weightI c.pr.N c.pr.δ (Y ^ j) ^ 2 ≤ fx P (c.Cj j) := by
        rw [sq, Cj]; exact le_mulHi hIj0 hIj0 hIj hIj
      have hj1r : (1 : ℝ) < j := by exact_mod_cast (by omega : 1 < j)
      have hNj : Y ≤ c.pr.N ^ ((j : ℝ)⁻¹) := by
        rw [Real.le_rpow_inv_iff_of_pos hY0.le hN0.le (by positivity), Real.rpow_natCast]
        exact hYj.le
      have hjs : fx P ((j - 1) * c.n0.s) = ((j : ℝ) - 1) * s := by
        rw [fx_mul_nat, Nat.cast_sub (by omega)]; push_cast; ring
      constructor
      · -- `v_j`
        have hint := (BigPrimes.integral_le_of_I (β := j) hN hδ hj hY1' hYj).trans
          (mul_le_mul_of_nonneg_left (BigPrimes.integral_log_rpow_le hj1r hY1'.le hNj)
            (sq_nonneg _))
        refine (close (Q := Real.log Y * Y ^ (-(j : ℝ))) hV hint (by ring) (sq_nonneg _) hC ?_
          (mul_nonneg (Real.log_nonneg hY1'.le) (Real.rpow_nonneg hY0.le _)) ?_ hK).trans
          (fx_mono hvbj)
        · -- `M_j`
          rw [Mj]
          refine le_trans ?_ (fx_div_le_divNatHi _ _ (pow_pos (by omega) 2))
          have e1 : Y ^ (1 - (j : ℝ)) = Real.exp (-fx P ((j - 1) * c.n0.s)) := by
            rw [hYdef, rpow_Y, hjs]; ring_nf
          have e2 : ((j : ℝ) - 1) * Real.log Y + 1 = fx P ((j - 1) * c.n0.s + 2 ^ P) := by
            rw [fx_add, hjs, fx_two_pow, hlogY]
          have e3 : (((j - 1) ^ 2 : ℕ) : ℝ) = ((j : ℝ) - 1) ^ 2 := by
            rw [Nat.cast_pow, Nat.cast_sub (by omega)]; push_cast; ring
          rw [e1, e2, e3]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact le_mulHi (Real.exp_pos _).le (fx_nonneg _ _) (exp_neg_le _) le_rfl
        · -- `log Y · Y^{-j}`
          rw [hlogY, hYdef, rpow_Y, show s * -(j : ℝ) = -fx P (j * c.n0.s) by
            rw [fx_mul_nat]; ring]
          exact le_mulHi hs0'.le (Real.exp_pos _).le le_rfl (exp_neg_le _)
      · -- `W_j`
        have hjs2 : fx P (j * (c.n0.s / 2)) = (j : ℝ) / 2 * s := by
          rw [fx_mul_nat, fx_half heven]; ring
        have hbd : Real.log Y * Y ^ (-((j : ℝ) / 2)) ≤
            fx P (mulHi P c.n0.s (expHi (-((j * (c.n0.s / 2) : ℕ) : ℤ)))) := by
          rw [hlogY, hYdef, rpow_Y, show s * -((j : ℝ) / 2) = -fx P (j * (c.n0.s / 2)) by
            rw [hjs2]; ring]
          exact le_mulHi hs0'.le (Real.exp_pos _).le le_rfl (exp_neg_le _)
        rcases Nat.lt_or_ge j 3 with hj3 | hj3
        · -- `j = 2`: `β = 1`
          have hj2' : j = 2 := by omega
          subst hj2'
          have e : -(((2 : ℕ) : ℝ) / 2) = -(1 : ℝ) := by norm_num
          rw [e] at hW hbd
          have hint := (BigPrimes.integral_le_of_I (β := 1) hN hδ hj hY1' hYj).trans_eq
            (congrArg _ (BigPrimes.integral_log_div_eq hY0 hNj))
          refine (close (Q := Real.log Y * Y ^ (-(1 : ℝ))) hW hint (by ring) (sq_nonneg _) hC ?_
            (mul_nonneg (Real.log_nonneg hY1'.le) (Real.rpow_nonneg hY0.le _)) hbd hK).trans
            (fx_mono hwbj)
          -- `((log N^{1/2})² - (log Y)²)/2 ≤ (log N/2)²/2`
          unfold Kj
          split_ifs with h2
          swap
          · exact absurd rfl h2
          refine le_trans ?_ (fx_half_le _)
          have hl2 : Real.log (c.pr.N ^ (((2 : ℕ) : ℝ)⁻¹)) = fx P (c.pr.lam / 2) := by
            rw [Real.log_rpow hN0, ← Pair.fx_lam, fx_half]
            · push_cast; ring
            · simp only [Pair.lam]
              rw [Nat.mul_mod, show 2 ^ (P - 2) % 2 = 0 by norm_num]; simp
          rw [hl2]
          have : fx P (c.pr.lam / 2) ^ 2 ≤ fx P (mulHi P (c.pr.lam / 2) (c.pr.lam / 2)) := by
            rw [sq]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
          have : 0 ≤ Real.log Y ^ 2 := sq_nonneg _
          linarith
        · -- `j ≥ 3`: `β = j/2 > 1`
          have hβ : (1 : ℝ) < (j : ℝ) / 2 := by
            have : (3 : ℝ) ≤ j := by exact_mod_cast hj3
            linarith
          have hint := (BigPrimes.integral_le_of_I (β := (j : ℝ) / 2) hN hδ hj hY1' hYj).trans
            (mul_le_mul_of_nonneg_left (BigPrimes.integral_log_rpow_le hβ hY1'.le hNj)
              (sq_nonneg _))
          refine (close (Q := Real.log Y * Y ^ (-((j : ℝ) / 2))) hW hint (by ring) (sq_nonneg _)
            hC ?_ (mul_nonneg (Real.log_nonneg hY1'.le) (Real.rpow_nonneg hY0.le _)) hbd hK).trans
            (fx_mono hwbj)
          unfold Kj
          split_ifs with h2
          · omega
          refine le_trans ?_ (fx_div_le_divNatHi _ _ (pow_pos (by omega) 2))
          have hjs3 : fx P ((j - 2) * (c.n0.s / 2)) = ((j : ℝ) / 2 - 1) * s := by
            rw [fx_mul_nat, fx_half heven, Nat.cast_sub (by omega)]; push_cast; ring
          have e1 : Y ^ (1 - (j : ℝ) / 2) = Real.exp (-fx P ((j - 2) * (c.n0.s / 2))) := by
            rw [hYdef, rpow_Y, hjs3]; ring_nf
          have e2 : ((j : ℝ) / 2 - 1) * Real.log Y + 1 =
              fx P ((j - 2) * (c.n0.s / 2) + 2 ^ P) := by
            rw [fx_add, hjs3, fx_two_pow, hlogY]
          have e3 : (((j - 2) ^ 2 : ℕ) : ℝ) = 4 * ((j : ℝ) / 2 - 1) ^ 2 := by
            rw [Nat.cast_pow, Nat.cast_sub (by omega)]; push_cast; ring
          rw [e1, e2, e3, fx_mul_nat P 4]
          have hβ1 : 0 < (j : ℝ) / 2 - 1 := by linarith
          have hd : 0 < ((j : ℝ) / 2 - 1) ^ 2 := by positivity
          rw [div_le_div_iff₀ hd (by positivity)]
          have := le_mulHi (Real.exp_pos _).le (fx_nonneg _ _) (exp_neg_le ((j - 2) * (c.n0.s / 2)))
            (le_refl (fx P ((j - 2) * (c.n0.s / 2) + 2 ^ P)))
          simp only [Nat.cast_ofNat]
          nlinarith
  · -- no terms
    have hYj : c.pr.N ≤ Y ^ j := by
      rw [hYpow, hNexp, Real.exp_le_exp, ← fx_mul_nat]
      exact fx_mono (hJge.trans (Nat.mul_le_mul_right _ (by omega)))
    have he := bigSet_empty hY2 hY0 hYj
    simp [bigV, bigW, he, fx_nonneg]

end BigCert

end MertensNote.ModelL
