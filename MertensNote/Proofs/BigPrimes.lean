/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.ConvexityLog
import MertensNote.Proofs.PartialSummation
import MertensNote.Model
import Mathlib.Tactic.NormNum.Prime

/-!
# The primes `p ≥ 1000`: sums of `(log p)² I(p^j)² p^{-β}` through Rosser and Schoenfeld

For `j ≥ 1`, `β ≥ 1/2` and `997 ≤ Y < 1009`, the function `f(y) = (log y) I(y^j)² y^{-β}` is
non-increasing and nonnegative on `[Y, N^{1/j}]` and vanishes at `N^{1/j}`, so Lemma 3.4 (iii) (with
`θ`) bounds `∑_{p ≥ 1000, p^j < N} (log p)² I(p^j)² p^{-β}` by
`c₀ ∫_Y^{N^{1/j}} f + (c₀Y - θ(Y)) f(Y)` (`bigSum_le`): the primes `p > ⌊Y⌋` are those `p ≥ 1000`.
With `β = j` these are the sums `2 v_j` of Lemma 3.4 (i), with `β = j/2` those of `σ̃`.

For `j ≥ 2`, `∫_Y^{N^{1/j}} f ≤ I(Y^j)² ∫_Y^{N^{1/j}} (log y) y^{-β} dy` (`integral_le_of_I`), and the
last integral has a closed form (`integral_log_rpow_le`, `integral_log_div_eq`). For `j = 1` the integral
is bounded by chords of the convex function `s ↦ I(e^s)²` (`convexOn_weightI_exp_sq`):
`integral_log_div_le` (`β = 1`, exactly for the chord) and `integral_log_sqrt_le` (`β = 1/2`, with
`log y ≤ b` on `[e^a, e^b]`).
-/

namespace MertensNote.BigPrimes

open Real Set MeasureTheory Finset

/-- `s ↦ I(e^s)` is non-increasing on `[A, B]`, `0 < A`, `B ≤ log N`. -/
lemma antitoneOn_weightI_exp {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 0 < A)
    (hB : B ≤ Real.log N) : AntitoneOn (fun s ↦ weightI N δ (Real.exp s)) (Icc A B) := by
  have hN0 : 0 < N := by linarith
  intro x hx y hy hxy
  have mem : ∀ z ∈ Icc A B, Real.exp z ∈ Ioc 1 N := fun z hz ↦
    ⟨Real.one_lt_exp_iff.mpr (by linarith [hz.1]),
      (Real.exp_le_exp.mpr (hz.2.trans hB)).trans_eq (Real.exp_log hN0)⟩
  exact ConvexityLog.antitoneOn_weightI hN hδ (mem x hx) (mem y hy) (Real.exp_le_exp.mpr hxy)

/-- **`s ↦ I(e^s)²` is convex** on `[A, B]`, `0 < A`, `B ≤ log N`. -/
theorem convexOn_weightI_exp_sq {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 0 < A)
    (hB : B ≤ Real.log N) : ConvexOn ℝ (Icc A B) (fun s ↦ weightI N δ (Real.exp s) ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hc := ConvexityLog.convexOn_weightI_exp hN hδ hA hB
  have h0 : ∀ ⦃s⦄, s ∈ Icc A B → 0 ≤ weightI N δ (Real.exp s) := fun s hs ↦
    ConvexityLog.weightI_nonneg_le hN hδ (Real.exp_pos _)
      ((Real.exp_le_exp.mpr (hs.2.trans hB)).trans_eq (Real.exp_log hN0))
  have ha := antitoneOn_weightI_exp hN hδ hA hB
  refine (hc.mul hc h0 h0 (ha.monovaryOn ha)).congr fun s _ ↦ ?_
  simp only [Pi.mul_apply, sq]

/-- The chord: `G(s) ≤ ((b - s) c_a + (s - a) c_b)/(b - a)` for `G` convex on `[a, b]`. -/
lemma le_chord {G : ℝ → ℝ} {a b ca cb s : ℝ} (hG : ConvexOn ℝ (Icc a b) G) (hab : a < b)
    (hca : G a ≤ ca) (hcb : G b ≤ cb) (hs : s ∈ Icc a b) :
    G s ≤ ((b - s) * ca + (s - a) * cb) / (b - a) := by
  refine (Convexity.chord_le hG hab hs).trans (div_le_div_of_nonneg_right ?_ (by linarith))
  exact add_le_add (mul_le_mul_of_nonneg_left hca (by linarith [hs.2]))
    (mul_le_mul_of_nonneg_left hcb (by linarith [hs.1]))

lemma chord_eq {a b ca cb s : ℝ} (hab : a < b) :
    ((b - s) * ca + (s - a) * cb) / (b - a) =
      (b * ca - a * cb) / (b - a) + (cb - ca) / (b - a) * s := by
  have : b - a ≠ 0 := by linarith
  field_simp
  ring

/-- `(α (log y)²/2 + β (log y)³/3)' = (log y)(α + β log y)/y`. -/
lemma hasDerivAt_primV {y : ℝ} (hy : 0 < y) (α β : ℝ) :
    HasDerivAt (fun y ↦ α * Real.log y ^ 2 / 2 + β * Real.log y ^ 3 / 3)
      (Real.log y * (α + β * Real.log y) / y) y := by
  have hl := Real.hasDerivAt_log hy.ne'
  have h := (((hl.pow 2).const_mul α).div_const 2).add (((hl.pow 3).const_mul β).div_const 3)
  refine h.congr_deriv ?_
  field_simp
  push_cast
  ring

/-- `∫_{e^a}^{e^b} (log y)(α + β log y)/y dy = α(b² - a²)/2 + β(b³ - a³)/3`. -/
lemma integral_primV {a b : ℝ} (hab : a ≤ b) (α β : ℝ) :
    ∫ y in Real.exp a..Real.exp b, Real.log y * (α + β * Real.log y) / y =
      α * (b ^ 2 - a ^ 2) / 2 + β * (b ^ 3 - a ^ 3) / 3 := by
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hpos : ∀ x ∈ uIcc (Real.exp a) (Real.exp b), 0 < x := fun x hx ↦ by
    rw [uIcc_of_le hab'] at hx
    exact (Real.exp_pos a).trans_le hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_primV (hpos x hx) α β)]
  · simp only [Real.log_exp]
    ring
  · refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx0 := hpos x hx
    exact (((Real.continuousAt_log hx0.ne').mul (continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log hx0.ne')))).div continuousAt_id hx0.ne').continuousWithinAt

/-- **The chord bound with the weight `(log y)/y`**: for `G` convex on `[a, b]`, `0 ≤ a < b`,
`∫_{e^a}^{e^b} (log y) G(log y)/y dy ≤ (b - a)(c_a (b + 2a) + c_b (2b + a))/6`. -/
theorem integral_log_div_le {G : ℝ → ℝ} {a b ca cb : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ConvexOn ℝ (Icc a b) G) (hca : G a ≤ ca) (hcb : G b ≤ cb)
    (hint : IntervalIntegrable (fun y ↦ Real.log y * G (Real.log y) / y) volume (Real.exp a)
      (Real.exp b)) :
    ∫ y in Real.exp a..Real.exp b, Real.log y * G (Real.log y) / y ≤
      (b - a) * (ca * (b + 2 * a) + cb * (2 * b + a)) / 6 := by
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab.le
  set α := (b * ca - a * cb) / (b - a) with hα
  set β := (cb - ca) / (b - a) with hβ
  have hpt : ∀ y ∈ Icc (Real.exp a) (Real.exp b),
      Real.log y * G (Real.log y) / y ≤ Real.log y * (α + β * Real.log y) / y := by
    intro y hy
    have hy0 : 0 < y := (Real.exp_pos a).trans_le hy.1
    have hs : Real.log y ∈ Icc a b :=
      ⟨by rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hy.1,
        by rw [← Real.log_exp b]; exact Real.log_le_log hy0 hy.2⟩
    have hl0 : 0 ≤ Real.log y := ha.trans hs.1
    have hc := le_chord hG hab hca hcb hs
    rw [chord_eq hab] at hc
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hl0) hy0.le
  have hgint : IntervalIntegrable (fun y ↦ Real.log y * (α + β * Real.log y) / y) volume
      (Real.exp a) (Real.exp b) := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le hab'] at hx
    have hx0 : 0 < x := (Real.exp_pos a).trans_le hx.1
    exact (((Real.continuousAt_log hx0.ne').mul (continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log hx0.ne')))).div continuousAt_id hx0.ne').continuousWithinAt
  refine (intervalIntegral.integral_mono_on hab' hint hgint hpt).trans_eq ?_
  rw [integral_primV hab.le, hα, hβ]
  have : b - a ≠ 0 := by linarith
  field_simp
  ring

/-- **The chord bound with the weight `(log y)/√y`**: for `G ≥ 0` convex on `[a, b]`, `0 ≤ a < b`,
`∫_{e^a}^{e^b} (log y) G(log y)/√y dy ≤ b (c_a (4D - 2E_a) + c_b (2E_b - 4D))`, `E_t = e^{t/2}`,
`D = (E_b - E_a)/(b - a)` (with `log y ≤ b`). -/
theorem integral_log_sqrt_le {G : ℝ → ℝ} {a b ca cb : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ConvexOn ℝ (Icc a b) G) (hG0 : ∀ s ∈ Icc a b, 0 ≤ G s) (hca : G a ≤ ca)
    (hcb : G b ≤ cb)
    (hint : IntervalIntegrable (fun y ↦ Real.log y * G (Real.log y) / Real.sqrt y) volume
      (Real.exp a) (Real.exp b)) :
    ∫ y in Real.exp a..Real.exp b, Real.log y * G (Real.log y) / Real.sqrt y ≤
      b * (ca * (4 * ((Real.exp (b / 2) - Real.exp (a / 2)) / (b - a)) - 2 * Real.exp (a / 2)) +
        cb * (2 * Real.exp (b / 2) - 4 * ((Real.exp (b / 2) - Real.exp (a / 2)) / (b - a)))) := by
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab.le
  set α := (b * ca - a * cb) / (b - a) with hα
  set β := (cb - ca) / (b - a) with hβ
  have hpt : ∀ y ∈ Icc (Real.exp a) (Real.exp b),
      Real.log y * G (Real.log y) / Real.sqrt y ≤ b * ((α + β * Real.log y) / Real.sqrt y) := by
    intro y hy
    have hy0 : 0 < y := (Real.exp_pos a).trans_le hy.1
    have hs : Real.log y ∈ Icc a b :=
      ⟨by rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hy.1,
        by rw [← Real.log_exp b]; exact Real.log_le_log hy0 hy.2⟩
    have hl0 : 0 ≤ Real.log y := ha.trans hs.1
    have hc := le_chord hG hab hca hcb hs
    rw [chord_eq hab] at hc
    have hG0' := hG0 _ hs
    have hq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    calc Real.log y * G (Real.log y) ≤ b * G (Real.log y) :=
          mul_le_mul_of_nonneg_right hs.2 hG0'
      _ ≤ b * (α + β * Real.log y) := mul_le_mul_of_nonneg_left hc (ha.trans hab.le)
  have hgint : IntervalIntegrable (fun y ↦ b * ((α + β * Real.log y) / Real.sqrt y)) volume
      (Real.exp a) (Real.exp b) := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le hab'] at hx
    have hx0 : 0 < x := (Real.exp_pos a).trans_le hx.1
    exact (continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log hx0.ne'))).div (Real.continuous_sqrt.continuousAt)
      (Real.sqrt_pos.mpr hx0).ne')).continuousWithinAt
  refine (intervalIntegral.integral_mono_on hab' hint hgint hpt).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, ConvexityLog.integral_chord hab.le, hα, hβ]
  have : b - a ≠ 0 := by linarith
  congr 1
  field_simp
  ring

/-! ### `(log y) y^{-β}` -/

/-- `(log y) y^{-β}` is non-increasing on `[A, ∞)` when `β log A ≥ 1`. -/
lemma antitoneOn_log_rpow {β A : ℝ} (hβ : 0 < β) (hA : 0 < A) (hlA : 1 ≤ β * Real.log A) :
    AntitoneOn (fun y ↦ Real.log y * y ^ (-β)) (Ici A) := by
  have hd : ∀ y, 0 < y → HasDerivAt (fun y ↦ Real.log y * y ^ (-β))
      (y ^ (-β) * (1 - β * Real.log y) / y) y := by
    intro y hy
    have h := (Real.hasDerivAt_log hy.ne').mul (Real.hasDerivAt_rpow_const (p := -β) (Or.inl hy.ne'))
    refine h.congr_deriv ?_
    rw [Real.rpow_sub_one hy.ne']
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici A)
  · intro y hy
    exact (hd y (hA.trans_le hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hd y (hA.trans hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := hA.trans hy
    rw [(hd y hy0).deriv]
    have : β * Real.log A ≤ β * Real.log y :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hA hy.le) hβ.le
    have h1 : 1 - β * Real.log y ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hy0.le _) h1) hy0.le

/-- The primitive of `(log y) y^{-β}`, `β ≠ 1`. -/
lemma hasDerivAt_primLog {y β : ℝ} (hy : 0 < y) (hβ : β ≠ 1) :
    HasDerivAt (fun y ↦ -(y ^ (1 - β) * ((β - 1) * Real.log y + 1)) / (β - 1) ^ 2)
      (Real.log y * y ^ (-β)) y := by
  have hb : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  have h := (((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hy.ne')).mul
    (((Real.hasDerivAt_log hy.ne').const_mul (β - 1)).add_const 1)).neg).div_const ((β - 1) ^ 2)
  refine h.congr_deriv ?_
  have e1 : y ^ (1 - β - 1) = y ^ (-β) := by ring_nf
  have e2 : y ^ (1 - β) = y ^ (-β) * y := by
    rw [show 1 - β = -β + 1 by ring, Real.rpow_add_one hy.ne']
  rw [e1, e2]
  field_simp
  ring

/-- **`∫_A^B (log y) y^{-β} dy ≤ A^{1-β}((β - 1) log A + 1)/(β - 1)²`** for `β > 1`, `1 ≤ A ≤ B`. -/
theorem integral_log_rpow_le {β A B : ℝ} (hβ : 1 < β) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∫ y in A..B, Real.log y * y ^ (-β) ≤ A ^ (1 - β) * ((β - 1) * Real.log A + 1) / (β - 1) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hpos : ∀ x ∈ uIcc A B, 0 < x := fun x hx ↦ by
    rw [uIcc_of_le hAB] at hx; exact hA0.trans_le hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_primLog (hpos x hx) hβ.ne')]
  · have hB0 : 0 < B := hA0.trans_le hAB
    have hB : 0 ≤ B ^ (1 - β) * ((β - 1) * Real.log B + 1) := by
      have : 0 ≤ Real.log B := Real.log_nonneg (hA.trans hAB)
      have : 0 ≤ β - 1 := by linarith
      positivity
    have hβ1 : 0 < β - 1 := by linarith
    have hd : 0 < (β - 1) ^ 2 := by positivity
    rw [neg_div, neg_div, sub_neg_eq_add]
    have : 0 ≤ B ^ (1 - β) * ((β - 1) * Real.log B + 1) / (β - 1) ^ 2 := div_nonneg hB hd.le
    linarith
  · refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx0 := hpos x hx
    exact ((Real.continuousAt_log hx0.ne').mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne'))).continuousWithinAt

/-- **`∫_A^B (log y)/y dy = ((log B)² - (log A)²)/2`**, `0 < A ≤ B`. -/
theorem integral_log_div_eq {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∫ y in A..B, Real.log y * y ^ (-(1 : ℝ)) = (Real.log B ^ 2 - Real.log A ^ 2) / 2 := by
  have hpos : ∀ x ∈ uIcc A B, 0 < x := fun x hx ↦ by
    rw [uIcc_of_le hAB] at hx; exact hA.trans_le hx.1
  have hd : ∀ x ∈ uIcc A B, HasDerivAt (fun y ↦ Real.log y ^ 2 / 2) (Real.log x * x ^ (-(1 : ℝ)))
      x := by
    intro x hx
    have hx0 := hpos x hx
    have h := ((Real.hasDerivAt_log hx0.ne').pow 2).div_const 2
    refine h.congr_deriv ?_
    rw [Real.rpow_neg_one]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx0 := hpos x hx
    exact ((Real.continuousAt_log hx0.ne').mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne'))).continuousWithinAt

/-! ### The sums over the primes `p ≥ 1000` -/

/-- The primes up to `⌊Y⌋`, `997 ≤ Y < 1009`, are those below `1000`; the primes `p > ⌊Y⌋` are
the primes `p ≥ 1000`. -/
lemma lt_floor_iff {Y : ℝ} (hY1 : 997 ≤ Y) (hY2 : Y < 1009) {p : ℕ} (hp : p.Prime) :
    ⌊Y⌋₊ < p ↔ 1000 ≤ p := by
  have hY0 : 0 ≤ Y := by linarith
  have hf1 : 997 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY1)
  have hf2 : ⌊Y⌋₊ < 1009 := (Nat.floor_lt hY0).mpr (by exact_mod_cast hY2)
  constructor
  · intro h
    by_contra hc
    have h1 : 998 ≤ p := by omega
    have h2 : p ≤ 999 := by omega
    interval_cases p <;> norm_num at hp
  · intro h
    by_contra hc
    have h2 : p ≤ 1008 := by omega
    interval_cases p <;> norm_num at hp

/-- **The sum over the primes `p ≥ 1000` with `p^j < N`, by Lemma 3.4 (iii).** -/
theorem bigSum_le (hRS : Inputs.PsiBoundRS62) {N δ Y β : ℝ} {j : ℕ} (hN : 1 < N) (hδ : 0 < δ)
    (hj : 1 ≤ j) (hβ : 1 / 2 ≤ β) (hY1 : 997 ≤ Y) (hY2 : Y < 1009) (hYj : Y ^ j < N) :
    ∑ p ∈ (range ⌈N⌉₊).filter (fun p ↦ p.Prime ∧ 1000 ≤ p ∧ j ∈ powersBelow N p),
        Real.log p ^ 2 * weightI N δ ((p : ℝ) ^ j) ^ 2 * (p : ℝ) ^ (-β) ≤
      1.03883 * (∫ y in Y..N ^ ((j : ℝ)⁻¹), Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-β)) +
        (1.03883 * Y - Chebyshev.theta Y) * (Real.log Y * weightI N δ (Y ^ j) ^ 2 * Y ^ (-β)) := by
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set Nj := N ^ ((j : ℝ)⁻¹) with hNj
  have hNj0 : 0 < Nj := Real.rpow_pos_of_pos hN0 _
  have hNjj : Nj ^ j = N := Real.rpow_inv_natCast_pow hN0.le (by omega)
  -- `y < N^{1/j} ↔ y^j < N`
  have hlt : ∀ y : ℝ, 0 ≤ y → (y < Nj ↔ y ^ j < N) := by
    intro y hy
    rw [hNj, Real.lt_rpow_inv_iff_of_pos hy hN0.le hj0, Real.rpow_natCast]
  have hYNj : Y < Nj := (hlt Y hY0.le).mpr hYj
  set f : ℝ → ℝ := fun y ↦ Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-β) with hf
  -- the facts on `f`
  have hpowmem : ∀ y ∈ Icc Y Nj, y ^ j ∈ Ioc 1 N := by
    intro y hy
    have hy1 : 1 < y := by linarith [hy.1]
    refine ⟨one_lt_pow₀ hy1 (by omega), ?_⟩
    calc y ^ j ≤ Nj ^ j := pow_le_pow_left₀ (by linarith) hy.2 j
      _ = N := hNjj
  have hI0 : ∀ y ∈ Icc Y Nj, 0 ≤ weightI N δ (y ^ j) := fun y hy ↦
    ConvexityLog.weightI_nonneg_le hN hδ (by linarith [(hpowmem y hy).1]) (hpowmem y hy).2
  have hlr0 : ∀ y ∈ Icc Y Nj, 0 ≤ Real.log y * y ^ (-β) := fun y hy ↦
    mul_nonneg (Real.log_nonneg (by linarith [hy.1])) (Real.rpow_nonneg (by linarith [hy.1]) _)
  have hf0 : ∀ y ∈ Icc Y Nj, 0 ≤ f y := by
    intro y hy
    have := hlr0 y hy
    have := hI0 y hy
    simp only [hf]
    have e : Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-β) =
        (Real.log y * y ^ (-β)) * weightI N δ (y ^ j) ^ 2 := by ring
    rw [e]; positivity
  have hlogY : 1 ≤ β * Real.log Y := by
    have h7 : (7 / 2 : ℝ) ≤ Real.log Y := by
      have : Real.exp (7 / 2) ≤ Y := by
        have := Real.exp_one_lt_d9
        have h : Real.exp (7 / 2) = Real.exp 1 ^ 3 * Real.sqrt (Real.exp 1) := by
          rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; norm_num
        have h2 : Real.sqrt (Real.exp 1) ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith
        rw [h]
        have : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le this.le 3
        nlinarith [Real.sqrt_nonneg (Real.exp 1), pow_pos (Real.exp_pos 1) 3]
      rw [← Real.log_exp (7 / 2)]
      exact Real.log_le_log (Real.exp_pos _) this
    nlinarith
  have hanti : AntitoneOn f (Icc Y Nj) := by
    intro x hx y hy hxy
    have h1 : Real.log y * y ^ (-β) ≤ Real.log x * x ^ (-β) :=
      antitoneOn_log_rpow (by linarith) hY0 hlogY hx.1 hy.1 hxy
    have h2 : weightI N δ (y ^ j) ≤ weightI N δ (x ^ j) :=
      ConvexityLog.antitoneOn_weightI hN hδ (hpowmem x hx) (hpowmem y hy)
        (pow_le_pow_left₀ (by linarith [hx.1]) hxy j)
    have h3 : weightI N δ (y ^ j) ^ 2 ≤ weightI N δ (x ^ j) ^ 2 :=
      pow_le_pow_left₀ (hI0 y hy) h2 2
    have e : ∀ z, f z = (Real.log z * z ^ (-β)) * weightI N δ (z ^ j) ^ 2 := fun z ↦ by
      simp only [hf]; ring
    rw [e, e]
    exact mul_le_mul h1 h3 (sq_nonneg _) (hlr0 x hx)
  have hfN : f Nj = 0 := by
    simp only [hf, hNjj, ConvexityLog.weightI_self N δ hN0]
    ring
  have h3 := (proof_lemma_3_4_iii hRS Y Nj f (by linarith) hYNj hanti hf0 hfN).2
  -- the primes
  have hset : (Finset.Ioo ⌊Y⌋₊ ⌈Nj⌉₊).filter Nat.Prime =
      (range ⌈N⌉₊).filter (fun p ↦ p.Prime ∧ 1000 ≤ p ∧ j ∈ powersBelow N p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range, powersBelow]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hp1000 := (lt_floor_iff hY1 hY2 hp).mp h1
      have hpN : (p : ℝ) ^ j < N := (hlt p (Nat.cast_nonneg _)).mp (Nat.lt_ceil.mp h2)
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hpj : (p : ℝ) ≤ (p : ℝ) ^ j := le_self_pow₀ (by linarith) (by omega)
      have hjp : (j : ℝ) < (p : ℝ) ^ j := by
        have : j < p ^ j := Nat.lt_pow_self hp.one_lt
        exact_mod_cast this
      exact ⟨Nat.lt_ceil.mpr (by linarith), hp, hp1000, Nat.lt_ceil.mpr (by linarith), hj, hpN⟩
    · rintro ⟨-, hp, hp1000, -, -, hpN⟩
      exact ⟨⟨(lt_floor_iff hY1 hY2 hp).mpr hp1000,
        Nat.lt_ceil.mpr ((hlt p (Nat.cast_nonneg _)).mpr hpN)⟩, hp⟩
  rw [hset] at h3
  refine le_trans (le_of_eq ?_) h3
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [hf]
  ring

/-- **For `j ≥ 2`**: `∫_Y^{N^{1/j}} f ≤ I(Y^j)² ∫_Y^{N^{1/j}} (log y) y^{-β} dy`. -/
theorem integral_le_of_I {N δ Y β : ℝ} {j : ℕ} (hN : 1 < N) (hδ : 0 < δ) (hj : 1 ≤ j)
    (hY1 : 1 < Y) (hYj : Y ^ j < N) :
    ∫ y in Y..N ^ ((j : ℝ)⁻¹), Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-β) ≤
      weightI N δ (Y ^ j) ^ 2 * ∫ y in Y..N ^ ((j : ℝ)⁻¹), Real.log y * y ^ (-β) := by
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set Nj := N ^ ((j : ℝ)⁻¹) with hNj
  have hNjj : Nj ^ j = N := Real.rpow_inv_natCast_pow hN0.le (by omega)
  have hYNj : Y < Nj := by
    rw [hNj, Real.lt_rpow_inv_iff_of_pos hY0.le hN0.le hj0, Real.rpow_natCast]; exact hYj
  have hpowmem : ∀ y ∈ Icc Y Nj, y ^ j ∈ Ioc 1 N := by
    intro y hy
    have hy1 : 1 < y := by linarith [hy.1]
    refine ⟨one_lt_pow₀ hy1 (by omega), ?_⟩
    calc y ^ j ≤ Nj ^ j := pow_le_pow_left₀ (by linarith) hy.2 j
      _ = N := hNjj
  have hYmem : Y ^ j ∈ Ioc 1 N := hpowmem Y ⟨le_rfl, hYNj.le⟩
  have hpt : ∀ y ∈ Icc Y Nj, Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-β) ≤
      weightI N δ (Y ^ j) ^ 2 * (Real.log y * y ^ (-β)) := by
    intro y hy
    have hI0 := ConvexityLog.weightI_nonneg_le hN hδ (by linarith [(hpowmem y hy).1])
      (hpowmem y hy).2
    have h2 : weightI N δ (y ^ j) ≤ weightI N δ (Y ^ j) :=
      ConvexityLog.antitoneOn_weightI hN hδ hYmem (hpowmem y hy)
        (pow_le_pow_left₀ hY0.le hy.1 j)
    have h3 := pow_le_pow_left₀ hI0 h2 2
    have h4 : 0 ≤ Real.log y * y ^ (-β) :=
      mul_nonneg (Real.log_nonneg (by linarith [hy.1])) (Real.rpow_nonneg (by linarith [hy.1]) _)
    nlinarith
  have hcont : ContinuousOn (fun y ↦ Real.log y * y ^ (-β)) (Icc Y Nj) := fun y hy ↦
    ((Real.continuousAt_log (by linarith [hy.1])).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hy.1])))).continuousWithinAt
  have hint2 : IntervalIntegrable (fun y ↦ weightI N δ (Y ^ j) ^ 2 * (Real.log y * y ^ (-β)))
      volume Y Nj := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hYNj.le]
    exact continuousOn_const.mul hcont
  -- `f` is bounded and measurable: the product of `I(y^j)²`, which is non-increasing, and a
  -- continuous function
  have hanti : AntitoneOn (fun y ↦ weightI N δ (y ^ j) ^ 2) (uIcc Y Nj) := by
    rw [uIcc_of_le hYNj.le]
    intro x hx y hy hxy
    have hI0 := ConvexityLog.weightI_nonneg_le hN hδ (by linarith [(hpowmem y hy).1])
      (hpowmem y hy).2
    exact pow_le_pow_left₀ hI0 (ConvexityLog.antitoneOn_weightI hN hδ (hpowmem x hx)
      (hpowmem y hy) (pow_le_pow_left₀ (by linarith [hx.1]) hxy j)) 2
  have hint1 : IntervalIntegrable (fun y ↦ Real.log y * weightI N δ (y ^ j) ^ 2 * y ^ (-β))
      volume Y Nj := by
    have h := (AntitoneOn.intervalIntegrable (μ := volume) hanti).continuousOn_mul
      (g := fun y ↦ Real.log y * y ^ (-β))
      (by rw [uIcc_of_le hYNj.le]; exact hcont)
    exact h.congr fun y _ ↦ by ring
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hYNj.le hint1 hint2 hpt

end MertensNote.BigPrimes
