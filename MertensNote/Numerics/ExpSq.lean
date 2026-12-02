/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SBound

/-!
# Signed fixed-point exponentials, by squaring

`e^{z/2^64}` for `z : ℤ`, as `e^a = (e^{a/2^{12}})^{2^{12}}`, with `e^{±a/2^{12}}` from the Taylor
series of `Fixed.expNeg` (`|a|/2^{12} ≤ 1`) and twelve squarings, rounded up (`expHi`) or down
(`expLo`). Values of size up to `e^{4096}` occur as natural numbers: there is no loss of relative
precision for large `a`, and the cost does not depend on `a`.

Logarithms are checked, not computed: `logLe y l` says `fx y ≤ e^{fz l}`, `logGe y l` says
`e^{fz l} ≤ fx y`.
-/

namespace MertensNote.ExpSq

open MertensNote.Fixed MertensNote.SBound

/-- Signed fixed point: `z/2^64`. -/
noncomputable def fz (z : ℤ) : ℝ := (z : ℝ) / 2 ^ P

lemma fz_natCast (n : ℕ) : fz n = fx P n := by simp [fz, fx]

lemma fz_add (a b : ℤ) : fz (a + b) = fz a + fz b := by unfold fz; push_cast; ring

lemma fz_sub (a b : ℤ) : fz (a - b) = fz a - fz b := by unfold fz; push_cast; ring

lemma fz_neg (a : ℤ) : fz (-a) = -fz a := by unfold fz; push_cast; ring

lemma fz_mono {a b : ℤ} (h : a ≤ b) : fz a ≤ fz b := by
  unfold fz; gcongr

/-- The number of squarings. -/
abbrev nsq : ℕ := 12

/-- `x^{2^k}`, rounded up at each step. -/
def sqHi : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => mulHi P (sqHi k x) (sqHi k x)

/-- `x^{2^k}`, rounded down at each step. -/
def sqLo : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => mulLo P (sqLo k x) (sqLo k x)

lemma exp_two_pow_succ (k : ℕ) (a : ℝ) :
    Real.exp (2 ^ (k + 1) * a) = Real.exp (2 ^ k * a) * Real.exp (2 ^ k * a) := by
  rw [← Real.exp_add]; ring_nf

lemma sqHi_spec {a : ℝ} {x : ℕ} (h : Real.exp a ≤ fx P x) :
    ∀ k, Real.exp (2 ^ k * a) ≤ fx P (sqHi k x)
  | 0 => by simpa [sqHi] using h
  | k + 1 => by
    rw [exp_two_pow_succ, sqHi]
    exact le_mulHi (Real.exp_pos _).le (Real.exp_pos _).le (sqHi_spec h k) (sqHi_spec h k)

lemma sqLo_spec {a : ℝ} {x : ℕ} (h : fx P x ≤ Real.exp a) :
    ∀ k, fx P (sqLo k x) ≤ Real.exp (2 ^ k * a)
  | 0 => by simpa [sqLo] using h
  | k + 1 => by
    rw [exp_two_pow_succ, sqLo]
    exact mulLo_le (sqLo_spec h k) (sqLo_spec h k)

/-- Upper bound for `e^{fz z}`; valid for `z ≤ 2^{P+12}` (`expHi_spec`). -/
def expHi (z : ℤ) : ℕ :=
  if 0 ≤ z then
    sqHi nsq (divHi P (2 ^ P) (max (expNegLo P ((z.toNat + (2 ^ nsq - 1)) / 2 ^ nsq) K) 1))
  else
    sqHi nsq (expNegHi P (min ((-z).toNat / 2 ^ nsq) (2 ^ P)) K)

/-- Lower bound for `e^{fz z}` (`expLo_spec`). -/
def expLo (z : ℤ) : ℕ :=
  if 0 ≤ z then
    sqLo nsq (divLo P (2 ^ P) (expNegHi P (min (z.toNat / 2 ^ nsq) (2 ^ P)) K))
  else if (-z).toNat ≤ 2 ^ (P + nsq) then
    sqLo nsq (expNegLo P (((-z).toNat + (2 ^ nsq - 1)) / 2 ^ nsq) K)
  else 0

lemma fx_div_le (n : ℕ) : fx P (n / 2 ^ nsq) * 2 ^ nsq ≤ fx P n := by
  unfold fx
  have h : ((n / 2 ^ nsq : ℕ) : ℝ) * 2 ^ nsq ≤ n := by
    have := Nat.div_mul_le_self n (2 ^ nsq); exact_mod_cast this
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma fx_le_ceil (n : ℕ) : fx P n ≤ fx P ((n + (2 ^ nsq - 1)) / 2 ^ nsq) * 2 ^ nsq := by
  unfold fx
  have h : (n : ℝ) ≤ (((n + (2 ^ nsq - 1)) / 2 ^ nsq : ℕ) : ℝ) * 2 ^ nsq := by
    have h1 := Nat.lt_div_mul_add (a := n + (2 ^ nsq - 1)) (b := 2 ^ nsq) (by positivity)
    have h2 : n ≤ (n + (2 ^ nsq - 1)) / 2 ^ nsq * 2 ^ nsq := by
      generalize (n + (2 ^ nsq - 1)) / 2 ^ nsq * 2 ^ nsq = X at h1
      have : (1 : ℕ) ≤ 2 ^ nsq := Nat.one_le_two_pow
      omega
    exact_mod_cast h2
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma ceil_le_two_pow {n : ℕ} (hn : n ≤ 2 ^ (P + nsq)) : (n + (2 ^ nsq - 1)) / 2 ^ nsq ≤ 2 ^ P := by
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
  rw [pow_add] at hn
  have : 2 ^ P * 2 ^ nsq = 2 ^ nsq * 2 ^ P := Nat.mul_comm _ _
  omega

lemma two_pow_le_exp_neg_one : fx P 1 ≤ Real.exp (-1) := by
  have h1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) h1
  refine le_trans ?_ h2
  unfold fx; norm_num

lemma exp_mul_le_of {a b : ℝ} (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h

/-- **`e^{fz z} ≤ fx (expHi z)`** for `z ≤ 2^{P+12}`. -/
theorem expHi_spec {z : ℤ} (hz : z ≤ 2 ^ (P + nsq)) : Real.exp (fz z) ≤ fx P (expHi z) := by
  unfold expHi
  split_ifs with h0
  · set n := z.toNat with hn
    have hzn : (z : ℤ) = n := (Int.toNat_of_nonneg h0).symm
    have hfz : fz z = fx P n := by rw [hzn, fz_natCast]
    set n' := (n + (2 ^ nsq - 1)) / 2 ^ nsq with hn'
    have hz' : (z : ℤ) ≤ ((2 ^ (P + nsq) : ℕ) : ℤ) := by push_cast; exact hz
    have hn2 : n ≤ 2 ^ (P + nsq) := by omega
    have hn'P : n' ≤ 2 ^ P := ceil_le_two_pow hn2
    set e := expNegLo P n' K
    have he : fx P (max e 1) ≤ Real.exp (-fx P n') := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h]
        refine two_pow_le_exp_neg_one.trans (Real.exp_le_exp.mpr ?_)
        have : fx P n' ≤ 1 := by rw [← fx_two_pow P]; exact fx_mono hn'P
        linarith
      · rw [max_eq_left h]; exact fx_expNegLo_le hn'P (by norm_num)
    have hpos : 0 < max e 1 := lt_max_of_lt_right one_pos
    have hx : Real.exp (fx P n') ≤ fx P (divHi P (2 ^ P) (max e 1)) := by
      have : Real.exp (fx P n') = 1 / Real.exp (-fx P n') := by
        rw [Real.exp_neg, one_div, inv_inv]
      rw [this]
      exact le_divHi hpos zero_le_one (by rw [fx_two_pow]) he
    have hs := sqHi_spec hx nsq
    refine le_trans (Real.exp_le_exp.mpr ?_) hs
    rw [hfz]
    have : fx P n ≤ fx P n' * 2 ^ nsq := fx_le_ceil n
    linarith
  · push Not at h0
    set m := (-z).toNat with hm
    have hfz : fz z = -fx P m := by
      have : z = -(m : ℤ) := by omega
      rw [this, fz_neg, fz_natCast]
    set m' := min (m / 2 ^ nsq) (2 ^ P)
    have hm'P : m' ≤ 2 ^ P := min_le_right _ _
    have hx : Real.exp (-fx P m') ≤ fx P (expNegHi P m' K) := le_fx_expNegHi hm'P (by norm_num)
    have hs := sqHi_spec hx nsq
    refine le_trans (Real.exp_le_exp.mpr ?_) hs
    rw [hfz]
    have h1 : fx P (m / 2 ^ nsq) * 2 ^ nsq ≤ fx P m := fx_div_le m
    have h3 : fx P m' ≤ fx P (m / 2 ^ nsq) := fx_mono (min_le_left _ _)
    have hc : (2 : ℝ) ^ nsq = 4096 := by norm_num
    rw [hc] at h1 ⊢
    linarith

/-- **`fx (expLo z) ≤ e^{fz z}`.** -/
theorem expLo_spec (z : ℤ) : fx P (expLo z) ≤ Real.exp (fz z) := by
  unfold expLo
  split_ifs with h0 h1
  · set n := z.toNat with hn
    have hzn : (z : ℤ) = n := (Int.toNat_of_nonneg h0).symm
    have hfz : fz z = fx P n := by rw [hzn, fz_natCast]
    set n'' := min (n / 2 ^ nsq) (2 ^ P)
    have hn''P : n'' ≤ 2 ^ P := min_le_right _ _
    have he : Real.exp (-fx P n'') ≤ fx P (expNegHi P n'' K) := le_fx_expNegHi hn''P (by norm_num)
    have hx : fx P (divLo P (2 ^ P) (expNegHi P n'' K)) ≤ Real.exp (fx P n'') := by
      have : Real.exp (fx P n'') = 1 / Real.exp (-fx P n'') := by
        rw [Real.exp_neg, one_div, inv_inv]
      rw [this]
      exact divLo_le (by rw [fx_two_pow]) he (Real.exp_pos _)
    have hs := sqLo_spec hx nsq
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    rw [hfz]
    have h1 : fx P (n / 2 ^ nsq) * 2 ^ nsq ≤ fx P n := fx_div_le n
    have h3 : fx P n'' ≤ fx P (n / 2 ^ nsq) := fx_mono (min_le_left _ _)
    have hc : (2 : ℝ) ^ nsq = 4096 := by norm_num
    rw [hc] at h1 ⊢
    linarith
  · push Not at h0
    set m := (-z).toNat with hm
    have hfz : fz z = -fx P m := by
      have : z = -(m : ℤ) := by omega
      rw [this, fz_neg, fz_natCast]
    set m'' := (m + (2 ^ nsq - 1)) / 2 ^ nsq
    have hm''P : m'' ≤ 2 ^ P := ceil_le_two_pow h1
    have hx : fx P (expNegLo P m'' K) ≤ Real.exp (-fx P m'') := fx_expNegLo_le hm''P (by norm_num)
    have hs := sqLo_spec hx nsq
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    rw [hfz]
    have : fx P m ≤ fx P m'' * 2 ^ nsq := fx_le_ceil m
    linarith
  · simp only [fx, Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le

/-! ### Logarithms, checked -/

/-- `fx y ≤ e^{fz l}`, checked as `fx y · e^{-fz l} ≤ 1` (for `l ≥ 0`). -/
def logLe (y : ℕ) (l : ℤ) : Bool := decide (0 ≤ l) && mulHi P y (expHi (-l)) ≤ 2 ^ P

/-- `e^{fz l} ≤ fx y`, checked as `fx y · e^{-fz l} ≥ 1`. -/
def logGe (y : ℕ) (l : ℤ) : Bool := 2 ^ P ≤ mulLo P y (expLo (-l))

theorem logLe_spec {y : ℕ} {l : ℤ} (h : logLe y l = true) : fx P y ≤ Real.exp (fz l) := by
  simp only [logLe, Bool.and_eq_true, decide_eq_true_eq] at h
  have h0 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
  have he := expHi_spec (z := -l) (by omega)
  have hm := le_mulHi (fx_nonneg P y) (Real.exp_pos _).le le_rfl he
  have h1 : fx P (mulHi P y (expHi (-l))) ≤ 1 := by
    rw [← fx_two_pow P]; exact fx_mono h.2
  rw [fz_neg, Real.exp_neg] at hm
  have hpos := Real.exp_pos (fz l)
  have : fx P y * (Real.exp (fz l))⁻¹ ≤ 1 := hm.trans h1
  rwa [← div_eq_mul_inv, div_le_one hpos] at this

theorem logGe_spec {y : ℕ} {l : ℤ} (h : logGe y l = true) : Real.exp (fz l) ≤ fx P y := by
  simp only [logGe, decide_eq_true_eq] at h
  have he := expLo_spec (-l)
  have hm := mulLo_le (le_refl (fx P y)) he
  have h1 : 1 ≤ fx P (mulLo P y (expLo (-l))) := by
    rw [← fx_two_pow P]; exact fx_mono h
  rw [fz_neg, Real.exp_neg] at hm
  have hpos := Real.exp_pos (fz l)
  have : 1 ≤ fx P y * (Real.exp (fz l))⁻¹ := h1.trans hm
  rwa [← div_eq_mul_inv, one_le_div hpos] at this

end MertensNote.ExpSq
