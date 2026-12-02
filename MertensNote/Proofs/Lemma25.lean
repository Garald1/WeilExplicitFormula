/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.ZetaBox
import MertensNote.Results
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Lemma 2.5

Under RH, `|ζ(σ + it)| ≥ 50/817 = 1/16.34` for `1/2 < σ ≤ 1`, `|t| ≤ e²`, `σ + it ≠ 1`.

Let `T = 7.39 ≥ e²`. Under RH, `1/ζ` is holomorphic on the open rectangle
`U = (1/2, 1) × (-T, T)` and extends continuously to its closure, with value `0` at the pole
`s = 1`. By the maximum modulus principle it is enough to bound `|ζ|` from below on the boundary
of `U`, and by `ζ(s̄) = conj ζ(s)` it is enough to take `t ≥ 0`. Three boundary segments are
checked by interval arithmetic (`MertensNote.ZetaBox`), evaluated by the kernel:

* `σ = 1/2`, `0 ≤ t ≤ T` (26 boxes);
* `σ = 1`, `1/4 ≤ t ≤ T` (12 boxes);
* `t = T`, `1/2 ≤ σ ≤ 1` (1 box).

On each box `|P(s)| ≥ 50/817 + 3/1250`, where `P` is the Euler–Maclaurin main term with `N = 4` and
Bernoulli terms up to `B₈`, and `|ζ(s) - P(s)| ≤ 3/1250` on the closed rectangle. The rest of the
boundary, `σ = 1`, `0 < t < 1/4`, is next to the pole, where Euler–Maclaurin with `N = 1` gives
`|ζ(s)| ≥ 1/|t| - 9/8 ≥ 23/8`.

Nothing about the zeros of `ζ` is used beyond RH itself; in particular the absence of zeros on the
segment `σ = 1/2`, `|t| ≤ T`, is part of what the check proves.
-/

namespace MertensNote

namespace Lemma25

open ZetaLean ZetaLean.ComplexInterval MertensNote.ZetaBox Complex ComplexConjugate Filter Topology
  Set

/-! ### Euler–Maclaurin with `N = 4` -/

private lemma four_cpow_neg_add (s : ℂ) (j : ℕ) :
    (4 : ℂ) ^ (-(s + j)) = (4 : ℂ) ^ (-s) / 4 ^ j := by
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  rw [neg_add, Complex.cpow_add _ _ h4, Complex.cpow_neg (4 : ℂ) (j : ℂ), Complex.cpow_natCast]
  ring

/-- The main term of `ZetaZeros.EM.riemannZeta_EM8` with `N = 4` is `P(s)`. -/
theorem em8_main_four {s : ℂ} (hs0 : s ≠ 0) :
    (∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ s) + ((4 : ℕ) : ℂ) ^ (1 - s) / (s - 1)
        - ((4 : ℕ) : ℂ) ^ (-s) / 2
        + (s / 12 * ((4 : ℕ) : ℂ) ^ (-(s + 1))
          - s * (s + 1) * (s + 2) / 720 * ((4 : ℕ) : ℂ) ^ (-(s + 3))
          + s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * ((4 : ℕ) : ℂ) ^ (-(s + 5))
          - s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) / 1209600
            * ((4 : ℕ) : ℂ) ^ (-(s + 7))) = Pfun s := by
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have e1 := four_cpow_neg_add s 1
  have e3 := four_cpow_neg_add s 3
  have e5 := four_cpow_neg_add s 5
  have e7 := four_cpow_neg_add s 7
  push_cast at e1 e3 e5 e7
  have e0 : (4 : ℂ) ^ (1 - s) = 4 * (4 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h4, Complex.cpow_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Complex.zero_cpow hs0, Complex.one_cpow, div_zero, div_one, e0, e1, e3, e5, e7,
    Pfun, Qfun, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [one_div, Complex.cpow_neg]
  ring

/-- Euler–Maclaurin with `N = 4` and Bernoulli terms up to `B₈`, in terms of `P(s)`. -/
theorem norm_zeta_sub_Pfun_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - Pfun s‖ ≤
      ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7)‖ / 1209600
        * (((4 : ℕ) : ℝ) ^ (-(s.re + 8) + 1) / (s.re + 7)) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have h := ZetaZeros.EM.riemannZeta_EM8 (N := 4) (by norm_num) hs hs1
  rwa [em8_main_four hs0] at h

/-- On `1/2 ≤ σ ≤ 1`, `|t| ≤ 7.39`: `|ζ(s) - P(s)| ≤ 3/1250`. -/
theorem norm_zeta_sub_Pfun_le_Eglob {s : ℂ} (hσ1 : 1 / 2 ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht : |s.im| ≤ 739 / 100) (hs1 : s ≠ 1) : ‖riemannZeta s - Pfun s‖ ≤ 3 / 1250 := by
  refine (norm_zeta_sub_Pfun_le (by linarith) hs1).trans ?_
  have hpoch : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7)‖ ≤
      ∏ i ∈ Finset.range 8, ((839 / 100 : ℝ) + i) := by
    have hp : s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) =
        ZetaZeros.EM.poch s 8 := by
      simp only [ZetaZeros.EM.poch, Finset.prod_range_succ, Finset.prod_range_zero]
      push_cast
      ring
    rw [hp]
    refine (ZetaZeros.EM.norm_poch_le s 8).trans
      (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_)
    have h1 : |s.re + i| ≤ 1 + i := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    linarith
  have hprod : ∏ i ∈ Finset.range 8, ((839 / 100 : ℝ) + i) ≤ 342600000 := by
    norm_num [Finset.prod_range_succ]
  have hrpow : ((4 : ℕ) : ℝ) ^ (-(s.re + 8) + 1) ≤ 1 / 16384 := by
    calc ((4 : ℕ) : ℝ) ^ (-(s.re + 8) + 1) ≤ ((4 : ℕ) : ℝ) ^ (-7 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 16384 := by
          rw [Real.rpow_neg (by norm_num), show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          norm_num
  calc ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7)‖ / 1209600
        * (((4 : ℕ) : ℝ) ^ (-(s.re + 8) + 1) / (s.re + 7))
      ≤ 342600000 / 1209600 * ((1 / 16384) / (15 / 2)) := by
        gcongr
        · exact hpoch.trans hprod
        · linarith
    _ ≤ 3 / 1250 := by norm_num

/-! ### The boundary segments -/

/-- `50/817 + 3/1250`: a lower bound for `|P(s)|` that gives `|ζ(s)| ≥ 50/817 = 1/16.34`. -/
def target : ℚ := 50 / 817 + 3 / 1250

/-- The box `S` passes: the side conditions of `PBox` hold and `|P| ≥ target` on `S`. -/
def boxOK (S : ComplexInterval) : Bool :=
  PGuard S && decide (target ≤ normLower (PBox S))

theorem boxOK_sound {S : ComplexInterval} (h : boxOK S = true) {s : ℂ} (hs : S.contains s) :
    s ≠ 1 ∧ ((target : ℚ) : ℝ) ≤ ‖Pfun s‖ := by
  simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨ne_one_of_PGuard hs h.1, ?_⟩
  have h2 : ((target : ℚ) : ℝ) ≤ ((normLower (PBox S) : ℚ) : ℝ) := by exact_mod_cast h.2
  exact h2.trans (normLower_le_norm (contains_PBox hs h.1))

/-- The segment from `a` to `b` cut at the points of the list, box by box. -/
def checkSeg (mk : ℚ → ℚ → ComplexInterval) (a b : ℚ) : List ℚ → Bool
  | [] => boxOK (mk a b)
  | c :: rest => boxOK (mk a c) && checkSeg mk c b rest

theorem checkSeg_sound (mk : ℚ → ℚ → ComplexInterval) (pt : ℝ → ℂ)
    (hmk : ∀ (a c : ℚ) (x : ℝ), min (a : ℝ) c ≤ x → x ≤ max (a : ℝ) c →
      (mk a c).contains (pt x)) :
    ∀ (l : List ℚ) (a b : ℚ), checkSeg mk a b l = true → ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ b →
      pt x ≠ 1 ∧ ((target : ℚ) : ℝ) ≤ ‖Pfun (pt x)‖
  | [], a, b, h, x, h1, h2 =>
    boxOK_sound h (hmk a b x ((min_le_left _ _).trans h1) (h2.trans (le_max_right _ _)))
  | c :: rest, a, b, h, x, h1, h2 => by
    simp only [checkSeg, Bool.and_eq_true] at h
    rcases le_total x c with hx | hx
    · exact boxOK_sound h.1 (hmk a c x ((min_le_left _ _).trans h1) (hx.trans (le_max_right _ _)))
    · exact checkSeg_sound mk pt hmk rest c b h.2 x hx h2

/-- The vertical box `{σ} × [a, c]`. -/
def vbox (σ a c : ℚ) : ComplexInterval := ⟨Interval.exact σ, ival a c⟩

/-- The horizontal box `[a, c] × {t}`. -/
def hbox (t a c : ℚ) : ComplexInterval := ⟨ival a c, Interval.exact t⟩

theorem vbox_contains (σ a c : ℚ) (x : ℝ) (h1 : min (a : ℝ) c ≤ x) (h2 : x ≤ max (a : ℝ) c) :
    (vbox σ a c).contains (((σ : ℝ) : ℂ) + x * I) := by
  refine ⟨?_, ?_⟩
  · simpa [vbox] using Interval.contains_exact σ
  · simpa [vbox] using contains_ival h1 h2

theorem hbox_contains (t a c : ℚ) (x : ℝ) (h1 : min (a : ℝ) c ≤ x) (h2 : x ≤ max (a : ℝ) c) :
    (hbox t a c).contains ((x : ℂ) + ((t : ℝ) : ℂ) * I) := by
  refine ⟨?_, ?_⟩
  · simpa [hbox] using contains_ival h1 h2
  · simpa [hbox] using Interval.contains_exact t

set_option maxRecDepth 100000 in
/-- `σ = 1/2`, `0 ≤ t ≤ 7.39`. -/
theorem cert_left : checkSeg (vbox (1 / 2)) 0 (739 / 100)
    [739/3200, 2217/6400, 739/1600, 739/1280, 2217/3200, 5173/6400, 739/800, 739/640, 2217/1600,
      9607/6400, 5173/3200, 2217/1280, 739/400, 12563/6400, 6651/3200, 739/320, 8129/3200,
      2217/800, 5173/1600, 739/200, 6651/1600, 739/160, 8129/1600, 2217/400, 5173/800] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `σ = 1`, `1/4 ≤ t ≤ 7.39`. -/
theorem cert_right : checkSeg (vbox 1) (1 / 4) (739 / 100)
    [557/800, 457/400, 437/320, 1271/800, 407/200, 397/160, 1171/400, 191/50, 377/80, 1121/200,
      2599/400] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `t = 7.39`, `1/2 ≤ σ ≤ 1`. -/
theorem cert_top : checkSeg (hbox (739 / 100)) (1 / 2) 1 [] = true := by
  decide +kernel

/-! ### `|ζ| ≥ 50/817` on the boundary -/

theorem zeta_lower_of_P {s : ℂ} (hσ1 : 1 / 2 ≤ s.re) (hσ2 : s.re ≤ 1) (ht : |s.im| ≤ 739 / 100)
    (hs1 : s ≠ 1) (hP : ((target : ℚ) : ℝ) ≤ ‖Pfun s‖) : 50 / 817 ≤ ‖riemannZeta s‖ := by
  have hE := norm_zeta_sub_Pfun_le_Eglob hσ1 hσ2 ht hs1
  have htri : ‖Pfun s‖ ≤ ‖riemannZeta s‖ + ‖riemannZeta s - Pfun s‖ := by
    have := norm_sub_le (riemannZeta s) (riemannZeta s - Pfun s)
    rwa [sub_sub_cancel] at this
  have htarget : ((target : ℚ) : ℝ) = 50 / 817 + 3 / 1250 := by norm_num [target]
  linarith

theorem zeta_lower_left {z : ℂ} (hre : z.re = 1 / 2) (h0 : 0 ≤ z.im) (h1 : z.im ≤ 739 / 100) :
    50 / 817 ≤ ‖riemannZeta z‖ := by
  have h := checkSeg_sound (vbox (1 / 2)) (fun x => (((1 / 2 : ℚ) : ℝ) : ℂ) + x * I)
    (fun a c x h1 h2 => vbox_contains _ a c x h1 h2) _ 0 (739 / 100) cert_left z.im
    (by push_cast; linarith) (by push_cast; linarith)
  have e : (((1 / 2 : ℚ) : ℝ) : ℂ) + z.im * I = z := by
    apply Complex.ext <;> simp [hre]
  rw [e] at h
  exact zeta_lower_of_P (by rw [hre]) (by rw [hre]; norm_num)
    (by rw [abs_of_nonneg h0]; exact h1) h.1 h.2

theorem zeta_lower_right {z : ℂ} (hre : z.re = 1) (h0 : 1 / 4 ≤ z.im) (h1 : z.im ≤ 739 / 100) :
    50 / 817 ≤ ‖riemannZeta z‖ := by
  have h := checkSeg_sound (vbox 1) (fun x => (((1 : ℚ) : ℝ) : ℂ) + x * I)
    (fun a c x h1 h2 => vbox_contains _ a c x h1 h2) _ (1 / 4) (739 / 100) cert_right z.im
    (by push_cast; linarith) (by push_cast; linarith)
  have e : (((1 : ℚ) : ℝ) : ℂ) + z.im * I = z := by
    apply Complex.ext <;> simp [hre]
  rw [e] at h
  exact zeta_lower_of_P (by rw [hre]; norm_num) (by rw [hre])
    (by rw [abs_of_nonneg (by linarith)]; exact h1) h.1 h.2

theorem zeta_lower_top {z : ℂ} (him : z.im = 739 / 100) (h0 : 1 / 2 ≤ z.re) (h1 : z.re ≤ 1) :
    50 / 817 ≤ ‖riemannZeta z‖ := by
  have h := checkSeg_sound (hbox (739 / 100)) (fun x => (x : ℂ) + (((739 / 100 : ℚ) : ℝ) : ℂ) * I)
    (fun a c x h1 h2 => hbox_contains _ a c x h1 h2) _ (1 / 2) 1 cert_top z.re
    (by push_cast; linarith) (by push_cast; linarith)
  have e : (z.re : ℂ) + (((739 / 100 : ℚ) : ℝ) : ℂ) * I = z := by
    apply Complex.ext <;> simp [him]
  rw [e] at h
  exact zeta_lower_of_P h0 h1 (by rw [him]; norm_num) h.1 h.2

/-- Next to the pole: `σ = 1`, `0 < |t| ≤ 1/4`, by Euler–Maclaurin with `N = 1`. -/
theorem zeta_lower_near_one {z : ℂ} (hre : z.re = 1) (h0 : z.im ≠ 0) (h1 : |z.im| ≤ 1 / 4) :
    50 / 817 ≤ ‖riemannZeta z‖ := by
  have hz0 : 0 < z.re := by rw [hre]; norm_num
  have hz1 : z ≠ 1 := by
    intro h; apply h0; rw [h]; simp
  have hzne0 : z ≠ 0 := by
    intro h; rw [h] at hre; simp at hre
  have hEM := ZetaZeros.EM.riemannZeta_sub_emMain_le (N := 1) (by norm_num) hz0 hz1 0
  have hmain : ZetaZeros.EM.emMain 1 0 z = (z - 1)⁻¹ + (1 / 2 + z / 12) := by
    simp [ZetaZeros.EM.emMain, ZetaZeros.EM.emTerm, ZetaZeros.EM.poch, Finset.sum_range_succ,
      Complex.zero_cpow hzne0, bernoulli_two]
    ring
  have herr : ZetaZeros.EM.emErr 1 0 z.re z.im ≤ 1 / 8 := by
    have hab := abs_nonneg z.im
    simp only [ZetaZeros.EM.emErr, Finset.prod_range_succ, Finset.prod_range_zero, hre,
      Nat.cast_one, Real.log_one, mul_zero, Real.exp_zero]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 hab]
  have hinv : 4 ≤ ‖(z - 1)⁻¹‖ := by
    have e : z - 1 = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hre]
    rw [e, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [le_inv_comm₀ (by norm_num) (abs_pos.mpr h0)]
    linarith
  have hrest : ‖1 / 2 + z / 12‖ ≤ 1 := by
    have hz : ‖z‖ ≤ 5 / 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [hre, abs_one]
      linarith
    calc ‖1 / 2 + z / 12‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖z / 12‖ := norm_add_le _ _
      _ = 1 / 2 + ‖z‖ / 12 := by
          rw [norm_div]
          norm_num
      _ ≤ 1 := by linarith
  rw [hmain] at hEM
  have h3 : ‖(z - 1)⁻¹‖ ≤ ‖riemannZeta z‖ + ‖riemannZeta z - ((z - 1)⁻¹ + (1 / 2 + z / 12))‖
      + ‖1 / 2 + z / 12‖ := by
    have e : (z - 1)⁻¹ = riemannZeta z - (riemannZeta z - ((z - 1)⁻¹ + (1 / 2 + z / 12)))
        - (1 / 2 + z / 12) := by ring
    calc ‖(z - 1)⁻¹‖ = ‖riemannZeta z - (riemannZeta z - ((z - 1)⁻¹ + (1 / 2 + z / 12)))
          - (1 / 2 + z / 12)‖ := by rw [← e]
      _ ≤ ‖riemannZeta z - (riemannZeta z - ((z - 1)⁻¹ + (1 / 2 + z / 12)))‖
          + ‖1 / 2 + z / 12‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  linarith

/-- `|ζ| ≥ 50/817` on the upper half of the boundary of the rectangle, except at the pole. -/
theorem zeta_lower_boundary_upper {z : ℂ} (hz1 : z ≠ 1) (h0 : 0 ≤ z.im)
    (hz : (z.re = 1 / 2 ∧ z.im ≤ 739 / 100) ∨ (z.re = 1 ∧ z.im ≤ 739 / 100) ∨
      (1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 739 / 100)) : 50 / 817 ≤ ‖riemannZeta z‖ := by
  rcases hz with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre1, hre2, him⟩
  · exact zeta_lower_left hre h0 him
  · have hne : z.im ≠ 0 := by
      intro h; apply hz1; apply Complex.ext <;> simp [hre, h]
    rcases le_or_gt (1 / 4) z.im with h4 | h4
    · exact zeta_lower_right hre h4 him
    · exact zeta_lower_near_one hre hne (by rw [abs_of_nonneg h0]; exact h4.le)
  · exact zeta_lower_top him hre1 hre2

/-- `|ζ| ≥ 50/817` on the boundary of the rectangle, except at the pole. -/
theorem zeta_lower_boundary {z : ℂ} (hz1 : z ≠ 1)
    (hz : (z.re = 1 / 2 ∧ |z.im| ≤ 739 / 100) ∨ (z.re = 1 ∧ |z.im| ≤ 739 / 100) ∨
      (1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| = 739 / 100)) : 50 / 817 ≤ ‖riemannZeta z‖ := by
  rcases le_total 0 z.im with h0 | h0
  · rw [abs_of_nonneg h0] at hz
    exact zeta_lower_boundary_upper hz1 h0 hz
  · rw [abs_of_nonpos h0] at hz
    have h' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    have hc1 : conj z ≠ 1 := by
      intro h; apply hz1; rw [← Complex.conj_conj z, h, map_one]
    have := zeta_lower_boundary_upper hc1 h' (by
      simp only [Complex.conj_re, Complex.conj_im]
      exact hz)
    rwa [riemannZeta_conj, Complex.norm_conj] at this

/-! ### The maximum modulus principle -/

/-- The open rectangle `(1/2, 1) × (-7.39, 7.39)`. -/
def rect : Set ℂ := Ioo (1 / 2 : ℝ) 1 ×ℂ Ioo (-(739 / 100 : ℝ)) (739 / 100)

/-- `1/ζ`, with the value `0` at the pole. -/
noncomputable def invZeta : ℂ → ℂ := Function.update (fun s => (riemannZeta s)⁻¹) 1 0

theorem closure_rect :
    closure rect = Icc (1 / 2 : ℝ) 1 ×ℂ Icc (-(739 / 100 : ℝ)) (739 / 100) := by
  rw [rect, closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]

theorem frontier_rect :
    frontier rect = Icc (1 / 2 : ℝ) 1 ×ℂ {-(739 / 100 : ℝ), 739 / 100} ∪
      {1 / 2, 1} ×ℂ Icc (-(739 / 100 : ℝ)) (739 / 100) := by
  rw [rect, frontier_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    frontier_Ioo (by norm_num), frontier_Ioo (by norm_num)]

theorem tendsto_inv_zeta_one : Tendsto (fun s => (riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]

theorem zeta_ne_zero_of_RH (hRH : RiemannHypothesis) {z : ℂ} (h1 : 1 / 2 < z.re) (hz1 : z ≠ 1) :
    riemannZeta z ≠ 0 := by
  intro h0
  have htriv : ¬∃ n : ℕ, z = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp at h1
    linarith
  have := hRH z h0 htriv hz1
  linarith

theorem invZeta_eventuallyEq {w : ℂ} (hw1 : w ≠ 1) :
    invZeta =ᶠ[𝓝 w] fun s => (riemannZeta s)⁻¹ := by
  filter_upwards [isOpen_ne.mem_nhds hw1] with s hs
  simp only [invZeta, Function.update_of_ne hs]

theorem norm_invZeta_le (hRH : RiemannHypothesis) {z : ℂ} (hz : z ∈ closure rect) :
    ‖invZeta z‖ ≤ 817 / 50 := by
  have hnz : ∀ w ∈ closure rect, w ≠ 1 → riemannZeta w ≠ 0 := by
    intro w hw hw1
    rw [closure_rect, Complex.mem_reProdIm] at hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    rcases eq_or_lt_of_le h1 with h | h
    · have := zeta_lower_boundary hw1 (Or.inl ⟨h.symm, abs_le.mpr ⟨h3, h4⟩⟩)
      intro h0
      rw [h0, norm_zero] at this
      norm_num at this
    · exact zeta_ne_zero_of_RH hRH h hw1
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := rect)
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)) ⟨?_, ?_⟩ ?_ hz
  · intro w hw
    have hw' := hw
    rw [rect, Complex.mem_reProdIm] at hw'
    have hw1 : w ≠ 1 := by
      intro h; rw [h] at hw'; simp at hw'
    have hd : DifferentiableAt ℂ (fun s => (riemannZeta s)⁻¹) w :=
      (differentiableAt_riemannZeta hw1).inv (hnz w (subset_closure hw) hw1)
    exact (hd.congr_of_eventuallyEq (invZeta_eventuallyEq hw1)).differentiableWithinAt
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      exact (continuousAt_update_same.mpr tendsto_inv_zeta_one).continuousWithinAt
    · have hc : ContinuousAt (fun s => (riemannZeta s)⁻¹) w :=
        (differentiableAt_riemannZeta hw1).continuousAt.inv₀ (hnz w hw hw1)
      exact (hc.congr (invZeta_eventuallyEq hw1).symm).continuousWithinAt
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      norm_num [invZeta]
    · rw [frontier_rect] at hw
      have hlow : 50 / 817 ≤ ‖riemannZeta w‖ := by
        refine zeta_lower_boundary hw1 ?_
        rcases hw with hw | hw <;> rw [Complex.mem_reProdIm] at hw
        · obtain ⟨⟨h1, h2⟩, h3⟩ := hw
          right; right
          refine ⟨h1, h2, ?_⟩
          rcases h3 with h3 | h3
          · rw [h3]; norm_num
          · rw [Set.mem_singleton_iff] at h3
            rw [h3]; norm_num
        · obtain ⟨h1, h2, h3⟩ := hw
          rcases h1 with h1 | h1
          · left; exact ⟨h1, abs_le.mpr ⟨h2, h3⟩⟩
          · rw [Set.mem_singleton_iff] at h1
            right; left; exact ⟨h1, abs_le.mpr ⟨h2, h3⟩⟩
      simp only [invZeta, Function.update_of_ne hw1]
      rw [norm_inv]
      calc ‖riemannZeta w‖⁻¹ ≤ (50 / 817)⁻¹ := inv_anti₀ (by norm_num) hlow
        _ = 817 / 50 := by norm_num

end Lemma25

/-- **Lemma 2.5.** -/
theorem lemma_2_5_holds : lemma_2_5 := by
  intro hRH σ t hσ hσ1 ht hne
  have hT : Real.exp 2 ≤ 739 / 100 := by
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  set z : ℂ := σ + t * Complex.I with hz
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hz1 : z ≠ 1 := by
    intro h
    rcases hne with h' | h'
    · have : z.re = 1 := by rw [h]; simp
      linarith
    · have : z.im = 0 := by rw [h]; simp
      exact h' (hzim ▸ this)
  have hmem : z ∈ closure Lemma25.rect := by
    rw [Lemma25.closure_rect, Complex.mem_reProdIm, hzre, hzim]
    exact ⟨⟨hσ.le, hσ1⟩, abs_le.mp (ht.trans hT)⟩
  have hle := Lemma25.norm_invZeta_le hRH hmem
  simp only [Lemma25.invZeta, Function.update_of_ne hz1, norm_inv] at hle
  rw [one_div]
  calc ‖riemannZeta z‖⁻¹ ≤ 817 / 50 := hle
    _ = 16.34 := by norm_num

end MertensNote
