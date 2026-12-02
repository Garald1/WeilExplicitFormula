/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.IntervalCExp
import MertensNote.Numerics.EM2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Boxes for the Euler–Maclaurin main term of `ζ(s)` with `N = 4`

For `s` with `0 < Re s` and `s ≠ 1`, Euler–Maclaurin with `N = 4` and Bernoulli terms up to `B₈`
(`ZetaZeros.EM.riemannZeta_EM8`) writes `ζ(s)` as

  `P(s) = 1 + 2^{-s} + 3^{-s} + 4^{-s} Q(s)`,
  `Q(s) = 1/2 + 4/(s-1) + s/48 - (s)₃/46080 + (s)₅/30965760 - (s)₇/19818086400`,

plus an error, where `(s)_j = s(s+1)⋯(s+j-1)` (see `MertensNote.Proofs.Lemma25`). This file
computes, for a rectangle `S` of values of `s`, a rectangle `PBox S` that provably contains `P(s)`
for every `s ∈ S` (`contains_PBox`). Everything is exact rational arithmetic on top of the vendored
`ZetaLean` interval layer, so a statement `c ≤ normLower (PBox S)` about a concrete `S` is decided
by the kernel.

The terms `n^{-s}` are enclosed in polar form, `n^{-s} = e^{-σ log n} e^{-it log n}`: the modulus by
`Interval.expI` on an interval, the phase as `e^{-ic}` at the midpoint `c` of the range of
`t log n` (evaluated at an exact point by `expCr`) times the box `[1 - h²/2, 1] × [-h, h]`, which
contains `e^{-iφ}` for `|φ| ≤ h`. Evaluating `exp` directly on a wide rectangle, as
`dirichletTermBox` does, wraps far worse.
-/

namespace MertensNote.ZetaBox

open ZetaLean ZetaLean.ComplexInterval Complex

/-! ### Additions to the interval layer -/

/-- The interval with endpoints `a` and `b`, in either order. -/
def ival (a b : ℚ) : Interval := ⟨min a b, max a b, min_le_max⟩

theorem contains_ival {a b : ℚ} {x : ℝ} (h1 : min (a : ℝ) b ≤ x) (h2 : x ≤ max (a : ℝ) b) :
    (ival a b).contains x := by
  refine ⟨?_, ?_⟩ <;> simp only [ival] <;> push_cast <;> assumption

/-- `[1/hi, 1/lo]` for an interval of positive reals; junk `[0, 0]` otherwise. -/
def invPos (x : Interval) : Interval :=
  if h : 0 < x.lo then
    ⟨1 / x.hi, 1 / x.lo, one_div_le_one_div_of_le h x.le⟩
  else ⟨0, 0, le_refl 0⟩

theorem contains_invPos {x : Interval} {a : ℝ} (hx : x.contains a) (h : 0 < x.lo) :
    (invPos x).contains a⁻¹ := by
  have hlo : (0 : ℝ) < x.lo := by exact_mod_cast h
  have ha : 0 < a := lt_of_lt_of_le hlo hx.1
  simp only [invPos, h, dite_true]
  refine ⟨?_, ?_⟩
  · push_cast
    rw [one_div]
    exact inv_anti₀ ha hx.2
  · push_cast
    rw [one_div]
    exact inv_anti₀ hlo hx.1

/-- A complex box scaled by a real interval. -/
def rmul (x : Interval) (B : ComplexInterval) : ComplexInterval :=
  ⟨x.mul B.re, x.mul B.im⟩

theorem contains_rmul {x : Interval} {B : ComplexInterval} {a : ℝ} {z : ℂ}
    (hx : x.contains a) (hB : B.contains z) : (rmul x B).contains ((a : ℂ) * z) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.re_ofReal_mul]; exact Interval.contains_mul hx hB.1
  · rw [Complex.im_ofReal_mul]; exact Interval.contains_mul hx hB.2

/-- `|z|² = (Re z)² + (Im z)²` on a box. -/
def normSqBox (D : ComplexInterval) : Interval :=
  (D.re.mul D.re).add (D.im.mul D.im)

theorem contains_normSqBox {D : ComplexInterval} {z : ℂ} (hD : D.contains z) :
    (normSqBox D).contains (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact Interval.contains_add (Interval.contains_mul hD.1 hD.1) (Interval.contains_mul hD.2 hD.2)

/-- `z⁻¹ = (Re z - i Im z)/|z|²` on a box; sound when `0 < (normSqBox D).lo`. -/
def invBox (D : ComplexInterval) : ComplexInterval :=
  ⟨D.re.mul (invPos (normSqBox D)), D.im.neg.mul (invPos (normSqBox D))⟩

theorem contains_invBox {D : ComplexInterval} {z : ℂ} (hD : D.contains z)
    (h : 0 < (normSqBox D).lo) : (invBox D).contains z⁻¹ := by
  have hw := contains_invPos (contains_normSqBox hD) h
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_re, div_eq_mul_inv]
    exact Interval.contains_mul hD.1 hw
  · rw [Complex.inv_im, div_eq_mul_inv]
    exact Interval.contains_mul (Interval.contains_neg hD.2) hw

/-- If `0 < (normSqBox D).lo`, the box `D` does not contain `0`. -/
theorem ne_zero_of_normSqBox {D : ComplexInterval} {z : ℂ} (hD : D.contains z)
    (h : 0 < (normSqBox D).lo) : z ≠ 0 := by
  rintro rfl
  have h1 := (contains_normSqBox hD).1
  rw [map_zero] at h1
  have h2 : (0 : ℝ) < (normSqBox D).lo := by exact_mod_cast h
  linarith

/-! ### The phase `e^{-iθ}` and the terms `n^{-s}` -/

/-- `[1 - h²/2, 1] × [-|h|, |h|]`, which contains `e^{-iφ}` when `|φ| ≤ h`. -/
def unitArc (h : ℚ) : ComplexInterval :=
  ⟨⟨1 - h ^ 2 / 2, 1, by nlinarith [sq_nonneg h]⟩,
    ⟨-|h|, |h|, by have := abs_nonneg h; linarith⟩⟩

theorem contains_unitArc {h : ℚ} {φ : ℝ} (hφ : |φ| ≤ h) :
    (unitArc h).contains (Complex.exp (-(φ : ℂ) * I)) := by
  have e : -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e]
  have hh : (0 : ℝ) ≤ h := (abs_nonneg φ).trans hφ
  have hsq : φ ^ 2 ≤ (h : ℝ) ^ 2 := by
    rw [← sq_abs φ]; exact pow_le_pow_left₀ (abs_nonneg φ) hφ 2
  have hsin : |Real.sin φ| ≤ h := Real.abs_sin_le_abs.trans hφ
  have habs : ((|h| : ℚ) : ℝ) = (h : ℝ) := by
    push_cast; exact abs_of_nonneg hh
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    show ((1 - h ^ 2 / 2 : ℚ) : ℝ) ≤ _
    push_cast
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := φ)]
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    show _ ≤ ((1 : ℚ) : ℝ)
    push_cast
    exact Real.cos_le_one φ
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    show ((-|h| : ℚ) : ℝ) ≤ _
    rw [Rat.cast_neg, habs]
    linarith [(abs_le.mp hsin).2]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    show _ ≤ ((|h| : ℚ) : ℝ)
    rw [habs]
    linarith [(abs_le.mp hsin).1]

/-- An enclosure of `e^{-iθ}` for every `θ ∈ Θ`: `e^{-ic}` at the midpoint `c` of `Θ`, by `expCr`
at an exact point, times `unitArc` of the half-width. -/
def phaseBox (n p k : ℕ) (Θ : Interval) : ComplexInterval :=
  ((expCr n p k (exact 0 (-((Θ.lo + Θ.hi) / 2)))).mul (unitArc ((Θ.hi - Θ.lo) / 2))).coarsen p

theorem contains_phaseBox {n p k : ℕ} (hn : 0 < n) {Θ : Interval} {θ : ℝ} (hθ : Θ.contains θ)
    (hk : normBound (exact 0 (-((Θ.lo + Θ.hi) / 2))) ≤ 2 ^ k) :
    (phaseBox n p k Θ).contains (Complex.exp (-(θ : ℂ) * I)) := by
  set c : ℚ := (Θ.lo + Θ.hi) / 2 with hc
  set h : ℚ := (Θ.hi - Θ.lo) / 2 with hh
  have hP : (expCr n p k (exact 0 (-c))).contains (Complex.exp (-((c : ℝ) : ℂ) * I)) := by
    have := contains_expCr n p hn k (exact 0 (-c)) ⟨((0 : ℚ) : ℝ), ((-c : ℚ) : ℝ)⟩
      (contains_exact 0 (-c)) hk
    convert this using 2
    apply Complex.ext <;> simp
  have hφ : |θ - (c : ℝ)| ≤ h := by
    obtain ⟨h1, h2⟩ := hθ
    rw [abs_le]
    constructor <;> simp only [hc, hh] <;> push_cast <;> linarith
  have hU := contains_unitArc hφ
  have hmul := contains_mul hP hU
  rw [← Complex.exp_add, show -((c : ℝ) : ℂ) * I + -(((θ - c : ℝ)) : ℂ) * I = -(θ : ℂ) * I by
    push_cast; ring] at hmul
  exact contains_coarsen p hmul

/-- `n^{-s}` in polar form. -/
theorem natCast_cpow_neg_polar {m : ℕ} (hm : m ≠ 0) (s : ℂ) :
    (m : ℂ) ^ (-s) = ((Real.exp (-(s.re * Real.log m)) : ℝ) : ℂ) *
      Complex.exp (-((s.im * Real.log m : ℝ) : ℂ) * I) := by
  rw [ZetaZeros.EM.natCast_cpow_neg_eq hm s]
  have e : -((s.im * Real.log m : ℝ) : ℂ) * I = ((-(s.im * Real.log m) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring_nf
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring_nf

/-- The enclosure of `m^{-s}` for `s ∈ S`, given an interval `L ∋ log m`. -/
def termBox (nE p kE kP : ℕ) (L : Interval) (S : ComplexInterval) : ComplexInterval :=
  (rmul ((Interval.expI nE kE ((S.re.mul L).neg.coarsen p)).coarsen p)
    (phaseBox nE p kP ((S.im.mul L).coarsen p))).coarsen p

/-- The side conditions of `termBox`, as a `Bool`. -/
def termGuard (p kE kP : ℕ) (L : Interval) (S : ComplexInterval) : Bool :=
  decide (-(2 ^ kE : ℚ) ≤ ((S.re.mul L).neg.coarsen p).lo) &&
    decide (((S.re.mul L).neg.coarsen p).hi ≤ 2 ^ kE) &&
    decide (normBound (exact 0 (-((((S.im.mul L).coarsen p).lo + ((S.im.mul L).coarsen p).hi)
      / 2))) ≤ 2 ^ kP)

theorem contains_termBox {nE p kE kP : ℕ} (hn : 0 < nE) {L : Interval} {m : ℕ} (hm : m ≠ 0)
    (hL : L.contains (Real.log m)) {S : ComplexInterval} {s : ℂ} (hS : S.contains s)
    (hg : termGuard p kE kP L S = true) :
    (termBox nE p kE kP L S).contains ((m : ℂ) ^ (-s)) := by
  simp only [termGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg
  rw [natCast_cpow_neg_polar hm s]
  have hX := Interval.contains_coarsen p (Interval.contains_neg (Interval.contains_mul hS.1 hL))
  have hR := Interval.contains_coarsen p (Interval.contains_expI nE hn kE _ _ hX hg1 hg2)
  have hΘ := Interval.contains_coarsen p (Interval.contains_mul hS.2 hL)
  have hP := contains_phaseBox (n := nE) (p := p) (k := kP) hn hΘ hg3
  exact contains_coarsen p (contains_rmul hR hP)

/-! ### `log 2`, `log 3`, `log 4` -/

/-- An enclosure of `log 2`. -/
def L2 : Interval := (Interval.logQ 40 1 2).coarsen 64
/-- An enclosure of `log 3`. -/
def L3 : Interval := (Interval.logQ 40 1 3).coarsen 64
/-- An enclosure of `log 4`. -/
def L4 : Interval := (Interval.logQ 40 2 4).coarsen 64

theorem contains_L2 : L2.contains (Real.log ((2 : ℕ) : ℝ)) := by
  have h := Interval.contains_logQ (n := 40) (k := 1) (q := 2) (by norm_num) (by norm_num)
  exact Interval.contains_coarsen 64 (by simpa using h)

theorem contains_L3 : L3.contains (Real.log ((3 : ℕ) : ℝ)) := by
  have h := Interval.contains_logQ (n := 40) (k := 1) (q := 3) (by norm_num) (by norm_num)
  exact Interval.contains_coarsen 64 (by simpa using h)

theorem contains_L4 : L4.contains (Real.log ((4 : ℕ) : ℝ)) := by
  have h := Interval.contains_logQ (n := 40) (k := 2) (q := 4) (by norm_num) (by norm_num)
  exact Interval.contains_coarsen 64 (by simpa using h)

/-! ### `P(s)` -/

/-- Working precision (bits) of the outward rounding. -/
def prec : ℕ := 40

/-- The box of `n^{-s}` used below: Taylor order 10, `2^2` and `2^4` for the range reductions. -/
def T (L : Interval) (S : ComplexInterval) : ComplexInterval := termBox 10 prec 2 4 L S

/-- `(s)_j = s(s+1)⋯(s+j-1)` on a box. -/
def pochBox (S : ComplexInterval) : ℕ → ComplexInterval
  | 0 => exact 1 0
  | j + 1 => ((pochBox S j).mul (S.add (exact j 0))).coarsen prec

theorem contains_pochBox {S : ComplexInterval} {s : ℂ} (hS : S.contains s) :
    ∀ j, (pochBox S j).contains (∏ i ∈ Finset.range j, (s + i))
  | 0 => by
    simp only [Finset.range_zero, Finset.prod_empty]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [pochBox, exact, Interval.exact]
  | j + 1 => by
    rw [Finset.prod_range_succ]
    have hj : (exact (j : ℚ) 0).contains (j : ℂ) := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [exact, Interval.exact]
    exact contains_coarsen prec (contains_mul (contains_pochBox hS j) (contains_add hS hj))

/-- `Q(s) = 1/2 + 4/(s-1) + s/48 - (s)₃/46080 + (s)₅/30965760 - (s)₇/19818086400`. -/
noncomputable def Qfun (s : ℂ) : ℂ :=
  1 / 2 + 4 * (s - 1)⁻¹ + 1 / 48 * (∏ i ∈ Finset.range 1, (s + i))
    - 1 / 46080 * (∏ i ∈ Finset.range 3, (s + i))
    + 1 / 30965760 * (∏ i ∈ Finset.range 5, (s + i))
    - 1 / 19818086400 * (∏ i ∈ Finset.range 7, (s + i))

/-- `P(s) = 1 + 2^{-s} + 3^{-s} + 4^{-s} Q(s)`. -/
noncomputable def Pfun (s : ℂ) : ℂ :=
  1 + ((2 : ℕ) : ℂ) ^ (-s) + ((3 : ℕ) : ℂ) ^ (-s) + ((4 : ℕ) : ℂ) ^ (-s) * Qfun s

/-- The box of `Q(s)`. -/
def QBox (S : ComplexInterval) : ComplexInterval :=
  ((((((exact (1 / 2) 0).add (smulQ 4 (invBox (S.sub (exact 1 0))))).add
    (smulQ (1 / 48) (pochBox S 1))).sub (smulQ (1 / 46080) (pochBox S 3))).add
    (smulQ (1 / 30965760) (pochBox S 5))).sub (smulQ (1 / 19818086400) (pochBox S 7))).coarsen prec

/-- The box of `P(s)`. -/
def PBox (S : ComplexInterval) : ComplexInterval :=
  ((((exact 1 0).add (T L2 S)).add (T L3 S)).add ((T L4 S).mul (QBox S))).coarsen prec

/-- The side conditions of `PBox`, including `0 ∉ S - 1`. -/
def PGuard (S : ComplexInterval) : Bool :=
  termGuard prec 2 4 L2 S && termGuard prec 2 4 L3 S && termGuard prec 2 4 L4 S &&
    decide (0 < (normSqBox (S.sub (exact 1 0))).lo)

private theorem contains_exact_rat (q : ℚ) : (exact q 0).contains (q : ℂ) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [exact, Interval.exact]

private theorem contains_smulQ' {q : ℚ} {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    (smulQ q x).contains ((q : ℂ) * z) := by
  have h := contains_smulQ (q := q) hx
  rwa [Complex.ofReal_ratCast] at h

theorem contains_QBox {S : ComplexInterval} {s : ℂ} (hS : S.contains s)
    (h0 : 0 < (normSqBox (S.sub (exact 1 0))).lo) : (QBox S).contains (Qfun s) := by
  have h1 : (exact 1 0).contains (1 : ℂ) := by simpa using contains_exact_rat 1
  have hinv := contains_invBox (contains_sub hS h1) h0
  have ha := contains_exact_rat (1 / 2)
  have hb := contains_smulQ' (q := 4) hinv
  have hc := contains_smulQ' (q := 1 / 48) (contains_pochBox hS 1)
  have hd := contains_smulQ' (q := 1 / 46080) (contains_pochBox hS 3)
  have he := contains_smulQ' (q := 1 / 30965760) (contains_pochBox hS 5)
  have hf := contains_smulQ' (q := 1 / 19818086400) (contains_pochBox hS 7)
  have hall := contains_coarsen prec (contains_sub (contains_add (contains_sub
    (contains_add (contains_add ha hb) hc) hd) he) hf)
  convert hall using 1
  · rfl
  · simp only [Qfun]
    push_cast
    ring

theorem contains_PBox {S : ComplexInterval} {s : ℂ} (hS : S.contains s)
    (hg : PGuard S = true) : (PBox S).contains (Pfun s) := by
  simp only [PGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨g2, g3⟩, g4⟩, g0⟩ := hg
  have h1 : (exact 1 0).contains (1 : ℂ) := by simpa using contains_exact_rat 1
  have t2 := contains_termBox (nE := 10) (by norm_num) (m := 2) (by norm_num) contains_L2 hS g2
  have t3 := contains_termBox (nE := 10) (by norm_num) (m := 3) (by norm_num) contains_L3 hS g3
  have t4 := contains_termBox (nE := 10) (by norm_num) (m := 4) (by norm_num) contains_L4 hS g4
  exact contains_coarsen prec (contains_add (contains_add (contains_add h1 t2) t3)
    (contains_mul t4 (contains_QBox hS g0)))

/-- If `PGuard S` holds, `s ≠ 1` on `S`. -/
theorem ne_one_of_PGuard {S : ComplexInterval} {s : ℂ} (hS : S.contains s)
    (hg : PGuard S = true) : s ≠ 1 := by
  simp only [PGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
  have h1 : (exact 1 0).contains (1 : ℂ) := by simpa using contains_exact_rat 1
  exact sub_ne_zero.mp (ne_zero_of_normSqBox (contains_sub hS h1) hg.2)

end MertensNote.ZetaBox
