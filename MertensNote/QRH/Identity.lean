/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Zeros

/-!
# Identity (2.4) under QRH(7/8)

The note (proof of Proposition 2.6): (2.4) "holds as stated", with `g` evaluated at the complex
points `t - γ`, `ρ = 1/2 + iγ`, because
`Re g(t - γ) + Re g(t - γ̄) = log|(s' - ρ)/(s - ρ)| + log|(s' - (1 - ρ̄))/(s - (1 - ρ̄))|`.

Here, for `3/8 < b < b'` and `t ≠ 0` (`s = 1/2 + b + it`, `s' = 1/2 + b' + it`):
`∑_ρ m_ρ ∫_b^{b'} Re P_a(t + i(ρ - 1/2)) da = rhs24 b b' t`, the right side of (2.4)
(`identity_2_4_qrh`). The steps:
* E2 with `w = 0` and C1 give `∑_ρ m_ρ Re 1/(z - ρ) = Re W(z) - (1/2) log π` whenever
  `ζ(z) ≠ 0`, `z ≠ 1` (no hypothesis on the zeros);
* `Re P_a(t + i(ρ - 1/2)) = (Re 1/(z - ρ) + Re 1/(z - (1 - ρ̄)))/2` for `z = 1/2 + a + it`, and
  `ρ ↦ 1 - ρ̄` permutes the zeros with their orders (`zeroInvol`);
* under QRH(7/8), `1/8 ≤ Re ρ ≤ 7/8`, so for `a > 3/8` every `Re P_a(t + i(ρ - 1/2))` is positive
  and at most a constant times `1/(1/4 + γ²)`, whose sum converges by C1; then integrate over `a`,
  as in `MertensNote/Proofs/Identity24.lean`.
-/

open Real MeasureTheory MertensNote.ZetaVocab Filter Topology Set
open Complex (I)
open scoped ComplexConjugate

noncomputable section

namespace MertensNote

namespace QRH

/-- The Poisson kernel at a complex point: `P_a(z) = a/(a² + z²)`. -/
def poissonC (a : ℝ) (z : ℂ) : ℂ := (a : ℂ) / (a ^ 2 + z ^ 2)

/-- `Re g(z) = ∫_b^{b'} Re P_a(z) da`. -/
def gQ (b b' : ℝ) (z : ℂ) : ℝ := ∫ a in b..b', (poissonC a z).re

/-- The point `t - γ = t + i(ρ - 1/2)` attached to a zero `ρ = 1/2 + iγ`. -/
def zpt (t : ℝ) (ρ : ℂ) : ℂ := t + I * (ρ - 1 / 2)

/-! ## Step A: the sum of `Re 1/(z - ρ)` -/

/-- E2 with `w = 0` and C1: `∑_ρ m_ρ Re 1/(z - ρ) = Re W(z) - (1/2) log π` for `ζ(z) ≠ 0`,
`z ≠ 1`. -/
lemma hasSum_re_inv (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros) {z : ℂ}
    (hz : z ≠ 1) (hζz : riemannZeta z ≠ 0) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * (1 / (z - (ρ : ℂ))).re)
      ((logDerivW z).re - Real.log π / 2) := by
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have h := (Complex.reCLM.hasSum (hH z 0 hz zero_ne_one hζz hζ0)).sub hC1
  have hf : ∀ ρ : NTZero, (zetaOrder (ρ : ℂ) : ℝ) * (1 / (z - (ρ : ℂ))).re =
      Complex.reCLM ((1 / (z - (ρ : ℂ)) - 1 / (0 - (ρ : ℂ))) * (zetaOrder (ρ : ℂ) : ℂ)) -
        (1 / (ρ : ℂ)).re * (zetaOrder (ρ : ℂ) : ℝ) := by
    intro ρ
    have hre2 : (1 / (0 - (ρ : ℂ))).re = -(1 / (ρ : ℂ)).re := by
      rw [zero_sub, one_div, one_div, inv_neg, Complex.neg_re]
    simp only [Complex.reCLM_apply]
    rw [Complex.mul_re, Complex.sub_re, hre2]
    simp only [Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]
    ring
  have hv : (logDerivW z).re - Real.log π / 2 =
      Complex.reCLM (deriv riemannZeta z / riemannZeta z - deriv riemannZeta 0 / riemannZeta 0 +
          (Complex.digamma (z / 2 + 1) - Complex.digamma (0 / 2 + 1)) / 2 + 1 / (z - 1) -
            1 / (0 - 1)) -
        (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * π) / 2) := by
    rw [deriv_riemannZeta_zero, riemannZeta_zero, show (0 : ℂ) / 2 + 1 = 1 by norm_num,
      Complex.digamma_one]
    have hlog : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by positivity)]
      push_cast
      rfl
    rw [hlog]
    simp only [logDerivW, Complex.reCLM_apply, Complex.add_re, Complex.sub_re]
    have h4 : Real.log (4 * π) = 2 * Real.log 2 + Real.log π := by
      rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      push_cast
      ring
    have h2 : Real.log (2 * π) = Real.log 2 + Real.log π :=
      Real.log_mul (by norm_num) Real.pi_ne_zero
    have e1 : (-((Real.log (2 * π) : ℝ) : ℂ) / 2 / (-1 / 2)).re = Real.log (2 * π) := by
      rw [show -((Real.log (2 * π) : ℝ) : ℂ) / 2 / (-1 / 2) = ((Real.log (2 * π) : ℝ) : ℂ) by
        field_simp]
      simp
    have e2 : ((Complex.digamma (z / 2 + 1) - -(Real.eulerMascheroniConstant : ℂ)) / 2).re =
        (Complex.digamma (z / 2 + 1) / 2).re + Real.eulerMascheroniConstant / 2 := by
      rw [sub_neg_eq_add, add_div, Complex.add_re]
      simp
    have e3 : (1 / ((0 : ℂ) - 1)).re = -1 := by norm_num
    rw [e1, e2, e3, h4, h2]
    ring
  simp_rw [hf]
  rw [hv]
  exact h

/-! ## Step A': pairing `ρ` with `1 - ρ̄` -/

/-- `Re P_a(t + i(ρ - 1/2)) = (Re 1/(z - ρ) + Re 1/(z - (1 - ρ̄)))/2` for `z = 1/2 + a + it`,
when both denominators are nonzero. -/
lemma re_poissonC_zpt {a t : ℝ} {ρ : ℂ} (h1 : (1 / 2 + a + t * I : ℂ) - ρ ≠ 0)
    (h2 : (1 / 2 + a + t * I : ℂ) - (1 - conj ρ) ≠ 0) :
    (poissonC a (zpt t ρ)).re =
      ((1 / ((1 / 2 + a + t * I : ℂ) - ρ)).re +
        (1 / ((1 / 2 + a + t * I : ℂ) - (1 - conj ρ))).re) / 2 := by
  set z : ℂ := 1 / 2 + a + t * I
  have e1 : (a : ℂ) + I * zpt t ρ = z - ρ := by
    simp only [zpt, z]
    ring_nf
    rw [Complex.I_sq]
    ring
  have e2 : (a : ℂ) - I * zpt t ρ = conj (z - (1 - conj ρ)) := by
    simp only [zpt, z, map_sub, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_conj, map_div₀, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2' : (a : ℂ) - I * zpt t ρ ≠ 0 := by
    rw [e2]
    exact (map_ne_zero _).2 h2
  have h1' : (a : ℂ) + I * zpt t ρ ≠ 0 := by rw [e1]; exact h1
  have hsplit : poissonC a (zpt t ρ) =
      (1 / ((a : ℂ) + I * zpt t ρ) + 1 / ((a : ℂ) - I * zpt t ρ)) / 2 := by
    have hprod : (a : ℂ) ^ 2 + zpt t ρ ^ 2 = ((a : ℂ) + I * zpt t ρ) * ((a : ℂ) - I * zpt t ρ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    unfold poissonC
    rw [hprod]
    field_simp
    ring
  rw [hsplit, e1, e2]
  have hc : (1 / conj (z - (1 - conj ρ))).re = (1 / (z - (1 - conj ρ))).re := by
    rw [one_div, one_div, ← map_inv₀, Complex.conj_re]
  rw [Complex.div_ofNat_re, Complex.add_re, hc]

lemma re_sub_pos {a t : ℝ} (ha : 3 / 8 < a) {ρ : ℂ} (hρ : ρ.re ≤ 7 / 8) :
    0 < ((1 / 2 + a + t * I : ℂ) - ρ).re := by
  simp
  linarith

lemma re_sub_one_sub_conj_pos {a t : ℝ} (ha : 3 / 8 < a) {ρ : ℂ} (hρ : 1 / 8 ≤ ρ.re) :
    0 < ((1 / 2 + a + t * I : ℂ) - (1 - conj ρ)).re := by
  simp
  linarith

lemma ne_zero_of_re_pos' {w : ℂ} (h : 0 < w.re) : w ≠ 0 := fun h0 ↦ by
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-- **The sum over zeros of `Re P_a(t - γ)`** under QRH(7/8), for `a > 3/8` and
`z = 1/2 + a + it ≠ 1`. -/
lemma hasSum_poissonC (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros)
    (hQ : QuasiRH (7 / 8)) {a t : ℝ} (ha : 3 / 8 < a) (hz : (1 / 2 + a + t * I : ℂ) ≠ 1) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * (poissonC a (zpt t (ρ : ℂ))).re)
      ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2) := by
  set z : ℂ := 1 / 2 + a + t * I with hz_def
  have hζz : riemannZeta z ≠ 0 := hQ z (by simp [z]; linarith)
  have h1 := hasSum_re_inv hH hC1 hz hζz
  have h2 : HasSum (fun ρ : NTZero ↦ (zetaOrder ((zeroInvol ρ : NTZero) : ℂ) : ℝ) *
      (1 / (z - ((zeroInvol ρ : NTZero) : ℂ))).re) ((logDerivW z).re - Real.log π / 2) :=
    (Equiv.hasSum_iff zeroInvol).2 h1
  have h3 := (h1.add h2).div_const 2
  rw [add_self_div_two] at h3
  refine h3.congr_fun fun ρ ↦ ?_
  have hr1 := re_le_of_quasiRH hQ ρ
  have hr2 := le_re_of_quasiRH hQ ρ
  rw [re_poissonC_zpt (ne_zero_of_re_pos' (re_sub_pos ha hr1))
    (ne_zero_of_re_pos' (re_sub_one_sub_conj_pos ha hr2)), zetaOrder_zeroInvol, zeroInvol_coe]
  ring

/-! ## Bounds for `Re P_a(t - γ)` -/

/-- Under QRH(7/8), `|m_ρ|/(1/4 + γ²)` is summable (from C1: `Re(1/ρ) ≥ (1/32)/(1/4 + γ²)`). -/
lemma summable_order_div_qrh (hQ : QuasiRH (7 / 8)) (hC1 : Inputs.SumReInvZeros) :
    Summable fun ρ : NTZero ↦ |(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2) := by
  have h := hC1.summable.abs.mul_left 32
  refine Summable.of_nonneg_of_le (fun ρ ↦ by positivity) (fun ρ ↦ ?_) h
  have hb1 := le_re_of_quasiRH hQ ρ
  have hb2 := re_le_of_quasiRH hQ ρ
  have hre : (1 / (ρ : ℂ)).re = (ρ : ℂ).re / ((ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    ring
  rw [abs_mul, hre, abs_of_pos (by positivity : 0 < (ρ : ℂ).re / ((ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2))]
  have hm := abs_nonneg ((zetaOrder (ρ : ℂ) : ℝ))
  have key : 1 / (1 / 4 + (ρ : ℂ).im ^ 2) ≤
      32 * ((ρ : ℂ).re / ((ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2)) := by
    set y := (ρ : ℂ).im
    set β := (ρ : ℂ).re
    have hA : 1 / (1 / 4 + y ^ 2) ≤ 4 / (1 + y ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg y]
    have hB : 4 / (1 + y ^ 2) ≤ 32 * (β / (β ^ 2 + y ^ 2)) := by
      have hβ0 : 0 < β := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : 1 ≤ 8 * β := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg y), sq_nonneg y]
    exact hA.trans hB
  calc |(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2)
      = |(zetaOrder (ρ : ℂ) : ℝ)| * (1 / (1 / 4 + (ρ : ℂ).im ^ 2)) := by ring
    _ ≤ |(zetaOrder (ρ : ℂ) : ℝ)| * (32 * ((ρ : ℂ).re / ((ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2))) :=
        mul_le_mul_of_nonneg_left key hm
    _ = 32 * ((ρ : ℂ).re / ((ρ : ℂ).re ^ 2 + (ρ : ℂ).im ^ 2) * |(zetaOrder (ρ : ℂ) : ℝ)|) := by
        ring

/-- `Re P_a(t + i(ρ - 1/2))` in real terms: with `β' = Re ρ - 1/2` and `u = t - Im ρ`, it is
`((a - β')/((a - β')² + u²) + (a + β')/((a + β')² + u²))/2`. -/
lemma re_poissonC_zpt_eq {a t : ℝ} (ha : 3 / 8 < a) {ρ : ℂ} (hr1 : 1 / 8 ≤ ρ.re)
    (hr2 : ρ.re ≤ 7 / 8) :
    (poissonC a (zpt t ρ)).re =
      ((a - (ρ.re - 1 / 2)) / ((a - (ρ.re - 1 / 2)) ^ 2 + (t - ρ.im) ^ 2) +
        (a + (ρ.re - 1 / 2)) / ((a + (ρ.re - 1 / 2)) ^ 2 + (t - ρ.im) ^ 2)) / 2 := by
  rw [re_poissonC_zpt (ne_zero_of_re_pos' (re_sub_pos (t := t) ha hr2))
    (ne_zero_of_re_pos' (re_sub_one_sub_conj_pos (t := t) ha hr1))]
  congr 1
  have e1 : (1 / 2 + a + t * I : ℂ) - ρ = ((a - (ρ.re - 1 / 2) : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp; ring
    · simp
  have e2 : (1 / 2 + a + t * I : ℂ) - (1 - conj ρ) =
      ((a + (ρ.re - 1 / 2) : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp; ring
    · simp
  have hre : ∀ x y : ℝ, (1 / ((x : ℂ) + (y : ℂ) * I)).re = x / (x ^ 2 + y ^ 2) := by
    intro x y
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  rw [e1, e2, hre, hre]

lemma re_poissonC_zpt_nonneg {a t : ℝ} (ha : 3 / 8 < a) {ρ : ℂ} (hr1 : 1 / 8 ≤ ρ.re)
    (hr2 : ρ.re ≤ 7 / 8) : 0 ≤ (poissonC a (zpt t ρ)).re := by
  rw [re_poissonC_zpt_eq ha hr1 hr2]
  have h1 : 0 < a - (ρ.re - 1 / 2) := by linarith
  have h2 : 0 < a + (ρ.re - 1 / 2) := by linarith
  positivity

/-- For `3/8 < b ≤ a ≤ b'`, `Re P_a(t + i(ρ - 1/2)) ≤ (b' + 1) K/(1/4 + γ²)` with
`K = (2c² + 1/4 + 2t²)/c²`, `c = b - 3/8`. -/
lemma re_poissonC_zpt_le {a b b' t : ℝ} (hb : 3 / 8 < b) (hab : b ≤ a) (hab' : a ≤ b') {ρ : ℂ}
    (hr1 : 1 / 8 ≤ ρ.re) (hr2 : ρ.re ≤ 7 / 8) :
    (poissonC a (zpt t ρ)).re ≤
      (b' + 1) * ((2 * (b - 3 / 8) ^ 2 + 1 / 4 + 2 * t ^ 2) / (b - 3 / 8) ^ 2) /
        (1 / 4 + ρ.im ^ 2) := by
  have ha : 3 / 8 < a := hb.trans_le hab
  rw [re_poissonC_zpt_eq ha hr1 hr2]
  set c := b - 3 / 8 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hK := inv_shift_le hc0 (t := t) (γ := ρ.im)
  -- each term is at most `(b' + 1)/(c² + (t - γ)²)`
  have hterm : ∀ x : ℝ, c ≤ x → x ≤ b' + 1 →
      x / (x ^ 2 + (t - ρ.im) ^ 2) ≤ (b' + 1) * (1 / (c ^ 2 + (t - ρ.im) ^ 2)) := by
    intro x hx1 hx2
    have hx0 : 0 < x := hc0.trans_le hx1
    rw [div_le_iff₀ (by positivity)]
    have : c ^ 2 ≤ x ^ 2 := by nlinarith
    have hpos : 0 < c ^ 2 + (t - ρ.im) ^ 2 := by positivity
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith [sq_nonneg (t - ρ.im)]
  have h1 := hterm (a - (ρ.re - 1 / 2)) (by rw [hc]; linarith) (by linarith)
  have h2 := hterm (a + (ρ.re - 1 / 2)) (by rw [hc]; linarith) (by linarith)
  have hb'0 : 0 ≤ b' + 1 := by linarith
  calc ((a - (ρ.re - 1 / 2)) / ((a - (ρ.re - 1 / 2)) ^ 2 + (t - ρ.im) ^ 2) +
        (a + (ρ.re - 1 / 2)) / ((a + (ρ.re - 1 / 2)) ^ 2 + (t - ρ.im) ^ 2)) / 2
      ≤ (b' + 1) * (1 / (c ^ 2 + (t - ρ.im) ^ 2)) := by linarith
    _ ≤ (b' + 1) * ((2 * c ^ 2 + 1 / 4 + 2 * t ^ 2) / c ^ 2 / (1 / 4 + ρ.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hK hb'0
    _ = _ := by ring

/-! ## Step B: the integral over `a` -/

lemma continuousOn_re_poissonC {b b' : ℝ} {z : ℂ} (hz : ∀ a ∈ Icc b b', (a : ℂ) ^ 2 + z ^ 2 ≠ 0) :
    ContinuousOn (fun a : ℝ ↦ (poissonC a z).re) (Icc b b') := by
  unfold poissonC
  refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) hz)

lemma sq_add_zpt_ne_zero {a t : ℝ} (ha : 3 / 8 < a) {ρ : ℂ} (hr1 : 1 / 8 ≤ ρ.re)
    (hr2 : ρ.re ≤ 7 / 8) : (a : ℂ) ^ 2 + zpt t ρ ^ 2 ≠ 0 := by
  have hprod : (a : ℂ) ^ 2 + zpt t ρ ^ 2 = ((a : ℂ) + I * zpt t ρ) * ((a : ℂ) - I * zpt t ρ) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have e1 : (a : ℂ) + I * zpt t ρ = (1 / 2 + a + t * I : ℂ) - ρ := by
    simp only [zpt]
    ring_nf
    rw [Complex.I_sq]
    ring
  have e2 : (a : ℂ) - I * zpt t ρ = conj ((1 / 2 + a + t * I : ℂ) - (1 - conj ρ)) := by
    simp only [zpt, map_sub, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_conj, map_div₀, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hprod, e1, e2]
  exact mul_ne_zero (ne_zero_of_re_pos' (re_sub_pos ha hr2))
    ((map_ne_zero _).2 (ne_zero_of_re_pos' (re_sub_one_sub_conj_pos ha hr1)))

/-- **The integral over `a`.** Under QRH(7/8), for `3/8 < b ≤ b'` and `t ≠ 0`,
`∑_ρ m_ρ Re g(t - γ) = ∫_b^{b'} (Re W(1/2 + a + it) - (1/2) log π) da`. -/
lemma hasSum_gQ_integral (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros)
    (hQ : QuasiRH (7 / 8)) {b b' t : ℝ} (hb : 3 / 8 < b) (hbb' : b ≤ b') (ht : t ≠ 0) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gQ b b' (zpt t (ρ : ℂ)))
      (∫ a in b..b', ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2)) := by
  have hz : ∀ a : ℝ, (1 / 2 + a + t * I : ℂ) ≠ 1 := fun a h ↦ ht (by
    simpa using congrArg Complex.im h)
  set F : NTZero → ℝ → ℝ :=
    fun ρ a ↦ (zetaOrder (ρ : ℂ) : ℝ) * (poissonC a (zpt t (ρ : ℂ))).re with hF
  have hcont : ∀ ρ : NTZero, ContinuousOn (fun a : ℝ ↦ (poissonC a (zpt t (ρ : ℂ))).re)
      (Icc b b') := fun ρ ↦ continuousOn_re_poissonC fun a ha ↦
    sq_add_zpt_ne_zero (hb.trans_le ha.1) (le_re_of_quasiRH hQ ρ) (re_le_of_quasiRH hQ ρ)
  have hint : ∀ ρ, Integrable (F ρ) (volume.restrict (Set.Ioc b b')) := fun ρ ↦
    (((hcont ρ).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul _
  set K : ℝ := (b' + 1) * ((2 * (b - 3 / 8) ^ 2 + 1 / 4 + 2 * t ^ 2) / (b - 3 / 8) ^ 2)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ b' + 1 := by linarith
    positivity
  have hnorm : ∀ ρ : NTZero, ∫ a in Set.Ioc b b', ‖F ρ a‖ ≤
      (b' - b) * K * (|(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2)) := by
    intro ρ
    have hr1 := le_re_of_quasiRH hQ ρ
    have hr2 := re_le_of_quasiRH hQ ρ
    have hle : ∀ a ∈ Set.Ioc b b', ‖F ρ a‖ ≤
        K * (|(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2)) := by
      intro a ha
      have ha0 : 3 / 8 < a := hb.trans ha.1
      simp only [F, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (re_poissonC_zpt_nonneg ha0 hr1 hr2)]
      have := re_poissonC_zpt_le hb ha.1.le ha.2 hr1 hr2 (t := t)
      calc |(zetaOrder (ρ : ℂ) : ℝ)| * (poissonC a (zpt t ↑ρ)).re
          ≤ |(zetaOrder (ρ : ℂ) : ℝ)| * (K / (1 / 4 + (ρ : ℂ).im ^ 2)) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    calc ∫ a in Set.Ioc b b', ‖F ρ a‖
        ≤ ∫ a in Set.Ioc b b', K * (|(zetaOrder (ρ : ℂ) : ℝ)| / (1 / 4 + (ρ : ℂ).im ^ 2)) :=
          setIntegral_mono_on (hint ρ).norm (integrableOn_const (by simp))
            measurableSet_Ioc hle
      _ = _ := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hbb', smul_eq_mul]
          ring
  have hsum : Summable fun ρ : NTZero ↦ ∫ a in Set.Ioc b b', ‖F ρ a‖ :=
    Summable.of_nonneg_of_le (fun ρ ↦ integral_nonneg fun a ↦ norm_nonneg _) hnorm
      ((summable_order_div_qrh hQ hC1).mul_left _)
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  have h1 : ∀ ρ : NTZero, ∫ a in Set.Ioc b b', F ρ a =
      (zetaOrder (ρ : ℂ) : ℝ) * gQ b b' (zpt t (ρ : ℂ)) := by
    intro ρ
    simp only [F, gQ]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hbb']
  have h2 : ∫ a in Set.Ioc b b', ∑' ρ, F ρ a =
      ∫ a in b..b', ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2) := by
    rw [intervalIntegral.integral_of_le hbb']
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha ↦ ?_
    exact (hasSum_poissonC hH hC1 hQ (hb.trans ha.1) (hz a)).tsum_eq
  simp_rw [h1] at key
  rw [h2] at key
  exact key

/-! ## Step C: the antiderivative (as in `Identity24`, with `ζ ≠ 0` from QRH(7/8)) -/

lemma hasDerivAt_Phi24_of {t a : ℝ} (ha : 0 < a) (hz : (1 / 2 + a + t * I : ℂ) ≠ 1)
    (hζ0 : riemannZeta (1 / 2 + a + t * I) ≠ 0) :
    HasDerivAt (Phi24 t) ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2) a := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (1 / 2 + (y : ℂ) + t * I)) 1 a := by
    have h := ((hasDerivAt_id a).ofReal_comp.const_add (1 / 2 : ℂ)).add_const ((t : ℂ) * I)
    simpa using h
  have hζ := (differentiableAt_riemannZeta hz).hasDerivAt.comp a hlin
  have hwre : ((1 / 2 + a + t * I : ℂ) / 2 + 1).re = (1 / 2 + a) / 2 + 1 := by simp
  have hwpos : 0 < ((1 / 2 + a + t * I : ℂ) / 2 + 1).re := by rw [hwre]; linarith
  have hΓ := (Complex.differentiableAt_Gamma _ (gamma_ne_neg_nat hwpos)).hasDerivAt.comp a
    ((hlin.div_const 2).add_const 1)
  have hΓ0 : Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hwpos
  have h1 := hasDerivAt_log_norm hζ hζ0
  have h2 := hasDerivAt_log_norm (hlin.sub_const 1) (sub_ne_zero.2 hz)
  have h3 := hasDerivAt_log_norm hΓ hΓ0
  have key := ((h1.add h2).add h3).sub ((hasDerivAt_id a).mul_const (Real.log π / 2))
  refine key.congr_deriv ?_
  have e1 : deriv riemannZeta (1 / 2 + a + t * I) * 1 / riemannZeta (1 / 2 + a + t * I) =
      deriv riemannZeta (1 / 2 + a + t * I) / riemannZeta (1 / 2 + a + t * I) := by ring
  have e2 : deriv Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) * (1 / 2) /
      Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) =
      Complex.digamma ((1 / 2 + a + t * I) / 2 + 1) / 2 := by
    rw [Complex.digamma, logDeriv_apply]
    ring
  simp only [Function.comp_def] at e1 e2 ⊢
  rw [e1, e2]
  simp only [logDerivW, Complex.add_re, one_mul]
  ring

lemma continuousOn_logDerivW_of {b b' t : ℝ} (hb : 0 < b) (ht : t ≠ 0)
    (hζ0 : ∀ a ∈ Icc b b', riemannZeta (1 / 2 + a + t * I) ≠ 0) :
    ContinuousOn (fun a : ℝ ↦ (logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2)
      (Icc b b') := by
  have hz : ∀ a : ℝ, (1 / 2 + a + t * I : ℂ) ≠ 1 := fun a h ↦ ht (by
    simpa using congrArg Complex.im h)
  have hlin : Continuous fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ) := by fun_prop
  have hζd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz ↦
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hΓd : DifferentiableOn ℂ Complex.Gamma {w | 0 < w.re} := fun w hw ↦
    (Complex.differentiableAt_Gamma w (gamma_ne_neg_nat hw)).differentiableWithinAt
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmaps1 : Set.MapsTo (fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ)) (Set.Icc b b') {1}ᶜ :=
    fun a _ ↦ hz a
  have hmaps2 : Set.MapsTo (fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ) / 2 + 1) (Set.Icc b b')
      {w | 0 < w.re} := by
    intro a ha
    have : 0 < a := lt_of_lt_of_le hb ha.1
    show 0 < ((1 / 2 + a + t * I : ℂ) / 2 + 1).re
    simp
    linarith
  have hΓ0 : ∀ a ∈ Set.Icc b b', Complex.Gamma ((1 / 2 + a + t * I) / 2 + 1) ≠ 0 := fun a ha ↦
    Complex.Gamma_ne_zero_of_re_pos (hmaps2 ha)
  have c1 : ContinuousOn (fun a : ℝ ↦ deriv riemannZeta (1 / 2 + a + t * I) /
      riemannZeta (1 / 2 + a + t * I)) (Set.Icc b b') :=
    ((hζd.deriv isOpen_compl_singleton).continuousOn.comp hlin.continuousOn hmaps1).div
      (hζd.continuousOn.comp hlin.continuousOn hmaps1) hζ0
  have c2 : ContinuousOn (fun a : ℝ ↦ Complex.digamma ((1 / 2 + a + t * I) / 2 + 1) / 2)
      (Set.Icc b b') := by
    have hw : Continuous fun a : ℝ ↦ (1 / 2 + a + t * I : ℂ) / 2 + 1 := by fun_prop
    simp only [Complex.digamma, logDeriv_apply]
    exact (((hΓd.deriv hopen).continuousOn.comp hw.continuousOn hmaps2).div
      (hΓd.continuousOn.comp hw.continuousOn hmaps2) hΓ0).div_const 2
  have c3 : ContinuousOn (fun a : ℝ ↦ 1 / ((1 / 2 + a + t * I : ℂ) - 1)) (Set.Icc b b') :=
    continuousOn_const.div (by fun_prop) fun a _ ↦ sub_ne_zero.2 (hz a)
  exact (Complex.continuous_re.comp_continuousOn ((c1.add c2).add c3)).sub continuousOn_const

lemma integral_logDerivW_of {b b' t : ℝ} (hb : 0 < b) (hbb' : b ≤ b') (ht : t ≠ 0)
    (hζ0 : ∀ a ∈ Icc b b', riemannZeta (1 / 2 + a + t * I) ≠ 0) :
    ∫ a in b..b', ((logDerivW (1 / 2 + a + t * I)).re - Real.log π / 2) =
      Phi24 t b' - Phi24 t b := by
  have hz : ∀ a : ℝ, (1 / 2 + a + t * I : ℂ) ≠ 1 := fun a h ↦ ht (by
    simpa using congrArg Complex.im h)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a ha ↦ ?_)
    ((continuousOn_logDerivW_of hb ht hζ0).intervalIntegrable_of_Icc hbb')
  rw [Set.uIcc_of_le hbb'] at ha
  exact hasDerivAt_Phi24_of (lt_of_lt_of_le hb ha.1) (hz a) (hζ0 a ha)

/-! ## (2.4) under QRH(7/8) -/

/-- **Identity (2.4) under QRH(7/8).** For `3/8 < b < b'` and `t ≠ 0`, with `s = 1/2 + b + it` and
`s' = 1/2 + b' + it`, `∑_ρ m_ρ Re g(t - γ) = rhs24 b b' t`, the right side of (2.4), where
`Re g(z) = ∫_b^{b'} Re P_a(z) da` and `t - γ = t + i(ρ - 1/2)`. -/
theorem identity_2_4_qrh (hH : Inputs.ZetaPartialFractions) (hC1 : Inputs.SumReInvZeros)
    (hQ : QuasiRH (7 / 8)) {b b' t : ℝ} (hb : 3 / 8 < b) (hbb' : b < b') (ht : t ≠ 0) :
    HasSum (fun ρ : NTZero ↦ (zetaOrder (ρ : ℂ) : ℝ) * gQ b b' (zpt t (ρ : ℂ)))
      (rhs24 b b' t) := by
  have hb0 : 0 < b := by linarith
  have hζ : ∀ a : ℝ, 3 / 8 < a → riemannZeta (1 / 2 + a + t * I) ≠ 0 := fun a ha ↦
    hQ _ (by simp; linarith)
  have h := hasSum_gQ_integral hH hC1 hQ hb hbb'.le ht
  rw [integral_logDerivW_of hb0 hbb'.le ht fun a ha ↦ hζ a (hb.trans_le ha.1)] at h
  have hb' : 3 / 8 < b' := hb.trans hbb'
  have hv : rhs24 b b' t = Phi24 t b' - Phi24 t b := by
    have hne : ∀ a : ℝ, 3 / 8 < a →
        ‖riemannZeta (1 / 2 + a + t * I)‖ ≠ 0 ∧ ‖(1 / 2 + a + t * I : ℂ)‖ ≠ 0 ∧
          ‖(1 / 2 + a + t * I : ℂ) - 1‖ ≠ 0 ∧ ‖Complex.Gamma ((1 / 2 + a + t * I) / 2)‖ ≠ 0 := by
      intro a ha
      have hre : 0 < ((1 / 2 + a + t * I : ℂ) / 2).re := by simp; linarith
      refine ⟨norm_ne_zero_iff.2 (hζ a ha),
        norm_ne_zero_iff.2 fun h ↦ ?_, norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ht ?_),
        norm_ne_zero_iff.2 (Complex.Gamma_ne_zero_of_re_pos hre)⟩
      · have := congrArg Complex.re h
        simp at this
        linarith
      · simpa using congrArg Complex.im h
    obtain ⟨a1, a2, a3, a4⟩ := hne b hb
    obtain ⟨b1, b2, b3, b4⟩ := hne b' hb'
    rw [phi24_eq hb0, phi24_eq (hb0.trans hbb')]
    unfold rhs24
    rw [Real.log_div one_ne_zero a1, Real.log_div one_ne_zero b1, norm_mul, norm_mul,
      Real.log_div (mul_ne_zero a2 a3) (mul_ne_zero b2 b3), Real.log_mul a2 a3,
      Real.log_mul b2 b3, Real.log_div a4 b4, Real.log_one]
    ring
  rw [hv]
  exact h

end QRH

end MertensNote
