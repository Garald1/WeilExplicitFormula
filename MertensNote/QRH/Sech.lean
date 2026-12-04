/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MertensNote.Classical.Integrals

/-!
# The kernel `S_η` and its Fourier transform (`η = 3/8`)

The proof of Proposition 2.6 uses `S_η(y) = (2η)^{-1} sech(πy/2η)`, whose Fourier transform is
`1/cosh(2πηξ)`. Here `η = 3/8`, so `S_η(z) = (4/3)/cosh(4πz/3)` (`kerS`) and
`1/cosh(2πηξ) = 1/cosh(3πξ/4)` (`sechQ`).

* `tendsto_sec`: the partial fractions of the secant,
  `π/cos(πv) = lim_K ∑_{k<K} (-1)^k (1/(v + 1/2 + k) - 1/(v - 1/2 - k))`, from Mathlib's
  `cot_series_rep'` and `1/sin θ = cot(θ/2) - cot θ`. (The series converges only conditionally.)
* `tendsto_kerS`: hence `S_η(z) = (2/π) lim_K ∑_{k<K} (-1)^k P_{c_k}(z)`, `c_k = (2k + 1) η`, for
  `|Im z| < η`.
* `integral_sechQ_exp`: `∫ sech(3πξ/4) e^{-2πyξ} e^{2πiξx} dξ = S_η(x + iy)` for `|y| < η`: expand
  `sech(3πξ/4) = 2 ∑_k (-1)^k e^{-2πc_k|ξ|}` (dominated convergence for the partial sums) and
  integrate term by term (`integral_expNegAbs_shift`).
* `fourier_kerS`: the Fourier transform of `x ↦ S_η(x + iy)` is `ξ ↦ sech(3πξ/4) e^{-2πyξ}`, by
  Fourier inversion.
-/

open Real Complex MeasureTheory Set Filter Topology FourierTransform

noncomputable section

namespace MertensNote

namespace QRH

/-! ## The partial fractions of the secant -/

local notation "ℂ_ℤ" => Complex.integerComplement

/-- `cot(θ/2) - cot θ = 1/sin θ`. -/
lemma cot_half_sub_cot {θ : ℂ} (h1 : Complex.sin (θ / 2) ≠ 0) (h2 : Complex.cos (θ / 2) ≠ 0) :
    Complex.cot (θ / 2) - Complex.cot θ = 1 / Complex.sin θ := by
  have hθ : θ = 2 * (θ / 2) := by ring
  have hs : Complex.sin θ = 2 * Complex.sin (θ / 2) * Complex.cos (θ / 2) := by
    conv_lhs => rw [hθ]
    exact Complex.sin_two_mul _
  have hc : Complex.cos θ = 2 * Complex.cos (θ / 2) ^ 2 - 1 := by
    conv_lhs => rw [hθ]
    exact Complex.cos_two_mul _
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, hs, hc]
  field_simp
  ring

lemma half_mem_integerComplement {w : ℂ} (hw : w ∈ ℂ_ℤ) : w / 2 ∈ ℂ_ℤ := by
  intro ⟨n, hn⟩
  apply hw
  refine ⟨2 * n, ?_⟩
  push_cast
  rw [hn]
  ring

lemma hasSum_cotTerm {w : ℂ} (hw : w ∈ ℂ_ℤ) :
    HasSum (fun n : ℕ ↦ cotTerm w n) (π * Complex.cot (π * w) - 1 / w) := by
  rw [cot_series_rep' hw]
  exact (summable_cotTerm hw).hasSum

lemma cotTerm_half (w : ℂ) (j : ℕ) : cotTerm (w / 2) j = 2 * cotTerm w (2 * j + 1) := by
  simp only [cotTerm]
  push_cast
  rw [show w / 2 - (j + 1) = (w - (2 * j + 1 + 1)) / 2 by ring,
    show w / 2 + (j + 1) = (w + (2 * j + 1 + 1)) / 2 by ring, one_div_div, one_div_div]
  ring

/-- `π/sin(πw) - 1/w = ∑_{n ≥ 0} (-1)^{n+1} (1/(w - (n+1)) + 1/(w + (n+1)))`. -/
lemma hasSum_csc {w : ℂ} (hw : w ∈ ℂ_ℤ) (hsin : Complex.sin (π * w) ≠ 0)
    (hs2 : Complex.sin (π * w / 2) ≠ 0) (hc2 : Complex.cos (π * w / 2) ≠ 0) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * cotTerm w n) (π / Complex.sin (π * w) - 1 / w) := by
  have h1 := hasSum_cotTerm hw
  have h2 := hasSum_cotTerm (half_mem_integerComplement hw)
  simp_rw [cotTerm_half] at h2
  have hodd : HasSum (fun j : ℕ ↦ cotTerm w (2 * j + 1))
      ((π * Complex.cot (π * (w / 2)) - 1 / (w / 2)) / 2) := by
    have := h2.div_const 2
    simpa [mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] using this
  have hevS : Summable fun j : ℕ ↦ cotTerm w (2 * j) :=
    h1.summable.comp_injective (fun a b h ↦ by simpa using h)
  have hev : HasSum (fun j : ℕ ↦ cotTerm w (2 * j))
      ((π * Complex.cot (π * w) - 1 / w) -
        (π * Complex.cot (π * (w / 2)) - 1 / (w / 2)) / 2) := by
    have htot := hevS.hasSum.even_add_odd hodd
    have := htot.unique h1
    rw [← this]
    simpa using hevS.hasSum
  set f : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * cotTerm w n with hf
  have he : HasSum (fun k ↦ f (2 * k)) (-((π * Complex.cot (π * w) - 1 / w) -
      (π * Complex.cot (π * (w / 2)) - 1 / (w / 2)) / 2)) := by
    refine hev.neg.congr_fun fun k ↦ ?_
    have : (-1 : ℂ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    simp only [hf, this, neg_one_mul]
  have ho : HasSum (fun k ↦ f (2 * k + 1))
      ((π * Complex.cot (π * (w / 2)) - 1 / (w / 2)) / 2) := by
    refine hodd.congr_fun fun k ↦ ?_
    have : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    simp only [hf, this, one_mul]
  have hall := he.even_add_odd ho
  convert hall using 1
  have htrig := cot_half_sub_cot (θ := π * w) (by rwa [show (π : ℂ) * w / 2 = π * w / 2 by ring])
    (by rwa [show (π : ℂ) * w / 2 = π * w / 2 by ring])
  rw [show (π : ℂ) * (w / 2) = π * w / 2 by ring]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw ⟨0, by simp⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [div_eq_mul_one_div (π : ℂ), ← htrig]
  field_simp
  ring


lemma sin_cos_half_ne_zero {w : ℂ} (hw : w ∈ ℂ_ℤ) :
    Complex.sin (π * w) ≠ 0 ∧ Complex.sin (π * w / 2) ≠ 0 ∧ Complex.cos (π * w / 2) ≠ 0 := by
  have hs : Complex.sin (π * w) ≠ 0 := sin_pi_mul_ne_zero hw
  have h2 : Complex.sin (π * w) = 2 * Complex.sin (π * w / 2) * Complex.cos (π * w / 2) := by
    rw [← Complex.sin_two_mul]
    ring_nf
  refine ⟨hs, fun h ↦ hs (by rw [h2, h]; ring), fun h ↦ hs (by rw [h2, h]; ring)⟩

/-- The partial sums of the secant series, against those of `hasSum_csc` (`w = v + 1/2`). -/
lemma sec_partial_eq (w : ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (-1 : ℂ) ^ k * (1 / (w + k) - 1 / (w - 1 - k)) =
      (1 / w + ∑ n ∈ Finset.range K, (-1 : ℂ) ^ (n + 1) * cotTerm w n) - (-1 : ℂ) ^ K / (w + K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [cotTerm]
    push_cast
    rw [show w - 1 - (K : ℂ) = w - ((K : ℂ) + 1) by ring]
    ring

lemma tendsto_neg_one_pow_div {w : ℂ} :
    Tendsto (fun K : ℕ ↦ (-1 : ℂ) ^ K / (w + K)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : ∀ K : ℕ, ‖(-1 : ℂ) ^ K / (w + K)‖ = 1 / ‖w + K‖ := by
    intro K
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
  simp_rw [h]
  refine tendsto_const_nhds.div_atTop ?_
  refine tendsto_atTop_mono (fun K : ℕ ↦ ?_) (tendsto_atTop_add_const_left atTop w.re
    tendsto_natCast_atTop_atTop)
  calc w.re + (K : ℝ) = (w + K).re := by simp
    _ ≤ ‖w + K‖ := Complex.re_le_norm _

/-- **The partial fractions of the secant**:
`π/cos(πv) = lim_K ∑_{k<K} (-1)^k (1/(v + 1/2 + k) - 1/(v - 1/2 - k))`, for `v + 1/2 ∉ ℤ`. -/
lemma tendsto_sec {v : ℂ} (hv : v + 1 / 2 ∈ ℂ_ℤ) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        (-1 : ℂ) ^ k * (1 / (v + 1 / 2 + k) - 1 / (v - 1 / 2 - k))) atTop
      (𝓝 (π / Complex.cos (π * v))) := by
  obtain ⟨h1, h2, h3⟩ := sin_cos_half_ne_zero hv
  have hc := (hasSum_csc hv h1 h2 h3).tendsto_sum_nat
  have hcos : Complex.cos (π * v) = Complex.sin (π * (v + 1 / 2)) := by
    rw [mul_add, show (π : ℂ) * (1 / 2) = π / 2 by ring, Complex.sin_add_pi_div_two]
  have e : ∀ K : ℕ, ∑ k ∈ Finset.range K, (-1 : ℂ) ^ k * (1 / (v + 1 / 2 + k) - 1 / (v - 1 / 2 - k)) =
      (1 / (v + 1 / 2) + ∑ n ∈ Finset.range K, (-1 : ℂ) ^ (n + 1) * cotTerm (v + 1 / 2) n) -
        (-1 : ℂ) ^ K / (v + 1 / 2 + K) := by
    intro K
    rw [← sec_partial_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show v + 1 / 2 - 1 - (k : ℂ) = v - 1 / 2 - k by ring]
  rw [show (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        (-1 : ℂ) ^ k * (1 / (v + 1 / 2 + k) - 1 / (v - 1 / 2 - k))) = fun K : ℕ ↦
      (1 / (v + 1 / 2) + ∑ n ∈ Finset.range K, (-1 : ℂ) ^ (n + 1) * cotTerm (v + 1 / 2) n) -
        (-1 : ℂ) ^ K / (v + 1 / 2 + K) from funext e]
  rw [hcos, show (π : ℂ) / Complex.sin (π * (v + 1 / 2)) =
    (1 / (v + 1 / 2) + (π / Complex.sin (π * (v + 1 / 2)) - 1 / (v + 1 / 2))) - 0 by ring]
  exact (tendsto_const_nhds.add hc).sub tendsto_neg_one_pow_div

/-! ## The kernel -/

/-- `S_η(z) = (4/3)/cosh(4πz/3)`, `η = 3/8`. -/
def kerS (z : ℂ) : ℂ := (4 / 3 : ℂ) / Complex.cosh (4 * π / 3 * z)

/-- `c_k = (2k + 1) η`, `η = 3/8`. -/
def cK (k : ℕ) : ℝ := 3 / 8 * (2 * k + 1)

lemma cK_pos (k : ℕ) : 0 < cK k := by unfold cK; positivity

lemma three_eighths_le_cK (k : ℕ) : 3 / 8 ≤ cK k := by
  unfold cK
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma sq_add_ne_zero_of_im {c : ℝ} {z : ℂ} (hz : |z.im| < c) : (c : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
  intro h
  have hf : (z - c * I) * (z + c * I) = 0 := by
    have : (z - c * I) * (z + c * I) = (c : ℂ) ^ 2 + z ^ 2 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [this, h]
  rcases mul_eq_zero.1 hf with h0 | h0
  · have := congrArg Complex.im h0
    simp at this
    rw [show z.im = c by linarith] at hz
    exact lt_irrefl _ ((le_abs_self c).trans_lt hz)
  · have := congrArg Complex.im h0
    simp at this
    rw [show z.im = -c by linarith, abs_neg] at hz
    exact lt_irrefl _ ((le_abs_self c).trans_lt hz)

lemma mem_integerComplement_of_im {z : ℂ} (hz : |z.im| < 3 / 8) :
    I * (4 * z / 3) + 1 / 2 ∈ ℂ_ℤ := by
  rintro ⟨n, hn⟩
  have h := congrArg Complex.re hn
  simp at h
  -- `Re(I · 4z/3) = -(4/3) z.im`
  have h' : -(4 * z.im / 3) + 1 / 2 = n := by linarith
  have hlt := abs_lt.1 hz
  have hn1 : (n : ℝ) < 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : n < 1 := by exact_mod_cast hn1
  have h0 : 0 < n := by exact_mod_cast hn0
  omega

lemma one_div_add_sub_one_div {A B : ℂ} (h1 : A + B ≠ 0) (h2 : A - B ≠ 0) :
    1 / (A + B) - 1 / (A - B) = -2 * B / (A ^ 2 - B ^ 2) := by
  have h3 : A ^ 2 - B ^ 2 ≠ 0 := by
    rw [show A ^ 2 - B ^ 2 = (A + B) * (A - B) by ring]
    exact mul_ne_zero h1 h2
  field_simp
  ring

lemma sec_term_eq {z : ℂ} (hz : |z.im| < 3 / 8) (k : ℕ) :
    1 / (I * (4 * z / 3) + 1 / 2 + k) - 1 / (I * (4 * z / 3) - 1 / 2 - k) =
      3 / 2 * ((cK k : ℂ) / ((cK k : ℂ) ^ 2 + z ^ 2)) := by
  have hne := sq_add_ne_zero_of_im (c := cK k) (hz.trans_le (three_eighths_le_cK k))
  have hA2 : (I * (4 * z / 3)) ^ 2 = -(16 / 9) * z ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcK : (cK k : ℂ) = 3 / 4 * ((k : ℂ) + 1 / 2) := by
    simp only [cK]
    push_cast
    ring
  have hprod : (I * (4 * z / 3)) ^ 2 - ((k : ℂ) + 1 / 2) ^ 2 =
      -(16 / 9) * ((cK k : ℂ) ^ 2 + z ^ 2) := by
    rw [hA2, hcK]
    ring
  have hP : (I * (4 * z / 3)) ^ 2 - ((k : ℂ) + 1 / 2) ^ 2 ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (by norm_num) hne
  have h1 : I * (4 * z / 3) + ((k : ℂ) + 1 / 2) ≠ 0 := by
    intro h0
    apply hP
    rw [show (I * (4 * z / 3)) ^ 2 - ((k : ℂ) + 1 / 2) ^ 2 =
      (I * (4 * z / 3) + ((k : ℂ) + 1 / 2)) * (I * (4 * z / 3) - ((k : ℂ) + 1 / 2)) by ring, h0,
      zero_mul]
  have h2 : I * (4 * z / 3) - ((k : ℂ) + 1 / 2) ≠ 0 := by
    intro h0
    apply hP
    rw [show (I * (4 * z / 3)) ^ 2 - ((k : ℂ) + 1 / 2) ^ 2 =
      (I * (4 * z / 3) + ((k : ℂ) + 1 / 2)) * (I * (4 * z / 3) - ((k : ℂ) + 1 / 2)) by ring, h0,
      mul_zero]
  rw [show I * (4 * z / 3) + 1 / 2 + k = I * (4 * z / 3) + ((k : ℂ) + 1 / 2) by ring,
    show I * (4 * z / 3) - 1 / 2 - k = I * (4 * z / 3) - ((k : ℂ) + 1 / 2) by ring,
    one_div_add_sub_one_div h1 h2, hprod, hcK]
  rw [hcK] at hne
  field_simp
  ring

/-- **`S_η` as an alternating sum of Poisson kernels**:
`S_η(z) = (2/π) lim_K ∑_{k<K} (-1)^k c_k/(c_k² + z²)` for `|Im z| < η`. -/
lemma tendsto_kerS {z : ℂ} (hz : |z.im| < 3 / 8) :
    Tendsto (fun K : ℕ ↦ (2 / π : ℂ) * ∑ k ∈ Finset.range K,
        (-1 : ℂ) ^ k * ((cK k : ℂ) / ((cK k : ℂ) ^ 2 + z ^ 2))) atTop (𝓝 (kerS z)) := by
  have h := (tendsto_sec (mem_integerComplement_of_im hz)).const_mul (4 / (3 * π) : ℂ)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hcos : Complex.cos (π * (I * (4 * z / 3))) = Complex.cosh (4 * π / 3 * z) := by
    rw [show (π : ℂ) * (I * (4 * z / 3)) = (4 * π / 3 * z) * I by ring, Complex.cos_mul_I]
  rw [hcos] at h
  have hlim : (4 / (3 * π) : ℂ) * (π / Complex.cosh (4 * π / 3 * z)) = kerS z := by
    unfold kerS
    field_simp
  rw [hlim] at h
  refine h.congr fun K ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sec_term_eq hz k]
  field_simp
  ring


/-! ## The Fourier integral of `sech(3πξ/4) e^{-2πyξ}` -/

/-- `sech(2πηξ) = 1/cosh(3πξ/4)`, `η = 3/8`. -/
def sechQ (ξ : ℝ) : ℝ := 1 / Real.cosh (3 * π / 4 * ξ)

/-- One term: `∫ e^{-2πc|ξ|} e^{-2πyξ} e^{2πiξx} dξ = (1/π) c/(c² + (x + iy)²)` for `|y| < c`. -/
lemma integral_expNegAbs_shift {c y : ℝ} (hc : |y| < c) (x : ℝ) :
    ∫ ξ : ℝ, ((Real.exp (-2 * π * c * |ξ|) * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ξ * x) =
      1 / π * ((c : ℂ) / ((c : ℂ) ^ 2 + (x + y * I) ^ 2)) := by
  have hy := abs_lt.1 hc
  have hc0 : 0 < c := lt_of_le_of_lt (abs_nonneg y) hc
  have hπ := Real.pi_pos
  set g : ℝ → ℂ := fun ξ ↦ ((Real.exp (-2 * π * c * |ξ|) * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
    Complex.exp (2 * π * I * ξ * x) with hg
  -- the two half-lines
  set kp : ℂ := -(2 * π : ℂ) * (c + y - x * I) with hkp
  set km : ℂ := -(2 * π : ℂ) * (c - y + x * I) with hkm
  have hkp_re : kp.re < 0 := by
    have : kp.re = -(2 * π * (c + y)) := by simp [hkp]
    rw [this]; nlinarith
  have hkm_re : km.re < 0 := by
    have : km.re = -(2 * π * (c - y)) := by simp [hkm]
    rw [this]; nlinarith
  have hpos : ∀ ξ : ℝ, 0 < ξ → g ξ = Complex.exp (kp * ξ) := by
    intro ξ hξ
    simp only [hg, hkp, abs_of_pos hξ]
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hneg : ∀ ξ : ℝ, 0 < ξ → g (-ξ) = Complex.exp (km * ξ) := by
    intro ξ hξ
    simp only [hg, hkm, abs_neg, abs_of_pos hξ]
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hint : Integrable g := by
    have hb : Integrable fun ξ : ℝ ↦ Real.exp (-2 * π * (c - |y|) * |ξ|) := by
      have := (Inputs.integrable_expNegAbs (a := c - |y|) (by linarith)).re
      refine this.congr (Eventually.of_forall fun ξ ↦ ?_)
      exact Complex.ofReal_re _
    have hgc : Continuous g := by simp only [hg]; fun_prop
    refine hb.mono' hgc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    simp only [hg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Complex.norm_exp]
    have hre : (2 * π * I * ξ * x : ℂ).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : -(2 * π * y * ξ) ≤ 2 * π * |y| * |ξ| := by
      have := neg_abs_le (y * ξ)
      rw [abs_mul] at this
      nlinarith
    nlinarith [abs_nonneg ξ]
  have hIoi : ∫ ξ in Ioi (0 : ℝ), g ξ = -1 / kp := by
    have h := integral_exp_mul_complex_Ioi hkp_re 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ hpos ξ hξ
  have hIic : ∫ ξ in Iic (0 : ℝ), g ξ = -1 / km := by
    have h := integral_exp_mul_complex_Ioi hkm_re 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [← neg_zero, ← integral_comp_neg_Ioi, ← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ hneg ξ hξ
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, hIoi, hIic]
  have hkp0 : kp ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hkp_re; exact lt_irrefl 0 hkp_re
  have hkm0 : km ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hkm_re; exact lt_irrefl 0 hkm_re
  have hne := sq_add_ne_zero_of_im (c := c) (z := x + y * I) (by simpa using hc)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hp' : (c : ℂ) + y - x * I ≠ 0 := fun h ↦ hkp0 (by rw [hkp, h, mul_zero])
  have hm' : (c : ℂ) - y + x * I ≠ 0 := fun h ↦ hkm0 (by rw [hkm, h, mul_zero])
  have hprod : ((c : ℂ) + y - x * I) * ((c : ℂ) - y + x * I) = (c : ℂ) ^ 2 + (x + y * I) ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hkp, hkm, ← hprod]
  field_simp
  ring

/-- `|2 ∑_{k<K} (-1)^k q^{2k+1}| ≤ 4q` and the limit `2q/(1 + q²)`, for `0 ≤ q < 1`. -/
lemma geom_alt_partial {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    2 * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * q ^ (2 * k + 1) =
      2 * q * (1 - (-q ^ 2) ^ K) / (1 + q ^ 2) := by
  have h : ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * q ^ (2 * k + 1) =
      q * ∑ k ∈ Finset.range K, (-q ^ 2) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_pow, pow_succ, pow_mul]
    ring
  have hgeom := geom_sum_eq (x := -q ^ 2) (by nlinarith) K
  have h1 : (1 : ℝ) + q ^ 2 ≠ 0 := by positivity
  have h2 : -q ^ 2 - 1 ≠ 0 := by nlinarith
  have hg' : ((-q ^ 2) ^ K - 1) / (-q ^ 2 - 1) = (1 - (-q ^ 2) ^ K) / (1 + q ^ 2) := by
    rw [div_eq_div_iff h2 h1]
    ring
  rw [h, hgeom, hg']
  ring

lemma sechQ_eq (ξ : ℝ) :
    sechQ ξ = 2 * Real.exp (-(3 * π / 4) * |ξ|) / (1 + Real.exp (-(3 * π / 4) * |ξ|) ^ 2) := by
  unfold sechQ
  have hu : Real.cosh (3 * π / 4 * ξ) =
      (Real.exp (3 * π / 4 * |ξ|) + Real.exp (-(3 * π / 4) * |ξ|)) / 2 := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π / 4), Real.cosh_eq,
      neg_mul]
  have hE : Real.exp (3 * π / 4 * |ξ|) = 1 / Real.exp (-(3 * π / 4) * |ξ|) := by
    rw [neg_mul, Real.exp_neg, one_div, inv_inv]
  have he := Real.exp_pos (-(3 * π / 4) * |ξ|)
  rw [hu, hE]
  field_simp

lemma exp_cK (k : ℕ) (ξ : ℝ) :
    Real.exp (-2 * π * cK k * |ξ|) = Real.exp (-(3 * π / 4) * |ξ|) ^ (2 * k + 1) := by
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [cK]
  push_cast
  ring

lemma sechQ_pos (ξ : ℝ) : 0 < sechQ ξ := by
  unfold sechQ
  exact div_pos one_pos (Real.cosh_pos _)

lemma sechQ_le_one (ξ : ℝ) : sechQ ξ ≤ 1 := by
  unfold sechQ
  rw [div_le_one (Real.cosh_pos _)]
  exact Real.one_le_cosh _

lemma continuous_sechQ : Continuous sechQ := by
  unfold sechQ
  exact continuous_const.div (by fun_prop) fun ξ ↦ (Real.cosh_pos _).ne'

/-- **The inverse Fourier transform of `sech(3πξ/4) e^{-2πyξ}`** is `S_η(x + iy)`, for `|y| < η`. -/
lemma integral_sechQ_exp {y : ℝ} (hy : |y| < 3 / 8) (x : ℝ) :
    ∫ ξ : ℝ, ((sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * x) =
      kerS (x + y * I) := by
  have hπ := Real.pi_pos
  set F : ℕ → ℝ → ℂ := fun K ξ ↦ ∑ k ∈ Finset.range K, (2 * (-1 : ℂ) ^ k) *
    (((Real.exp (-2 * π * cK k * |ξ|) * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
      Complex.exp (2 * π * I * ξ * x)) with hF
  set f : ℝ → ℂ := fun ξ ↦ ((sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
    Complex.exp (2 * π * I * ξ * x) with hf
  -- the integrals of the partial sums
  have hint1 : ∀ k : ℕ, Integrable fun ξ : ℝ ↦
      ((Real.exp (-2 * π * cK k * |ξ|) * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * ξ * x) := by
    intro k
    by_contra h
    have := integral_undef h
    rw [integral_expNegAbs_shift (hy.trans_le (three_eighths_le_cK k))] at this
    have hne := sq_add_ne_zero_of_im (c := cK k) (z := x + y * I)
      (by simpa using hy.trans_le (three_eighths_le_cK k))
    have hc := cK_pos k
    have : (cK k : ℂ) / ((cK k : ℂ) ^ 2 + (x + y * I) ^ 2) = 0 := by
      have hpi : (1 / π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      exact (mul_eq_zero.1 this).resolve_left hpi
    rw [div_eq_zero_iff] at this
    rcases this with h0 | h0
    · exact (ofReal_ne_zero.2 hc.ne') h0
    · exact hne h0
  have hIF : ∀ K, ∫ ξ, F K ξ = (2 / π : ℂ) * ∑ k ∈ Finset.range K,
      (-1 : ℂ) ^ k * ((cK k : ℂ) / ((cK k : ℂ) ^ 2 + (x + y * I) ^ 2)) := by
    intro K
    rw [hF, integral_finsetSum _ fun k _ ↦ (hint1 k).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_expNegAbs_shift (hy.trans_le (three_eighths_le_cK k))]
    ring
  -- dominated convergence
  have hbound : Integrable fun ξ : ℝ ↦ 4 * Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) := by
    have := (Inputs.integrable_expNegAbs (a := 3 / 8 - |y|) (by linarith)).re
    refine (this.const_mul 4).congr (Eventually.of_forall fun ξ ↦ ?_)
    show 4 * (((Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) : ℝ) : ℂ)).re = _
    rw [Complex.ofReal_re]
  have hFK : ∀ K ξ, F K ξ = ((2 * ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k *
      Real.exp (-(3 * π / 4) * |ξ|) ^ (2 * k + 1) : ℝ) : ℂ) *
        ((Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * x) := by
    intro K ξ
    simp only [hF, exp_cK]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hq : ∀ ξ : ℝ, 0 ≤ Real.exp (-(3 * π / 4) * |ξ|) ∧ Real.exp (-(3 * π / 4) * |ξ|) ≤ 1 := by
    intro ξ
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have := abs_nonneg ξ
    nlinarith
  have hdom : ∀ K, ∀ᵐ ξ ∂volume, ‖F K ξ‖ ≤ 4 * Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) := by
    intro K
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have hq1 : Real.exp (-(3 * π / 4) * |ξ|) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := abs_pos.2 hξ
      nlinarith
    obtain ⟨hq0, -⟩ := hq ξ
    set q := Real.exp (-(3 * π / 4) * |ξ|) with hqdef
    rw [hFK, geom_alt_partial hq0 hq1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_exp]
    have hre : (2 * π * I * ξ * x : ℂ).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 : |2 * q * (1 - (-q ^ 2) ^ K) / (1 + q ^ 2)| ≤ 4 * q := by
      have hq2 : |(-q ^ 2) ^ K| ≤ 1 := by
        rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (by nlinarith)
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + q ^ 2), div_le_iff₀ (by positivity),
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * q)]
      have h2 : |1 - (-q ^ 2) ^ K| ≤ 2 := by
        calc |1 - (-q ^ 2) ^ K| ≤ |(1 : ℝ)| + |(-q ^ 2) ^ K| := abs_sub _ _
          _ ≤ 2 := by rw [abs_one]; linarith
      nlinarith [sq_nonneg q]
    have h2 : Real.exp (-2 * π * y * ξ) * q = Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) *
        Real.exp (-2 * π * y * ξ - 2 * π * |y| * |ξ|) := by
      rw [hqdef, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (-2 * π * y * ξ - 2 * π * |y| * |ξ|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := neg_abs_le (y * ξ)
      rw [abs_mul] at this
      nlinarith
    calc |2 * q * (1 - (-q ^ 2) ^ K) / (1 + q ^ 2)| * Real.exp (-2 * π * y * ξ)
        ≤ 4 * q * Real.exp (-2 * π * y * ξ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 4 * (Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) *
            Real.exp (-2 * π * y * ξ - 2 * π * |y| * |ξ|)) := by rw [← h2]; ring
      _ ≤ 4 * Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) := by
          have := Real.exp_pos (-2 * π * (3 / 8 - |y|) * |ξ|)
          nlinarith
  have hlim : ∀ᵐ ξ ∂volume, Tendsto (fun K ↦ F K ξ) atTop (𝓝 (f ξ)) := by
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    have hq1 : Real.exp (-(3 * π / 4) * |ξ|) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := abs_pos.2 hξ
      nlinarith
    obtain ⟨hq0, -⟩ := hq ξ
    simp_rw [hFK, geom_alt_partial hq0 hq1]
    have hpow : Tendsto (fun K : ℕ ↦ (-Real.exp (-(3 * π / 4) * |ξ|) ^ 2) ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        nlinarith)
    have hreal : Tendsto (fun K : ℕ ↦ 2 * Real.exp (-(3 * π / 4) * |ξ|) *
        (1 - (-Real.exp (-(3 * π / 4) * |ξ|) ^ 2) ^ K) / (1 + Real.exp (-(3 * π / 4) * |ξ|) ^ 2))
        atTop (𝓝 (sechQ ξ)) := by
      rw [sechQ_eq]
      have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul
        (2 * Real.exp (-(3 * π / 4) * |ξ|))).div_const (1 + Real.exp (-(3 * π / 4) * |ξ|) ^ 2)
      simpa using this
    have hc := ((Complex.continuous_ofReal.tendsto _).comp hreal).mul_const
      (((Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) * Complex.exp (2 * π * I * ξ * x))
    simp only [hf]
    convert hc using 1
    · funext K
      simp only [Function.comp]
      ring
    · push_cast
      ring_nf
  have hmeas : ∀ K, AEStronglyMeasurable (F K) volume := fun K ↦
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ((hint1 k).const_mul _).aestronglyMeasurable)
  have hconv := tendsto_integral_of_dominated_convergence _ hmeas hbound hdom hlim
  simp_rw [hIF] at hconv
  exact tendsto_nhds_unique hconv (tendsto_kerS (z := x + y * I) (by simpa using hy))


/-! ## The Fourier transform of `x ↦ S_η(x + iy)` -/

lemma cosh_add_mul_I_re (a b : ℝ) :
    (Complex.cosh ((a : ℂ) + b * I)).re = Real.cosh a * Real.cos b := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]

/-- `|cosh(a + ib)| ≥ cosh(a) cos(b)`. -/
lemma cosh_mul_cos_le_norm (a b : ℝ) : Real.cosh a * Real.cos b ≤ ‖Complex.cosh ((a : ℂ) + b * I)‖ := by
  rw [← cosh_add_mul_I_re]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

lemma kerS_add (x y : ℝ) :
    kerS (x + y * I) = (4 / 3 : ℂ) / Complex.cosh (((4 * π / 3 * x : ℝ) : ℂ) + (4 * π / 3 * y : ℝ) * I) := by
  unfold kerS
  congr 2
  push_cast
  ring

lemma cos_pos_of_abs_lt {y : ℝ} (hy : |y| < 3 / 8) : 0 < Real.cos (4 * π / 3 * y) := by
  have hπ := Real.pi_pos
  apply Real.cos_pos_of_mem_Ioo
  have := abs_lt.1 hy
  constructor <;> nlinarith

lemma one_div_cosh_le (u : ℝ) : 1 / Real.cosh u ≤ 2 * Real.exp (-|u|) := by
  rw [← Real.cosh_abs, Real.cosh_eq, div_le_iff₀ (by positivity)]
  have h1 : Real.exp (-|u|) * Real.exp |u| = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.exp_pos (-|u|)
  have h3 := Real.exp_pos (-(|u|))
  nlinarith

/-- `|S_η(x + iy)| ≤ (8/3) e^{-(4π/3)|x|}/cos(4πy/3)` for `|y| < η`. -/
lemma norm_kerS_le {y : ℝ} (hy : |y| < 3 / 8) (x : ℝ) :
    ‖kerS (x + y * I)‖ ≤ 8 / 3 / Real.cos (4 * π / 3 * y) * Real.exp (-2 * π * (2 / 3) * |x|) := by
  have hc := cos_pos_of_abs_lt hy
  have hch := Real.cosh_pos (4 * π / 3 * x)
  rw [kerS_add, norm_div]
  have hlow := cosh_mul_cos_le_norm (4 * π / 3 * x) (4 * π / 3 * y)
  have hpos : 0 < Real.cosh (4 * π / 3 * x) * Real.cos (4 * π / 3 * y) := mul_pos hch hc
  calc ‖(4 / 3 : ℂ)‖ / ‖Complex.cosh (((4 * π / 3 * x : ℝ) : ℂ) + (4 * π / 3 * y : ℝ) * I)‖
      ≤ 4 / 3 / (Real.cosh (4 * π / 3 * x) * Real.cos (4 * π / 3 * y)) := by
        rw [show ‖(4 / 3 : ℂ)‖ = 4 / 3 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) hpos hlow
    _ = 4 / 3 / Real.cos (4 * π / 3 * y) * (1 / Real.cosh (4 * π / 3 * x)) := by
        field_simp
    _ ≤ 4 / 3 / Real.cos (4 * π / 3 * y) * (2 * Real.exp (-|4 * π / 3 * x|)) :=
        mul_le_mul_of_nonneg_left (one_div_cosh_le _) (by positivity)
    _ = _ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π / 3)]
        ring_nf

lemma continuous_kerS_line {y : ℝ} (hy : |y| < 3 / 8) : Continuous fun x : ℝ ↦ kerS (x + y * I) := by
  have hne : ∀ x : ℝ, Complex.cosh (4 * π / 3 * ((x : ℂ) + y * I)) ≠ 0 := by
    intro x h
    have := cosh_mul_cos_le_norm (4 * π / 3 * x) (4 * π / 3 * y)
    have hpos := mul_pos (Real.cosh_pos (4 * π / 3 * x)) (cos_pos_of_abs_lt hy)
    have e : Complex.cosh (((4 * π / 3 * x : ℝ) : ℂ) + (4 * π / 3 * y : ℝ) * I) =
        Complex.cosh (4 * π / 3 * ((x : ℂ) + y * I)) := by congr 1; push_cast; ring
    rw [e, h, norm_zero] at this
    linarith
  unfold kerS
  exact continuous_const.div (by fun_prop) hne

lemma integrable_kerS_line {y : ℝ} (hy : |y| < 3 / 8) : Integrable fun x : ℝ ↦ kerS (x + y * I) := by
  have hb : Integrable fun x : ℝ ↦ 8 / 3 / Real.cos (4 * π / 3 * y) * Real.exp (-2 * π * (2 / 3) * |x|) := by
    have := (Inputs.integrable_expNegAbs (a := 2 / 3) (by norm_num)).re
    refine (this.const_mul (8 / 3 / Real.cos (4 * π / 3 * y))).congr
      (Eventually.of_forall fun x ↦ ?_)
    show _ * (((Real.exp (-2 * π * (2 / 3) * |x|) : ℝ) : ℂ)).re = _
    rw [Complex.ofReal_re]
  exact hb.mono' (continuous_kerS_line hy).aestronglyMeasurable
    (Eventually.of_forall (norm_kerS_le hy))

/-- **The Fourier transform of `x ↦ S_η(x + iy)`** is `sech(3πξ/4) e^{-2πyξ}`, for `|y| < η`. -/
lemma fourier_kerS {y : ℝ} (hy : |y| < 3 / 8) (ξ : ℝ) :
    ∫ x : ℝ, kerS (x + y * I) * Complex.exp (-2 * π * I * x * ξ) =
      ((sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun ξ ↦ ((sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) with hg
  have hπ := Real.pi_pos
  have hinv : 𝓕⁻ g = fun x : ℝ ↦ kerS (x + y * I) := by
    funext x
    rw [fourierInv_eq', ← integral_sechQ_exp hy x]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [hg, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 1
    push_cast
    ring_nf
  have hgc : Continuous g := by
    simp only [hg]
    exact Complex.continuous_ofReal.comp (continuous_sechQ.mul (by fun_prop))
  have hgi : Integrable g := by
    have hb : Integrable fun ξ : ℝ ↦ Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) * 2 := by
      have := (Inputs.integrable_expNegAbs (a := 3 / 8 - |y|) (by linarith)).re
      refine (this.mul_const 2).congr (Eventually.of_forall fun x ↦ ?_)
      show (((Real.exp (-2 * π * (3 / 8 - |y|) * |x|) : ℝ) : ℂ)).re * 2 = _
      rw [Complex.ofReal_re]
    refine hb.mono' hgc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    simp only [hg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (mul_pos (sechQ_pos ξ) (Real.exp_pos _)), sechQ_eq]
    set E := Real.exp (-(3 * π / 4) * |ξ|) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have h1 : 2 * E / (1 + E ^ 2) ≤ 2 * E := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg E]
    have h2 : E * Real.exp (-2 * π * y * ξ) ≤ Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) := by
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := neg_abs_le (y * ξ)
      rw [abs_mul] at this
      nlinarith [abs_nonneg ξ]
    calc 2 * E / (1 + E ^ 2) * Real.exp (-2 * π * y * ξ) ≤ 2 * E * Real.exp (-2 * π * y * ξ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Real.exp (-2 * π * (3 / 8 - |y|) * |ξ|) * 2 := by nlinarith
  have hFg : Integrable (𝓕 g) := by
    have : 𝓕 g = fun x : ℝ ↦ kerS ((-x : ℝ) + y * I) := by
      funext x
      rw [show 𝓕 g x = 𝓕⁻ g (-x) by rw [fourierInv_eq_fourier_neg, neg_neg], hinv]
    rw [this]
    exact (integrable_kerS_line hy).comp_neg
  have key := hgc.fourier_fourierInv_eq hgi hFg
  rw [hinv] at key
  have hk := congrFun key ξ
  rw [fourier_real_eq_integral_exp_smul] at hk
  rw [show ((sechQ ξ * Real.exp (-2 * π * y * ξ) : ℝ) : ℂ) = g ξ from rfl, ← hk]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 1
  push_cast
  ring_nf

end QRH

end MertensNote
