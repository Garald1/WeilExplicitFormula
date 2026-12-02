/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Convexity
import MertensNote.Proofs.Asymptotic

/-!
# `I(e^s)` is convex in `s`, and `∫ y^{-1/2} I(y) dy` by chords in `log y`

For `N > 1` and `δ > 0`:

* `I` is non-increasing and nonnegative on `(1, N]`, with `I(N) = 0` (`antitoneOn_weightI`,
  `weightI_nonneg_le`, `weightI_self`); hence so is `f(y) = y^{-1/2} I(y)` (`antitoneOn_fI`).
* `s ↦ I(e^s)` is convex on `[A, B]` for `0 < A` and `B ≤ log N` (`convexOn_weightI_exp`): for each
  `a > 0` the integrand `e^{-as} - e^{as} N^{-2a}` has second derivative
  `a² (e^{-as} - e^{as} N^{-2a})`, which is `≥ 0` for `s ≤ log N`.
* On `[e^a, e^b]`, with `0 < a < b ≤ log N`, `c_a ≥ I(e^a)` and `c_b ≥ I(e^b)`, the chord of
  `I(e^s)` gives (`integral_fI_le_chord`)
  `∫_{e^a}^{e^b} f ≤ c_a (4D - 2E_a) + c_b (2E_b - 4D)`, `E_t = e^{t/2}`, `D = (E_b - E_a)/(b - a)`.
  The chord is `α + β log y`, and `2√y (α + β log y) - 4β√y` is a primitive of
  `(α + β log y)/√y` (`integral_chord`).
-/

namespace MertensNote.ConvexityLog

open Real Set MeasureTheory

/-- The integrand of `I(y)` vanishes at `y = N`. -/
lemma integrand_self {N : ℝ} (hN : 0 < N) (a : ℝ) :
    (N ^ (-a) - N ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2 = 0 := by
  rw [← Real.rpow_add hN, show a + -2 * a = -a by ring, sub_self, zero_div]

/-- `I(N) = 0`. -/
lemma weightI_self (N δ : ℝ) (hN : 0 < N) : weightI N δ N = 0 := by
  unfold weightI
  simp only [integrand_self hN, integral_zero]

/-- The integrand of `I(y)` is integrable on `(δ, ∞)` for `1 < y ≤ N`. -/
lemma integrableOn_integrand_le {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 1 < y) (hyN : y ≤ N) :
    IntegrableOn (fun a ↦ (y ^ (-a) - y ^ a * N ^ (-2 * a)) / (1 - N ^ (-a)) ^ 2) (Ioi δ) := by
  rcases lt_or_eq_of_le hyN with h | h
  · exact Convexity.integrableOn_integrand hN hδ hy h
  · subst h
    have e : (fun a : ℝ ↦ (y ^ (-a) - y ^ a * y ^ (-2 * a)) / (1 - y ^ (-a)) ^ 2) =
        fun _ : ℝ ↦ (0 : ℝ) :=
      funext fun a ↦ integrand_self (by linarith) a
    rw [e]
    exact integrableOn_zero

/-- `I(y) ≥ 0` for `0 < y ≤ N`. -/
lemma weightI_nonneg_le {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 0 < y) (hyN : y ≤ N) :
    0 ≤ weightI N δ y := by
  rcases lt_or_eq_of_le hyN with h | h
  · exact Convexity.weightI_nonneg hN hδ hy h
  · rw [h, weightI_self N δ (by linarith)]

/-- **`I` is non-increasing on `(1, N]`.** -/
theorem antitoneOn_weightI {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) :
    AntitoneOn (weightI N δ) (Ioc 1 N) := by
  intro y₁ hy₁ y₂ hy₂ h12
  have hN0 : 0 < N := by linarith
  have h10 : 0 < y₁ := by linarith [hy₁.1]
  unfold weightI
  refine setIntegral_mono_on (integrableOn_integrand_le hN hδ hy₂.1 hy₂.2)
    (integrableOn_integrand_le hN hδ hy₁.1 hy₁.2) measurableSet_Ioi fun a ha ↦ ?_
  have ha0 : 0 < a := by have : δ < a := ha; linarith
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : y₂ ^ (-a) ≤ y₁ ^ (-a) := Real.rpow_le_rpow_of_nonpos h10 h12 (by linarith)
  have h2 : y₁ ^ a ≤ y₂ ^ a := Real.rpow_le_rpow h10.le h12 ha0.le
  have h3 : 0 ≤ N ^ (-2 * a) := Real.rpow_nonneg hN0.le _
  nlinarith

/-- `f(y) = y^{-1/2} I(y) ≥ 0` for `0 < y ≤ N`. -/
lemma fI_nonneg {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 0 < y) (hyN : y ≤ N) :
    0 ≤ fI N δ y :=
  mul_nonneg (Real.rpow_nonneg hy.le _) (weightI_nonneg_le hN hδ hy hyN)

/-- `f(N) = 0`. -/
lemma fI_self (N δ : ℝ) (hN : 0 < N) : fI N δ N = 0 := by
  rw [fI, weightI_self N δ hN, mul_zero]

/-- **`f(y) = y^{-1/2} I(y)` is non-increasing on `[Y, N]`** for `Y > 1`. -/
theorem antitoneOn_fI {N δ Y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hY : 1 < Y) :
    AntitoneOn (fI N δ) (Icc Y N) := by
  intro y₁ hy₁ y₂ hy₂ h12
  have h1 : 0 < y₁ := by linarith [hy₁.1]
  have hpow : y₂ ^ (-(1 / 2 : ℝ)) ≤ y₁ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h1 h12 (by norm_num)
  have hI2 : 0 ≤ weightI N δ y₂ := weightI_nonneg_le hN hδ (by linarith [hy₂.1]) hy₂.2
  have hp1 : 0 ≤ y₁ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h1.le _
  have hI : weightI N δ y₂ ≤ weightI N δ y₁ :=
    antitoneOn_weightI hN hδ ⟨by linarith [hy₁.1], hy₁.2⟩ ⟨by linarith [hy₂.1], hy₂.2⟩ h12
  calc fI N δ y₂ ≤ y₁ ^ (-(1 / 2 : ℝ)) * weightI N δ y₂ := mul_le_mul_of_nonneg_right hpow hI2
    _ ≤ fI N δ y₁ := mul_le_mul_of_nonneg_left hI hp1

/-- The integrand of `I(e^s)`, with exponentials. -/
lemma integrand_exp (N a s : ℝ) :
    Real.exp s ^ (-a) - Real.exp s ^ a * N ^ (-2 * a) =
      Real.exp (-a * s) - Real.exp (a * s) * N ^ (-2 * a) := by
  rw [← Real.exp_mul, ← Real.exp_mul]
  ring_nf

/-- For `a > 0`, `s ↦ e^{-as} - e^{as} N^{-2a}` is convex on `(-∞, log N]`: its second derivative
`a² (e^{-as} - e^{as} N^{-2a})` is `≥ 0` there. -/
lemma convexOn_integrand_exp {N a : ℝ} (hN : 0 < N) (ha : 0 < a) :
    ConvexOn ℝ (Iic (Real.log N))
      (fun s : ℝ ↦ Real.exp (-a * s) - Real.exp (a * s) * N ^ (-2 * a)) := by
  set c := N ^ (-2 * a) with hc
  have d1 : ∀ s : ℝ, HasDerivAt (fun s ↦ Real.exp (-a * s)) (Real.exp (-a * s) * (-a)) s :=
    fun s ↦ by simpa using ((hasDerivAt_id s).const_mul (-a)).exp
  have d2 : ∀ s : ℝ, HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * s) * a) s :=
    fun s ↦ by simpa using ((hasDerivAt_id s).const_mul a).exp
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic _)
    (f' := fun s ↦ Real.exp (-a * s) * (-a) - Real.exp (a * s) * a * c)
    (f'' := fun s ↦ Real.exp (-a * s) * (-a) * (-a) - Real.exp (a * s) * a * a * c)
  · intro s _
    exact ((d1 s).sub ((d2 s).mul_const c)).continuousAt.continuousWithinAt
  · intro s _
    exact ((d1 s).sub ((d2 s).mul_const c)).hasDerivWithinAt
  · intro s _
    exact (((d1 s).mul_const (-a)).sub (((d2 s).mul_const a).mul_const c)).hasDerivWithinAt
  · intro s hs
    rw [interior_Iic] at hs
    have hs' : s < Real.log N := hs
    have hcexp : c = Real.exp (-2 * a * Real.log N) := by
      rw [hc, Real.rpow_def_of_pos hN]; ring_nf
    have key : Real.exp (a * s) * c ≤ Real.exp (-a * s) := by
      rw [hcexp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have e : Real.exp (-a * s) * (-a) * (-a) - Real.exp (a * s) * a * a * c =
        a ^ 2 * (Real.exp (-a * s) - Real.exp (a * s) * c) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg a) (by linarith)

/-- **`s ↦ I(e^s)` is convex** on `[A, B]` for `0 < A` and `B ≤ log N`. -/
theorem convexOn_weightI_exp {N δ A B : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 0 < A)
    (hB : B ≤ Real.log N) :
    ConvexOn ℝ (Icc A B) (fun s ↦ weightI N δ (Real.exp s)) := by
  have hN0 : 0 < N := by linarith
  have mem : ∀ x ∈ Icc A B, 1 < Real.exp x ∧ Real.exp x ≤ N := fun x hx ↦
    ⟨Real.one_lt_exp_iff.mpr (by linarith [hx.1]),
      (Real.exp_le_exp.mpr (hx.2.trans hB)).trans_eq (Real.exp_log hN0)⟩
  refine ⟨convex_Icc A B, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have hz := (convex_Icc A B) hx hy hs ht hst
  simp only [smul_eq_mul] at hz ⊢
  have ix := integrableOn_integrand_le hN hδ (mem x hx).1 (mem x hx).2
  have iy := integrableOn_integrand_le hN hδ (mem y hy).1 (mem y hy).2
  have iz := integrableOn_integrand_le hN hδ (mem _ hz).1 (mem _ hz).2
  unfold weightI
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ix.const_mul s) (iy.const_mul t)]
  refine setIntegral_mono_on iz ((ix.const_mul s).add (iy.const_mul t)) measurableSet_Ioi
    fun a ha ↦ ?_
  have ha0 : 0 < a := by have : δ < a := ha; linarith
  have hc := (convexOn_integrand_exp hN0 ha0).2 (hx.2.trans hB : x ≤ Real.log N)
    (hy.2.trans hB : y ≤ Real.log N) hs ht hst
  simp only [smul_eq_mul] at hc
  have hD : 0 ≤ (1 - N ^ (-a)) ^ 2 := sq_nonneg _
  simp only [integrand_exp]
  calc (Real.exp (-a * (s * x + t * y)) - Real.exp (a * (s * x + t * y)) * N ^ (-2 * a)) /
        (1 - N ^ (-a)) ^ 2
      ≤ (s * (Real.exp (-a * x) - Real.exp (a * x) * N ^ (-2 * a)) +
          t * (Real.exp (-a * y) - Real.exp (a * y) * N ^ (-2 * a))) / (1 - N ^ (-a)) ^ 2 :=
        div_le_div_of_nonneg_right hc hD
    _ = _ := by rw [add_div, mul_div_assoc, mul_div_assoc]

/-- `√(e^t) = e^{t/2}`. -/
lemma sqrt_exp (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  rw [show Real.exp t = Real.exp (t / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

/-- `2√y (α + β log y) - 4β√y` is a primitive of `(α + β log y)/√y` on `(0, ∞)`. -/
lemma hasDerivAt_chordPrim {y : ℝ} (hy : 0 < y) (α β : ℝ) :
    HasDerivAt (fun y ↦ 2 * Real.sqrt y * (α + β * Real.log y) - 4 * β * Real.sqrt y)
      ((α + β * Real.log y) / Real.sqrt y) y := by
  have hs := Real.hasDerivAt_sqrt hy.ne'
  have hl := Real.hasDerivAt_log hy.ne'
  have h : HasDerivAt (fun y ↦ 2 * Real.sqrt y * (α + β * Real.log y) - 4 * β * Real.sqrt y)
      (2 * (1 / (2 * Real.sqrt y)) * (α + β * Real.log y) + 2 * Real.sqrt y * (β * y⁻¹) -
        4 * β * (1 / (2 * Real.sqrt y))) y :=
    ((hs.const_mul 2).mul ((hl.const_mul β).const_add α)).sub (hs.const_mul (4 * β))
  refine h.congr_deriv ?_
  have hq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  field_simp
  rw [Real.sq_sqrt hy.le]
  ring

/-- **The integral of the chord**: `∫_{e^a}^{e^b} (α + β log y)/√y dy
= 2E_b(α + βb) - 2E_a(α + βa) - 4β(E_b - E_a)`, `E_t = e^{t/2}`. -/
lemma integral_chord {a b : ℝ} (hab : a ≤ b) (α β : ℝ) :
    ∫ y in Real.exp a..Real.exp b, (α + β * Real.log y) / Real.sqrt y =
      2 * Real.exp (b / 2) * (α + β * b) - 2 * Real.exp (a / 2) * (α + β * a) -
        4 * β * (Real.exp (b / 2) - Real.exp (a / 2)) := by
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hpos : ∀ x ∈ uIcc (Real.exp a) (Real.exp b), 0 < x := fun x hx ↦ by
    rw [uIcc_of_le hab'] at hx
    exact (Real.exp_pos a).trans_le hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_chordPrim (hpos x hx) α β)]
  · simp only [Real.log_exp, sqrt_exp]
    ring
  · refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx0 := hpos x hx
    exact ((continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log hx0.ne'))).div (Real.continuous_sqrt.continuousAt)
      (Real.sqrt_pos.mpr hx0).ne').continuousWithinAt

/-- **The chord bound for `∫ f`.** For `0 < a < b ≤ log N`, `I(e^a) ≤ c_a` and `I(e^b) ≤ c_b`,
`∫_{e^a}^{e^b} y^{-1/2} I(y) dy ≤ c_a (4D - 2E_a) + c_b (2E_b - 4D)`, where `E_t = e^{t/2}` and
`D = (E_b - E_a)/(b - a)`. -/
theorem integral_fI_le_chord {N δ a b ca cb : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ Real.log N) (hca : weightI N δ (Real.exp a) ≤ ca)
    (hcb : weightI N δ (Real.exp b) ≤ cb) :
    ∫ y in Real.exp a..Real.exp b, fI N δ y ≤
      ca * (4 * ((Real.exp (b / 2) - Real.exp (a / 2)) / (b - a)) - 2 * Real.exp (a / 2)) +
        cb * (2 * Real.exp (b / 2) - 4 * ((Real.exp (b / 2) - Real.exp (a / 2)) / (b - a))) := by
  have hN0 : 0 < N := by linarith
  have hba : 0 < b - a := by linarith
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab.le
  have hea : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hebN : Real.exp b ≤ N := (Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log hN0)
  set α := (b * ca - a * cb) / (b - a) with hα
  set β := (cb - ca) / (b - a) with hβ
  have hconv := convexOn_weightI_exp hN hδ ha hb
  -- the pointwise bound
  have hpt : ∀ y ∈ Icc (Real.exp a) (Real.exp b), fI N δ y ≤ (α + β * Real.log y) / Real.sqrt y := by
    intro y hy
    have hy0 : 0 < y := (Real.exp_pos a).trans_le hy.1
    have hs : Real.log y ∈ Icc a b :=
      ⟨by rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hy.1,
        by rw [← Real.log_exp b]; exact Real.log_le_log hy0 hy.2⟩
    have hch := Convexity.chord_le hconv hab hs
    simp only [Real.exp_log hy0] at hch
    have hchord : weightI N δ y ≤ α + β * Real.log y := by
      have e : α + β * Real.log y = ((b - Real.log y) * ca + (Real.log y - a) * cb) / (b - a) := by
        rw [hα, hβ]; field_simp; ring
      rw [e]
      refine hch.trans (div_le_div_of_nonneg_right ?_ hba.le)
      exact add_le_add (mul_le_mul_of_nonneg_left hca (by linarith [hs.2]))
        (mul_le_mul_of_nonneg_left hcb (by linarith [hs.1]))
    have hq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    rw [fI, Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hchord hq.le
  have hfint : IntervalIntegrable (fI N δ) volume (Real.exp a) (Real.exp b) := by
    refine AntitoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hab']
    exact (antitoneOn_fI hN hδ hea).mono (Icc_subset_Icc le_rfl hebN)
  have hgint : IntervalIntegrable (fun y ↦ (α + β * Real.log y) / Real.sqrt y) volume
      (Real.exp a) (Real.exp b) := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le hab'] at hx
    have hx0 : 0 < x := (Real.exp_pos a).trans_le hx.1
    exact ((continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log hx0.ne'))).div (Real.continuous_sqrt.continuousAt)
      (Real.sqrt_pos.mpr hx0).ne').continuousWithinAt
  refine (intervalIntegral.integral_mono_on hab' hfint hgint hpt).trans_eq ?_
  rw [integral_chord hab.le, hα, hβ]
  field_simp
  ring

end MertensNote.ConvexityLog
