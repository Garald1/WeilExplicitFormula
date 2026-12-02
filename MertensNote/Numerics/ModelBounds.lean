/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SBound
import MertensNote.Proofs.WeightJ

/-!
# Bounds for `κ`, `J₀`, `J₁`, `J_{1/2}` and `cosh²(log N/4)` at a pair `(N, δ)`

For `N = e^{k/4}` and `δ = dn/2^64` (a `Pair`), with `Λ = log N = k/4`, `u = N^{-δ} = e^{-δΛ}`,
`v = δΛ/2` and `w = -log(1 - u)`, the closed forms of `Proofs/WeightJ.lean` become

  `κ = w/Λ`, `J₀ = 4u/(Λ(1 - u))`, `J₁ = (4/Λ²)(2uv/(1 - u) + w)`, `J_{1/2} ≤ √(J₀J₁)`,

since `coth v = (1 + u)/(1 - u)` and `2 sinh v = e^v (1 - u)`. The pair already carries fixed-point
bounds for `u`; `wOk` checks fixed-point bounds `[wl, wh]` for `w` (through `e^{-w} = 1 - u`), and
`coshOk` bounds for `e^{-Λ/4}`. These are the quantities of the model, other than `S`, that the
certificate without averaging uses (`R(t)`, `C_j`, `M_σ`, and the exponents `t^κ`).
-/

namespace MertensNote.SBound

open MertensNote.Fixed

namespace Pair

/-- `N^{-δ} = u`. -/
lemma rpow_neg_δ (pr : Pair) : pr.N ^ (-pr.δ) = Real.exp (-pr.δ * Real.log pr.N) := by
  have hN : 0 < pr.N := Real.exp_pos _
  rw [Real.rpow_def_of_pos hN]
  ring_nf

/-- The check for `w = -log(1 - u) ∈ [wl, wh]/2^64`: `e^{-wh} ≤ 1 - u_hi`, `1 - u_lo ≤ e^{-wl}`. -/
def wOk (pr : Pair) (wl wh : ℕ) : Bool :=
  expBigHi wh ≤ 2 ^ P - pr.uh && 2 ^ P - pr.ul ≤ expBigLo wl

lemma one_sub_u_mem {pr : Pair} (h : pr.ok = true) :
    fx P (2 ^ P - pr.uh) ≤ 1 - Real.exp (-pr.δ * Real.log pr.N) ∧
      1 - Real.exp (-pr.δ * Real.log pr.N) ≤ fx P (2 ^ P - pr.ul) := by
  have hu := u_mem h
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  have huh : pr.uh ≤ 2 ^ P := h'.1.1.1.1.2.le
  have hul : pr.ul ≤ 2 ^ P := by
    have := hu.1.trans hu.2
    exact (fx_le_fx_iff.mp this).trans huh
  have e : ∀ x : ℕ, x ≤ 2 ^ P → fx P (2 ^ P - x) = 1 - fx P x := fun x hx ↦ by
    unfold fx; rw [Nat.cast_sub hx]; push_cast; field_simp
  rw [e _ huh, e _ hul]
  constructor <;> linarith [hu.1, hu.2]

/-- `w = -log(1 - u) ∈ [wl, wh]/2^64`. -/
theorem w_mem {pr : Pair} (h : pr.ok = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    fx P wl ≤ -Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) ∧
      -Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) ≤ fx P wh := by
  simp only [wOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hu := one_sub_u_mem h
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  have hpos : 0 < 1 - Real.exp (-pr.δ * Real.log pr.N) :=
    (fx_pos (by omega : 0 < 2 ^ P - pr.uh)).trans_le hu.1
  constructor
  · -- `1 - u ≤ e^{-wl}`
    have : 1 - Real.exp (-pr.δ * Real.log pr.N) ≤ Real.exp (-fx P wl) :=
      hu.2.trans ((fx_mono hw.2).trans (expBig_spec wl).1)
    have := Real.log_le_log hpos this
    rw [Real.log_exp] at this
    linarith
  · -- `e^{-wh} ≤ 1 - u`
    have : Real.exp (-fx P wh) ≤ 1 - Real.exp (-pr.δ * Real.log pr.N) :=
      (expBig_spec wh).2.trans ((fx_mono hw.1).trans hu.1)
    have := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at this
    linarith

lemma kappa_eq (pr : Pair) : kappa pr.N pr.δ =
    -Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) / Real.log pr.N := by
  rw [kappa, rpow_neg_δ, one_div, Real.log_inv]

/-- **`κ ∈ [wl, wh]/(2^64 Λ)`.** -/
theorem kappa_mem {pr : Pair} (h : pr.ok = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    fx P wl / Real.log pr.N ≤ kappa pr.N pr.δ ∧ kappa pr.N pr.δ ≤ fx P wh / Real.log pr.N := by
  have hL : 0 < Real.log pr.N := Real.log_pos (one_lt_N h)
  have hw' := w_mem h hw
  rw [kappa_eq]
  exact ⟨div_le_div_of_nonneg_right hw'.1 hL.le, div_le_div_of_nonneg_right hw'.2 hL.le⟩

/-- The closed forms in terms of `u` and `w`. -/
lemma weightJ_eq {pr : Pair} (h : pr.ok = true) :
    weightJ pr.N pr.δ 0 = 4 * Real.exp (-pr.δ * Real.log pr.N) /
        (Real.log pr.N * (1 - Real.exp (-pr.δ * Real.log pr.N))) ∧
      weightJ pr.N pr.δ 1 = 4 / Real.log pr.N ^ 2 *
        (2 * Real.exp (-pr.δ * Real.log pr.N) * (pr.δ * Real.log pr.N / 2) /
          (1 - Real.exp (-pr.δ * Real.log pr.N)) -
          Real.log (1 - Real.exp (-pr.δ * Real.log pr.N))) := by
  have hN := one_lt_N h
  have hδ := δ_pos h
  have hL : 0 < Real.log pr.N := Real.log_pos hN
  obtain ⟨h0, h1, -⟩ := proof_weightJ_closed pr.N pr.δ hN hδ
  set v := pr.δ * Real.log pr.N / 2 with hv
  have hv0 : 0 < v := by positivity
  have hu : Real.exp (-(2 * v)) = Real.exp (-pr.δ * Real.log pr.N) := by rw [hv]; ring_nf
  have hu1 : Real.exp (-pr.δ * Real.log pr.N) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < 1 - Real.exp (-pr.δ * Real.log pr.N) := by linarith
  have hcoth := coth_eq_of_pos hv0
  rw [hu] at hcoth
  have hsinh : 2 * Real.sinh v = Real.exp v * (1 - Real.exp (-pr.δ * Real.log pr.N)) := by
    rw [Real.sinh_eq, ← hu, mul_sub, ← Real.exp_add]; ring_nf
  have hlog : Real.log (2 * Real.sinh v) = v + Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) := by
    rw [hsinh, Real.log_mul (Real.exp_pos v).ne' hd.ne', Real.log_exp]
  set u := Real.exp (-pr.δ * Real.log pr.N) with hu_def
  have hd' : 1 - u ≠ 0 := hd.ne'
  refine ⟨?_, ?_⟩
  · rw [h0, hcoth]
    field_simp
    ring
  · rw [h1, hcoth, hlog, hv]
    field_simp
    ring

/-- **Upper bounds for `J₀` and `J₁`.** -/
theorem weightJ_le {pr : Pair} (h : pr.ok = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    weightJ pr.N pr.δ 0 ≤ 4 * fx P pr.uh / (Real.log pr.N * fx P (2 ^ P - pr.uh)) ∧
      weightJ pr.N pr.δ 1 ≤ 4 / Real.log pr.N ^ 2 *
        (2 * fx P pr.uh * (fx P pr.xu / 2) / fx P (2 ^ P - pr.uh) + fx P wh) := by
  have hN := one_lt_N h
  have hL : 0 < Real.log pr.N := Real.log_pos hN
  have hu := u_mem h
  have hd := one_sub_u_mem h
  have hw' := w_mem h hw
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  have hd0 : 0 < fx P (2 ^ P - pr.uh) := fx_pos (by omega)
  obtain ⟨e0, e1⟩ := weightJ_eq h
  have hxu : pr.δ * Real.log pr.N / 2 = fx P pr.xu / 2 := by rw [fx_xu h]
  set u := Real.exp (-pr.δ * Real.log pr.N) with hu_def
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  -- `u/(1 - u) ≤ u_hi/(1 - u_hi)`
  have hq : u / (1 - u) ≤ fx P pr.uh / fx P (2 ^ P - pr.uh) := by
    rw [div_le_div_iff₀ (hd0.trans_le hd.1) hd0]
    have := hu.2
    have := hd.1
    nlinarith [fx_nonneg P pr.uh]
  constructor
  · rw [e0]
    have e : 4 * u / (Real.log pr.N * (1 - u)) = 4 / Real.log pr.N * (u / (1 - u)) := by
      field_simp
    have e' : 4 * fx P pr.uh / (Real.log pr.N * fx P (2 ^ P - pr.uh)) =
        4 / Real.log pr.N * (fx P pr.uh / fx P (2 ^ P - pr.uh)) := by field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  · rw [e1, hxu]
    have hx0 : 0 ≤ fx P pr.xu / 2 := by have := fx_nonneg P pr.xu; positivity
    have e : 2 * u * (fx P pr.xu / 2) / (1 - u) = 2 * (fx P pr.xu / 2) * (u / (1 - u)) := by
      have : (1 - u) ≠ 0 := (hd0.trans_le hd.1).ne'
      field_simp
    have e' : 2 * fx P pr.uh * (fx P pr.xu / 2) / fx P (2 ^ P - pr.uh) =
        2 * (fx P pr.xu / 2) * (fx P pr.uh / fx P (2 ^ P - pr.uh)) := by field_simp
    rw [e, e']
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by linarith [hw'.2])) (by positivity)
    exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- **`J_{1/2} ≤ √(J₀J₁)`**, with the bounds above. -/
theorem weightJ_half_le {pr : Pair} (h : pr.ok = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    weightJ pr.N pr.δ (1 / 2) ≤
      Real.sqrt (4 * fx P pr.uh / (Real.log pr.N * fx P (2 ^ P - pr.uh)) *
        (4 / Real.log pr.N ^ 2 *
          (2 * fx P pr.uh * (fx P pr.xu / 2) / fx P (2 ^ P - pr.uh) + fx P wh))) := by
  obtain ⟨-, -, hhalf⟩ := proof_weightJ_closed pr.N pr.δ (one_lt_N h) (δ_pos h)
  obtain ⟨b0, b1⟩ := weightJ_le h hw
  have hN := one_lt_N h
  have hL : 0 < Real.log pr.N := Real.log_pos hN
  obtain ⟨e0, e1⟩ := weightJ_eq h
  have hu1 : Real.exp (-pr.δ * Real.log pr.N) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := δ_pos h; nlinarith)
  have hd : 0 < 1 - Real.exp (-pr.δ * Real.log pr.N) := by linarith
  have hJ0 : 0 ≤ weightJ pr.N pr.δ 0 := by rw [e0]; have := Real.exp_pos (-pr.δ * Real.log pr.N); positivity
  refine hhalf.trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul b0 b1 (by
    rw [e1]
    have hw' := w_mem h hw
    have : 0 ≤ -Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) := (fx_nonneg _ _).trans hw'.1
    have := Real.exp_pos (-pr.δ * Real.log pr.N)
    have := δ_pos h
    have : 0 ≤ 2 * Real.exp (-pr.δ * Real.log pr.N) * (pr.δ * Real.log pr.N / 2) /
      (1 - Real.exp (-pr.δ * Real.log pr.N)) := by positivity
    have : (0 : ℝ) ≤ 4 / Real.log pr.N ^ 2 := by positivity
    nlinarith) (hJ0.trans b0)

/-- **`cosh(log N/4)² ≤ ((1/e_lo + e_hi)/2)²`** with `e^{-k/16} ∈ [e_lo, e_hi]`
(`expBigLo`, `expBigHi` at `k 2^60 = (k/16) 2^64`). -/
theorem cosh_sq_le (pr : Pair) (hpos : 0 < expBigLo (pr.k * 2 ^ (P - 4))) :
    Real.cosh (Real.log pr.N / 4) ^ 2 ≤
      ((1 / fx P (expBigLo (pr.k * 2 ^ (P - 4))) + fx P (expBigHi (pr.k * 2 ^ (P - 4)))) / 2) ^ 2 := by
  have hk : fx P (pr.k * 2 ^ (P - 4)) = Real.log pr.N / 4 := by
    rw [log_N, fx_mul_nat]; unfold fx; norm_num; ring
  have hb := expBig_spec (pr.k * 2 ^ (P - 4))
  rw [hk] at hb
  set a := Real.log pr.N / 4
  have hlo : 0 < fx P (expBigLo (pr.k * 2 ^ (P - 4))) := fx_pos hpos
  have hcosh : Real.cosh a = (1 / Real.exp (-a) + Real.exp (-a)) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, one_div, inv_inv]
  rw [hcosh]
  have h1 : 1 / Real.exp (-a) ≤ 1 / fx P (expBigLo (pr.k * 2 ^ (P - 4))) :=
    one_div_le_one_div_of_le hlo hb.1
  have h0 : 0 ≤ (1 / Real.exp (-a) + Real.exp (-a)) / 2 := by
    have := Real.exp_pos (-a); positivity
  exact pow_le_pow_left₀ h0 (div_le_div_of_nonneg_right (add_le_add h1 hb.2) (by norm_num)) 2

end Pair

end MertensNote.SBound
