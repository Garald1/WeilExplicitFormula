/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.ModelBounds
import MertensNote.Numerics.ExpSq

/-!
# Pairs `(N, δ)` without `⌈N⌉`

`Pair.ok` checks `M = ⌈N⌉₊` through fixed-point bounds for `e^{-k/4}`, which underflow for
`log N > 44`. The checks below (`Pair.okL`) are the other conjuncts of `Pair.ok`; they are all that
the bounds for `u = N^{-δ}`, `I(y)`, `κ`, `J₀`, `J₁` and `J_{1/2}` use. The lemmas are those of
`SBound` and `ModelBounds`, proved again from `okL` (suffix `L`). For `cosh²(log N/4)` the bound
`((e^{Λ/4} + e^{-Λ/4})/2)²` with `expHi` replaces the one through `expBigLo` (which underflows
for `log N > 177`).
-/

namespace MertensNote.SBound

open MertensNote.Fixed MertensNote.IEval MertensNote.ExpSq

namespace Pair

/-- The checks on a pair, without `M`. -/
def okL (pr : Pair) : Bool :=
  0 < pr.k && 0 < pr.dn && pr.dn * pr.k % 4 == 0 && pr.xu ≤ 2 ^ P && pr.uh < 2 ^ P &&
    0 < mulLo P (2 ^ P - pr.uh) (2 ^ P - pr.uh)

lemma okL_spec {pr : Pair} (h : pr.okL = true) :
    0 < pr.k ∧ 0 < pr.dn ∧ pr.dn * pr.k % 4 = 0 ∧ pr.xu ≤ 2 ^ P ∧ pr.uh < 2 ^ P ∧
      0 < mulLo P (2 ^ P - pr.uh) (2 ^ P - pr.uh) := by
  simp only [okL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma okL_of_ok {pr : Pair} (h : pr.ok = true) : pr.okL = true := by
  simp only [ok, okL, Bool.and_eq_true] at h ⊢
  exact h.1.1.1

lemma one_lt_N_L {pr : Pair} (h : pr.okL = true) : 1 < pr.N := by
  obtain ⟨h1, -⟩ := okL_spec h
  rw [N, Real.one_lt_exp_iff]
  have : (0 : ℝ) < pr.k := by exact_mod_cast h1
  positivity

lemma δ_pos_L {pr : Pair} (h : pr.okL = true) : 0 < pr.δ := by
  obtain ⟨-, h2, -⟩ := okL_spec h
  exact fx_pos h2

lemma fx_xu_L {pr : Pair} (h : pr.okL = true) : fx P pr.xu = pr.δ * Real.log pr.N := by
  obtain ⟨-, -, h4, -⟩ := okL_spec h
  rw [log_N, δ, xu]
  have e : pr.dn * pr.k / 4 * 4 = pr.dn * pr.k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h4)
  unfold fx
  have : ((pr.dn * pr.k / 4 : ℕ) : ℝ) = (pr.dn : ℝ) * pr.k / 4 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast e
  rw [this]; ring

lemma u_mem_L {pr : Pair} (h : pr.okL = true) :
    fx P pr.ul ≤ Real.exp (-pr.δ * Real.log pr.N) ∧ Real.exp (-pr.δ * Real.log pr.N) ≤ fx P pr.uh := by
  obtain ⟨-, -, -, hx, -⟩ := okL_spec h
  rw [neg_mul, ← fx_xu_L h]
  exact ⟨fx_expNegLo_le hx (by norm_num), le_fx_expNegHi hx (by norm_num)⟩

lemma R_le_L {pr : Pair} (h : pr.okL = true) :
    Real.exp (-pr.δ * Real.log pr.N) ^ pr.J * ((pr.J : ℝ) + 1 - pr.J * Real.exp (-pr.δ * Real.log pr.N)) /
      (1 - Real.exp (-pr.δ * Real.log pr.N)) ^ 2 ≤ fx P pr.RH := by
  obtain ⟨-, -, -, -, h5, h6⟩ := okL_spec h
  have hu := u_mem_L h
  have huh : pr.uh ≤ 2 ^ P := h5.le
  have hul : pr.ul ≤ pr.uh := by
    have := hu.1.trans hu.2
    unfold fx at this
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp this
  exact rBound_spec hu.1 hu.2 huh (hul.trans huh) h6

/-- **`I(y)` in fixed point**, as `Pair.I_mem`. -/
theorem I_mem_L {pr : Pair} (h : pr.okL = true) {y : ℝ} (hy : 1 < y) (hyN : y < pr.N) {ll lh : ℕ}
    (hl : fx P ll ≤ Real.log y ∧ Real.log y ≤ fx P lh) (hp : pr.pointOk ll lh = true) :
    fx P (pr.Ilo lh) ≤ weightI pr.N pr.δ y ∧ weightI pr.N pr.δ y ≤ fx P (pr.Ihi ll) := by
  simp only [pointOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hll0, hlh2⟩, hdl⟩, hEl⟩ := hp
  have hN := one_lt_N_L h
  have hδ := δ_pos_L h
  have hl0 : 0 ≤ Real.log y := (Real.log_pos hy).le
  have hu := u_mem_L h
  have hx1 : fx P (mulLo P pr.dn ll) ≤ pr.δ * Real.log y := mulLo_le le_rfl hl.1
  have hx2 : pr.δ * Real.log y ≤ fx P (mulHi P pr.dn lh) := le_mulHi hδ.le hl0 le_rfl hl.2
  have hx12 : mulLo P pr.dn ll ≤ 2 ^ P := by
    rw [← fx_le_fx_iff]
    refine (hx1.trans hx2).trans ?_
    rw [fx_le_fx_iff]; exact hdl
  have hE1 : fx P (pr.El lh) ≤ Real.exp (-pr.δ * Real.log y) := by
    refine (fx_expNegLo_le hdl (by norm_num)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hE2 : Real.exp (-pr.δ * Real.log y) ≤ fx P (pr.Eh ll) := by
    refine (Real.exp_le_exp.mpr ?_).trans (le_fx_expNegHi hx12 (by norm_num))
    linarith
  have hEpos := Real.exp_pos (-pr.δ * Real.log y)
  have hinv : 1 / Real.exp (-pr.δ * Real.log y) = Real.exp (pr.δ * Real.log y) := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  have hF : Real.exp (pr.δ * Real.log y) * Real.exp (-pr.δ * Real.log pr.N) *
      Real.exp (-pr.δ * Real.log pr.N) = Real.exp (-pr.δ * (2 * Real.log pr.N - Real.log y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hep1 : fx P (divLo P (2 ^ P) (pr.Eh ll)) ≤ Real.exp (pr.δ * Real.log y) := by
    rw [← hinv]; exact divLo_le (fx_two_pow P).le hE2 hEpos
  have hep2 : Real.exp (pr.δ * Real.log y) ≤ fx P (divHi P (2 ^ P) (pr.El lh)) := by
    rw [← hinv]; exact le_divHi hEl zero_le_one (fx_two_pow P).ge hE1
  have hu0 := (Real.exp_pos (-pr.δ * Real.log pr.N)).le
  have hF1 : fx P (pr.Fl ll) ≤ Real.exp (-pr.δ * (2 * Real.log pr.N - Real.log y)) := by
    rw [← hF]; exact mulLo_le (mulLo_le hep1 hu.1) hu.1
  have hF2 : Real.exp (-pr.δ * (2 * Real.log pr.N - Real.log y)) ≤ fx P (pr.Fh lh) := by
    rw [← hF]
    exact le_mulHi (mul_nonneg (Real.exp_pos _).le hu0) hu0
      (le_mulHi (Real.exp_pos _).le hu0 hep2 hu.2) hu.2
  exact weightI_mem hN hδ hy hyN (fx_lam pr) hl.1 hl.2 hll0 hlh2 hE1 hE2 hF1 hF2 hu.1 hu.2
    (R_le_L h)

lemma one_sub_u_mem_L {pr : Pair} (h : pr.okL = true) :
    fx P (2 ^ P - pr.uh) ≤ 1 - Real.exp (-pr.δ * Real.log pr.N) ∧
      1 - Real.exp (-pr.δ * Real.log pr.N) ≤ fx P (2 ^ P - pr.ul) := by
  have hu := u_mem_L h
  obtain ⟨-, -, -, -, h5, -⟩ := okL_spec h
  have huh : pr.uh ≤ 2 ^ P := h5.le
  have hul : pr.ul ≤ 2 ^ P := by
    have := hu.1.trans hu.2
    exact (fx_le_fx_iff.mp this).trans huh
  have e : ∀ x : ℕ, x ≤ 2 ^ P → fx P (2 ^ P - x) = 1 - fx P x := fun x hx ↦ by
    unfold fx; rw [Nat.cast_sub hx]; push_cast; field_simp
  rw [e _ huh, e _ hul]
  constructor <;> linarith [hu.1, hu.2]

/-- `w = -log(1 - u) ∈ [wl, wh]/2^64`. -/
theorem w_mem_L {pr : Pair} (h : pr.okL = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    fx P wl ≤ -Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) ∧
      -Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) ≤ fx P wh := by
  simp only [wOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hu := one_sub_u_mem_L h
  obtain ⟨-, -, -, -, h5, -⟩ := okL_spec h
  have hpos : 0 < 1 - Real.exp (-pr.δ * Real.log pr.N) :=
    (fx_pos (by omega : 0 < 2 ^ P - pr.uh)).trans_le hu.1
  constructor
  · have : 1 - Real.exp (-pr.δ * Real.log pr.N) ≤ Real.exp (-fx P wl) :=
      hu.2.trans ((fx_mono hw.2).trans (expBig_spec wl).1)
    have := Real.log_le_log hpos this
    rw [Real.log_exp] at this
    linarith
  · have : Real.exp (-fx P wh) ≤ 1 - Real.exp (-pr.δ * Real.log pr.N) :=
      (expBig_spec wh).2.trans ((fx_mono hw.1).trans hu.1)
    have := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at this
    linarith

/-- **`κ ∈ [wl, wh]/(2^64 Λ)`.** -/
theorem kappa_mem_L {pr : Pair} (h : pr.okL = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    fx P wl / Real.log pr.N ≤ kappa pr.N pr.δ ∧ kappa pr.N pr.δ ≤ fx P wh / Real.log pr.N := by
  have hL : 0 < Real.log pr.N := Real.log_pos (one_lt_N_L h)
  have hw' := w_mem_L h hw
  rw [kappa_eq]
  exact ⟨div_le_div_of_nonneg_right hw'.1 hL.le, div_le_div_of_nonneg_right hw'.2 hL.le⟩

lemma weightJ_eq_L {pr : Pair} (h : pr.okL = true) :
    weightJ pr.N pr.δ 0 = 4 * Real.exp (-pr.δ * Real.log pr.N) /
        (Real.log pr.N * (1 - Real.exp (-pr.δ * Real.log pr.N))) ∧
      weightJ pr.N pr.δ 1 = 4 / Real.log pr.N ^ 2 *
        (2 * Real.exp (-pr.δ * Real.log pr.N) * (pr.δ * Real.log pr.N / 2) /
          (1 - Real.exp (-pr.δ * Real.log pr.N)) -
          Real.log (1 - Real.exp (-pr.δ * Real.log pr.N))) := by
  have hN := one_lt_N_L h
  have hδ := δ_pos_L h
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
theorem weightJ_le_L {pr : Pair} (h : pr.okL = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    weightJ pr.N pr.δ 0 ≤ 4 * fx P pr.uh / (Real.log pr.N * fx P (2 ^ P - pr.uh)) ∧
      weightJ pr.N pr.δ 1 ≤ 4 / Real.log pr.N ^ 2 *
        (2 * fx P pr.uh * (fx P pr.xu / 2) / fx P (2 ^ P - pr.uh) + fx P wh) := by
  have hN := one_lt_N_L h
  have hL : 0 < Real.log pr.N := Real.log_pos hN
  have hu := u_mem_L h
  have hd := one_sub_u_mem_L h
  have hw' := w_mem_L h hw
  obtain ⟨-, -, -, -, h5, -⟩ := okL_spec h
  have hd0 : 0 < fx P (2 ^ P - pr.uh) := fx_pos (by omega)
  obtain ⟨e0, e1⟩ := weightJ_eq_L h
  have hxu : pr.δ * Real.log pr.N / 2 = fx P pr.xu / 2 := by rw [fx_xu_L h]
  set u := Real.exp (-pr.δ * Real.log pr.N) with hu_def
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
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
theorem weightJ_half_le_L {pr : Pair} (h : pr.okL = true) {wl wh : ℕ} (hw : pr.wOk wl wh = true) :
    weightJ pr.N pr.δ (1 / 2) ≤
      Real.sqrt (4 * fx P pr.uh / (Real.log pr.N * fx P (2 ^ P - pr.uh)) *
        (4 / Real.log pr.N ^ 2 *
          (2 * fx P pr.uh * (fx P pr.xu / 2) / fx P (2 ^ P - pr.uh) + fx P wh))) := by
  obtain ⟨-, -, hhalf⟩ := proof_weightJ_closed pr.N pr.δ (one_lt_N_L h) (δ_pos_L h)
  obtain ⟨b0, b1⟩ := weightJ_le_L h hw
  have hN := one_lt_N_L h
  have hL : 0 < Real.log pr.N := Real.log_pos hN
  obtain ⟨e0, e1⟩ := weightJ_eq_L h
  have hu1 : Real.exp (-pr.δ * Real.log pr.N) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := δ_pos_L h; nlinarith)
  have hd : 0 < 1 - Real.exp (-pr.δ * Real.log pr.N) := by linarith
  have hJ0 : 0 ≤ weightJ pr.N pr.δ 0 := by
    rw [e0]; have := Real.exp_pos (-pr.δ * Real.log pr.N); positivity
  refine hhalf.trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul b0 b1 (by
    rw [e1]
    have hw' := w_mem_L h hw
    have : 0 ≤ -Real.log (1 - Real.exp (-pr.δ * Real.log pr.N)) := (fx_nonneg _ _).trans hw'.1
    have := Real.exp_pos (-pr.δ * Real.log pr.N)
    have := δ_pos_L h
    have : 0 ≤ 2 * Real.exp (-pr.δ * Real.log pr.N) * (pr.δ * Real.log pr.N / 2) /
      (1 - Real.exp (-pr.δ * Real.log pr.N)) := by positivity
    have : (0 : ℝ) ≤ 4 / Real.log pr.N ^ 2 := by positivity
    nlinarith) (hJ0.trans b0)

/-- `cosh(Λ/4) ≤ chhL`, `Λ = log N = k/4`. -/
def chhL (pr : Pair) : ℕ := (expHi ((pr.k * 2 ^ (P - 4) : ℕ) : ℤ) +
  expHi (-((pr.k * 2 ^ (P - 4) : ℕ) : ℤ)) + 1) / 2

lemma fx_k16 (pr : Pair) : fx P (pr.k * 2 ^ (P - 4)) = Real.log pr.N / 4 := by
  rw [log_N, fx_mul_nat]; unfold fx; norm_num; ring

/-- **`cosh²(log N/4) ≤ chhL²`** for `k/16 ≤ 2^12`. -/
theorem cosh_sq_le_L (pr : Pair) (hk : pr.k * 2 ^ (P - 4) ≤ 2 ^ (P + nsq)) :
    Real.cosh (Real.log pr.N / 4) ^ 2 ≤ fx P pr.chhL ^ 2 := by
  have hz : ((pr.k * 2 ^ (P - 4) : ℕ) : ℤ) ≤ 2 ^ (P + nsq) := by exact_mod_cast hk
  have h1 := expHi_spec hz
  have h2 := expHi_spec (z := -((pr.k * 2 ^ (P - 4) : ℕ) : ℤ)) (by
    have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
    omega)
  rw [fz_natCast, fx_k16] at h1
  rw [fz_neg, fz_natCast, fx_k16] at h2
  have hc : Real.cosh (Real.log pr.N / 4) ≤ fx P pr.chhL := by
    rw [Real.cosh_eq]
    unfold chhL
    generalize expHi ((pr.k * 2 ^ (P - 4) : ℕ) : ℤ) = A at h1 ⊢
    generalize expHi (-((pr.k * 2 ^ (P - 4) : ℕ) : ℤ)) = B at h2 ⊢
    have hd : ((A + B : ℕ) : ℝ) ≤ 2 * (((A + B + 1) / 2 : ℕ) : ℝ) := by
      have : A + B ≤ 2 * ((A + B + 1) / 2) := by omega
      exact_mod_cast this
    push_cast at hd
    unfold fx at h1 h2 ⊢
    have hp : (0 : ℝ) < 2 ^ P := by positivity
    rw [le_div_iff₀ hp] at h1 h2
    rw [div_le_div_iff₀ (by norm_num) hp]
    nlinarith
  have h0 : 0 ≤ Real.cosh (Real.log pr.N / 4) := (Real.cosh_pos _).le
  exact pow_le_pow_left₀ h0 hc 2

end Pair

end MertensNote.SBound
