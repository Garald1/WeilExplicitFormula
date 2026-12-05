/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.PairL
import MertensNote.QRH.ModelQ

/-!
# Fixed-point enclosures of the coefficients `a*_n` (QRH)

For a pair `(N, δ)` (`SBound.Pair`, checked by `Pair.okL`: `N = e^{k/4}`, `δ = dn/2^64`), the
coefficients of Proposition 2.6 are
`a*_{p^j} = (log p) (I(p^j; δ) + I(p^j; δ̄)) w(p^j)`, `δ̄ = δ + 3/4`, `w(y) = 1/(y^{7/8} + y^{1/8})`.

* `I(y; δ)` comes from `Pair.I_mem_L`. For `δ̄`, `δ̄ log N` exceeds `1`, so `u = e^{-δ̄ log N}`,
  `e^{-δ̄ℓ}` and `e^{-δ̄(2 log N - ℓ)}` are taken from the exponentials by squaring of `ExpSq`, and
  `IEval.weightI_mem` gives the enclosure (`Ib_mem`), with its own number `Jb` of terms.
* `w(y)` is bounded through `t = y^{1/8}`: `w = 1/(t^7 + t)`; `rootOk` checks `t ∈ [tl, th]/2^64`
  by eighth powers.
* `κ̄ = κ(N, δ̄)`, `J₀(δ̄)`, `J₁(δ̄)` and `J_{1/2}(δ̄)` have the bounds of `ModelBounds.lean`, from the
  enclosure of `ū` (`kappa_mem_of`, `weightJ_le_of`, `weightJ_half_le_of`, stated for any
  enclosure of `u`).
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval

/-! ### Eighth roots and the weight `w` -/

/-- `fx tl ≤ y^{1/8} ≤ fx th`, checked by eighth powers. -/
def rootOk (y tl th : ℕ) : Bool := tl ^ 8 ≤ y * 2 ^ (8 * P) && y * 2 ^ (8 * P) ≤ th ^ 8

lemma rpow_eighth_pow {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 8 : ℝ)) ^ 8 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

lemma fx_pow_eighth (r : ℕ) : fx P r ^ 8 = ((r ^ 8 : ℕ) : ℝ) / ((2 ^ (8 * P) : ℕ) : ℝ) := by
  unfold fx; push_cast; rw [div_pow, ← pow_mul, mul_comm P 8]

theorem root_mem {y tl th : ℕ} (h : rootOk y tl th = true) :
    fx P tl ≤ (y : ℝ) ^ (1 / 8 : ℝ) ∧ (y : ℝ) ^ (1 / 8 : ℝ) ≤ fx P th := by
  simp only [rootOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have ht0 : 0 ≤ (y : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hy0 _
  have hP : (0 : ℝ) < ((2 ^ (8 * P) : ℕ) : ℝ) := by positivity
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) ht0 ?_
    rw [rpow_eighth_pow hy0, fx_pow_eighth, div_le_iff₀ hP]
    exact_mod_cast h.1
  · refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (fx_nonneg _ _) ?_
    rw [rpow_eighth_pow hy0, fx_pow_eighth, le_div_iff₀ hP]
    exact_mod_cast h.2

/-- Powers of an enclosure of `t ≥ 0`. -/
lemma pow_mem {t : ℝ} {tl th : ℕ} (ht : fx P tl ≤ t ∧ t ≤ fx P th) (j : ℕ) :
    fx P (powLo tl j) ≤ t ^ j ∧ t ^ j ≤ fx P (IEval.powHi P th j) := by
  have ht0 : 0 ≤ t := (fx_nonneg _ _).trans ht.1
  exact ⟨fx_powLo_le ht.1 j, IEval.le_powHi ht0 ht.2 j⟩

/-- `(p^j)^{1/8} = (p^{1/8})^j`. -/
lemma rpow_eighth_natPow (p j : ℕ) :
    ((p ^ j : ℕ) : ℝ) ^ (1 / 8 : ℝ) = ((p : ℝ) ^ (1 / 8 : ℝ)) ^ j := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

/-- `w(y) = 1/(y^{7/8} + y^{1/8})`. -/
noncomputable def wq (y : ℝ) : ℝ := 1 / (y ^ (7 / 8 : ℝ) + y ^ (1 / 8 : ℝ))

lemma rpow_seven_eighths {y : ℝ} (hy : 0 ≤ y) : y ^ (7 / 8 : ℝ) = (y ^ (1 / 8 : ℝ)) ^ 7 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

lemma wq_eq {y : ℝ} (hy : 0 ≤ y) : wq y = 1 / ((y ^ (1 / 8 : ℝ)) ^ 7 + y ^ (1 / 8 : ℝ)) := by
  rw [wq, rpow_seven_eighths hy]

/-- Bounds for `w` from `t = y^{1/8} ∈ [tl, th]`. -/
def wHi (tl : ℕ) : ℕ := divHi P (2 ^ P) (powLo tl 7 + tl)
def wLo (th : ℕ) : ℕ := divLo P (2 ^ P) (IEval.powHi P th 7 + th)

theorem w_mem {y : ℝ} (hy : 0 ≤ y) {tl th : ℕ}
    (ht : fx P tl ≤ y ^ (1 / 8 : ℝ) ∧ y ^ (1 / 8 : ℝ) ≤ fx P th) (htl : 0 < tl) :
    fx P (wLo th) ≤ wq y ∧ wq y ≤ fx P (wHi tl) := by
  rw [wq_eq hy]
  set t := y ^ (1 / 8 : ℝ)
  have ht0 : 0 ≤ t := (fx_nonneg _ _).trans ht.1
  have h7 := pow_mem ht 7
  have hlo : fx P (powLo tl 7 + tl) ≤ t ^ 7 + t := by rw [fx_add]; linarith [h7.1, ht.1]
  have hhi : t ^ 7 + t ≤ fx P (IEval.powHi P th 7 + th) := by rw [fx_add]; linarith [h7.2, ht.2]
  have hpos : 0 < t ^ 7 + t := by
    have : 0 < fx P tl := fx_pos htl
    have : 0 < t := lt_of_lt_of_le this ht.1
    positivity
  constructor
  · exact divLo_le (fx_two_pow P).le hhi hpos
  · exact le_divHi (by omega) zero_le_one (fx_two_pow P).ge hlo

lemma wq_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ wq y := by
  unfold wq; positivity

/-- `w(y) ≤ y^{-7/8}`. -/
lemma wq_le {y : ℝ} (hy : 0 < y) : wq y ≤ y ^ (-(7 / 8) : ℝ) := by
  unfold wq
  rw [Real.rpow_neg hy.le, ← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hy _)
    (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))

/-! ### `δ̄ = δ + 3/4` -/

namespace QP

variable (pr : Pair)

/-- `δ̄ = dnb/2^64`. -/
def dnb : ℕ := pr.dn + 3 * 2 ^ (P - 2)

/-- `δ̄ log N`, exact when `4 ∣ dn k`. -/
def xub : ℕ := dnb pr * pr.k / 4

/-- `ū = e^{-δ̄ log N}`. -/
def ubl : ℕ := expLo (-(xub pr : ℤ))
def ubh : ℕ := expHi (-(xub pr : ℤ))

/-- The tail factor of (2.3) for `δ̄`, with `Jb` terms. -/
def RbH (Jb : ℕ) : ℕ := rBound P (ubl pr) (ubh pr) Jb

/-- `e^{-δ̄ℓ}` and `e^{-δ̄(2 log N - ℓ)}`. -/
def Ebl (lh : ℕ) : ℕ := expLo (-(mulHi P (dnb pr) lh : ℤ))
def Ebh (ll : ℕ) : ℕ := expHi (-(mulLo P (dnb pr) ll : ℤ))
def Fbl (ll : ℕ) : ℕ := expLo (-(mulHi P (dnb pr) (2 * pr.lam - ll) : ℤ))
def Fbh (lh : ℕ) : ℕ := expHi (-(mulLo P (dnb pr) (2 * pr.lam - lh) : ℤ))

/-- Bounds for `I(y; δ̄)`, `log y ∈ [ll, lh]/2^64`. -/
def Ibhi (Jb ll : ℕ) : ℕ :=
  highI P pr.lam ll (Ebh pr ll) (Fbl pr ll) (ubl pr) (ubh pr) (RbH pr Jb) Jb
def Iblo (Jb lh : ℕ) : ℕ :=
  lowI P pr.lam lh (Ebl pr lh) (Fbh pr lh) (ubl pr) (ubh pr) (RbH pr Jb) Jb

/-- The checks on a pair for `δ̄`, besides `Pair.okL`. -/
def okB : Bool := ubh pr < 2 ^ P && 0 < mulLo P (2 ^ P - ubh pr) (2 ^ P - ubh pr)

variable {pr}

lemma fx_dnb : fx P (dnb pr) = pr.δ + 3 / 4 := by
  unfold dnb Pair.δ; rw [fx_add, fx_mul_nat]; unfold fx; norm_num

lemma fx_xub (h : pr.okL = true) : fx P (xub pr) = (pr.δ + 3 / 4) * Real.log pr.N := by
  obtain ⟨-, -, h4, -⟩ := Pair.okL_spec h
  have h4' : dnb pr * pr.k % 4 = 0 := by
    unfold dnb
    have : 3 * 2 ^ (P - 2) * pr.k % 4 = 0 := by
      rw [show 3 * 2 ^ (P - 2) * pr.k = 4 * (3 * 2 ^ (P - 4) * pr.k) by
        rw [show P - 2 = (P - 4) + 2 by norm_num, pow_add]; ring]
      exact Nat.mul_mod_right _ _
    rw [add_mul]; omega
  rw [Pair.log_N, ← fx_dnb, xub]
  have e : dnb pr * pr.k / 4 * 4 = dnb pr * pr.k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h4')
  unfold fx
  have : ((dnb pr * pr.k / 4 : ℕ) : ℝ) = (dnb pr : ℝ) * pr.k / 4 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast e
  rw [this]; ring

lemma ub_mem (h : pr.okL = true) :
    fx P (ubl pr) ≤ Real.exp (-(pr.δ + 3 / 4) * Real.log pr.N) ∧
      Real.exp (-(pr.δ + 3 / 4) * Real.log pr.N) ≤ fx P (ubh pr) := by
  have e : -(pr.δ + 3 / 4) * Real.log pr.N = fz (-(xub pr : ℤ)) := by
    rw [fz_neg, fz_natCast, fx_xub h]; ring
  rw [e]
  have h2 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
  exact ⟨expLo_spec _, expHi_spec (by have := Int.natCast_nonneg (xub pr); omega)⟩

lemma okB_spec (h : okB pr = true) : ubh pr < 2 ^ P ∧ 0 < mulLo P (2 ^ P - ubh pr) (2 ^ P - ubh pr) := by
  simpa [okB] using h

lemma Rb_le (h : pr.okL = true) (hb : okB pr = true) (Jb : ℕ) :
    Real.exp (-(pr.δ + 3 / 4) * Real.log pr.N) ^ Jb * ((Jb : ℝ) + 1 -
        Jb * Real.exp (-(pr.δ + 3 / 4) * Real.log pr.N)) /
      (1 - Real.exp (-(pr.δ + 3 / 4) * Real.log pr.N)) ^ 2 ≤ fx P (RbH pr Jb) := by
  obtain ⟨h1, h2⟩ := okB_spec hb
  have hu := ub_mem h
  have hul : ubl pr ≤ ubh pr := by
    have := hu.1.trans hu.2
    unfold fx at this
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp this
  exact rBound_spec hu.1 hu.2 h1.le (hul.trans h1.le) h2

/-- **`I(y; δ̄)` in fixed point.** -/
theorem Ib_mem (h : pr.okL = true) (hb : okB pr = true) (Jb : ℕ) {y : ℝ} (hy : 1 < y)
    (hyN : y < pr.N) {ll lh : ℕ} (hl : fx P ll ≤ Real.log y ∧ Real.log y ≤ fx P lh)
    (hll0 : 0 < ll) (hlh2 : lh < 2 * pr.lam) :
    fx P (Iblo pr Jb lh) ≤ weightI pr.N (pr.δ + 3 / 4) y ∧
      weightI pr.N (pr.δ + 3 / 4) y ≤ fx P (Ibhi pr Jb ll) := by
  have hN := Pair.one_lt_N_L h
  have hδ := Pair.δ_pos_L h
  have hδb : 0 < pr.δ + 3 / 4 := by linarith
  have hl0 : 0 ≤ Real.log y := (Real.log_pos hy).le
  have hlam := Pair.fx_lam pr
  have hlN : Real.log y < Real.log pr.N := Real.log_lt_log (by linarith) hyN
  have hdnb := fx_dnb (pr := pr)
  set δb := pr.δ + 3 / 4 with hδbdef
  -- `δ̄ℓ` and `δ̄(2Λ - ℓ)` in fixed point
  have hx1 : fx P (mulLo P (dnb pr) ll) ≤ δb * Real.log y := by
    rw [← hdnb]; exact mulLo_le le_rfl hl.1
  have hx2 : δb * Real.log y ≤ fx P (mulHi P (dnb pr) lh) := by
    rw [← hdnb]; exact le_mulHi (fx_nonneg _ _) hl0 le_rfl hl.2
  have hlh2' : lh ≤ 2 * pr.lam := hlh2.le
  have hll2' : ll ≤ 2 * pr.lam := by
    have : fx P ll ≤ fx P lh := hl.1.trans hl.2
    exact (fx_le_fx_iff.mp this).trans hlh2'
  have hfx2l : ∀ m : ℕ, m ≤ 2 * pr.lam → fx P (2 * pr.lam - m) = 2 * Real.log pr.N - fx P m := by
    intro m hm
    unfold fx; rw [Nat.cast_sub hm]; push_cast
    rw [← hlam]; unfold fx; ring
  have hy1 : fx P (mulLo P (dnb pr) (2 * pr.lam - lh)) ≤ δb * (2 * Real.log pr.N - Real.log y) := by
    rw [← hdnb]
    refine mulLo_le le_rfl ?_
    rw [hfx2l lh hlh2']; linarith [hl.2]
  have hy2 : δb * (2 * Real.log pr.N - Real.log y) ≤ fx P (mulHi P (dnb pr) (2 * pr.lam - ll)) := by
    rw [← hdnb]
    refine le_mulHi (fx_nonneg _ _) (by linarith) le_rfl ?_
    rw [hfx2l ll hll2']; linarith [hl.1]
  have hz : ∀ a : ℕ, (-(a : ℤ)) ≤ 2 ^ (P + nsq) := fun a ↦ by
    have := Int.natCast_nonneg a
    have h2 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
    omega
  have hE1 : fx P (Ebl pr lh) ≤ Real.exp (-δb * Real.log y) := by
    refine (expLo_spec _).trans (Real.exp_le_exp.mpr ?_)
    rw [fz_neg, fz_natCast]; linarith
  have hE2 : Real.exp (-δb * Real.log y) ≤ fx P (Ebh pr ll) := by
    refine (Real.exp_le_exp.mpr ?_).trans (expHi_spec (hz _))
    rw [fz_neg, fz_natCast]; linarith
  have hF1 : fx P (Fbl pr ll) ≤ Real.exp (-δb * (2 * Real.log pr.N - Real.log y)) := by
    refine (expLo_spec _).trans (Real.exp_le_exp.mpr ?_)
    rw [fz_neg, fz_natCast]; linarith
  have hF2 : Real.exp (-δb * (2 * Real.log pr.N - Real.log y)) ≤ fx P (Fbh pr lh) := by
    refine (Real.exp_le_exp.mpr ?_).trans (expHi_spec (hz _))
    rw [fz_neg, fz_natCast]; linarith
  have hu := ub_mem h
  exact weightI_mem hN hδb hy hyN hlam hl.1 hl.2 hll0 hlh2 hE1 hE2 hF1 hF2 hu.1 hu.2 (Rb_le h hb Jb)

end QP

/-! ### `κ`, `J₀`, `J₁`, `J_{1/2}` from any enclosure of `u` -/

section Generic

variable {N δ : ℝ} {ul uh : ℕ}

lemma one_sub_u_mem_of (hu : fx P ul ≤ Real.exp (-δ * Real.log N) ∧
      Real.exp (-δ * Real.log N) ≤ fx P uh) (huh : uh ≤ 2 ^ P) :
    fx P (2 ^ P - uh) ≤ 1 - Real.exp (-δ * Real.log N) ∧
      1 - Real.exp (-δ * Real.log N) ≤ fx P (2 ^ P - ul) := by
  have hul : ul ≤ 2 ^ P := (fx_le_fx_iff.mp (hu.1.trans hu.2)).trans huh
  have e : ∀ x : ℕ, x ≤ 2 ^ P → fx P (2 ^ P - x) = 1 - fx P x := fun x hx ↦ by
    unfold fx; rw [Nat.cast_sub hx]; push_cast; field_simp
  rw [e _ huh, e _ hul]
  constructor <;> linarith [hu.1, hu.2]

/-- `w = -log(1 - u) ∈ [wl, wh]/2^64`, from `Pair.wOk`-style checks on any enclosure of `u`. -/
theorem w_mem_of (hu : fx P ul ≤ Real.exp (-δ * Real.log N) ∧
      Real.exp (-δ * Real.log N) ≤ fx P uh) (huh : uh < 2 ^ P) {wl wh : ℕ}
    (hw1 : expBigHi wh ≤ 2 ^ P - uh) (hw2 : 2 ^ P - ul ≤ expBigLo wl) :
    fx P wl ≤ -Real.log (1 - Real.exp (-δ * Real.log N)) ∧
      -Real.log (1 - Real.exp (-δ * Real.log N)) ≤ fx P wh := by
  have hd := one_sub_u_mem_of hu huh.le
  have hpos : 0 < 1 - Real.exp (-δ * Real.log N) := (fx_pos (by omega : 0 < 2 ^ P - uh)).trans_le hd.1
  constructor
  · have : 1 - Real.exp (-δ * Real.log N) ≤ Real.exp (-fx P wl) :=
      hd.2.trans ((fx_mono hw2).trans (expBig_spec wl).1)
    have := Real.log_le_log hpos this
    rw [Real.log_exp] at this
    linarith
  · have : Real.exp (-fx P wh) ≤ 1 - Real.exp (-δ * Real.log N) :=
      (expBig_spec wh).2.trans ((fx_mono hw1).trans hd.1)
    have := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at this
    linarith

lemma kappa_eq_of (hN : 0 < N) : kappa N δ = -Real.log (1 - Real.exp (-δ * Real.log N)) / Real.log N := by
  rw [kappa, Real.rpow_def_of_pos hN, one_div, Real.log_inv]
  ring_nf

theorem kappa_mem_of (hN : 1 < N) (hu : fx P ul ≤ Real.exp (-δ * Real.log N) ∧
      Real.exp (-δ * Real.log N) ≤ fx P uh) (huh : uh < 2 ^ P) {wl wh : ℕ}
    (hw1 : expBigHi wh ≤ 2 ^ P - uh) (hw2 : 2 ^ P - ul ≤ expBigLo wl) :
    fx P wl / Real.log N ≤ kappa N δ ∧ kappa N δ ≤ fx P wh / Real.log N := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hw' := w_mem_of hu huh hw1 hw2
  rw [kappa_eq_of (by linarith)]
  exact ⟨div_le_div_of_nonneg_right hw'.1 hL.le, div_le_div_of_nonneg_right hw'.2 hL.le⟩

lemma weightJ_eq_of (hN : 1 < N) (hδ : 0 < δ) :
    weightJ N δ 0 = 4 * Real.exp (-δ * Real.log N) / (Real.log N * (1 - Real.exp (-δ * Real.log N))) ∧
      weightJ N δ 1 = 4 / Real.log N ^ 2 *
        (2 * Real.exp (-δ * Real.log N) * (δ * Real.log N / 2) / (1 - Real.exp (-δ * Real.log N)) -
          Real.log (1 - Real.exp (-δ * Real.log N))) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  obtain ⟨h0, h1, -⟩ := proof_weightJ_closed N δ hN hδ
  set v := δ * Real.log N / 2 with hv
  have hv0 : 0 < v := by positivity
  have hu : Real.exp (-(2 * v)) = Real.exp (-δ * Real.log N) := by rw [hv]; ring_nf
  have hu1 : Real.exp (-δ * Real.log N) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < 1 - Real.exp (-δ * Real.log N) := by linarith
  have hcoth := coth_eq_of_pos hv0
  rw [hu] at hcoth
  have hsinh : 2 * Real.sinh v = Real.exp v * (1 - Real.exp (-δ * Real.log N)) := by
    rw [Real.sinh_eq, ← hu, mul_sub, ← Real.exp_add]; ring_nf
  have hlog : Real.log (2 * Real.sinh v) = v + Real.log (1 - Real.exp (-δ * Real.log N)) := by
    rw [hsinh, Real.log_mul (Real.exp_pos v).ne' hd.ne', Real.log_exp]
  set u := Real.exp (-δ * Real.log N) with hu_def
  have hd' : 1 - u ≠ 0 := hd.ne'
  refine ⟨?_, ?_⟩
  · rw [h0, hcoth]
    field_simp
    ring
  · rw [h1, hcoth, hlog, hv]
    field_simp
    ring

/-- **Upper bounds for `J₀` and `J₁`**, with `x ≥ δ log N` (`fx xu`). -/
theorem weightJ_le_of (hN : 1 < N) (hδ : 0 < δ) (hu : fx P ul ≤ Real.exp (-δ * Real.log N) ∧
      Real.exp (-δ * Real.log N) ≤ fx P uh) (huh : uh < 2 ^ P) {wl wh xu : ℕ}
    (hw1 : expBigHi wh ≤ 2 ^ P - uh) (hw2 : 2 ^ P - ul ≤ expBigLo wl)
    (hxu : δ * Real.log N ≤ fx P xu) :
    weightJ N δ 0 ≤ 4 * fx P uh / (Real.log N * fx P (2 ^ P - uh)) ∧
      weightJ N δ 1 ≤ 4 / Real.log N ^ 2 * (2 * fx P uh * (fx P xu / 2) / fx P (2 ^ P - uh) + fx P wh) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hd := one_sub_u_mem_of hu huh.le
  have hw' := w_mem_of hu huh hw1 hw2
  have hd0 : 0 < fx P (2 ^ P - uh) := fx_pos (by omega)
  obtain ⟨e0, e1⟩ := weightJ_eq_of hN hδ
  set u := Real.exp (-δ * Real.log N) with hu_def
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hq : u / (1 - u) ≤ fx P uh / fx P (2 ^ P - uh) := by
    rw [div_le_div_iff₀ (hd0.trans_le hd.1) hd0]
    have := hu.2
    have := hd.1
    nlinarith [fx_nonneg P uh]
  constructor
  · rw [e0]
    have e : 4 * u / (Real.log N * (1 - u)) = 4 / Real.log N * (u / (1 - u)) := by field_simp
    have e' : 4 * fx P uh / (Real.log N * fx P (2 ^ P - uh)) =
        4 / Real.log N * (fx P uh / fx P (2 ^ P - uh)) := by field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  · rw [e1]
    have hx0 : 0 ≤ δ * Real.log N / 2 := by positivity
    have e : 2 * u * (δ * Real.log N / 2) / (1 - u) = 2 * (δ * Real.log N / 2) * (u / (1 - u)) := by
      have : (1 - u) ≠ 0 := (hd0.trans_le hd.1).ne'
      field_simp
    have e' : 2 * fx P uh * (fx P xu / 2) / fx P (2 ^ P - uh) =
        2 * (fx P xu / 2) * (fx P uh / fx P (2 ^ P - uh)) := by field_simp
    rw [e, e']
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by linarith [hw'.2])) (by positivity)
    have hq0 : 0 ≤ u / (1 - u) := div_nonneg hu0 (hd0.le.trans hd.1)
    exact mul_le_mul (by linarith) hq hq0 (by linarith [fx_nonneg P xu])

/-- **`J_{1/2} ≤ √(J₀J₁)`**, with the bounds above. -/
theorem weightJ_half_le_of (hN : 1 < N) (hδ : 0 < δ) (hu : fx P ul ≤ Real.exp (-δ * Real.log N) ∧
      Real.exp (-δ * Real.log N) ≤ fx P uh) (huh : uh < 2 ^ P) {wl wh xu : ℕ}
    (hw1 : expBigHi wh ≤ 2 ^ P - uh) (hw2 : 2 ^ P - ul ≤ expBigLo wl)
    (hxu : δ * Real.log N ≤ fx P xu) :
    weightJ N δ (1 / 2) ≤
      Real.sqrt (4 * fx P uh / (Real.log N * fx P (2 ^ P - uh)) *
        (4 / Real.log N ^ 2 * (2 * fx P uh * (fx P xu / 2) / fx P (2 ^ P - uh) + fx P wh))) := by
  obtain ⟨-, -, hhalf⟩ := proof_weightJ_closed N δ hN hδ
  obtain ⟨b0, b1⟩ := weightJ_le_of hN hδ hu huh hw1 hw2 hxu
  have hL : 0 < Real.log N := Real.log_pos hN
  obtain ⟨e0, e1⟩ := weightJ_eq_of hN hδ
  have hu1 : Real.exp (-δ * Real.log N) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < 1 - Real.exp (-δ * Real.log N) := by linarith
  have hJ0 : 0 ≤ weightJ N δ 0 := by rw [e0]; have := Real.exp_pos (-δ * Real.log N); positivity
  refine hhalf.trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul b0 b1 (by
    rw [e1]
    have hw' := w_mem_of hu huh hw1 hw2
    have : 0 ≤ -Real.log (1 - Real.exp (-δ * Real.log N)) := (fx_nonneg _ _).trans hw'.1
    have := Real.exp_pos (-δ * Real.log N)
    have : 0 ≤ 2 * Real.exp (-δ * Real.log N) * (δ * Real.log N / 2) /
      (1 - Real.exp (-δ * Real.log N)) := by positivity
    have : (0 : ℝ) ≤ 4 / Real.log N ^ 2 := by positivity
    nlinarith) (hJ0.trans b0)

end Generic

/-! ### The coefficients -/

/-- `a*_{p^j} = (log p)(I(p^j; δ) + I(p^j; δ̄)) w(p^j)` for `p` prime, `j ≥ 1`. -/
lemma coeffAQ_prime_pow {N δ : ℝ} {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    coeffAQ N δ (p ^ j) = Real.log p *
      (weightI N δ ((p ^ j : ℕ) : ℝ) + weightI N (δ + 3 / 4) ((p ^ j : ℕ) : ℝ)) *
        wq ((p ^ j : ℕ) : ℝ) := by
  rw [coeffAQ, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp, wq]
  ring

/-- Upper and lower bounds for `a*`. -/
def aHi (lh IH IbH wH : ℕ) : ℕ := mulHi P lh (mulHi P (IH + IbH) wH)
def aLo (ll IL IbL wL : ℕ) : ℕ := mulLo P ll (mulLo P (IL + IbL) wL)

/-- **Enclosure of `a*_{p^j}`** from enclosures of `log p`, the two `I`s and `(p^j)^{1/8}`. -/
theorem coeffAQ_mem {N δ : ℝ} {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    {ll lh IL IH IbL IbH tl th : ℕ}
    (hl : fx P ll ≤ Real.log p ∧ Real.log p ≤ fx P lh)
    (hI : fx P IL ≤ weightI N δ ((p ^ j : ℕ) : ℝ) ∧ weightI N δ ((p ^ j : ℕ) : ℝ) ≤ fx P IH)
    (hIb : fx P IbL ≤ weightI N (δ + 3 / 4) ((p ^ j : ℕ) : ℝ) ∧
      weightI N (δ + 3 / 4) ((p ^ j : ℕ) : ℝ) ≤ fx P IbH)
    (ht : fx P tl ≤ ((p ^ j : ℕ) : ℝ) ^ (1 / 8 : ℝ) ∧ ((p ^ j : ℕ) : ℝ) ^ (1 / 8 : ℝ) ≤ fx P th)
    (htl : 0 < tl) :
    fx P (aLo ll IL IbL (wLo th)) ≤ coeffAQ N δ (p ^ j) ∧
      coeffAQ N δ (p ^ j) ≤ fx P (aHi lh IH IbH (wHi tl)) := by
  rw [coeffAQ_prime_pow hp hj]
  have hy0 : (0 : ℝ) ≤ ((p ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hw := w_mem hy0 ht htl
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hI0 : 0 ≤ weightI N δ ((p ^ j : ℕ) : ℝ) := (fx_nonneg _ _).trans hI.1
  have hIb0 : 0 ≤ weightI N (δ + 3 / 4) ((p ^ j : ℕ) : ℝ) := (fx_nonneg _ _).trans hIb.1
  have hw0 := wq_nonneg hy0
  have hs1 : fx P (IL + IbL) ≤ weightI N δ ((p ^ j : ℕ) : ℝ) + weightI N (δ + 3 / 4) ((p ^ j : ℕ) : ℝ) := by
    rw [fx_add]; linarith [hI.1, hIb.1]
  have hs2 : weightI N δ ((p ^ j : ℕ) : ℝ) + weightI N (δ + 3 / 4) ((p ^ j : ℕ) : ℝ) ≤ fx P (IH + IbH) := by
    rw [fx_add]; linarith [hI.2, hIb.2]
  constructor
  · unfold aLo
    rw [mul_assoc]
    exact mulLo_le hl.1 (mulLo_le hs1 hw.1)
  · unfold aHi
    rw [mul_assoc]
    exact le_mulHi hlog0 (mul_nonneg (by positivity) hw0) hl.2
      (le_mulHi (by positivity) hw0 hs2 hw.2)

end MertensNote.QRHNum
