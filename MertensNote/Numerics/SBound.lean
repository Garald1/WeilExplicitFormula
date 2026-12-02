/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.IEval
import MertensNote.Numerics.Sieve
import MertensNote.Proofs.TrigMax
import MertensNote.Model
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified bounds `S ≥ max X` for the model of §3.1

For `N = e^{k/4}` and `δ = dn/2^64`, `checkPair` verifies a certificate and `sBound_of_check`
turns its success into `∀ θ, modelX N δ θ ≤ S`. The bound is

  `S = ∑_{p < P₀} B_p + ∑_{bins (A, B]} ((cB - Σ) f(A) + (Σ - cA) f(B))/(B - A)`,

where `B_p ≥ max_θ Y_p(θ)` for the primes `p < P₀ = 1000` (`primeBound`: one harmonic, two
harmonics exactly, or the node bound of `TrigMax`), and the primes `P₀ ≤ p < N`, which have one
harmonic, are grouped in bins `(A, B]` on which `f(y) = (log y) y^{-1/2} I(y)` is convex
(`Convexity.convexOn_fI`); `c` and `Σ` are the number and the sum of the primes of the bin, read
off a sieve (`Sieve.primeMask`, `Sieve.binData`).

All the arithmetic is in fixed point with `P = 64` bits (`Fixed`), and `I(y)` comes from
`IEval.weightI_mem`. Logarithms are not computed but checked: the certificate gives
`ℓ_lo ≤ log y ≤ ℓ_hi`, and `logOk` verifies `y e^{-ℓ_lo} ≥ 1 ≥ y e^{-ℓ_hi}`.
-/

namespace MertensNote.SBound

open MertensNote.Fixed MertensNote.IEval Finset

/-- The precision. -/
abbrev P : ℕ := 64

/-- Taylor terms for `e^{-t}`, `t ∈ [0, 1]`. -/
abbrev K : ℕ := 24

lemma P_pos : 2 ≤ P := by norm_num

/-! ### `e^{-x}` for `x ≥ 0` -/

/-- `x^k`, rounded down. -/
def powLo (x : ℕ) : ℕ → ℕ
  | 0 => 2 ^ P
  | k + 1 => mulLo P (powLo x k) x

lemma fx_powLo_le {x : ℕ} {u : ℝ} (hx : fx P x ≤ u) : ∀ k, fx P (powLo x k) ≤ u ^ k
  | 0 => by simp [powLo, fx_two_pow]
  | k + 1 => by
    rw [pow_succ, powLo]
    exact mulLo_le (fx_powLo_le hx k) hx

/-- Lower and upper bounds for `e^{-1/4}`. -/
def q4l : ℕ := expNegLo P (2 ^ (P - 2)) K
def q4h : ℕ := expNegHi P (2 ^ (P - 2)) K

lemma fx_quarter : fx P (2 ^ (P - 2)) = 1 / 4 := by
  unfold fx; norm_num

lemma q4_spec : fx P q4l ≤ Real.exp (-(1 / 4)) ∧ Real.exp (-(1 / 4)) ≤ fx P q4h := by
  have h1 : 2 ^ (P - 2) ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a := fx_expNegLo_le (P := P) (K := K) h1 (by norm_num)
  have b := le_fx_expNegHi (P := P) (K := K) h1 (by norm_num)
  rw [fx_quarter] at a b
  exact ⟨a, b⟩

/-- `e^{-x}` for `x = fx P n ≥ 0` of any size: `e^{-m/4} e^{-r}`, `m = ⌊4x⌋`. -/
def expBigLo (n : ℕ) : ℕ := mulLo P (powLo q4l (n / 2 ^ (P - 2))) (expNegLo P (n % 2 ^ (P - 2)) K)
def expBigHi (n : ℕ) : ℕ := mulHi P (IEval.powHi P q4h (n / 2 ^ (P - 2)))
  (expNegHi P (n % 2 ^ (P - 2)) K)

lemma exp_split (n : ℕ) : Real.exp (-fx P n) =
    Real.exp (-(1 / 4)) ^ (n / 2 ^ (P - 2)) * Real.exp (-fx P (n % 2 ^ (P - 2))) := by
  have e : fx P n = (n / 2 ^ (P - 2) : ℕ) * (1 / 4) + fx P (n % 2 ^ (P - 2)) := by
    have h := Nat.div_add_mod n (2 ^ (P - 2))
    rw [← fx_quarter, ← fx_mul_nat, ← fx_add, mul_comm]
    congr 1
    omega
  rw [e, ← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf

lemma expBig_spec (n : ℕ) :
    fx P (expBigLo n) ≤ Real.exp (-fx P n) ∧ Real.exp (-fx P n) ≤ fx P (expBigHi n) := by
  have hr : n % 2 ^ (P - 2) ≤ 2 ^ P :=
    (Nat.mod_lt _ (by positivity)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 := fx_expNegLo_le (P := P) (K := K) hr (by norm_num)
  have h2 := le_fx_expNegHi (P := P) (K := K) hr (by norm_num)
  rw [exp_split]
  refine ⟨mulLo_le (fx_powLo_le q4_spec.1 _) h1, ?_⟩
  exact le_mulHi (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le
    (IEval.le_powHi (Real.exp_pos _).le q4_spec.2 _) h2

/-! ### Logarithms and square roots, checked -/

/-- `ℓ_lo ≤ log y ≤ ℓ_hi`, checked through `y e^{-ℓ_lo} ≥ 1 ≥ y e^{-ℓ_hi}`. -/
def logOk (y ll lh : ℕ) : Bool := 2 ^ P ≤ y * expBigLo ll && y * expBigHi lh ≤ 2 ^ P

lemma log_mem {y ll lh : ℕ} (hy : 0 < y) (h : logOk y ll lh = true) :
    fx P ll ≤ Real.log y ∧ Real.log y ≤ fx P lh := by
  simp only [logOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have e1 := (expBig_spec ll).1
  have e2 := (expBig_spec lh).2
  have hfx : ∀ m : ℕ, (y : ℝ) * fx P m = ((y * m : ℕ) : ℝ) / 2 ^ P := fun m ↦ by
    unfold fx; push_cast; ring
  constructor
  · rw [Real.le_log_iff_exp_le hy']
    have : 1 ≤ (y : ℝ) * Real.exp (-fx P ll) := by
      calc (1 : ℝ) ≤ ((y * expBigLo ll : ℕ) : ℝ) / 2 ^ P := by
            rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h.1
        _ = y * fx P (expBigLo ll) := (hfx _).symm
        _ ≤ y * Real.exp (-fx P ll) := mul_le_mul_of_nonneg_left e1 hy'.le
    rw [Real.exp_neg] at this
    have hpos := Real.exp_pos (fx P ll)
    rw [← div_eq_mul_inv, one_le_div hpos] at this
    exact this
  · rw [Real.log_le_iff_le_exp hy']
    have : (y : ℝ) * Real.exp (-fx P lh) ≤ 1 := by
      calc (y : ℝ) * Real.exp (-fx P lh) ≤ y * fx P (expBigHi lh) :=
            mul_le_mul_of_nonneg_left e2 hy'.le
        _ = ((y * expBigHi lh : ℕ) : ℝ) / 2 ^ P := hfx _
        _ ≤ 1 := by rw [div_le_iff₀ (by positivity), one_mul]; exact_mod_cast h.2
    rw [Real.exp_neg] at this
    have hpos := Real.exp_pos (fx P lh)
    rw [← div_eq_mul_inv, div_le_one hpos] at this
    exact this

/-- `r_lo ≤ y^{-1/2} ≤ r_hi`, checked by squaring. -/
def sqrtOk (y rl rh : ℕ) : Bool := rl * rl * y ≤ 2 ^ (2 * P) && 2 ^ (2 * P) ≤ rh * rh * y

lemma invSqrt_mem {y rl rh : ℕ} (hy : 0 < y) (h : sqrtOk y rl rh = true) :
    fx P rl ≤ 1 / Real.sqrt y ∧ 1 / Real.sqrt y ≤ fx P rh := by
  simp only [sqrtOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy'
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy'.le
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have e : ∀ r : ℕ, (fx P r * Real.sqrt y) ^ 2 = ((r * r * y : ℕ) : ℝ) / ((2 ^ (2 * P) : ℕ) : ℝ) := by
    intro r; unfold fx; rw [mul_pow, div_pow, hsq]; push_cast; rw [pow_mul]; ring
  constructor
  · rw [le_div_iff₀ hs]
    have h1 : (fx P rl * Real.sqrt y) ^ 2 ≤ 1 := by
      rw [e, div_le_one (by positivity)]; exact_mod_cast h.1
    nlinarith [fx_nonneg P rl, mul_nonneg (fx_nonneg P rl) hs.le]
  · rw [div_le_iff₀ hs]
    have h1 : 1 ≤ (fx P rh * Real.sqrt y) ^ 2 := by
      rw [e, one_le_div (by positivity)]; exact_mod_cast h.2
    nlinarith [fx_nonneg P rh, mul_nonneg (fx_nonneg P rh) hs.le]

/-! ### The pair `(N, δ)` -/

/-- `N = e^{k/4}`, `δ = dn/2^64`, `M = ⌈N⌉₊`, `J` terms of (2.3). -/
structure Pair where
  k : ℕ
  dn : ℕ
  M : ℕ
  J : ℕ
  deriving Repr

namespace Pair

/-- `N = e^{k/4}`. -/
noncomputable def N (pr : Pair) : ℝ := Real.exp (pr.k / 4)

/-- `δ = dn/2^64`. -/
noncomputable def δ (pr : Pair) : ℝ := fx P pr.dn

/-- `log N` in fixed point (exact). -/
def lam (pr : Pair) : ℕ := pr.k * 2 ^ (P - 2)

/-- `δ log N` in fixed point (exact when `4 ∣ dn k`). -/
def xu (pr : Pair) : ℕ := pr.dn * pr.k / 4

/-- Bounds for `u = e^{-δ log N}`. -/
def ul (pr : Pair) : ℕ := expNegLo P pr.xu K
def uh (pr : Pair) : ℕ := expNegHi P pr.xu K

/-- A bound for `u^J (J + 1 - Ju)/(1 - u)²`. -/
def RH (pr : Pair) : ℕ := rBound P pr.ul pr.uh pr.J

/-- The checks on the pair itself. -/
def ok (pr : Pair) : Bool :=
  0 < pr.k && 0 < pr.dn && pr.dn * pr.k % 4 == 0 && pr.xu ≤ 2 ^ P && pr.uh < 2 ^ P &&
    0 < mulLo P (2 ^ P - pr.uh) (2 ^ P - pr.uh) &&
    2 ^ P ≤ pr.M * powLo q4l pr.k && (pr.M - 1) * IEval.powHi P q4h pr.k < 2 ^ P && 2 ≤ pr.M

lemma log_N (pr : Pair) : Real.log pr.N = pr.k / 4 := by rw [N, Real.log_exp]

lemma fx_lam (pr : Pair) : fx P pr.lam = Real.log pr.N := by
  rw [log_N, lam, fx_mul_nat, fx_quarter]; ring

lemma one_lt_N {pr : Pair} (h : pr.ok = true) : 1 < pr.N := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [N, Real.one_lt_exp_iff]
  have : (0 : ℝ) < pr.k := by exact_mod_cast h.1.1.1.1.1.1.1.1
  positivity

lemma δ_pos {pr : Pair} (h : pr.ok = true) : 0 < pr.δ := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact fx_pos h.1.1.1.1.1.1.1.2

lemma fx_xu {pr : Pair} (h : pr.ok = true) : fx P pr.xu = pr.δ * Real.log pr.N := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have h4 : pr.dn * pr.k % 4 = 0 := h.1.1.1.1.1.1.2
  rw [log_N, δ, xu]
  have e : pr.dn * pr.k / 4 * 4 = pr.dn * pr.k := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h4)
  unfold fx
  have : ((pr.dn * pr.k / 4 : ℕ) : ℝ) = (pr.dn : ℝ) * pr.k / 4 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast e
  rw [this]; ring

lemma u_mem {pr : Pair} (h : pr.ok = true) :
    fx P pr.ul ≤ Real.exp (-pr.δ * Real.log pr.N) ∧ Real.exp (-pr.δ * Real.log pr.N) ≤ fx P pr.uh := by
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  have hx : pr.xu ≤ 2 ^ P := h'.1.1.1.1.1.2
  rw [neg_mul, ← fx_xu h]
  exact ⟨fx_expNegLo_le hx (by norm_num), le_fx_expNegHi hx (by norm_num)⟩

lemma R_le {pr : Pair} (h : pr.ok = true) :
    Real.exp (-pr.δ * Real.log pr.N) ^ pr.J * ((pr.J : ℝ) + 1 - pr.J * Real.exp (-pr.δ * Real.log pr.N)) /
      (1 - Real.exp (-pr.δ * Real.log pr.N)) ^ 2 ≤ fx P pr.RH := by
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  have hu := u_mem h
  have huh : pr.uh ≤ 2 ^ P := h'.1.1.1.1.2.le
  have hul : pr.ul ≤ pr.uh := by
    have := hu.1.trans hu.2
    unfold fx at this
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp this
  exact rBound_spec hu.1 hu.2 huh (hul.trans huh) h'.1.1.1.2

/-- `⌈N⌉₊ = M`. -/
lemma ceil_N {pr : Pair} (h : pr.ok = true) : ⌈pr.N⌉₊ = pr.M := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hM2 : 2 ≤ pr.M := h.2
  have hlo := fx_powLo_le q4_spec.1 pr.k
  have hhi := IEval.le_powHi (Real.exp_pos _).le q4_spec.2 pr.k
  have hq : Real.exp (-(1 / 4)) ^ pr.k = Real.exp (-(pr.k / 4)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hq] at hlo hhi
  have hNe : pr.N * Real.exp (-(pr.k / 4)) = 1 := by
    rw [N, ← Real.exp_add]; simp
  have hN0 : 0 < pr.N := Real.exp_pos _
  rw [Nat.ceil_eq_iff (by omega)]
  constructor
  · -- `M - 1 < N`
    have h1 : ((pr.M - 1 : ℕ) : ℝ) * fx P (IEval.powHi P q4h pr.k) < 1 := by
      unfold fx
      rw [← mul_div_assoc, div_lt_one (by positivity)]
      exact_mod_cast h.1.2
    have h2 : ((pr.M - 1 : ℕ) : ℝ) * Real.exp (-(pr.k / 4)) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi (by positivity)) h1
    by_contra hc
    have hc' := not_lt.mp hc
    have := mul_le_mul_of_nonneg_right hc' (Real.exp_pos (-(pr.k / 4 : ℝ))).le
    linarith
  · -- `N ≤ M`
    have h1 : 1 ≤ (pr.M : ℝ) * fx P (powLo q4l pr.k) := by
      unfold fx
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast h.1.1.2
    have h2 : 1 ≤ (pr.M : ℝ) * Real.exp (-(pr.k / 4)) :=
      h1.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
    by_contra hc
    have hc' := not_le.mp hc
    have := mul_lt_mul_of_pos_right hc' (Real.exp_pos (-(pr.k / 4 : ℝ)))
    linarith

end Pair

lemma fx_le_fx_iff {a b : ℕ} : fx P a ≤ fx P b ↔ a ≤ b := by
  unfold fx
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

/-! ### `I(y)` and the coefficients `a_{p^j}` -/

namespace Pair

/-- Bounds for `E = e^{-δℓ}` from `ℓ ≤ fx lh`, resp. `fx ll ≤ ℓ`. -/
def El (pr : Pair) (lh : ℕ) : ℕ := expNegLo P (mulHi P pr.dn lh) K
def Eh (pr : Pair) (ll : ℕ) : ℕ := expNegHi P (mulLo P pr.dn ll) K

/-- Bounds for `F = e^{-δ(2Λ - ℓ)} = e^{δℓ} u²`. -/
def Fl (pr : Pair) (ll : ℕ) : ℕ := mulLo P (mulLo P (divLo P (2 ^ P) (pr.Eh ll)) pr.ul) pr.ul
def Fh (pr : Pair) (lh : ℕ) : ℕ := mulHi P (mulHi P (divHi P (2 ^ P) (pr.El lh)) pr.uh) pr.uh

/-- Bounds for `I(y)`, `ℓ = log y ∈ [fx ll, fx lh]`. -/
def Ilo (pr : Pair) (lh : ℕ) : ℕ := lowI P pr.lam lh (pr.El lh) (pr.Fh lh) pr.ul pr.uh pr.RH pr.J
def Ihi (pr : Pair) (ll : ℕ) : ℕ := highI P pr.lam ll (pr.Eh ll) (pr.Fl ll) pr.ul pr.uh pr.RH pr.J

/-- The checks at a point. -/
def pointOk (pr : Pair) (ll lh : ℕ) : Bool :=
  0 < ll && lh < 2 * pr.lam && mulHi P pr.dn lh ≤ 2 ^ P && 0 < pr.El lh

theorem I_mem {pr : Pair} (h : pr.ok = true) {y : ℝ} (hy : 1 < y) (hyN : y < pr.N) {ll lh : ℕ}
    (hl : fx P ll ≤ Real.log y ∧ Real.log y ≤ fx P lh) (hp : pr.pointOk ll lh = true) :
    fx P (pr.Ilo lh) ≤ weightI pr.N pr.δ y ∧ weightI pr.N pr.δ y ≤ fx P (pr.Ihi ll) := by
  simp only [pointOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hll0, hlh2⟩, hdl⟩, hEl⟩ := hp
  have hN := one_lt_N h
  have hδ := δ_pos h
  have hl0 : 0 ≤ Real.log y := (Real.log_pos hy).le
  have hu := u_mem h
  -- `δℓ` in fixed point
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
    (R_le h)

/-- `⌈N⌉₊ = M`, as the two inequalities. -/
lemma M_bounds {pr : Pair} (h : pr.ok = true) : ((pr.M - 1 : ℕ) : ℝ) < pr.N ∧ pr.N ≤ pr.M := by
  have hc := ceil_N h
  have h' := h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  have hN0 : 0 ≤ pr.N := (Real.exp_pos _).le
  have := (Nat.ceil_eq_iff (by omega : pr.M ≠ 0)).mp hc
  exact this

/-- `powersBelow N p = {1, …, h}`. -/
lemma powersBelow_eq {pr : Pair} (h : pr.ok = true) {p hh : ℕ} (hp : 2 ≤ p)
    (h2 : p ^ hh ≤ pr.M - 1) (h3 : pr.M ≤ p ^ (hh + 1)) :
    powersBelow pr.N p = Finset.Icc 1 hh := by
  have hMb := M_bounds h
  have hc := ceil_N h
  ext j
  simp only [powersBelow, hc, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨-, hj1, hjN⟩
    refine ⟨hj1, ?_⟩
    by_contra hc'
    have hj : hh + 1 ≤ j := by omega
    have : ((p ^ (hh + 1) : ℕ) : ℝ) ≤ (p : ℝ) ^ j := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) hj
    have hM : (pr.M : ℝ) ≤ ((p ^ (hh + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith [hMb.2]
  · rintro ⟨hj1, hjh⟩
    have hpj : p ^ j ≤ pr.M - 1 := (Nat.pow_le_pow_right (by omega) hjh).trans h2
    refine ⟨?_, hj1, ?_⟩
    · have := Nat.lt_pow_self (n := j) (by omega : 1 < p)
      omega
    · have : ((p ^ j : ℕ) : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast hpj
      push_cast at this
      linarith [hMb.1]

end Pair

/-! ### The primes below `P₀`, one at a time -/

/-- The certificate for a prime `p < P₀`: `log p ∈ [ll, lh]` (fixed point), the number `h` of
harmonics, bounds `rs[j-1]` for `(p^j)^{-1/2}`, the method (`0`: one harmonic, `1`: `a - b`,
`2`: the quadratic, `3`: nodes) and the node bound `Mn`. -/
structure PrimeCert where
  p : ℕ
  ll : ℕ
  lh : ℕ
  h : ℕ
  rs : List (ℕ × ℕ)
  meth : ℕ
  Mn : ℕ
  B : ℕ
  deriving Repr

/-- The number of nodes is `2(q + 1)`, and cosines are kept to `Q` bits. -/
abbrev q : ℕ := 256
abbrev Q : ℕ := 40

namespace PrimeCert

def rl (pc : PrimeCert) (j : ℕ) : ℕ := (pc.rs.getD (j - 1) (0, 0)).1
def rh (pc : PrimeCert) (j : ℕ) : ℕ := (pc.rs.getD (j - 1) (0, 0)).2

/-- Bounds for `a_{p^j} = (log p) (p^j)^{-1/2} I(p^j)`. -/
def aL (pr : Pair) (pc : PrimeCert) (j : ℕ) : ℕ :=
  mulLo P (mulLo P pc.ll (pc.rl j)) (pr.Ilo (j * pc.lh))
def aH (pr : Pair) (pc : PrimeCert) (j : ℕ) : ℕ :=
  mulHi P (mulHi P pc.lh (pc.rh j)) (pr.Ihi (j * pc.ll))

/-- The checks for `j = 1, …, n`. -/
def coeffOk (pr : Pair) (pc : PrimeCert) : ℕ → Bool
  | 0 => true
  | j + 1 => coeffOk pr pc j && pr.pointOk ((j + 1) * pc.ll) ((j + 1) * pc.lh) &&
      sqrtOk (pc.p ^ (j + 1)) (pc.rl (j + 1)) (pc.rh (j + 1))

/-- `∑_{3 ≤ j ≤ n} aH j`. -/
def tailH (pr : Pair) (pc : PrimeCert) : ℕ → ℕ
  | 0 => 0
  | j + 1 => tailH pr pc j + if 3 ≤ j + 1 then pc.aH pr (j + 1) else 0

/-- `2^{P+Q}` times an upper bound for `-b c`, `b ∈ [al, ah]/2^P`, `c ∈ [t, t + 1]/2^Q`. -/
def term (al ah : ℕ) (t : ℤ) : ℤ := if 0 ≤ t then -((al : ℤ) * t) else (ah : ℤ) * (-t)

/-- The node loop: `UU = (U_j, U_{j+1})`, `Dj = D^j`. -/
def nodeAcc (pr : Pair) (pc : PrimeCert) (a D : ℤ) (sgn : Bool) :
    ℕ → ℕ → ℤ × ℤ → ℤ → ℤ → ℤ
  | 0, _, _, _, acc => acc
  | n + 1, j, UU, Dj, acc =>
    nodeAcc pr pc a D sgn n (j + 1) (UU.2, 2 * a * UU.2 - D ^ 2 * UU.1) (Dj * D)
      (acc + term (pc.aL pr j) (pc.aH pr j)
        (if sgn && j % 2 == 1 then -(UU.1 * 2 ^ Q / Dj) - 1 else UU.1 * 2 ^ Q / Dj))

/-- `2^{P+Q}` times an upper bound for `Y` at the node `2 arctan(i/q)` (or `π -` it). -/
def nodeVal (pr : Pair) (pc : PrimeCert) (i : ℕ) (sgn : Bool) : ℤ :=
  nodeAcc pr pc ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn pc.h 1
    (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) 1)
    ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) 0

/-- All nodes `i < n`. -/
def nodesOk (pr : Pair) (pc : PrimeCert) : ℕ → Bool
  | 0 => true
  | n + 1 => nodesOk pr pc n && nodeVal pr pc n false ≤ (pc.Mn : ℤ) * 2 ^ Q &&
      nodeVal pr pc n true ≤ (pc.Mn : ℤ) * 2 ^ Q

/-- `∑_{j ≤ n} ⌈aH j (2qj² + j³)/(4q³)⌉`. -/
def nodeErr (pr : Pair) (pc : PrimeCert) : ℕ → ℕ
  | 0 => 0
  | j + 1 => nodeErr pr pc j +
      (pc.aH pr (j + 1) * (2 * q * (j + 1) ^ 2 + (j + 1) ^ 3) + (4 * q ^ 3 - 1)) / (4 * q ^ 3)

/-- The bound for `max_θ Y_p`. -/
def bound (pr : Pair) (pc : PrimeCert) : ℕ :=
  match pc.meth with
  | 0 => pc.aH pr 1
  | 1 => pc.aH pr 1 + pc.tailH pr pc.h - pc.aL pr 2
  | 2 => pc.aH pr 2 + divHi P (mulHi P (pc.aH pr 1) (pc.aH pr 1)) (8 * pc.aL pr 2) + pc.tailH pr pc.h
  | _ => pc.Mn + pc.nodeErr pr pc.h

/-- The checks. -/
def ok (pr : Pair) (pc : PrimeCert) : Bool :=
  2 ≤ pc.p && 1 ≤ pc.h && pc.p ^ pc.h ≤ pr.M - 1 && pr.M ≤ pc.p ^ (pc.h + 1) &&
    logOk pc.p pc.ll pc.lh && pc.coeffOk pr pc.h &&
    (match pc.meth with
     | 0 => pc.h == 1
     | 1 => 2 ≤ pc.h && 4 * pc.aH pr 2 ≤ pc.aL pr 1
     | 2 => 2 ≤ pc.h && 0 < pc.aL pr 2
     | _ => pc.h ≤ q && pc.nodesOk pr (q + 1))

/-- The checks, and `bound ≤ B`. -/
def okB (pr : Pair) (pc : PrimeCert) : Bool := pc.ok pr && decide (pc.bound pr ≤ pc.B)

end PrimeCert

namespace PrimeCert

lemma coeffOk_le {pr : Pair} {pc : PrimeCert} : ∀ n, coeffOk pr pc n = true → ∀ j, 1 ≤ j → j ≤ n →
    pr.pointOk (j * pc.ll) (j * pc.lh) = true ∧ sqrtOk (pc.p ^ j) (pc.rl j) (pc.rh j) = true
  | 0, _, j, h1, h2 => by omega
  | n + 1, h, j, h1, h2 => by
    simp only [coeffOk, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · exact coeffOk_le n h.1.1 j h1 (by omega)
    · have : j = n + 1 := by omega
      subst this; exact ⟨h.1.2, h.2⟩

theorem coeffA_mem {pr : Pair} (hpr : pr.ok = true) {pc : PrimeCert} (hp : pc.p.Prime)
    (hl : fx P pc.ll ≤ Real.log pc.p ∧ Real.log pc.p ≤ fx P pc.lh) {j : ℕ} (hj : 1 ≤ j)
    (hjN : (pc.p : ℝ) ^ j < pr.N) (hpt : pr.pointOk (j * pc.ll) (j * pc.lh) = true)
    (hsq : sqrtOk (pc.p ^ j) (pc.rl j) (pc.rh j) = true) :
    fx P (pc.aL pr j) ≤ coeffA pr.N pr.δ (pc.p ^ j) ∧
      coeffA pr.N pr.δ (pc.p ^ j) ≤ fx P (pc.aH pr j) := by
  have hp2 := hp.two_le
  have hpj : 0 < pc.p ^ j := by positivity
  have hy1 : (1 : ℝ) < ((pc.p ^ j : ℕ) : ℝ) := by
    have : 1 < pc.p ^ j := Nat.one_lt_pow (by omega) (by omega)
    exact_mod_cast this
  have hyN : ((pc.p ^ j : ℕ) : ℝ) < pr.N := by push_cast; exact hjN
  have hlog : fx P (j * pc.ll) ≤ Real.log ((pc.p ^ j : ℕ) : ℝ) ∧
      Real.log ((pc.p ^ j : ℕ) : ℝ) ≤ fx P (j * pc.lh) := by
    rw [Nat.cast_pow, Real.log_pow, fx_mul_nat, fx_mul_nat]
    exact ⟨mul_le_mul_of_nonneg_left hl.1 (by positivity),
      mul_le_mul_of_nonneg_left hl.2 (by positivity)⟩
  have hI := Pair.I_mem hpr hy1 hyN hlog hpt
  have hr := invSqrt_mem hpj hsq
  have hΛ : ArithmeticFunction.vonMangoldt (pc.p ^ j) = Real.log pc.p := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have e : coeffA pr.N pr.δ (pc.p ^ j) = Real.log pc.p * (1 / Real.sqrt ((pc.p ^ j : ℕ) : ℝ)) *
      weightI pr.N pr.δ ((pc.p ^ j : ℕ) : ℝ) := by
    rw [coeffA, hΛ]; ring
  rw [e]
  have hlog0 : 0 ≤ Real.log pc.p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hr0 : 0 ≤ 1 / Real.sqrt ((pc.p ^ j : ℕ) : ℝ) := by positivity
  have hI0 : 0 ≤ weightI pr.N pr.δ ((pc.p ^ j : ℕ) : ℝ) := (fx_nonneg _ _).trans hI.1
  exact ⟨mulLo_le (mulLo_le hl.1 hr.1) hI.1,
    le_mulHi (mul_nonneg hlog0 hr0) hI0 (le_mulHi hlog0 hr0 hl.2 hr.2) hI.2⟩

lemma fx_tailH (pr : Pair) (pc : PrimeCert) :
    ∀ n, fx P (pc.tailH pr n) = ∑ j ∈ Finset.Icc 3 n, fx P (pc.aH pr j)
  | 0 => by simp [tailH, fx]
  | n + 1 => by
    rw [tailH, fx_add, fx_tailH pr pc n]
    split_ifs with h
    · rw [Finset.sum_Icc_succ_top h]
    · have : Finset.Icc 3 (n + 1) = Finset.Icc 3 n := by
        ext j; simp only [Finset.mem_Icc]; omega
      rw [this]; simp [fx]

lemma term_le {al ah : ℕ} {t : ℤ} {b c : ℝ} (hb1 : fx P al ≤ b) (hb2 : b ≤ fx P ah)
    (hc1 : (t : ℝ) / 2 ^ Q ≤ c) (hc2 : c ≤ ((t : ℝ) + 1) / 2 ^ Q) :
    -(b * c) ≤ (term al ah t : ℝ) / 2 ^ (P + Q) := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hP' : (0 : ℝ) < 2 ^ P := by positivity
  have hPQ : (2 : ℝ) ^ (P + Q) = 2 ^ P * 2 ^ Q := pow_add _ _ _
  have hb0 : 0 ≤ b := (fx_nonneg _ _).trans hb1
  unfold fx at hb1 hb2
  unfold term
  split_ifs with ht
  · have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
    have : (al : ℝ) / 2 ^ P * ((t : ℝ) / 2 ^ Q) ≤ b * c :=
      mul_le_mul hb1 hc1 (by positivity) hb0
    have e : ((-((al : ℤ) * t) : ℤ) : ℝ) / 2 ^ (P + Q) = -((al : ℝ) / 2 ^ P * ((t : ℝ) / 2 ^ Q)) := by
      push_cast; rw [hPQ]; field_simp
    rw [e]; linarith
  · have ht' : (t : ℝ) ≤ -1 := by exact_mod_cast (by omega : t ≤ -1)
    have h1 : -c ≤ -(t : ℝ) / 2 ^ Q := by rw [neg_div]; linarith
    have hc0 : 0 ≤ -c := by
      have : ((t : ℝ) + 1) / 2 ^ Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hQ.le
      linarith
    have : b * (-c) ≤ (ah : ℝ) / 2 ^ P * (-(t : ℝ) / 2 ^ Q) :=
      mul_le_mul hb2 h1 hc0 (by positivity)
    have e : (((ah : ℤ) * -t : ℤ) : ℝ) / 2 ^ (P + Q) = (ah : ℝ) / 2 ^ P * (-(t : ℝ) / 2 ^ Q) := by
      push_cast; rw [hPQ]; field_simp
    rw [e]; linarith

/-- The cosines at the nodes, through the integer Chebyshev recurrence. -/
lemma cos_node_eq {i : ℕ} (_hi : i ≤ q) (j : ℕ) :
    Real.cos (j * (2 * Real.arctan (i / q))) =
      ((TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j).1 : ℝ) /
        (((q : ℤ) ^ 2 + (i : ℤ) ^ 2 : ℤ) : ℝ) ^ j := by
  have hD : ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ≠ 0 := by positivity
  have hD' : ((((q : ℤ) ^ 2 + (i : ℤ) ^ 2 : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast hD
  rw [(TrigMax.chebPair_spec _ _ hD j).1, TrigMax.cos_nat_mul_eq_cheb,
    TrigMax.cos_node q i (by norm_num)]
  push_cast
  field_simp
  norm_num

lemma floor_bounds {U Dj : ℤ} (hD : 0 < Dj) :
    ((U * 2 ^ Q / Dj : ℤ) : ℝ) / 2 ^ Q ≤ (U : ℝ) / Dj ∧
      (U : ℝ) / Dj ≤ (((U * 2 ^ Q / Dj : ℤ) : ℝ) + 1) / 2 ^ Q := by
  have h1 := Int.ediv_mul_le (U * 2 ^ Q) hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (U * 2 ^ Q) hD
  have hD' : (0 : ℝ) < Dj := by exact_mod_cast hD
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  set t := U * 2 ^ Q / Dj
  have h1' : (t : ℝ) * Dj ≤ U * 2 ^ Q := by exact_mod_cast h1
  have h2' : (U : ℝ) * 2 ^ Q < (t + 1) * Dj := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ hQ hD']; linarith
  · rw [div_le_div_iff₀ hD' hQ]; linarith

lemma nodeAcc_spec (pr : Pair) (pc : PrimeCert) {i : ℕ} (hi : i ≤ q) (sgn : Bool) (b : ℕ → ℝ)
    (hB : ∀ j, 1 ≤ j → j ≤ pc.h → fx P (pc.aL pr j) ≤ b j ∧ b j ≤ fx P (pc.aH pr j)) :
    ∀ n j (acc : ℤ), 1 ≤ j → j + n ≤ pc.h + 1 →
      (acc : ℝ) / 2 ^ (P + Q) - ∑ j' ∈ Finset.Ico j (j + n), b j' *
          Real.cos (j' * (if sgn then Real.pi - 2 * Real.arctan (i / q) else 2 * Real.arctan (i / q))) ≤
        (nodeAcc pr pc ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn n j
          (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j)
          (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j) acc : ℝ) / 2 ^ (P + Q)
  | 0, j, acc, _, _ => by simp [nodeAcc]
  | n + 1, j, acc, hj, hjn => by
    have hD : (0 : ℤ) < (q : ℤ) ^ 2 + (i : ℤ) ^ 2 := by positivity
    have hDj : (0 : ℤ) < ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j := pow_pos hD j
    obtain ⟨hfl1, hfl2⟩ := floor_bounds
      (U := (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j).1) hDj
    have hcos : Real.cos (j * (2 * Real.arctan (i / q))) =
        ((TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j).1 : ℝ) /
          ((((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j : ℤ) : ℝ) := by
      rw [cos_node_eq hi j, Int.cast_pow]
    set U := (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j).1
      with hU
    set Dj := ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j with hDjdef
    set t := U * 2 ^ Q / Dj with ht
    -- the term for `j`
    have hterm : -(b j * Real.cos (j *
        (if sgn then Real.pi - 2 * Real.arctan (i / q) else 2 * Real.arctan (i / q)))) ≤ (term (pc.aL pr j) (pc.aH pr j)
        (if sgn && j % 2 == 1 then -t - 1 else t) : ℝ) / 2 ^ (P + Q) := by
      have hb := hB j hj (by omega)
      by_cases hs : (sgn && j % 2 == 1) = true
      · rw [ite_eq_left hs]
        have hsgn : sgn = true := by simp_all
        have hodd : j % 2 = 1 := by simp_all
        have hc : Real.cos (j * (if sgn then Real.pi - 2 * Real.arctan (i / q)
            else 2 * Real.arctan (i / q))) = -((U : ℝ) / (Dj : ℝ)) := by
          rw [ite_eq_left hsgn, TrigMax.cos_nat_mul_pi_sub', hcos,
            Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
          ring
        refine term_le hb.1 hb.2 ?_ ?_ <;> rw [hc] <;>
          simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
        · rw [show ((-(t : ℝ) - 1) / 2 ^ Q) = -(((t : ℝ) + 1) / 2 ^ Q) by ring]
          exact neg_le_neg hfl2
        · rw [show ((-(t : ℝ) - 1 + 1) / 2 ^ Q) = -((t : ℝ) / 2 ^ Q) by ring]
          exact neg_le_neg hfl1
      · rw [ite_eq_right hs]
        have hc : Real.cos (j * (if sgn then Real.pi - 2 * Real.arctan (i / q)
            else 2 * Real.arctan (i / q))) = (U : ℝ) / (Dj : ℝ) := by
          by_cases hsgn : sgn = true
          · have heven : j % 2 = 0 := by
              simp only [hsgn, Bool.true_and, beq_iff_eq] at hs; omega
            rw [ite_eq_left hsgn, TrigMax.cos_nat_mul_pi_sub', hcos,
              Even.neg_one_pow (Nat.even_iff.mpr heven), one_mul]
          · rw [ite_eq_right hsgn, hcos]
        exact term_le hb.1 hb.2 (by rw [hc]; exact hfl1) (by rw [hc]; exact hfl2)
    have ih := nodeAcc_spec pr pc hi sgn b hB n (j + 1)
      (acc + term (pc.aL pr j) (pc.aH pr j) (if sgn && j % 2 == 1 then -t - 1 else t))
      (by omega) (by omega)
    have hstep : nodeAcc pr pc ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn (n + 1) j
        (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j) Dj acc =
        nodeAcc pr pc ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn n (j + 1)
          (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) (j + 1))
          (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ (j + 1))
          (acc + term (pc.aL pr j) (pc.aH pr j) (if sgn && j % 2 == 1 then -t - 1 else t)) := by
      rw [nodeAcc, hDjdef, ← pow_succ]
      rfl
    rw [hstep]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j + (n + 1)),
      show j + (n + 1) = j + 1 + n by ring]
    have e : ((acc + term (pc.aL pr j) (pc.aH pr j) (if sgn && j % 2 == 1 then -t - 1 else t) : ℤ) :
        ℝ) / 2 ^ (P + Q) = (acc : ℝ) / 2 ^ (P + Q) + (term (pc.aL pr j) (pc.aH pr j)
          (if sgn && j % 2 == 1 then -t - 1 else t) : ℝ) / 2 ^ (P + Q) := by
      push_cast; ring
    rw [e] at ih
    linarith

lemma nodesOk_spec {pr : Pair} {pc : PrimeCert} : ∀ n, nodesOk pr pc n = true → ∀ i < n,
    nodeVal pr pc i false ≤ (pc.Mn : ℤ) * 2 ^ Q ∧ nodeVal pr pc i true ≤ (pc.Mn : ℤ) * 2 ^ Q
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [nodesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge i n with hin | hin
    · exact nodesOk_spec n h.1.1 i hin
    · have : i = n := by omega
      subst this; exact ⟨h.1.2, h.2⟩

lemma nodeErr_spec (pr : Pair) (pc : PrimeCert) (b : ℕ → ℝ) :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → 0 ≤ b j ∧ b j ≤ fx P (pc.aH pr j)) →
      ∑ j ∈ Finset.Icc 1 n, |b j| * (((j : ℝ) / q) ^ 2 / 2 + ((j : ℝ) / q) ^ 3 / 4) ≤
        fx P (pc.nodeErr pr n)
  | 0, _ => by simp [nodeErr, fx]
  | n + 1, hB => by
    rw [Finset.sum_Icc_succ_top (by omega), nodeErr, fx_add]
    refine add_le_add (nodeErr_spec pr pc b n fun j h1 h2 ↦ hB j h1 (by omega)) ?_
    obtain ⟨hb0, hb⟩ := hB (n + 1) (by omega) le_rfl
    rw [abs_of_nonneg hb0]
    have hq : (0 : ℝ) < q := by norm_num
    have e : (((n + 1 : ℕ) : ℝ) / q) ^ 2 / 2 + (((n + 1 : ℕ) : ℝ) / q) ^ 3 / 4 =
        ((2 * q * (n + 1) ^ 2 + (n + 1) ^ 3 : ℕ) : ℝ) / ((4 * q ^ 3 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e]
    calc b (n + 1) * (((2 * q * (n + 1) ^ 2 + (n + 1) ^ 3 : ℕ) : ℝ) / ((4 * q ^ 3 : ℕ) : ℝ))
        ≤ fx P (pc.aH pr (n + 1)) * (((2 * q * (n + 1) ^ 2 + (n + 1) ^ 3 : ℕ) : ℝ) /
            ((4 * q ^ 3 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((pc.aH pr (n + 1) * (2 * q * (n + 1) ^ 2 + (n + 1) ^ 3) : ℕ) : ℝ) /
            ((4 * q ^ 3 : ℕ) : ℝ) / 2 ^ P := by unfold fx; push_cast; field_simp
      _ ≤ _ := by
          unfold fx
          gcongr
          exact div_le_ceilDiv _ _ (by norm_num)

/-- **`max_θ Y_p ≤ bound`** for a checked certificate. -/
theorem modelY_le {pr : Pair} (hpr : pr.ok = true) {pc : PrimeCert} (hpc : pc.ok pr = true)
    (hp : pc.p.Prime) (θ : ℝ) : modelY pr.N pr.δ pc.p θ ≤ fx P (pc.bound pr) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hpc
  obtain ⟨⟨⟨⟨⟨⟨hp2, hh1⟩, hph⟩, hMh⟩, hlog⟩, hco⟩, hmeth⟩ := hpc
  have hl := log_mem (by omega) hlog
  have hMb := Pair.M_bounds hpr
  set b : ℕ → ℝ := fun j ↦ coeffA pr.N pr.δ (pc.p ^ j) with hbdef
  have hY : modelY pr.N pr.δ pc.p θ = TrigMax.trigY (Finset.Icc 1 pc.h) b θ := by
    rw [modelY, Pair.powersBelow_eq hpr hp2 hph hMh]; rfl
  rw [hY]
  have hB : ∀ j, 1 ≤ j → j ≤ pc.h → fx P (pc.aL pr j) ≤ b j ∧ b j ≤ fx P (pc.aH pr j) := by
    intro j h1 h2
    obtain ⟨hpt, hsq⟩ := coeffOk_le pc.h hco j h1 h2
    have hjN : (pc.p : ℝ) ^ j < pr.N := by
      have : pc.p ^ j ≤ pr.M - 1 := (Nat.pow_le_pow_right (by omega) h2).trans hph
      have : ((pc.p ^ j : ℕ) : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith [hMb.1]
    exact coeffA_mem hpr hp hl h1 hjN hpt hsq
  have hb0 : ∀ j, 1 ≤ j → j ≤ pc.h → 0 ≤ b j := fun j h1 h2 ↦ (fx_nonneg _ _).trans (hB j h1 h2).1
  have htail : ∑ j ∈ Finset.Icc 3 pc.h, |b j| ≤ fx P (pc.tailH pr pc.h) := by
    rw [fx_tailH]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [abs_of_nonneg (hb0 j (by omega) hj.2)]
    exact (hB j (by omega) hj.2).2
  obtain hm | hm | hm | ⟨m, hm⟩ : pc.meth = 0 ∨ pc.meth = 1 ∨ pc.meth = 2 ∨ ∃ m, pc.meth = m + 3 := by
    rcases pc.meth with _ | _ | _ | m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨m, rfl⟩))
  · -- one harmonic
    simp only [hm, beq_iff_eq] at hmeth
    simp only [bound, hm]
    refine (TrigMax.trigY_le_sum_abs _ _ θ).trans ?_
    rw [hmeth, Finset.Icc_self, Finset.sum_singleton, abs_of_nonneg (hb0 1 le_rfl (by omega))]
    exact (hB 1 le_rfl (by omega)).2
  · -- `a - b`
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hmeth
    obtain ⟨hh2, h4⟩ := hmeth
    simp only [bound, hm]
    have hB1 := hB 1 le_rfl (by omega)
    have hB2 := hB 2 (by omega) hh2
    have h4r : 4 * b 2 ≤ b 1 := by
      have : fx P (4 * pc.aH pr 2) ≤ fx P (pc.aL pr 1) := fx_mono h4
      rw [fx_mul_nat] at this
      push_cast at this
      linarith [hB2.2, hB1.1]
    have hle := TrigMax.trigY_le_sub b hh2 (hb0 2 (by omega) hh2) h4r θ
    have hsub : pc.aL pr 2 ≤ pc.aH pr 1 + pc.tailH pr pc.h := by
      have a1 : pc.aL pr 1 ≤ pc.aH pr 1 := fx_le_fx_iff.mp (hB1.1.trans hB1.2)
      have a2 : pc.aL pr 2 ≤ pc.aH pr 2 := fx_le_fx_iff.mp (hB2.1.trans hB2.2)
      omega
    have e : fx P (pc.aH pr 1 + pc.tailH pr pc.h - pc.aL pr 2) =
        fx P (pc.aH pr 1) + fx P (pc.tailH pr pc.h) - fx P (pc.aL pr 2) := by
      unfold fx; rw [Nat.cast_sub hsub]; push_cast; ring
    rw [e]
    linarith [hB1.2, hB2.1]
  · -- the quadratic
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hmeth
    obtain ⟨hh2, hpos⟩ := hmeth
    simp only [bound, hm]
    have hB1 := hB 1 le_rfl (by omega)
    have hB2 := hB 2 (by omega) hh2
    have hb2 : 0 < b 2 := (fx_pos hpos).trans_le hB2.1
    have hle := TrigMax.trigY_le_quad b hh2 hb2 θ
    have hq : b 1 ^ 2 / (8 * b 2) ≤
        fx P (divHi P (mulHi P (pc.aH pr 1) (pc.aH pr 1)) (8 * pc.aL pr 2)) := by
      have hb1 : 0 ≤ b 1 := hb0 1 le_rfl (by omega)
      have hsq : b 1 ^ 2 ≤ fx P (mulHi P (pc.aH pr 1) (pc.aH pr 1)) := by
        rw [sq]; exact le_mulHi hb1 hb1 hB1.2 hB1.2
      refine le_divHi (by omega) (by positivity) hsq ?_
      rw [fx_mul_nat]; push_cast; linarith [hB2.1]
    rw [fx_add, fx_add]
    linarith [hB2.2]
  · -- nodes
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hmeth
    obtain ⟨hhq, hnodes⟩ := hmeth
    simp only [bound, hm]
    have hM : ∀ i ≤ q, TrigMax.trigY (Finset.Icc 1 pc.h) b (2 * Real.arctan (i / q)) ≤ fx P pc.Mn ∧
        TrigMax.trigY (Finset.Icc 1 pc.h) b (Real.pi - 2 * Real.arctan (i / q)) ≤ fx P pc.Mn := by
      intro i hi
      have hn := nodesOk_spec (q + 1) hnodes i (by omega)
      have hD : ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ≠ 0 := by positivity
      have key : ∀ sgn : Bool, TrigMax.trigY (Finset.Icc 1 pc.h) b
          (if sgn then Real.pi - 2 * Real.arctan (i / q) else 2 * Real.arctan (i / q)) ≤
            (nodeVal pr pc i sgn : ℝ) / 2 ^ (P + Q) := by
        intro sgn
        have h := nodeAcc_spec pr pc hi sgn b hB pc.h 1 0 le_rfl (by omega)
        rw [show 1 + pc.h = pc.h + 1 by ring, Finset.Ico_add_one_right_eq_Icc, pow_one] at h
        simp only [Int.cast_zero, zero_div, zero_sub] at h
        exact h
      have hMQ : ∀ z : ℤ, z ≤ (pc.Mn : ℤ) * 2 ^ Q → (z : ℝ) / 2 ^ (P + Q) ≤ fx P pc.Mn := by
        intro z hz
        have : (z : ℝ) ≤ (pc.Mn : ℝ) * 2 ^ Q := by exact_mod_cast hz
        unfold fx
        rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]
      have k0 := key false
      have k1 := key true
      simp only [Bool.false_eq_true, ite_false, ite_true] at k0 k1
      exact ⟨k0.trans (hMQ _ hn.1), k1.trans (hMQ _ hn.2)⟩
    have hs : ∀ j ∈ Finset.Icc 1 pc.h, j ≤ q := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; omega
    refine (TrigMax.trigY_le_of_nodes _ b (by norm_num) hs hM θ).trans ?_
    rw [fx_add]
    exact add_le_add le_rfl (nodeErr_spec pr pc b pc.h fun j h1 h2 ↦ ⟨hb0 j h1 h2, (hB j h1 h2).2⟩)

end PrimeCert

/-! ### The primes `P₀ ≤ p < N`, in bins -/

/-- `P₀ = 1000`: the primes below it are treated one at a time. -/
abbrev P0 : ℕ := 1000

/-- A point `y` with `log y ∈ [ll, lh]` and `y^{-1/2} ∈ [rl, rh]` (fixed point). -/
structure Pt where
  y : ℕ
  ll : ℕ
  lh : ℕ
  rl : ℕ
  rh : ℕ
  deriving Repr

namespace Pt

def ok (pr : Pair) (pt : Pt) : Bool :=
  21 ≤ pt.y && pt.y + 1 ≤ pr.M && logOk pt.y pt.ll pt.lh && sqrtOk pt.y pt.rl pt.rh &&
    pr.pointOk pt.ll pt.lh

/-- An upper bound for `f(y) = (log y) y^{-1/2} I(y)`. -/
def fH (pr : Pair) (pt : Pt) : ℕ := mulHi P (mulHi P pt.lh pt.rh) (pr.Ihi pt.ll)

theorem f_le {pr : Pair} (hpr : pr.ok = true) {pt : Pt} (h : pt.ok pr = true) :
    Real.log pt.y / Real.sqrt pt.y * weightI pr.N pr.δ pt.y ≤ fx P (pt.fH pr) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h21, hM⟩, hlog⟩, hsq⟩, hpt⟩ := h
  have hl := log_mem (by omega) hlog
  have hr := invSqrt_mem (by omega) hsq
  have hMb := Pair.M_bounds hpr
  have hy1 : (1 : ℝ) < pt.y := by exact_mod_cast (by omega : 1 < pt.y)
  have hyN : (pt.y : ℝ) < pr.N := by
    have : (pt.y : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : pt.y ≤ pr.M - 1)
    linarith [hMb.1]
  have hI := Pair.I_mem hpr hy1 hyN hl hpt
  have hlog0 : 0 ≤ Real.log pt.y := (Real.log_pos hy1).le
  have hr0 : 0 ≤ 1 / Real.sqrt pt.y := by positivity
  rw [div_eq_mul_one_div]
  exact le_mulHi (mul_nonneg hlog0 hr0) ((fx_nonneg _ _).trans hI.1) (le_mulHi hlog0 hr0 hl.2 hr.2) hI.2

end Pt

/-- `⌈((cB - Σ) f_A + (Σ - cA) f_B)/(B - A)⌉`. -/
def chordHi (cnt sum A B fA fB : ℕ) : ℕ :=
  ((cnt * B - sum) * fA + (sum - cnt * A) * fB + (B - A - 1)) / (B - A)

lemma exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 := (Real.exp_pos 1).le
  calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ h0 h.le 3
    _ < 21 := by norm_num

lemma log_ge_of_21 {A : ℝ} (hA : 21 ≤ A) : 8 / 3 ≤ Real.log A := by
  have : (3 : ℝ) ≤ Real.log A := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [exp_three_lt]
  linarith

/-- A bin `(A, B]`, `B = pt.y`: claimed bounds `fA ≥ f(A)` and `fB ≥ f(B)`, the number `cnt` and the
sum `sum` of its primes, and `ch` at least the chord bound. -/
structure BinCert where
  A : ℕ
  fA : ℕ
  pt : Pt
  fB : ℕ
  cnt : ℕ
  sum : ℕ
  ch : ℕ
  deriving Repr

namespace BinCert

/-- The checks for one bin. -/
def ok (pr : Pair) (mask : ℕ) (bc : BinCert) : Bool :=
  21 ≤ bc.A && bc.A < bc.pt.y && bc.pt.ok pr && bc.pt.fH pr ≤ bc.fB &&
    Sieve.binData (Sieve.chunk mask bc.A (bc.pt.y - bc.A)) bc.A (bc.pt.y - bc.A) == (bc.cnt, bc.sum) &&
    chordHi bc.cnt bc.sum bc.A bc.pt.y bc.fA bc.fB ≤ bc.ch

/-- **One bin**: the primes of `(A, B]` contribute at most `ch`. -/
theorem sum_le {pr : Pair} (hpr : pr.ok = true) {mask : ℕ}
    (hmask : ∀ n < pr.M, mask.testBit n = true ↔ Nat.Prime n) {bc : BinCert}
    (h : bc.ok pr mask = true)
    (hfA : Real.log bc.A / Real.sqrt bc.A * weightI pr.N pr.δ bc.A ≤ fx P bc.fA) :
    ∑ p ∈ (Finset.Ioc bc.A bc.pt.y).filter Nat.Prime,
        Real.log p / Real.sqrt p * weightI pr.N pr.δ p ≤ fx P bc.ch ∧
      Real.log bc.pt.y / Real.sqrt bc.pt.y * weightI pr.N pr.δ bc.pt.y ≤ fx P bc.fB := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hAB⟩, hpt⟩, hfH⟩, hbd⟩, hch⟩ := h
  have hfB : Real.log bc.pt.y / Real.sqrt bc.pt.y * weightI pr.N pr.δ bc.pt.y ≤ fx P bc.fB :=
    (Pt.f_le hpr hpt).trans (fx_mono hfH)
  refine ⟨?_, hfB⟩
  have hpt' := hpt
  simp only [Pt.ok, Bool.and_eq_true, decide_eq_true_eq] at hpt'
  have hBM : bc.pt.y + 1 ≤ pr.M := hpt'.1.1.1.2
  set A := bc.A
  set B := bc.pt.y
  set s := (Finset.Ioc A B).filter Nat.Prime with hs
  have hbd' := Sieve.binData_eq mask A (B - A) (Sieve.chunk mask A (B - A))
    (fun i hi ↦ Sieve.testBit_chunk hi)
  rw [show A + (B - A) = B by omega] at hbd'
  have hsf : (Finset.Ioc A B).filter (fun n ↦ mask.testBit n = true) = s := by
    rw [hs]
    refine Finset.filter_congr fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    exact hmask n (by omega)
  rw [hsf, hbd] at hbd'
  simp only [Prod.mk.injEq] at hbd'
  obtain ⟨hcnt, hsum⟩ := hbd'
  have hAr : (21 : ℝ) ≤ A := by exact_mod_cast hA
  have hABr : (A : ℝ) < B := by exact_mod_cast hAB
  have hMb := Pair.M_bounds hpr
  have hBN : (B : ℝ) < pr.N := by
    have : (B : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ pr.M - 1)
    linarith [hMb.1]
  have hconv := Convexity.convexOn_fI (Pair.one_lt_N hpr) (Pair.δ_pos hpr) (by linarith)
    (log_ge_of_21 hAr) hBN
  have hmem : ∀ p ∈ s, (p : ℝ) ∈ Set.Icc (A : ℝ) B := by
    intro p hp
    rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨by exact_mod_cast hp.1.1.le, by exact_mod_cast hp.1.2⟩
  have hch' := Convexity.sum_le_chord hconv hABr s hmem
  refine hch'.trans ?_
  have hsumB : ∑ p ∈ s, p ≤ s.card * B := by
    have := Finset.sum_le_card_nsmul s (fun p ↦ p) B fun p hp ↦ by
      rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.2
    simpa using this
  have hsumA : s.card * A ≤ ∑ p ∈ s, p := by
    have := Finset.card_nsmul_le_sum s (fun p ↦ p) A fun p hp ↦ by
      rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.1.le
    simpa using this
  have hw1 : ((s.card : ℝ) * B - ∑ p ∈ s, (p : ℝ)) = ((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsumB]; push_cast; ring
  have hw2 : (∑ p ∈ s, (p : ℝ) - s.card * A) = ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsumA]; push_cast; ring
  rw [hw1, hw2]
  have hBA : (0 : ℝ) < (B : ℝ) - A := by linarith
  calc (((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) * (Real.log A / Real.sqrt A * weightI pr.N pr.δ A) +
          ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) * (Real.log B / Real.sqrt B * weightI pr.N pr.δ B)) /
        ((B : ℝ) - A)
      ≤ (((s.card * B - ∑ p ∈ s, p : ℕ) : ℝ) * fx P bc.fA +
          ((∑ p ∈ s, p - s.card * A : ℕ) : ℝ) * fx P bc.fB) / ((B : ℝ) - A) := by
        gcongr
    _ = ((((s.card * B - ∑ p ∈ s, p) * bc.fA + (∑ p ∈ s, p - s.card * A) * bc.fB : ℕ) : ℝ) /
          ((B - A : ℕ) : ℝ)) / 2 ^ P := by
        unfold fx; rw [Nat.cast_sub hAB.le]; push_cast; field_simp
    _ ≤ fx P (chordHi s.card (∑ p ∈ s, p) A B bc.fA bc.fB) := by
        unfold fx chordHi
        gcongr
        exact div_le_ceilDiv _ _ (by omega)
    _ ≤ fx P bc.ch := by rw [← hcnt, ← hsum]; exact fx_mono hch

end BinCert

/-- Consecutive bins: each starts where the previous one ends, with the same bound there. -/
def chainOk : ℕ → ℕ → List BinCert → Bool
  | _, _, [] => true
  | A, fA, bc :: rest => bc.A == A && bc.fA == fA && chainOk bc.pt.y bc.fB rest

/-- The last endpoint. -/
def lastY : ℕ → List BinCert → ℕ
  | A, [] => A
  | _, bc :: rest => lastY bc.pt.y rest

/-- The sum of the bin bounds. -/
def chSum (bins : List BinCert) : ℕ := (bins.map (·.ch)).sum

theorem chain_spec {pr : Pair} (hpr : pr.ok = true) {mask : ℕ}
    (hmask : ∀ n < pr.M, mask.testBit n = true ↔ Nat.Prime n) :
    ∀ (bins : List BinCert) (A fA : ℕ), chainOk A fA bins = true →
      bins.all (·.ok pr mask) = true →
      Real.log A / Real.sqrt A * weightI pr.N pr.δ A ≤ fx P fA →
      A ≤ lastY A bins ∧
      ∑ p ∈ (Finset.Ioc A (lastY A bins)).filter Nat.Prime,
        Real.log p / Real.sqrt p * weightI pr.N pr.δ p ≤ fx P (chSum bins)
  | [], A, fA, _, _, _ => by simp [lastY, chSum, fx]
  | bc :: rest, A, fA, hc, hall, hfA => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hA, hfA'⟩, hrest⟩ := hc
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hbc, hall'⟩ := hall
    subst hA hfA'
    obtain ⟨hbin, hfB⟩ := BinCert.sum_le hpr hmask hbc hfA
    have hbc' := hbc
    simp only [BinCert.ok, Bool.and_eq_true, decide_eq_true_eq] at hbc'
    have hAB : bc.A < bc.pt.y := hbc'.1.1.1.1.2
    obtain ⟨hlast, ih⟩ := chain_spec hpr hmask rest bc.pt.y bc.fB hrest hall' hfB
    have hlast' : lastY bc.A (bc :: rest) = lastY bc.pt.y rest := rfl
    refine ⟨by rw [hlast']; omega, ?_⟩
    rw [hlast']
    rw [show Finset.filter Nat.Prime (Finset.Ioc bc.A (lastY bc.pt.y rest)) =
      Finset.filter Nat.Prime (Finset.Ioc bc.A bc.pt.y) ∪
        Finset.filter Nat.Prime (Finset.Ioc bc.pt.y (lastY bc.pt.y rest)) by
        rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc hAB.le hlast]]
    rw [Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl))]
    have e : chSum (bc :: rest) = bc.ch + chSum rest := by simp [chSum]
    rw [e, fx_add]
    exact add_le_add hbin ih

/-- For `p ≥ P₀` (and `N ≤ 10^6`), `Y_p` has one harmonic: `max Y_p = a_p = f(p)`. -/
lemma modelY_le_big {pr : Pair} (h : pr.ok = true) (hM : pr.M ≤ 10 ^ 6) {p : ℕ} (hp : p.Prime)
    (hp0 : P0 ≤ p) (hpM : p < pr.M) (x : ℝ) :
    modelY pr.N pr.δ p x ≤ Real.log p / Real.sqrt p * weightI pr.N pr.δ p := by
  have hp0' : 1000 ≤ p := hp0
  have hpow := Pair.powersBelow_eq h (hh := 1) (p := p) hp.two_le (by rw [pow_one]; omega)
    (by rw [show 1 + 1 = 2 by rfl]; nlinarith)
  rw [modelY, hpow]
  refine (TrigMax.trigY_le_sum_abs (Finset.Icc 1 1) (fun j ↦ coeffA pr.N pr.δ (p ^ j)) x).trans ?_
  rw [Finset.Icc_self, Finset.sum_singleton, pow_one, coeffA,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hMb := Pair.M_bounds h
  have hpN : (p : ℝ) < pr.N := by
    have : (p : ℝ) ≤ ((pr.M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ pr.M - 1)
    linarith [hMb.1]
  have hI := Convexity.weightI_nonneg (Pair.one_lt_N h) (Pair.δ_pos h) (by linarith) hpN
  have : 0 ≤ Real.log p / Real.sqrt p * weightI pr.N pr.δ p := by
    have := Real.log_pos hp1
    positivity
  rw [abs_of_nonneg this]

/-! ### The certificate for a pair -/

/-- A certificate: the pair, the primes below `min(P₀, M)` in order, the point `P₀ - 1` with a
bound `fA0` for `f` there, the bins (if `M > P₀`), and the bound `S` (fixed point). -/
structure Cert where
  pr : Pair
  smalls : List PrimeCert
  a0 : Pt
  fA0 : ℕ
  bins : List BinCert
  S : ℕ
  deriving Repr

/-- `fx` of a sum is the sum of the `fx`. -/
lemma fx_list_sum (l : List ℕ) : fx P l.sum = (l.map (fx P)).sum := by
  induction l with
  | nil => simp [fx]
  | cons a l ih => simp [fx_add, ih]

namespace Cert

def mask (c : Cert) : ℕ := Sieve.primeMask c.pr.M (Nat.sqrt c.pr.M)

def smallTotal (c : Cert) : ℕ := (c.smalls.map (·.B)).sum

/-- The primes of the certificate are the primes below `min(P₀, M)`. -/
def checkList (c : Cert) : Bool :=
  c.smalls.map (·.p) == (List.range (min P0 c.pr.M)).filter (fun n ↦ c.mask.testBit n)

/-- The checks that do not evaluate `I`: the chain of bins and the total. -/
def checkRest (c : Cert) : Bool :=
  if c.pr.M ≤ P0 then decide (c.smallTotal ≤ c.S)
  else decide (c.pr.M ≤ 10 ^ 6) && c.a0.y == P0 - 1 && c.a0.ok c.pr &&
    decide (c.a0.fH c.pr ≤ c.fA0) && chainOk (P0 - 1) c.fA0 c.bins &&
    lastY (P0 - 1) c.bins == c.pr.M - 1 && decide (c.smallTotal + chSum c.bins ≤ c.S)

/-- The check, in parts that can be given to separate kernel calls (to keep the memory down). -/
def check (c : Cert) : Bool :=
  c.pr.ok && c.checkList && c.smalls.all (·.okB c.pr) && c.bins.all (·.ok c.pr c.mask) &&
    c.checkRest

end Cert

/-- To check `l.all f` in chunks. -/
theorem all_drop_step {α : Type*} (l : List α) (f : α → Bool) (d c : ℕ)
    (h1 : ((l.drop d).take c).all f = true) (h2 : (l.drop (d + c)).all f = true) :
    (l.drop d).all f = true := by
  rw [← List.take_append_drop c (l.drop d), List.all_append, h1, List.drop_drop, h2]
  rfl

namespace PrimeCert

theorem modelY_le_B {pr : Pair} (hpr : pr.ok = true) {pc : PrimeCert} (hpc : pc.okB pr = true)
    (hp : pc.p.Prime) (θ : ℝ) : modelY pr.N pr.δ pc.p θ ≤ fx P pc.B := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at hpc
  exact (modelY_le hpr hpc.1 hp θ).trans (fx_mono hpc.2)

end PrimeCert

namespace Cert

/-- **Soundness**: a checked certificate gives `max X ≤ S`. -/
theorem sound (c : Cert) (hc : c.check = true) (θ : primesBelow c.pr.N → ℝ) :
    modelX c.pr.N c.pr.δ θ ≤ fx P c.S := by
  simp only [check, checkList, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hpr, hlist⟩, hall⟩, hbins⟩, hrest⟩ := hc
  have hpr' := hpr
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr'
  have hM2 : 2 ≤ c.pr.M := hpr'.2
  have hceil := Pair.ceil_N hpr
  have hmask : ∀ n < c.pr.M, c.mask.testBit n = true ↔ Nat.Prime n := fun n hn ↦ by
    rw [mask, Sieve.testBit_primeMask hM2 (Nat.lt_succ_sqrt c.pr.M).le n]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩
  rw [List.all_eq_true] at hall
  -- `θ`, extended to `ℕ`
  set Yθ : ℕ → ℝ := fun p ↦ if h : p ∈ primesBelow c.pr.N then
    modelY c.pr.N c.pr.δ p (θ ⟨p, h⟩) else 0 with hYθ
  have hX : modelX c.pr.N c.pr.δ θ = ∑ x ∈ primesBelow c.pr.N, Yθ x := by
    rw [modelX, ← Finset.sum_attach (primesBelow c.pr.N) Yθ, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hYθ, dite_eq_left x.2]
  rw [hX]
  set L := min P0 c.pr.M with hL
  have hLM : L ≤ c.pr.M := min_le_right _ _
  have hprimes : primesBelow c.pr.N =
      (Finset.range L).filter Nat.Prime ∪ (Finset.Ico L c.pr.M).filter Nat.Prime := by
    rw [primesBelow, hceil, ← Finset.filter_union, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hLM]
  have hdisj : Disjoint ((Finset.range L).filter Nat.Prime)
      ((Finset.Ico L c.pr.M).filter Nat.Prime) := by
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 L c.pr.M
  rw [hprimes, Finset.sum_union hdisj]
  -- the primes below `L`
  have hnodup : (c.smalls.map (·.p)).Nodup := by
    rw [hlist]; exact List.nodup_range.filter _
  have hsmallset : (Finset.range L).filter Nat.Prime = (c.smalls.map (·.p)).toFinset := by
    rw [hlist, List.toFinset_filter, List.toFinset_range]
    refine Finset.filter_congr fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    exact (hmask n (by omega)).symm
  have hmemp : ∀ pc ∈ c.smalls, Nat.Prime pc.p ∧ pc.p < L := by
    intro pc hpc
    have : pc.p ∈ (c.smalls.map (·.p)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hpc)
    rw [← hsmallset, Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.2, this.1⟩
  have hsmall : ∑ x ∈ (Finset.range L).filter Nat.Prime, Yθ x ≤ fx P c.smallTotal := by
    rw [hsmallset, List.sum_toFinset _ hnodup, List.map_map, smallTotal, fx_list_sum,
      List.map_map]
    refine List.sum_le_sum fun pc hpc ↦ ?_
    obtain ⟨hp, hpL⟩ := hmemp pc hpc
    have hmem : pc.p ∈ primesBelow c.pr.N := by
      rw [primesBelow, hceil, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩
    simp only [Function.comp, hYθ, dite_eq_left hmem]
    exact PrimeCert.modelY_le_B hpr (hall pc hpc) hp _
  simp only [checkRest] at hrest
  split_ifs at hrest with hMP0
  · -- no bins
    have hLe : L = c.pr.M := by rw [hL]; exact min_eq_right hMP0
    rw [hLe, Finset.Ico_self, Finset.filter_empty, Finset.sum_empty, add_zero]
    simp only [decide_eq_true_eq] at hrest
    rw [hLe] at hsmall
    exact hsmall.trans (fx_mono hrest)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨⟨⟨hM6, ha0y⟩, ha0⟩, hfA0⟩, hchain⟩, hlast⟩, hS⟩ := hrest
    have hMP0' : ¬c.pr.M ≤ 1000 := hMP0
    have hLe : L = P0 := by rw [hL]; exact min_eq_left (Nat.le_of_lt (not_le.mp hMP0'))
    have hfA := (Pt.f_le hpr ha0).trans (fx_mono hfA0)
    rw [ha0y] at hfA
    obtain ⟨-, hbin⟩ := chain_spec hpr hmask c.bins (P0 - 1) c.fA0 hchain hbins hfA
    rw [hlast] at hbin
    have hIoc : Finset.Ioc (P0 - 1) (c.pr.M - 1) = Finset.Ico P0 c.pr.M := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico, P0]; omega
    rw [hIoc] at hbin
    have hbig : ∑ x ∈ (Finset.Ico L c.pr.M).filter Nat.Prime, Yθ x ≤
        ∑ p ∈ (Finset.Ico P0 c.pr.M).filter Nat.Prime,
          Real.log p / Real.sqrt p * weightI c.pr.N c.pr.δ p := by
      rw [hLe]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ico] at hp
      have hmem : p ∈ primesBelow c.pr.N := by
        rw [primesBelow, hceil, Finset.mem_filter, Finset.mem_range]; exact ⟨hp.1.2, hp.2⟩
      simp only [hYθ, dite_eq_left hmem]
      exact modelY_le_big hpr hM6 hp.2 hp.1.1 hp.1.2 _
    calc _ ≤ fx P c.smallTotal + fx P (chSum c.bins) := add_le_add hsmall (hbig.trans hbin)
      _ = fx P (c.smallTotal + chSum c.bins) := (fx_add _ _ _).symm
      _ ≤ fx P c.S := fx_mono hS

end Cert

end MertensNote.SBound
