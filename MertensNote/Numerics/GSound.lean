/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.GBound

/-!
# Soundness of the check of `G`: constants and pieces

What the computations of `GBound.lean` bound: the constants (`π`, `log 2`, `e`, …), and, for a
piece that passes `Piece.ok`, `κ`, `R(e^b)`, `C_j + Sm` (`Sm = S_j` if `k_j = 0`), `M_σ`, and the
factors of the integrals `F_j` (`Piece.nonTop_le`, `Piece.top_le`). The pieces with `k_j ≥ 1` are in
`GSoundK.lean`.
-/

namespace MertensNote.GBound

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq Real

/-! ### Constants -/

lemma fx_one : fx P one = 1 := fx_two_pow P

lemma fx_nat_mul_one (k : ℕ) : fx P (k * one) = k := by rw [fx_mul_nat, fx_one, mul_one]

lemma pi_mem : fx P piLo ≤ π ∧ π ≤ fx P piHi := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · refine le_trans ?_ h1.le; unfold fx piLo; norm_num
  · refine h2.le.trans ?_; unfold fx piHi; norm_num

lemma z0_ge : (16.34 : ℝ) ≤ fx P z0 := by unfold fx z0; norm_num

lemma s999_le : fx P s999 ≤ 0.999 := by unfold fx s999; norm_num

lemma piLo_pos : 0 < fx P piLo := by unfold fx piLo; norm_num

theorem constsOk_eq : constsOk = true := by decide +kernel

lemma consts : fz l2lo ≤ Real.log 2 ∧ Real.log 2 ≤ fz l2hi ∧ fz lpilo ≤ Real.log π ∧ 0 < e2lo ∧
    0 ≤ l2lo ∧ 0 ≤ lpilo := by
  have h := constsOk_eq
  simp only [constsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e2 : fx P (2 * one) = 2 := by rw [fx_nat_mul_one]; norm_num
  have a1 := logGe_spec h1
  have a2 := logLe_spec h2
  have a3 := logGe_spec h3
  rw [e2] at a1 a2
  refine ⟨?_, ?_, ?_, h4, h5, h6⟩
  · rw [Real.le_log_iff_exp_le (by norm_num)]; exact a1
  · rw [Real.log_le_iff_le_exp (by norm_num)]; exact a2
  · rw [Real.le_log_iff_exp_le Real.pi_pos]; exact a3.trans pi_mem.1

lemma log2_mem : fz l2lo ≤ Real.log 2 ∧ Real.log 2 ≤ fz l2hi := ⟨consts.1, consts.2.1⟩

lemma log8_mem : fz l8lo ≤ Real.log 8 ∧ Real.log 8 ≤ fz l8hi := by
  have e : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h1 : fz l8lo = 3 * fz l2lo := by unfold l8lo fz; push_cast; ring
  have h2 : fz l8hi = 3 * fz l2hi := by unfold l8hi fz; push_cast; ring
  rw [e, h1, h2]
  constructor <;> linarith [log2_mem.1, log2_mem.2]

lemma log16_le : Real.log 16 ≤ fz l16hi := by
  have e : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h2 : fz l16hi = 4 * fz l2hi := by unfold l16hi fz; push_cast; ring
  rw [e, h2]; linarith [log2_mem.2]

lemma log_two_pi_ge : fz l2pilo ≤ Real.log (2 * π) := by
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  have : fz l2pilo = fz l2lo + fz lpilo := by unfold l2pilo; rw [fz_add]
  rw [this]; linarith [log2_mem.1, consts.2.2.1]

lemma l2pilo_nonneg : 0 ≤ l2pilo := by unfold l2pilo; linarith [consts.2.2.2.2.1, consts.2.2.2.2.2]

lemma fx_toNat {z : ℤ} (hz : 0 ≤ z) : fx P z.toNat = fz z := by
  rw [← fz_natCast, Int.toNat_of_nonneg hz]

lemma fz_le_fx_toNat (z : ℤ) : fz z ≤ fx P z.toNat := by
  rw [← fz_natCast]; exact fz_mono (Int.self_le_toNat z)

lemma e_le : Real.exp 1 ≤ fx P eHi := by
  have := expHi_spec (z := (one : ℤ)) (by norm_num)
  rwa [fz_natCast, fx_one] at this

lemma e2_mem : fx P e2lo ≤ Real.exp 2 ∧ Real.exp 2 ≤ fx P e2hi := by
  have e : fz ((2 * one : ℕ) : ℤ) = 2 := by rw [fz_natCast, fx_nat_mul_one]; norm_num
  have h1 := expLo_spec ((2 * one : ℕ) : ℤ)
  have h2 := expHi_spec (z := ((2 * one : ℕ) : ℤ)) (by norm_num)
  rw [e] at h1 h2
  exact ⟨by simpa [e2lo] using h1, by simpa [e2hi] using h2⟩

lemma y2_ge : 1 / (2 * Real.exp 2) ≤ fx P y2 := by
  have hpos : 0 < e2lo := consts.2.2.2.1
  refine le_divHi (by positivity) zero_le_one (by rw [fx_one]) ?_
  rw [fx_mul_nat]; push_cast; linarith [e2_mem.1]

lemma ipiH_ge : 1 / π ≤ fx P ipiH :=
  le_divHi (by unfold piLo; norm_num) zero_le_one (by rw [fx_one]) pi_mem.1

lemma c32_ge : 32 / (3 * π) ≤ fx P c32 := by
  refine le_divHi (by unfold piLo; norm_num) (by norm_num) (by rw [fx_nat_mul_one]; norm_num) ?_
  rw [fx_mul_nat]; push_cast; linarith [pi_mem.1]

/-! ### `1/√y`, checked by squaring -/

lemma inv_sqrt_le {y : ℝ} {r m : ℕ} (hy : fx P m ≤ y) (hm : 0 < m) (h : 2 ^ (3 * P) ≤ r * r * m) :
    1 / Real.sqrt y ≤ fx P r := by
  have hm' : 0 < fx P m := fx_pos hm
  have hy0 : 0 < y := hm'.trans_le hy
  have hs : 0 < Real.sqrt (fx P m) := Real.sqrt_pos.mpr hm'
  have h1 : 1 ≤ fx P r ^ 2 * fx P m := by
    have e : fx P r ^ 2 * fx P m = ((r * r * m : ℕ) : ℝ) / ((2 ^ (3 * P) : ℕ) : ℝ) := by
      unfold fx; push_cast; rw [pow_mul]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h
  have h2 : 1 ≤ fx P r * Real.sqrt (fx P m) := by
    have hsq : (fx P r * Real.sqrt (fx P m)) ^ 2 = fx P r ^ 2 * fx P m := by
      rw [mul_pow, Real.sq_sqrt hm'.le]
    nlinarith [fx_nonneg P r, mul_nonneg (fx_nonneg P r) hs.le]
  calc 1 / Real.sqrt y ≤ 1 / Real.sqrt (fx P m) :=
        one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt hy)
    _ ≤ fx P r := by rw [div_le_iff₀ hs]; exact h2

lemma fx_zero : fx P 0 = 0 := by simp [fx]

lemma fx_sub_of_le {a b : ℕ} (h : b ≤ a) : fx P (a - b) = fx P a - fx P b := by
  unfold fx; rw [Nat.cast_sub h]; ring

lemma le_fx_sub (a b : ℕ) : fx P a - fx P b ≤ fx P (a - b) := by
  rcases le_total b a with h | h
  · rw [fx_sub_of_le h]
  · rw [Nat.sub_eq_zero_of_le h, fx_zero]; linarith [fx_mono (P := P) h]

lemma fx_max (a b : ℕ) : fx P (max a b) = max (fx P a) (fx P b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (fx_mono h)]
  · rw [max_eq_left h, max_eq_left (fx_mono h)]

lemma fx_one_sub_le {e : ℕ} {y : ℝ} (he : y ≤ fx P e) (hy : 0 ≤ 1 - y) :
    fx P (one - e) ≤ 1 - y := by
  rcases le_total e one with h | h
  · rw [fx_sub_of_le h, fx_one]; linarith
  · rw [Nat.sub_eq_zero_of_le h, fx_zero]; exact hy

lemma half_ceil_le (A B : ℕ) : (fx P A + fx P B) / 2 ≤ fx P ((A + B + 1) / 2) := by
  unfold fx
  rw [← add_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((A + B : ℕ) : ℝ) ≤ 2 * (((A + B + 1) / 2 : ℕ) : ℝ) := by
    have : A + B ≤ 2 * ((A + B + 1) / 2) := by omega
    exact_mod_cast this
  push_cast at this
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

/-! ### Pieces -/

namespace Piece

variable {pc : Piece}

/-- The facts that `Piece.ok` gives, unpacked. -/
lemma ok_spec (h : pc.ok = true) :
    pc.pr.ok = true ∧ pc.pr.wOk pc.wl pc.wh = true ∧ 0 < expBigLo (pc.pr.k * 2 ^ (P - 4)) ∧
      pc.J0h * pc.J1h ≤ pc.rJ * pc.rJ ∧ 0 < pc.kl ∧ rsqOk pc.b pc.rb = true ∧
      rsqOk (2 * one) pc.r2 = true ∧ 0 < mulLo P pc.pr.lam (one - pc.pr.uh) ∧
      0 < mulLo P pc.pr.lam pc.pr.lam ∧ 0 < mulLo P pc.kl (pc.kl + 2 * one) ∧
      (expHi (-(pc.b : ℤ)) + 1) / 2 ≤ l2pilo.toNat ∧ 0 < pc.b ∧ pc.chi ≤ 2 ^ (P + nsq) ∧
      pc.msArg ≤ 2 ^ (P + nsq) ∧ mulHi P pc.kh pc.b' ≤ 2 ^ (P + nsq) ∧ pc.mOk = true := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩,
    h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- `κ ∈ [kl, kh]`, `κ > 0`. -/
lemma kappa_mem (h : pc.ok = true) :
    fx P pc.kl ≤ kappa pc.pr.N pc.pr.δ ∧ kappa pc.pr.N pc.pr.δ ≤ fx P pc.kh ∧
      0 < kappa pc.pr.N pc.pr.δ := by
  obtain ⟨hpr, hw, -, -, hkl, -⟩ := ok_spec h
  have hk := Pair.kappa_mem hpr hw
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (Pair.one_lt_N hpr)
  have hlam : fx P pc.pr.lam = Real.log pc.pr.N := Pair.fx_lam pc.pr
  have hlam0 : 0 < pc.pr.lam := by
    have : 0 < fx P pc.pr.lam := hlam ▸ hL
    unfold fx at this
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp this
  refine ⟨?_, ?_, ?_⟩
  · exact (divLo_le le_rfl hlam.symm.le hL).trans hk.1
  · exact hk.2.trans (le_divHi hlam0 (fx_nonneg _ _) le_rfl hlam.le)
  · exact (fx_pos hkl).trans_le ((divLo_le le_rfl hlam.symm.le hL).trans hk.1)

lemma uh_lt (h : pc.ok = true) : pc.pr.uh < 2 ^ P := by
  have hpr := (ok_spec h).1
  simp only [Pair.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr
  exact hpr.1.1.1.1.2

/-- `J₀ ≤ J0h`. -/
lemma J0_le (h : pc.ok = true) :
    4 * fx P pc.pr.uh / (Real.log pc.pr.N * fx P (2 ^ P - pc.pr.uh)) ≤ fx P pc.J0h := by
  obtain ⟨hpr, -, -, -, -, -, -, h8, -⟩ := ok_spec h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (Pair.one_lt_N hpr)
  have hd : 0 < fx P (2 ^ P - pc.pr.uh) := fx_pos (by have := uh_lt h; omega)
  have := fx_nonneg P pc.pr.uh
  refine le_divHi h8 (by positivity) (by rw [fx_mul_nat]; push_cast; rfl) ?_
  exact mulLo_le (Pair.fx_lam pc.pr).le le_rfl

/-- `J₁ ≤ J1h`. -/
lemma J1_le (h : pc.ok = true) :
    4 / Real.log pc.pr.N ^ 2 *
        (2 * fx P pc.pr.uh * (fx P pc.pr.xu / 2) / fx P (2 ^ P - pc.pr.uh) + fx P pc.wh) ≤
      fx P pc.J1h := by
  obtain ⟨hpr, -, -, -, -, -, -, -, h9, -⟩ := ok_spec h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (Pair.one_lt_N hpr)
  have hd0 : 0 < 2 ^ P - pc.pr.uh := by have := uh_lt h; omega
  have hd : 0 < fx P (2 ^ P - pc.pr.uh) := fx_pos hd0
  have e : 4 / Real.log pc.pr.N ^ 2 *
      (2 * fx P pc.pr.uh * (fx P pc.pr.xu / 2) / fx P (2 ^ P - pc.pr.uh) + fx P pc.wh) =
      4 * (fx P pc.pr.uh * fx P pc.pr.xu / fx P (2 ^ P - pc.pr.uh) + fx P pc.wh) /
        (Real.log pc.pr.N * Real.log pc.pr.N) := by
    field_simp
  rw [e]
  have := fx_nonneg P pc.pr.uh
  have := fx_nonneg P pc.pr.xu
  have := fx_nonneg P pc.wh
  have h1 : fx P pc.pr.uh * fx P pc.pr.xu / fx P (2 ^ P - pc.pr.uh) ≤
      fx P (divHi P (mulHi P pc.pr.uh pc.pr.xu) (one - pc.pr.uh)) :=
    le_divHi hd0 (by positivity) (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl) le_rfl
  refine le_divHi h9 (by positivity) ?_ (mulLo_le (Pair.fx_lam pc.pr).le (Pair.fx_lam pc.pr).le)
  rw [fx_mul_nat, fx_add]; push_cast; linarith

/-- `cosh²(log N/4) ≤ ch2`. -/
lemma cosh_sq_le' (h : pc.ok = true) :
    Real.cosh (Real.log pc.pr.N / 4) ^ 2 ≤ fx P pc.ch2 := by
  obtain ⟨-, -, h3, -⟩ := ok_spec h
  have hc := Pair.cosh_sq_le pc.pr h3
  set eL := expBigLo (pc.pr.k * 2 ^ (P - 4)) with heL
  set eH := expBigHi (pc.pr.k * 2 ^ (P - 4)) with heH
  have h1 : 1 / fx P eL ≤ fx P (divHi P one eL) := le_divHi h3 zero_le_one (by rw [fx_one]) le_rfl
  have h2 : (1 / fx P eL + fx P eH) / 2 ≤ fx P pc.chh := by
    have := half_ceil_le (divHi P one eL) eH
    have e : pc.chh = (divHi P one eL + eH + 1) / 2 := rfl
    rw [e]; linarith
  have h0 : 0 ≤ (1 / fx P eL + fx P eH) / 2 := by
    have := fx_pos (P := P) h3; have := fx_nonneg P eH; positivity
  calc Real.cosh (Real.log pc.pr.N / 4) ^ 2 ≤ ((1 / fx P eL + fx P eH) / 2) ^ 2 := hc
    _ ≤ fx P pc.chh * fx P pc.chh := by rw [sq]; exact mul_le_mul h2 h2 h0 (h0.trans h2)
    _ ≤ fx P pc.ch2 := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl

/-- **`R(e^b) ≤ Rhi b r`.** -/
theorem R_le (h : pc.ok = true) {b r : ℕ} (hr : rsqOk b r = true) :
    remainderR pc.pr.N pc.pr.δ (Real.exp (fx P b)) ≤ fx P (pc.Rhi b r) := by
  obtain ⟨hpr, hw, -, hJ, -⟩ := ok_spec h
  have hN := Pair.one_lt_N hpr
  have hL : 0 < Real.log pc.pr.N := Real.log_pos hN
  have ht : 0 < Real.exp (fx P b) := Real.exp_pos _
  -- `J_{1/2} ≤ rJ`
  have hJ12 : weightJ pc.pr.N pc.pr.δ (1 / 2) ≤ fx P pc.rJ := by
    refine (Pair.weightJ_half_le hpr hw).trans ?_
    have hd : 0 < fx P (2 ^ P - pc.pr.uh) := fx_pos (by have := uh_lt h; omega)
    have a0 : 0 ≤ 4 * fx P pc.pr.uh / (Real.log pc.pr.N * fx P (2 ^ P - pc.pr.uh)) := by
      have := fx_nonneg P pc.pr.uh; positivity
    have a1 : 0 ≤ 4 / Real.log pc.pr.N ^ 2 *
        (2 * fx P pc.pr.uh * (fx P pc.pr.xu / 2) / fx P (2 ^ P - pc.pr.uh) + fx P pc.wh) := by
      have := fx_nonneg P pc.pr.uh; have := fx_nonneg P pc.pr.xu; have := fx_nonneg P pc.wh
      positivity
    have hprod := mul_le_mul (J0_le h) (J1_le h) a1 (a0.trans (J0_le h))
    refine (Real.sqrt_le_sqrt hprod).trans ?_
    rw [Real.sqrt_le_left (fx_nonneg _ _)]
    unfold fx
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((pc.J0h * pc.J1h : ℕ) : ℝ) ≤ ((pc.rJ * pc.rJ : ℕ) : ℝ) := by exact_mod_cast hJ
    push_cast at this
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]
  -- `1/√(2t + 1) ≤ r`
  have hsq : 1 / Real.sqrt (2 * Real.exp (fx P b) + 1) ≤ fx P r := by
    simp only [rsqOk, decide_eq_true_eq] at hr
    have hm : fx P (2 * expLo b + one) ≤ 2 * Real.exp (fx P b) + 1 := by
      rw [fx_add, fx_mul_nat, fx_one]
      have := expLo_spec (b : ℤ)
      rw [fz_natCast] at this
      push_cast; linarith
    exact inv_sqrt_le hm (by positivity) hr
  -- `1/t² ≤ e^{-2b}`
  have ht2 : 1 / Real.exp (fx P b) ^ 2 ≤ fx P (expHi (-((2 * b : ℕ) : ℤ))) := by
    have := expHi_spec (z := -((2 * b : ℕ) : ℤ)) (by
      have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
      omega)
    rw [fz_neg, fz_natCast, fx_mul_nat] at this
    refine le_trans (le_of_eq ?_) this
    rw [Real.exp_neg, ← one_div]
    congr 1
    rw [← Real.exp_nat_mul]
  have hJ1 : weightJ pc.pr.N pc.pr.δ 1 ≤ fx P pc.J1h := (Pair.weightJ_le hpr hw).2.trans (J1_le h)
  have hch := cosh_sq_le' h
  unfold remainderR Rhi
  have e1 : weightJ pc.pr.N pc.pr.δ (1 / 2) / Real.sqrt (2 * Real.exp (fx P b) + 1) =
      weightJ pc.pr.N pc.pr.δ (1 / 2) * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) := by ring
  have e2 : 2 * Real.cosh (Real.log pc.pr.N / 4) ^ 2 * weightJ pc.pr.N pc.pr.δ 1 /
      Real.exp (fx P b) ^ 2 = 2 * (Real.cosh (Real.log pc.pr.N / 4) ^ 2 * weightJ pc.pr.N pc.pr.δ 1 *
        (1 / Real.exp (fx P b) ^ 2)) := by ring
  rw [e1, e2]
  have p1 : weightJ pc.pr.N pc.pr.δ (1 / 2) * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) ≤
      fx P (mulHi P pc.rJ r) := by
    have hs0 : 0 ≤ 1 / Real.sqrt (2 * Real.exp (fx P b) + 1) := by positivity
    calc weightJ pc.pr.N pc.pr.δ (1 / 2) * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) ≤
          fx P pc.rJ * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) :=
          mul_le_mul_of_nonneg_right hJ12 hs0
      _ ≤ fx P pc.rJ * fx P r := mul_le_mul_of_nonneg_left hsq (fx_nonneg _ _)
      _ ≤ fx P (mulHi P pc.rJ r) := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have p2 : Real.cosh (Real.log pc.pr.N / 4) ^ 2 * weightJ pc.pr.N pc.pr.δ 1 *
      (1 / Real.exp (fx P b) ^ 2) ≤
      fx P (mulHi P (mulHi P pc.ch2 pc.J1h) (expHi (-((2 * b : ℕ) : ℤ)))) := by
    have hc0 : 0 ≤ Real.cosh (Real.log pc.pr.N / 4) ^ 2 := sq_nonneg _
    have hi0 : 0 ≤ 1 / Real.exp (fx P b) ^ 2 := by positivity
    calc Real.cosh (Real.log pc.pr.N / 4) ^ 2 * weightJ pc.pr.N pc.pr.δ 1 *
          (1 / Real.exp (fx P b) ^ 2) ≤
          fx P pc.ch2 * fx P pc.J1h * (1 / Real.exp (fx P b) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hi0
          calc Real.cosh (Real.log pc.pr.N / 4) ^ 2 * weightJ pc.pr.N pc.pr.δ 1 ≤
                Real.cosh (Real.log pc.pr.N / 4) ^ 2 * fx P pc.J1h :=
                mul_le_mul_of_nonneg_left hJ1 hc0
            _ ≤ fx P pc.ch2 * fx P pc.J1h := mul_le_mul_of_nonneg_right hch (fx_nonneg _ _)
      _ ≤ fx P (mulHi P pc.ch2 pc.J1h) * fx P (expHi (-((2 * b : ℕ) : ℤ))) :=
          mul_le_mul (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl) ht2 hi0
            (fx_nonneg _ _)
      _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  rw [fx_add, fx_mul_nat, Nat.cast_ofNat]
  linarith

/-- **`C_j + Sm ≤ chi`** (`Sm = S_j` when `k_j = 0`; in general `𝔐_j ≤ e^{Sm}`). -/
theorem C_le (h : pc.ok = true) :
    constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm ≤ fz pc.chi := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, -, h11, -⟩ := ok_spec h
  have hκ := kappa_mem h
  have hR := R_le h h6
  unfold constC
  have hv : Real.log ((1 + Real.exp (-fx P pc.b) / 2) / (2 * π)) ≤ -fx P pc.vneg := by
    have hpos : 0 < 1 + Real.exp (-fx P pc.b) / 2 := by positivity
    rw [Real.log_div hpos.ne' (by positivity)]
    have h1 : Real.log (1 + Real.exp (-fx P pc.b) / 2) ≤ Real.exp (-fx P pc.b) / 2 := by
      have := Real.log_le_sub_one_of_pos hpos; linarith
    have h2 : Real.exp (-fx P pc.b) ≤ fx P (expHi (-(pc.b : ℤ))) := by
      have h0 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
      have := expHi_spec (z := -(pc.b : ℤ)) (by omega)
      rwa [fz_neg, fz_natCast] at this
    have h3 : fx P (expHi (-(pc.b : ℤ))) / 2 ≤ fx P ((expHi (-(pc.b : ℤ)) + 1) / 2) := by
      have := half_ceil_le (expHi (-(pc.b : ℤ))) 0
      rwa [fx_zero, add_zero, add_zero] at this
    have h4 : fx P pc.vneg = fz l2pilo - fx P ((expHi (-(pc.b : ℤ)) + 1) / 2) := by
      unfold vneg
      rw [fx_sub_of_le h11, fx_toNat l2pilo_nonneg]
    linarith [log_two_pi_ge]
  have hv0 : 0 ≤ fx P pc.vneg := fx_nonneg _ _
  have hm : fx P (mulLo P pc.kl pc.vneg) ≤ fx P pc.kl * fx P pc.vneg := mulLo_le le_rfl le_rfl
  have hκv : kappa pc.pr.N pc.pr.δ * Real.log ((1 + Real.exp (-fx P pc.b) / 2) / (2 * π)) ≤
      -(fx P pc.kl * fx P pc.vneg) := by
    calc kappa pc.pr.N pc.pr.δ * Real.log ((1 + Real.exp (-fx P pc.b) / 2) / (2 * π)) ≤
          kappa pc.pr.N pc.pr.δ * (-fx P pc.vneg) := mul_le_mul_of_nonneg_left hv hκ.2.2.le
      _ ≤ fx P pc.kl * (-fx P pc.vneg) := mul_le_mul_of_nonpos_right hκ.1 (by linarith)
      _ = _ := by ring
  unfold chi cArg
  rw [fz_add, fz_sub, fz_natCast, fz_natCast, fz_natCast]
  linarith

/-- **`e^{C_j + Sm} ≤ ec`.** -/
theorem ec_ge (h : pc.ok = true) :
    Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) ≤ fx P pc.ec :=
  (Real.exp_le_exp.mpr (C_le h)).trans (expHi_spec (ok_spec h).2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- **`M_σ ≤ ms`.** -/
theorem ms_ge (h : pc.ok = true) : mSigma41 pc.pr.N pc.pr.δ (fx P pc.S) ≤ fx P pc.ms := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, -, -, -, -, h14, -⟩ := ok_spec h
  have hκ := kappa_mem h
  unfold mSigma41 ms
  rw [fx_max]
  refine max_le_max z0_ge ?_
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hrp : (1 + 1 / (2 * Real.exp 2)) ^ kappa pc.pr.N pc.pr.δ ≤
      Real.exp (fx P (mulHi P pc.kh y2)) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hl : Real.log (1 + 1 / (2 * Real.exp 2)) ≤ 1 / (2 * Real.exp 2) := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (2 * Real.exp 2)) (by positivity)
      linarith
    have hl0 : 0 ≤ Real.log (1 + 1 / (2 * Real.exp 2)) :=
      Real.log_nonneg (by have : 0 ≤ 1 / (2 * Real.exp 2) := by positivity
                          linarith)
    calc Real.log (1 + 1 / (2 * Real.exp 2)) * kappa pc.pr.N pc.pr.δ ≤
          1 / (2 * Real.exp 2) * fx P pc.kh := mul_le_mul hl hκ.2.1 hκ.2.2.le (by positivity)
      _ ≤ fx P y2 * fx P pc.kh := mul_le_mul_of_nonneg_right y2_ge (fx_nonneg _ _)
      _ = fx P pc.kh * fx P y2 := by ring
      _ ≤ fx P (mulHi P pc.kh y2) := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have hR := R_le h h7
  have e2 : Real.exp (fx P (2 * one)) = Real.exp 2 := by rw [fx_nat_mul_one]; norm_num
  rw [e2] at hR
  have hE := expHi_spec h14
  calc (1 + 1 / (2 * Real.exp 2)) ^ kappa pc.pr.N pc.pr.δ *
        Real.exp (remainderR pc.pr.N pc.pr.δ (Real.exp 2) + fx P pc.S) ≤
        Real.exp (fx P (mulHi P pc.kh y2)) *
          Real.exp (fx P (pc.Rhi (2 * one) pc.r2) + fx P pc.S) :=
        mul_le_mul hrp (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (fz pc.msArg) := by
        rw [← Real.exp_add]; unfold msArg; rw [fz_add, fz_add, fz_natCast, fz_natCast, fz_natCast]
        ring_nf
    _ ≤ fx P (expHi pc.msArg) := hE

end Piece

/-! ### The integrals `F_j` -/

open PieceIntegral in
/-- `F` below the top, factored. -/
lemma piece_eq_nonTop {A T κ b b' : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hbb : b ≤ b') :
    ∫ t in Real.exp b..Real.exp b', (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ =
      Real.exp (κ * b') * (A ^ 2 * ((1 - Real.exp (-(κ * (b' - b)))) / κ) -
        Real.exp (2 * b' - 2 * Real.log T) * ((1 - Real.exp (-((κ + 2) * (b' - b)))) / (κ + 2))) := by
  rw [integral_piece hκ (Real.exp_pos b) (Real.exp_le_exp.mpr hbb)]
  unfold g
  have r1 : ∀ x y : ℝ, Real.exp x ^ y = Real.exp (y * x) := fun x y ↦ by
    rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm]
  rw [r1, r1, r1, r1]
  have e1 : Real.exp ((κ + 2) * b) = Real.exp (κ * b) * Real.exp (2 * b) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((κ + 2) * b') = Real.exp (κ * b') * Real.exp (2 * b') := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(κ * (b' - b))) = Real.exp (κ * b) / Real.exp (κ * b') := by
    rw [← Real.exp_sub]; ring_nf
  have e4 : Real.exp (-((κ + 2) * (b' - b))) =
      Real.exp (κ * b) * Real.exp (2 * b) / (Real.exp (κ * b') * Real.exp (2 * b')) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; ring_nf
  have e5 : Real.exp (2 * b' - 2 * Real.log T) = Real.exp (2 * b') / T ^ 2 := by
    rw [Real.exp_sub, show 2 * Real.log T = (2 : ℕ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log hT]
  rw [e1, e2, e3, e4, e5]
  have := Real.exp_pos (κ * b')
  have := Real.exp_pos (2 * b')
  have hκ2 : κ + 2 ≠ 0 := by linarith
  field_simp
  ring

open PieceIntegral in
/-- `F` for the top piece, factored. -/
lemma piece_eq_top {A T κ b : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hT : 0 < T)
    (hb : Real.exp b ≤ A * T) :
    ∫ t in Real.exp b..A * T, (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ =
      A ^ 2 * Real.exp (κ * Real.log (A * T)) * (2 / (κ * (κ + 2)) -
        Real.exp (-(κ * (Real.log (A * T) - b))) / κ +
        Real.exp (-((κ + 2) * (Real.log (A * T) - b))) / (κ + 2)) := by
  rw [integral_piece hκ (Real.exp_pos b) hb]
  unfold g
  have hAT : 0 < A * T := mul_pos hA hT
  set L := Real.log (A * T) with hL
  have r1 : ∀ x y : ℝ, Real.exp x ^ y = Real.exp (y * x) := fun x y ↦ by
    rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm]
  have r2 : ∀ y : ℝ, (A * T) ^ y = Real.exp (y * L) := fun y ↦ by
    rw [Real.rpow_def_of_pos hAT, mul_comm]
  rw [r1, r1, r2, r2]
  have eL : Real.exp (2 * L) = (A * T) ^ 2 := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hAT]
  have e1 : Real.exp ((κ + 2) * L) = Real.exp (κ * L) * (A * T) ^ 2 := by
    rw [← eL, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (κ * b) = Real.exp (κ * L) * Real.exp (-(κ * (L - b))) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp ((κ + 2) * b) =
      Real.exp (κ * L) * (A * T) ^ 2 * Real.exp (-((κ + 2) * (L - b))) := by
    rw [← eL, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e1, e2, e3]
  have hκ2 : κ + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- `F ≥ 0` up to `ĀT̄`. -/
lemma piece_nonneg {A T κ a c : ℝ} (hT : 0 < T) (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ A * T) :
    0 ≤ ∫ t in a..c, (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ κ := by
  refine intervalIntegral.integral_nonneg hac fun t ht ↦ ?_
  have ht0 : 0 < t := ha.trans_le ht.1
  have : t ^ 2 / T ^ 2 ≤ A ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ ht0.le (ht.2.trans hc) 2
  have : 0 ≤ A ^ 2 - t ^ 2 / T ^ 2 := by linarith
  have := Real.rpow_nonneg ht0.le κ
  positivity

namespace Piece

variable {pc : Piece}

/-- **A piece below the top.** -/
theorem nonTop_le (h : pc.ok = true) (hbb : pc.b < pc.b') {A T : ℝ} {A2 : ℕ} {lTH : ℤ}
    (_hA : 0 < A) (hT : 0 < T) (hA2 : A ^ 2 ≤ fx P A2) (hlT : Real.log T ≤ fz lTH)
    (htop : Real.exp (fx P pc.b') ≤ A * T) :
    0 ≤ (∫ t in Real.exp (fx P pc.b)..Real.exp (fx P pc.b'),
        (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ∧
      Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
          (∫ t in Real.exp (fx P pc.b)..Real.exp (fx P pc.b'),
            (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ≤
        fx P (mulHi P A2 pc.px - mulLo P (expLo (-2 * (lTH - pc.b'))) pc.py) := by
  obtain ⟨-, -, -, -, hkl, -, -, -, -, -, -, -, -, -, h15, -⟩ := ok_spec h
  have hκ := kappa_mem h
  set κ := kappa pc.pr.N pc.pr.δ with hκdef
  have hb : fx P pc.b ≤ fx P pc.b' := fx_mono hbb.le
  have hF0 := piece_nonneg (κ := κ) hT (Real.exp_pos (fx P pc.b)) (Real.exp_le_exp.mpr hb) htop
  refine ⟨hF0, ?_⟩
  rw [piece_eq_nonTop hκ.2.2 hT hb] at hF0 ⊢
  set Δ := fx P pc.b' - fx P pc.b with hΔ
  have hΔ0 : 0 ≤ Δ := by linarith
  have hΔ' : fx P (pc.b' - pc.b) = Δ := fx_sub_of_le hbb.le
  set X := (1 - Real.exp (-(κ * Δ))) / κ with hX
  set Z := Real.exp (2 * fx P pc.b' - 2 * Real.log T) with hZ
  set Y := (1 - Real.exp (-((κ + 2) * Δ))) / (κ + 2) with hY
  have hE := ec_ge h
  have h15' : ((mulHi P pc.kh pc.b' : ℕ) : ℤ) ≤ 2 ^ (P + nsq) := by exact_mod_cast h15
  have hek : Real.exp (κ * fx P pc.b') ≤ fx P pc.ek := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (expHi_spec h15')
    rw [fz_natCast]
    exact (mul_le_mul_of_nonneg_right hκ.2.1 (fx_nonneg _ _)).trans
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
  have hx1 : Real.exp (-(κ * Δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hκ.2.2])
  have hX0 : 0 ≤ X := div_nonneg (by linarith) hκ.2.2.le
  have hXh : X ≤ fx P pc.xh := by
    have ha : κ * Δ ≤ fx P (mulHi P pc.kh (pc.b' - pc.b)) := by
      rw [← hΔ'] at hΔ0 ⊢
      exact (mul_le_mul_of_nonneg_right hκ.2.1 hΔ0).trans
        (le_mulHi (fx_nonneg _ _) hΔ0 le_rfl le_rfl)
    have he := expLo_spec (-(mulHi P pc.kh (pc.b' - pc.b) : ℤ))
    rw [fz_neg, fz_natCast] at he
    have h1 : 1 - Real.exp (-(κ * Δ)) ≤ fx P (one - expLo (-(mulHi P pc.kh (pc.b' - pc.b) : ℤ))) := by
      have h2 : Real.exp (-fx P (mulHi P pc.kh (pc.b' - pc.b))) ≤ Real.exp (-(κ * Δ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have := le_fx_sub one (expLo (-(mulHi P pc.kh (pc.b' - pc.b) : ℤ)))
      rw [fx_one] at this
      linarith
    exact le_divHi hkl (by linarith) h1 hκ.1
  have hYl : fx P pc.yl ≤ Y := by
    have ha : fx P (mulLo P (pc.kl + 2 * one) (pc.b' - pc.b)) ≤ (κ + 2) * Δ := by
      refine mulLo_le ?_ hΔ'.le
      rw [fx_add, fx_nat_mul_one]; push_cast; linarith [hκ.1]
    have he := expHi_spec (z := -(mulLo P (pc.kl + 2 * one) (pc.b' - pc.b) : ℤ)) (by
      have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
      omega)
    rw [fz_neg, fz_natCast] at he
    have h2 : Real.exp (-((κ + 2) * Δ)) ≤
        fx P (expHi (-(mulLo P (pc.kl + 2 * one) (pc.b' - pc.b) : ℤ))) :=
      (Real.exp_le_exp.mpr (by linarith)).trans he
    have h3 : 0 ≤ 1 - Real.exp (-((κ + 2) * Δ)) := by
      have : Real.exp (-((κ + 2) * Δ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hκ.2.2])
      linarith
    refine divLo_le (fx_one_sub_le h2 h3) ?_ (by linarith [hκ.2.2])
    rw [fx_add, fx_nat_mul_one]; push_cast; linarith [hκ.2.1]
  have hzl : fx P (expLo (-2 * (lTH - pc.b'))) ≤ Z := by
    refine (expLo_spec _).trans (Real.exp_le_exp.mpr ?_)
    have : fz (-2 * (lTH - (pc.b' : ℤ))) = -2 * fz lTH + 2 * fx P pc.b' := by
      unfold fz fx; push_cast; ring
    rw [this]; linarith
  have hY0 : 0 ≤ fx P pc.yl := fx_nonneg _ _
  set β := A ^ 2 * X - Z * Y with hβ
  have hβ0 : 0 ≤ β := by
    have := Real.exp_pos (κ * fx P pc.b')
    exact (mul_nonneg_iff_of_pos_left this).mp hF0
  have hβ1 : β ≤ fx P A2 * fx P pc.xh - fx P (expLo (-2 * (lTH - pc.b'))) * fx P pc.yl := by
    have h1 : A ^ 2 * X ≤ fx P A2 * fx P pc.xh := mul_le_mul hA2 hXh hX0 (fx_nonneg _ _)
    have h2 : fx P (expLo (-2 * (lTH - pc.b'))) * fx P pc.yl ≤ Z * Y :=
      mul_le_mul hzl hYl hY0 (Real.exp_pos _).le
    linarith
  have hM : Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
      Real.exp (κ * fx P pc.b') ≤ fx P pc.Mh :=
    le_mulHi (Real.exp_pos _).le (Real.exp_pos _).le hE hek
  have hpx : fx P pc.Mh * fx P pc.xh ≤ fx P pc.px := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have hpy : fx P pc.py ≤ fx P pc.Mh * fx P pc.yl := mulLo_le le_rfl le_rfl
  calc Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * (Real.exp (κ * fx P pc.b') * β)
        = Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
            Real.exp (κ * fx P pc.b') * β := by ring
    _ ≤ fx P pc.Mh * β := mul_le_mul_of_nonneg_right hM hβ0
    _ ≤ fx P pc.Mh * (fx P A2 * fx P pc.xh - fx P (expLo (-2 * (lTH - pc.b'))) * fx P pc.yl) :=
        mul_le_mul_of_nonneg_left hβ1 (fx_nonneg _ _)
    _ = fx P A2 * (fx P pc.Mh * fx P pc.xh) -
          fx P (expLo (-2 * (lTH - pc.b'))) * (fx P pc.Mh * fx P pc.yl) := by ring
    _ ≤ fx P A2 * fx P pc.px - fx P (expLo (-2 * (lTH - pc.b'))) * fx P pc.py := by
        have := mul_le_mul_of_nonneg_left hpx (fx_nonneg P A2)
        have := mul_le_mul_of_nonneg_left hpy (fx_nonneg P (expLo (-2 * (lTH - pc.b'))))
        linarith
    _ ≤ fx P (mulHi P A2 pc.px) - fx P (mulLo P (expLo (-2 * (lTH - pc.b'))) pc.py) := by
        have := le_mulHi (P := P) (fx_nonneg P A2) (fx_nonneg P pc.px) (le_refl (fx P A2)) le_rfl
        have := mulLo_le (P := P) (le_refl (fx P (expLo (-2 * (lTH - pc.b'))))) (le_refl (fx P pc.py))
        linarith
    _ ≤ _ := le_fx_sub _ _

/-- **The top piece.** -/
theorem top_le (h : pc.ok = true) {A T : ℝ} {A2 : ℕ} {ltH ltL : ℤ}
    (hA : 0 < A) (hT : 0 < T) (hA2 : A ^ 2 ≤ fx P A2) (hL : fz ltL ≤ Real.log (A * T))
    (hH : Real.log (A * T) ≤ fz ltH) (hb : (pc.b : ℤ) < ltL)
    (htk : mulHi P pc.kh ltH.toNat ≤ 2 ^ (P + nsq)) :
    0 ≤ (∫ t in Real.exp (fx P pc.b)..A * T,
        (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ∧
      Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
          (∫ t in Real.exp (fx P pc.b)..A * T,
            (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ≤
        fx P (mulHi P (mulHi P pc.ec A2) (mulHi P (expHi (mulHi P pc.kh ltH.toNat))
          (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ))) pc.ik2 -
            mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik))) := by
  obtain ⟨-, -, -, -, hkl, -, -, -, -, h10, -⟩ := ok_spec h
  have hκ := kappa_mem h
  set κ := kappa pc.pr.N pc.pr.δ with hκdef
  set L := Real.log (A * T) with hLdef
  have hAT : 0 < A * T := mul_pos hA hT
  have hbL : fx P pc.b < fz ltL := by
    rw [← fz_natCast]; unfold fz; gcongr
  have hb0 : 0 ≤ fx P pc.b := fx_nonneg _ _
  have hexp : Real.exp (fx P pc.b) ≤ A * T := by
    rw [← Real.exp_log hAT]; exact Real.exp_le_exp.mpr (by linarith)
  have hF0 := piece_nonneg (κ := κ) hT (Real.exp_pos (fx P pc.b)) hexp le_rfl
  refine ⟨hF0, ?_⟩
  rw [piece_eq_top hκ.2.2 hA hT hexp] at hF0 ⊢
  set d := L - fx P pc.b with hd
  set β := 2 / (κ * (κ + 2)) - Real.exp (-(κ * d)) / κ + Real.exp (-((κ + 2) * d)) / (κ + 2)
    with hβ
  have hW0 := Real.exp_pos (κ * L)
  have hβ0 : 0 ≤ β := by
    have : 0 < A ^ 2 * Real.exp (κ * L) := by positivity
    exact (mul_nonneg_iff_of_pos_left this).mp hF0
  -- `top^κ ≤ tk`
  have hL0 : 0 ≤ L := by linarith
  have htk' : ((mulHi P pc.kh ltH.toNat : ℕ) : ℤ) ≤ 2 ^ (P + nsq) := by exact_mod_cast htk
  have hW : Real.exp (κ * L) ≤ fx P (expHi (mulHi P pc.kh ltH.toNat)) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (expHi_spec htk')
    rw [fz_natCast]
    have : L ≤ fx P ltH.toNat := hH.trans (fz_le_fx_toNat _)
    exact (mul_le_mul hκ.2.1 this hL0 (fx_nonneg _ _)).trans
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
  -- the bracket
  have hd2 : 2 / (κ * (κ + 2)) ≤ fx P pc.d2 := by
    refine le_divHi h10 (by norm_num) (by rw [fx_nat_mul_one]; norm_num) ?_
    refine mulLo_le hκ.1 ?_
    rw [fx_add, fx_nat_mul_one]; push_cast; linarith [hκ.1]
  have hrk : fx P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) ≤ Real.exp (-(κ * d)) := by
    refine (expLo_spec _).trans (Real.exp_le_exp.mpr ?_)
    rw [fz_neg, fz_natCast]
    have hd0 : 0 ≤ d := by linarith
    have h1 : d ≤ fx P (ltH - pc.b).toNat := by
      refine le_trans ?_ (fz_le_fx_toNat _)
      rw [fz_sub, fz_natCast]; linarith
    have := (mul_le_mul hκ.2.1 h1 hd0 (fx_nonneg _ _)).trans
      (le_mulHi (P := P) (fx_nonneg P pc.kh) (fx_nonneg _ _) le_rfl (le_refl (fx P (ltH - pc.b).toNat)))
    linarith
  have hik : fx P pc.ik ≤ 1 / κ := divLo_le (by rw [fx_one]) hκ.2.1 hκ.2.2
  have hrk2 : Real.exp (-((κ + 2) * d)) ≤
      fx P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ))) := by
    have h0 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
    refine le_trans (Real.exp_le_exp.mpr ?_) (expHi_spec (by omega))
    rw [fz_neg, fz_natCast]
    have hpos : 0 ≤ ltL - (pc.b : ℤ) := by omega
    have h1 : fx P (ltL - pc.b).toNat ≤ d := by
      rw [fx_toNat hpos, fz_sub, fz_natCast]; linarith
    have h2 : fx P (pc.kl + 2 * one) ≤ κ + 2 := by
      rw [fx_add, fx_nat_mul_one]; push_cast; linarith [hκ.1]
    have := (mulLo_le (P := P) h2 h1).trans (le_refl ((κ + 2) * d))
    linarith
  have hik2 : 1 / (κ + 2) ≤ fx P pc.ik2 := by
    refine le_divHi (by positivity) zero_le_one (by rw [fx_one]) ?_
    rw [fx_add, fx_nat_mul_one]; push_cast; linarith [hκ.1]
  have hbr : β ≤ fx P (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ)))
      pc.ik2 - mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik) := by
    set rk := expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))
    set rk2 := expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ))
    have a1 : fx P rk * fx P pc.ik ≤ Real.exp (-(κ * d)) / κ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hrk hik (fx_nonneg _ _) (Real.exp_pos _).le
    have a2 : Real.exp (-((κ + 2) * d)) / (κ + 2) ≤ fx P rk2 * fx P pc.ik2 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hrk2 hik2 (by have : 0 < κ + 2 := by linarith [hκ.2.2]
                                     positivity) (fx_nonneg _ _)
    have a3 : fx P rk2 * fx P pc.ik2 ≤ fx P (mulHi P rk2 pc.ik2) :=
      le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    have a4 : fx P (mulLo P rk pc.ik) ≤ fx P rk * fx P pc.ik := mulLo_le le_rfl le_rfl
    have a5 := le_fx_sub (pc.d2 + mulHi P rk2 pc.ik2) (mulLo P rk pc.ik)
    rw [fx_add] at a5
    linarith
  have hE := ec_ge h
  calc Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * (A ^ 2 * Real.exp (κ * L) * β)
        = (Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * A ^ 2) *
            (Real.exp (κ * L) * β) := by ring
    _ ≤ (fx P pc.ec * fx P A2) * (fx P (expHi (mulHi P pc.kh ltH.toNat)) *
          fx P (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ)))
            pc.ik2 - mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik)) := by
        refine mul_le_mul (mul_le_mul hE hA2 (sq_nonneg _) (fx_nonneg _ _))
          (mul_le_mul hW hbr hβ0 (fx_nonneg _ _)) (mul_nonneg hW0.le hβ0)
          (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))
    _ ≤ fx P (mulHi P pc.ec A2) * fx P (mulHi P (expHi (mulHi P pc.kh ltH.toNat))
          (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ))) pc.ik2 -
            mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik)) :=
        mul_le_mul (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
          (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
          (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _)) (fx_nonneg _ _)
    _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl

end Piece

end MertensNote.GBound
