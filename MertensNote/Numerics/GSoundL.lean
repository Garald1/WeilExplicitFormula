/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.GBoundL
import MertensNote.Numerics.GSoundK

/-!
# Soundness of the scaled check of `G`: the pieces

For a piece that passes `PieceL.ok`: the bounds of `GSound.lean` for `κ`, `J₀`, `J₁`, `R(e^b)`,
`C_j` and `M_σ`, proved from `Pair.okL`; the integrals `F_j` below the top and at the top, as
`e^{x} Y` with `x : ℤ` and `Y` in fixed point (`nonTop_le`, `top_le`); and, for `k_j ≥ 1`,
`ϱ ≤ e^{lr}` (`rho_le`, with Stirling's bounds), `𝔐_j ≤ e^{Sm}` and `𝔈_j ≤ e^{lE}`.
-/

namespace MertensNote.GBoundL

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.GBound Real

/-! ### Logarithms, and sums of scaled exponentials -/

lemma logUp_spec {y : ℕ} {l : ℤ} (h : logUp y l = true) : fx P y ≤ Real.exp (fz l) := by
  simp only [logUp, decide_eq_true_eq] at h
  exact (fx_mono h).trans (expLo_spec l)

lemma logDn_spec {y : ℕ} {l : ℤ} (h : logDn y l = true) : Real.exp (fz l) ≤ fx P y := by
  simp only [logDn, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (expHi_spec h.1).trans (fx_mono h.2)

lemma rangeOk_spec {xs : List ℤ} (h : rangeOk xs = true) : ∀ x ∈ xs, x ≤ 2 ^ (P + nsq) := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

lemma rangeOk_cons {x : ℤ} {xs : List ℤ} (h : rangeOk (x :: xs) = true) :
    x ≤ 2 ^ (P + nsq) ∧ rangeOk xs = true := by
  simp only [rangeOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- The real value of a list of terms `e^{x} Y`. -/
noncomputable def rsum (ts : List (ℤ × ℕ)) : ℝ := (ts.map fun t ↦ Real.exp (fz t.1) * fx P t.2).sum

lemma rsum_nil : rsum [] = 0 := rfl

lemma rsum_cons (t : ℤ × ℕ) (ts : List (ℤ × ℕ)) :
    rsum (t :: ts) = Real.exp (fz t.1) * fx P t.2 + rsum ts := by
  simp [rsum]

lemma rsum_append (a b : List (ℤ × ℕ)) : rsum (a ++ b) = rsum a + rsum b := by
  simp [rsum]

lemma rsum_nonneg (ts : List (ℤ × ℕ)) : 0 ≤ rsum ts := by
  unfold rsum
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (Real.exp_pos _).le (fx_nonneg _ _)

/-- **`∑ e^{x_i} Y_i ≤ scSum`** when every `x_i ≤ 2^{12}`. -/
theorem rsum_le_scSum : ∀ (ts : List (ℤ × ℕ)), rangeOk (ts.map (·.1)) = true →
    rsum ts ≤ fx P (scSum ts)
  | [], _ => by simp [rsum, scSum, fx_zero]
  | t :: ts, h => by
    simp only [List.map_cons] at h
    obtain ⟨h1, h2⟩ := rangeOk_cons h
    rw [rsum_cons, scSum, fx_add]
    have a := le_mulHi (P := P) (Real.exp_pos _).le (fx_nonneg _ _) (expHi_spec h1)
      (le_refl (fx P t.2))
    have b := rsum_le_scSum ts h2
    linarith

/-- Scaling by `e^{-Λ}`. -/
lemma rsum_shift (ts : List (ℤ × ℕ)) (L : ℤ) :
    rsum (ts.map fun t ↦ (t.1 - L, t.2)) = Real.exp (-fz L) * rsum ts := by
  induction ts with
  | nil => simp [rsum]
  | cons t ts ih =>
    rw [List.map_cons, rsum_cons, rsum_cons, ih]
    simp only
    rw [fz_sub, sub_eq_add_neg, Real.exp_add]
    ring

/-- `scSum [(x, one), ...] ≤ one` gives `∑ e^{x_i} ≤ 1`. -/
lemma sum_exp_le_one {xs : List ℤ} (hr : rangeOk xs = true)
    (h : scSum (xs.map (·, one)) ≤ one) : (xs.map fun x ↦ Real.exp (fz x)).sum ≤ 1 := by
  have h1 := rsum_le_scSum (xs.map (·, one)) (by
    rw [List.map_map]; simpa [Function.comp_def] using hr)
  have h2 : rsum (xs.map (·, one)) = (xs.map fun x ↦ Real.exp (fz x)).sum := by
    unfold rsum
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    simp [fx_one]
  rw [h2] at h1
  have := fx_mono (P := P) h
  rw [fx_one] at this
  linarith

/-! ### Pieces -/

namespace PieceL

variable {pc : PieceL}

lemma ok_spec (h : pc.ok = true) :
    pc.pr.okL = true ∧ pc.pr.wOk pc.wl pc.wh = true ∧ pc.pr.k * 2 ^ (P - 4) ≤ 2 ^ (P + nsq) ∧
      pc.J0h * pc.J1h ≤ pc.rJ * pc.rJ ∧ 0 < pc.kl ∧ rsqOk pc.b pc.rb = true ∧
      rsqOk (2 * one) pc.r2 = true ∧ 0 < mulLo P pc.pr.lam (one - pc.pr.uh) ∧
      0 < mulLo P pc.pr.lam pc.pr.lam ∧ 0 < mulLo P pc.kl (pc.kl + 2 * one) ∧
      (expHi (-(pc.b : ℤ)) + 1) / 2 ≤ l2pilo.toNat ∧ 0 < pc.b ∧ pc.mOk = true := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

lemma one_lt_N (h : pc.ok = true) : 1 < pc.pr.N := Pair.one_lt_N_L (ok_spec h).1

/-- `κ ∈ [kl, kh]`, `κ > 0`. -/
lemma kappa_mem (h : pc.ok = true) :
    fx P pc.kl ≤ kappa pc.pr.N pc.pr.δ ∧ kappa pc.pr.N pc.pr.δ ≤ fx P pc.kh ∧
      0 < kappa pc.pr.N pc.pr.δ := by
  obtain ⟨hpr, hw, -, -, hkl, -⟩ := ok_spec h
  have hk := Pair.kappa_mem_L hpr hw
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (Pair.one_lt_N_L hpr)
  have hlam : fx P pc.pr.lam = Real.log pc.pr.N := Pair.fx_lam pc.pr
  have hlam0 : 0 < pc.pr.lam := by
    have : 0 < fx P pc.pr.lam := hlam ▸ hL
    unfold fx at this
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp this
  refine ⟨?_, ?_, ?_⟩
  · exact (divLo_le le_rfl hlam.symm.le hL).trans hk.1
  · exact hk.2.trans (le_divHi hlam0 (fx_nonneg _ _) le_rfl hlam.le)
  · exact (fx_pos hkl).trans_le ((divLo_le le_rfl hlam.symm.le hL).trans hk.1)

lemma uh_lt (h : pc.ok = true) : pc.pr.uh < 2 ^ P := (Pair.okL_spec (ok_spec h).1).2.2.2.2.1

lemma J0_le (h : pc.ok = true) :
    4 * fx P pc.pr.uh / (Real.log pc.pr.N * fx P (2 ^ P - pc.pr.uh)) ≤ fx P pc.J0h := by
  obtain ⟨hpr, -, -, -, -, -, -, h8, -⟩ := ok_spec h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (Pair.one_lt_N_L hpr)
  have hd : 0 < fx P (2 ^ P - pc.pr.uh) := fx_pos (by have := uh_lt h; omega)
  have := fx_nonneg P pc.pr.uh
  refine le_divHi h8 (by positivity) (by rw [fx_mul_nat]; push_cast; rfl) ?_
  exact mulLo_le (Pair.fx_lam pc.pr).le le_rfl

lemma J1_le (h : pc.ok = true) :
    4 / Real.log pc.pr.N ^ 2 *
        (2 * fx P pc.pr.uh * (fx P pc.pr.xu / 2) / fx P (2 ^ P - pc.pr.uh) + fx P pc.wh) ≤
      fx P pc.J1h := by
  obtain ⟨hpr, -, -, -, -, -, -, -, h9, -⟩ := ok_spec h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (Pair.one_lt_N_L hpr)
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

lemma cosh_sq_le (h : pc.ok = true) : Real.cosh (Real.log pc.pr.N / 4) ^ 2 ≤ fx P pc.ch2 := by
  obtain ⟨-, -, h3, -⟩ := ok_spec h
  refine (Pair.cosh_sq_le_L pc.pr h3).trans ?_
  rw [sq]
  exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl

/-- **`R(e^b) ≤ Rhi b r`.** -/
theorem R_le (h : pc.ok = true) {b r : ℕ} (hr : rsqOk b r = true) :
    remainderR pc.pr.N pc.pr.δ (Real.exp (fx P b)) ≤ fx P (pc.Rhi b r) := by
  obtain ⟨hpr, hw, -, hJ, -⟩ := ok_spec h
  have hN := Pair.one_lt_N_L hpr
  have hL : 0 < Real.log pc.pr.N := Real.log_pos hN
  have hJ12 : weightJ pc.pr.N pc.pr.δ (1 / 2) ≤ fx P pc.rJ := by
    refine (Pair.weightJ_half_le_L hpr hw).trans ?_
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
  have hsq : 1 / Real.sqrt (2 * Real.exp (fx P b) + 1) ≤ fx P r := by
    simp only [rsqOk, decide_eq_true_eq] at hr
    have hm : fx P (2 * expLo b + one) ≤ 2 * Real.exp (fx P b) + 1 := by
      rw [fx_add, fx_mul_nat, fx_one]
      have := expLo_spec (b : ℤ)
      rw [fz_natCast] at this
      push_cast; linarith
    exact inv_sqrt_le hm (by positivity) hr
  have ht2 : 1 / Real.exp (fx P b) ^ 2 ≤ fx P (expHi (-((2 * b : ℕ) : ℤ))) := by
    have := expHi_spec (z := -((2 * b : ℕ) : ℤ)) (by
      have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
      omega)
    rw [fz_neg, fz_natCast, fx_mul_nat] at this
    refine le_trans (le_of_eq ?_) this
    rw [Real.exp_neg, ← one_div]
    congr 1
    rw [← Real.exp_nat_mul]
  have hJ1 : weightJ pc.pr.N pc.pr.δ 1 ≤ fx P pc.J1h :=
    (Pair.weightJ_le_L hpr hw).2.trans (J1_le h)
  have hch := cosh_sq_le h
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

/-- **`C_j ≤ cArg`**. -/
theorem C_le_cArg (h : pc.ok = true) : constC pc.pr.N pc.pr.δ (fx P pc.b) ≤ fz pc.cArg := by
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
  unfold cArg
  rw [fz_sub, fz_natCast, fz_natCast]
  linarith

/-- **`C_j + Sm ≤ chi`.** -/
theorem C_le (h : pc.ok = true) :
    constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm ≤ fz pc.chi := by
  have := C_le_cArg h
  unfold chi; rw [fz_add, fz_natCast]; linarith

/-- **`M_σ ≤ e^{max(lz0, msArg)}`.** -/
theorem ms_le (h : pc.ok = true) :
    mSigma41 pc.pr.N pc.pr.δ (fx P pc.S) ≤ Real.exp (fz (max lz0 pc.msArg)) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := ok_spec h
  have hκ := kappa_mem h
  have hz : (16.34 : ℝ) ≤ Real.exp (fz lz0) := by
    have hc : constsL = true := by decide +kernel
    simp only [constsL, Bool.and_eq_true] at hc
    exact z0_ge.trans (logUp_spec hc.2)
  unfold mSigma41
  rw [show fz (max lz0 pc.msArg) = max (fz lz0) (fz pc.msArg) by
    rcases le_total lz0 pc.msArg with e | e
    · rw [max_eq_right e, max_eq_right (fz_mono e)]
    · rw [max_eq_left e, max_eq_left (fz_mono e)]]
  refine max_le (hz.trans (Real.exp_le_exp.mpr (le_max_left _ _)))
    (le_trans ?_ (Real.exp_le_exp.mpr (le_max_right _ _)))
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
  calc (1 + 1 / (2 * Real.exp 2)) ^ kappa pc.pr.N pc.pr.δ *
        Real.exp (remainderR pc.pr.N pc.pr.δ (Real.exp 2) + fx P pc.S) ≤
        Real.exp (fx P (mulHi P pc.kh y2)) *
          Real.exp (fx P (pc.Rhi (2 * one) pc.r2) + fx P pc.S) :=
        mul_le_mul hrp (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (fz pc.msArg) := by
        rw [← Real.exp_add]; unfold msArg; rw [fz_add, fz_add, fz_natCast, fz_natCast, fz_natCast]
        ring_nf

/-- **`ω_j ≤ (Ā² - e^{2b}/T̄²) e^{omArg}`** (as `GBound.Piece.omega_le`). -/
theorem omega_le (h : pc.ok = true) {A T : ℝ} (hT : 0 < T) {A2 : ℕ} (hA2 : A ^ 2 ≤ fx P A2)
    {lTH : ℤ} (hlT : Real.log T ≤ fz lTH) :
    (A ^ 2 - Real.exp (fx P pc.b) ^ 2 / T ^ 2) / Real.exp (fx P pc.b) *
      ampA pc.pr.N pc.pr.δ (Real.exp (fx P pc.b)) ≤
      fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH))) * Real.exp (fz pc.omArg) := by
  have hκ := kappa_mem h
  set b := fx P pc.b
  have heb := Real.exp_pos b
  have hamp : ampA pc.pr.N pc.pr.δ (Real.exp b) =
      Real.exp (constC pc.pr.N pc.pr.δ b + kappa pc.pr.N pc.pr.δ * b) := by
    unfold ampA constC
    have hbase : (Real.exp b + 1 / 2) / (2 * π) = Real.exp b * ((1 + Real.exp (-b) / 2) / (2 * π)) := by
      rw [Real.exp_neg]; field_simp
    have hpos : 0 < (1 + Real.exp (-b) / 2) / (2 * π) := by positivity
    rw [hbase, Real.mul_rpow heb.le hpos.le, Real.rpow_def_of_pos heb, Real.log_exp,
      Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  set κ := kappa pc.pr.N pc.pr.δ
  have hsub : fx P (expLo (2 * ((pc.b : ℤ) - lTH))) ≤ Real.exp b ^ 2 / T ^ 2 := by
    refine (expLo_spec _).trans ?_
    have hz : fz (2 * ((pc.b : ℤ) - lTH)) = 2 * (b - fz lTH) := by
      have h1 : fz (2 * ((pc.b : ℤ) - lTH)) = 2 * fz ((pc.b : ℤ) - lTH) := by unfold fz; push_cast; ring
      rw [h1, fz_sub, fz_natCast]
    have hT2 : Real.exp b ^ 2 / T ^ 2 = Real.exp (2 * (b - Real.log T)) := by
      rw [show 2 * (b - Real.log T) = b + b - (Real.log T + Real.log T) by ring, Real.exp_sub,
        Real.exp_add, Real.exp_add, Real.exp_log hT]
      ring
    rw [hz, hT2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hw : A ^ 2 - Real.exp b ^ 2 / T ^ 2 ≤ fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH))) :=
    le_trans (by linarith) (le_fx_sub _ _)
  have hC := C_le_cArg h
  have hkb : κ * b ≤ fx P (mulHi P pc.kh pc.b) :=
    le_mulHi hκ.2.2.le (fx_nonneg _ _) hκ.2.1 le_rfl
  have hom : constC pc.pr.N pc.pr.δ b + κ * b - b ≤ fz pc.omArg := by
    unfold omArg
    rw [fz_sub, fz_add, fz_natCast, fz_natCast]
    linarith
  calc (A ^ 2 - Real.exp b ^ 2 / T ^ 2) / Real.exp b * ampA pc.pr.N pc.pr.δ (Real.exp b)
      = (A ^ 2 - Real.exp b ^ 2 / T ^ 2) * Real.exp (constC pc.pr.N pc.pr.δ b + κ * b - b) := by
        rw [hamp, Real.exp_sub]; ring
    _ ≤ fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH))) * Real.exp (fz pc.omArg) :=
        mul_le_mul hw (Real.exp_le_exp.mpr hom) (Real.exp_pos _).le (fx_nonneg _ _)

/-- **A piece below the top**, as `e^{chi + κb'} Y`. -/
theorem nonTop_le (h : pc.ok = true) (hbb : pc.b < pc.b') {A T : ℝ} {A2 : ℕ} {lTH : ℤ}
    (hT : 0 < T) (hA2 : A ^ 2 ≤ fx P A2) (hlT : Real.log T ≤ fz lTH)
    (htop : Real.exp (fx P pc.b') ≤ A * T) :
    0 ≤ (∫ t in Real.exp (fx P pc.b)..Real.exp (fx P pc.b'),
        (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ∧
      Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
          (∫ t in Real.exp (fx P pc.b)..Real.exp (fx P pc.b'),
            (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ≤
        Real.exp (fz (pc.chi + mulHi P pc.kh pc.b')) *
          fx P (mulHi P A2 pc.xh - mulLo P (expLo (-2 * (lTH - pc.b'))) pc.yl) := by
  obtain ⟨-, -, -, -, hkl, -⟩ := ok_spec h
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
  have hβ1 : β ≤ fx P (mulHi P A2 pc.xh - mulLo P (expLo (-2 * (lTH - pc.b'))) pc.yl) := by
    have h1 : A ^ 2 * X ≤ fx P A2 * fx P pc.xh := mul_le_mul hA2 hXh hX0 (fx_nonneg _ _)
    have h2 : fx P (expLo (-2 * (lTH - pc.b'))) * fx P pc.yl ≤ Z * Y :=
      mul_le_mul hzl hYl hY0 (Real.exp_pos _).le
    have h3 := le_mulHi (P := P) (fx_nonneg P A2) (fx_nonneg P pc.xh) (le_refl (fx P A2)) le_rfl
    have h4 := mulLo_le (P := P) (le_refl (fx P (expLo (-2 * (lTH - pc.b'))))) (le_refl (fx P pc.yl))
    have h5 := le_fx_sub (mulHi P A2 pc.xh) (mulLo P (expLo (-2 * (lTH - pc.b'))) pc.yl)
    linarith
  have hC := C_le h
  have hkb : κ * fx P pc.b' ≤ fx P (mulHi P pc.kh pc.b') :=
    (mul_le_mul_of_nonneg_right hκ.2.1 (fx_nonneg _ _)).trans
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
  have hE : Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * Real.exp (κ * fx P pc.b') ≤
      Real.exp (fz (pc.chi + mulHi P pc.kh pc.b')) := by
    rw [← Real.exp_add, fz_add, fz_natCast]
    exact Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * (Real.exp (κ * fx P pc.b') * β)
        = Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
            Real.exp (κ * fx P pc.b') * β := by ring
    _ ≤ Real.exp (fz (pc.chi + mulHi P pc.kh pc.b')) *
          fx P (mulHi P A2 pc.xh - mulLo P (expLo (-2 * (lTH - pc.b'))) pc.yl) :=
        mul_le_mul hE hβ1 hβ0 (Real.exp_pos _).le

/-- **The top piece**, as `e^{chi + tkArg} Y`. -/
theorem top_le (h : pc.ok = true) {A T : ℝ} {A2 : ℕ} {ltH ltL : ℤ}
    (hA : 0 < A) (hT : 0 < T) (hA2 : A ^ 2 ≤ fx P A2) (hL : fz ltL ≤ Real.log (A * T))
    (hH : Real.log (A * T) ≤ fz ltH) (hb : (pc.b : ℤ) < ltL) :
    0 ≤ (∫ t in Real.exp (fx P pc.b)..A * T,
        (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ∧
      Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
          (∫ t in Real.exp (fx P pc.b)..A * T,
            (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa pc.pr.N pc.pr.δ) ≤
        Real.exp (fz (pc.chi + mulHi P pc.kh ltH.toNat)) * fx P (mulHi P A2
          (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ))) pc.ik2 -
            mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik)) := by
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
  have hL0 : 0 ≤ L := by linarith
  have hW : κ * L ≤ fx P (mulHi P pc.kh ltH.toNat) := by
    have : L ≤ fx P ltH.toNat := hH.trans (fz_le_fx_toNat _)
    exact (mul_le_mul hκ.2.1 this hL0 (fx_nonneg _ _)).trans
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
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
  have hC := C_le h
  have hE : Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * Real.exp (κ * L) ≤
      Real.exp (fz (pc.chi + mulHi P pc.kh ltH.toNat)) := by
    rw [← Real.exp_add, fz_add, fz_natCast]
    exact Real.exp_le_exp.mpr (by linarith)
  set B := fx P (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ)))
      pc.ik2 - mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik) with hB
  calc Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * (A ^ 2 * Real.exp (κ * L) * β)
        = (Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * Real.exp (κ * L)) *
            (A ^ 2 * β) := by ring
    _ ≤ Real.exp (fz (pc.chi + mulHi P pc.kh ltH.toNat)) * (fx P A2 * B) :=
        mul_le_mul hE (mul_le_mul hA2 hbr hβ0 (fx_nonneg _ _)) (by positivity) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
        (Real.exp_pos _).le

end PieceL

end MertensNote.GBoundL
