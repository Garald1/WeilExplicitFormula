/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.GBoundQ
import MertensNote.Numerics.GSoundLK
import MertensNote.QRH.ModelQ

/-!
# Soundness of the check of `G` under QRH: the pieces

For a piece that passes `PieceQ.ok`: `κ* ∈ [kl, kh]` (`kappa_mem`, from `kappa_mem_of` for `δ`
and `δ̄`), `R*(e^b) ≤ Rhi b r` (`R_le`, from `weightJ_le_of` and `weightJ_half_le_of` for `δ` and
`δ̄`), `C_j ≤ cArg` and `M_σ ≤ e^{max(lz0, msArg)}`; and the integrals `F_j` below the top and at
the top, as `e^{x} Y` (`nonTop_le`, `top_le`), as `GSoundL.lean` does for RH.
-/

namespace MertensNote.GBoundQ

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.GBound MertensNote.GBoundL
  MertensNote.QRHNum Real

namespace PieceQ

variable {pc : PieceQ}

lemma ok_spec (h : pc.ok = true) :
    pc.qp.ok = true ∧ pc.pr.wOk pc.wl pc.wh = true ∧ pc.wOkB = true ∧
      pc.pr.k * 2 ^ (P - 6) ≤ 2 ^ (P + nsq) ∧
      pc.J0h * pc.J1h ≤ pc.rJa * pc.rJa ∧ pc.Jb0h * pc.Jb1h ≤ pc.rJb * pc.rJb ∧ 0 < pc.kl ∧
      rsqOk pc.b pc.rb = true ∧ rsqOk (2 * one) pc.r2 = true ∧
      0 < mulLo P pc.pr.lam (one - pc.pr.uh) ∧ 0 < mulLo P pc.pr.lam (one - QP.ubh pc.pr) ∧
      0 < mulLo P pc.pr.lam pc.pr.lam ∧ 0 < mulLo P pc.kl (pc.kl + 2 * one) ∧
      (expHi (-(pc.b : ℤ)) + 1) / 2 ≤ l2pilo.toNat ∧ 0 < pc.b ∧ pc.mOk = true := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

lemma okL (h : pc.ok = true) : pc.pr.okL = true := (QPair.ok_spec (ok_spec h).1).1

lemma okB (h : pc.ok = true) : QP.okB pc.pr = true := (QPair.ok_spec (ok_spec h).1).2

lemma one_lt_N (h : pc.ok = true) : 1 < pc.pr.N := Pair.one_lt_N_L (okL h)

lemma δ_pos (h : pc.ok = true) : 0 < pc.pr.δ := Pair.δ_pos_L (okL h)

lemma uh_lt (h : pc.ok = true) : pc.pr.uh < 2 ^ P := (Pair.okL_spec (okL h)).2.2.2.2.1

lemma ubh_lt (h : pc.ok = true) : QP.ubh pc.pr < 2 ^ P := (QP.okB_spec (okB h)).1

lemma wOk_spec (h : pc.ok = true) :
    expBigHi pc.wh ≤ 2 ^ P - pc.pr.uh ∧ 2 ^ P - pc.pr.ul ≤ expBigLo pc.wl := by
  have := (ok_spec h).2.1
  simpa [Pair.wOk] using this

lemma wOkB_spec (h : pc.ok = true) :
    expBigHi pc.wbh ≤ 2 ^ P - QP.ubh pc.pr ∧ 2 ^ P - QP.ubl pc.pr ≤ expBigLo pc.wbl := by
  have := (ok_spec h).2.2.1
  simpa [wOkB] using this

/-- `u = e^{-δ log N}` and `ū = e^{-δ̄ log N}` in their enclosures. -/
lemma u_mem (h : pc.ok = true) :
    fx P pc.pr.ul ≤ Real.exp (-pc.pr.δ * Real.log pc.pr.N) ∧
      Real.exp (-pc.pr.δ * Real.log pc.pr.N) ≤ fx P pc.pr.uh := Pair.u_mem_L (okL h)

lemma ub_mem (h : pc.ok = true) :
    fx P (QP.ubl pc.pr) ≤ Real.exp (-(pc.pr.δ + 3 / 4) * Real.log pc.pr.N) ∧
      Real.exp (-(pc.pr.δ + 3 / 4) * Real.log pc.pr.N) ≤ fx P (QP.ubh pc.pr) := QP.ub_mem (okL h)

lemma lam_pos (h : pc.ok = true) : 0 < pc.pr.lam := by
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (one_lt_N h)
  have : 0 < fx P pc.pr.lam := (Pair.fx_lam pc.pr) ▸ hL
  unfold fx at this
  exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp this

/-- **`κ* ∈ [kl, kh]`, `κ* > 0`.** -/
lemma kappa_mem (h : pc.ok = true) :
    fx P pc.kl ≤ kappaQ pc.pr.N pc.pr.δ ∧ kappaQ pc.pr.N pc.pr.δ ≤ fx P pc.kh ∧
      0 < kappaQ pc.pr.N pc.pr.δ := by
  have hN := one_lt_N h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos hN
  obtain ⟨hw1, hw2⟩ := wOk_spec h
  obtain ⟨hb1, hb2⟩ := wOkB_spec h
  have k1 := kappa_mem_of hN (u_mem h) (uh_lt h) hw1 hw2
  have k2 := kappa_mem_of (δ := pc.pr.δ + 3 / 4) hN (ub_mem h) (ubh_lt h) hb1 hb2
  have hlam : fx P (2 * pc.pr.lam) = 2 * Real.log pc.pr.N := by
    rw [fx_mul_nat, Pair.fx_lam]; push_cast; ring
  have hlam0 := lam_pos h
  have hkl := (ok_spec h).2.2.2.2.2.2.1
  have e1 : fx P (pc.wl + pc.wbl) / (2 * Real.log pc.pr.N) =
      (fx P pc.wl / Real.log pc.pr.N + fx P pc.wbl / Real.log pc.pr.N) / 2 := by
    rw [fx_add]; field_simp
  have e2 : fx P (pc.wh + pc.wbh) / (2 * Real.log pc.pr.N) =
      (fx P pc.wh / Real.log pc.pr.N + fx P pc.wbh / Real.log pc.pr.N) / 2 := by
    rw [fx_add]; field_simp
  have hlo : fx P pc.kl ≤ kappaQ pc.pr.N pc.pr.δ := by
    have h1 : fx P pc.kl ≤ fx P (pc.wl + pc.wbl) / (2 * Real.log pc.pr.N) :=
      divLo_le le_rfl hlam.symm.le (by positivity)
    refine h1.trans ?_
    rw [e1]
    unfold kappaQ
    linarith [k1.1, k2.1]
  refine ⟨hlo, ?_, (fx_pos hkl).trans_le hlo⟩
  have h2 : fx P (pc.wh + pc.wbh) / (2 * Real.log pc.pr.N) ≤ fx P pc.kh :=
    le_divHi (by omega) (fx_nonneg _ _) le_rfl hlam.le
  refine le_trans ?_ h2
  rw [e2]
  unfold kappaQ
  linarith [k1.2, k2.2]

/-- `J₀(δ) ≤ J0h`. -/
lemma J0_le (h : pc.ok = true) :
    4 * fx P pc.pr.uh / (Real.log pc.pr.N * fx P (2 ^ P - pc.pr.uh)) ≤ fx P pc.J0h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := ok_spec h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (one_lt_N h)
  have hd : 0 < fx P (2 ^ P - pc.pr.uh) := fx_pos (by have := uh_lt h; omega)
  have := fx_nonneg P pc.pr.uh
  refine le_divHi h10 (by positivity) (by rw [fx_mul_nat]; push_cast; rfl) ?_
  exact mulLo_le (Pair.fx_lam pc.pr).le le_rfl

/-- `J₀(δ̄) ≤ Jb0h`. -/
lemma Jb0_le (h : pc.ok = true) :
    4 * fx P (QP.ubh pc.pr) / (Real.log pc.pr.N * fx P (2 ^ P - QP.ubh pc.pr)) ≤ fx P pc.Jb0h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := ok_spec h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (one_lt_N h)
  have hd : 0 < fx P (2 ^ P - QP.ubh pc.pr) := fx_pos (by have := ubh_lt h; omega)
  have := fx_nonneg P (QP.ubh pc.pr)
  refine le_divHi h11 (by positivity) (by rw [fx_mul_nat]; push_cast; rfl) ?_
  exact mulLo_le (Pair.fx_lam pc.pr).le le_rfl

/-- `J₁ ≤ J1h`-type bound, for any `u`, `x`, `w`. -/
lemma J1_le_of (h : pc.ok = true) {uh xu w : ℕ} (huh : uh < 2 ^ P) :
    4 / Real.log pc.pr.N ^ 2 * (2 * fx P uh * (fx P xu / 2) / fx P (2 ^ P - uh) + fx P w) ≤
      fx P (divHi P (4 * (divHi P (mulHi P uh xu) (one - uh) + w)) (mulLo P pc.pr.lam pc.pr.lam)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := ok_spec h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos (one_lt_N h)
  have hd0 : 0 < 2 ^ P - uh := by omega
  have hd : 0 < fx P (2 ^ P - uh) := fx_pos hd0
  have e : 4 / Real.log pc.pr.N ^ 2 * (2 * fx P uh * (fx P xu / 2) / fx P (2 ^ P - uh) + fx P w) =
      4 * (fx P uh * fx P xu / fx P (2 ^ P - uh) + fx P w) /
        (Real.log pc.pr.N * Real.log pc.pr.N) := by
    field_simp
  rw [e]
  have := fx_nonneg P uh
  have := fx_nonneg P xu
  have := fx_nonneg P w
  have h1 : fx P uh * fx P xu / fx P (2 ^ P - uh) ≤
      fx P (divHi P (mulHi P uh xu) (one - uh)) :=
    le_divHi hd0 (by positivity) (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl) le_rfl
  refine le_divHi h12 (by positivity) ?_ (mulLo_le (Pair.fx_lam pc.pr).le (Pair.fx_lam pc.pr).le)
  rw [fx_mul_nat, fx_add]; push_cast; linarith

/-- `J₁(δ) ≤ J1h`, `J₁(δ̄) ≤ Jb1h`. -/
lemma J1_le (h : pc.ok = true) : weightJ pc.pr.N pc.pr.δ 1 ≤ fx P pc.J1h := by
  obtain ⟨hw1, hw2⟩ := wOk_spec h
  have := (weightJ_le_of (one_lt_N h) (δ_pos h) (u_mem h) (uh_lt h) hw1 hw2
    (Pair.fx_xu_L (okL h)).symm.le).2
  exact this.trans (J1_le_of h (uh_lt h))

lemma Jb1_le (h : pc.ok = true) : weightJ pc.pr.N (pc.pr.δ + 3 / 4) 1 ≤ fx P pc.Jb1h := by
  obtain ⟨hw1, hw2⟩ := wOkB_spec h
  have hδ : 0 < pc.pr.δ + 3 / 4 := by linarith [δ_pos h]
  have := (weightJ_le_of (one_lt_N h) hδ (ub_mem h) (ubh_lt h) hw1 hw2
    (QP.fx_xub (okL h)).symm.le).2
  exact this.trans (J1_le_of h (ubh_lt h))

/-- `J_{1/2} ≤ r` when `r² ≥ J0h J1h`-type products. -/
lemma Jhalf_le {J0 J1 r : ℕ} {B0 B1 Jh : ℝ} (hJ : Jh ≤ Real.sqrt (B0 * B1)) (h0 : B0 ≤ fx P J0)
    (h1 : B1 ≤ fx P J1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hr : J0 * J1 ≤ r * r) : Jh ≤ fx P r := by
  have hprod := mul_le_mul h0 h1 hB1 (hB0.trans h0)
  refine hJ.trans ((Real.sqrt_le_sqrt hprod).trans ?_)
  rw [Real.sqrt_le_left (fx_nonneg _ _)]
  unfold fx
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((J0 * J1 : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast hr
  push_cast at this
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

/-- **`J_{1/2}(δ)/2 + J_{1/2}(δ̄)/2 + 0.675κ* ≤ rJ`.** -/
lemma rJ_le (h : pc.ok = true) :
    weightJ pc.pr.N pc.pr.δ (1 / 2) / 2 + weightJ pc.pr.N (pc.pr.δ + 3 / 4) (1 / 2) / 2 +
      0.675 * kappaQ pc.pr.N pc.pr.δ ≤ fx P pc.rJ := by
  obtain ⟨-, -, -, -, hJa, hJb, -⟩ := ok_spec h
  have hN := one_lt_N h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos hN
  obtain ⟨hw1, hw2⟩ := wOk_spec h
  obtain ⟨hb1, hb2⟩ := wOkB_spec h
  have hδb : 0 < pc.pr.δ + 3 / 4 := by linarith [δ_pos h]
  have hd : 0 < fx P (2 ^ P - pc.pr.uh) := fx_pos (by have := uh_lt h; omega)
  have hdb : 0 < fx P (2 ^ P - QP.ubh pc.pr) := fx_pos (by have := ubh_lt h; omega)
  have ha := Jhalf_le (weightJ_half_le_of hN (δ_pos h) (u_mem h) (uh_lt h) hw1 hw2
      (Pair.fx_xu_L (okL h)).symm.le) (J0_le h) (J1_le_of h (uh_lt h))
    (by have := fx_nonneg P pc.pr.uh; positivity)
    (by have := fx_nonneg P pc.pr.uh; have := fx_nonneg P pc.pr.xu; have := fx_nonneg P pc.wh
        positivity) hJa
  have hb := Jhalf_le (weightJ_half_le_of hN hδb (ub_mem h) (ubh_lt h) hb1 hb2
      (QP.fx_xub (okL h)).symm.le) (Jb0_le h) (J1_le_of h (ubh_lt h))
    (by have := fx_nonneg P (QP.ubh pc.pr); positivity)
    (by have := fx_nonneg P (QP.ubh pc.pr); have := fx_nonneg P (QP.xub pc.pr)
        have := fx_nonneg P pc.wbh; positivity) hJb
  have hκ := kappa_mem h
  have hc : (0.675 : ℝ) ≤ fx P c675 := by unfold fx c675; norm_num
  have hck : 0.675 * kappaQ pc.pr.N pc.pr.δ ≤ fx P (mulHi P c675 pc.kh) :=
    le_mulHi (by norm_num) hκ.2.2.le hc hκ.2.1
  have hhalf := half_ceil_le pc.rJa pc.rJb
  unfold rJ
  rw [fx_add]
  linarith

/-- `cosh²(log N/16) ≤ ch2`. -/
lemma cosh_sq_le (h : pc.ok = true) : Real.cosh (Real.log pc.pr.N / 16) ^ 2 ≤ fx P pc.ch2 := by
  obtain ⟨-, -, -, h4, -⟩ := ok_spec h
  have e : fx P (pc.pr.k * 2 ^ (P - 6)) = Real.log pc.pr.N / 16 := by
    rw [Pair.log_N, fx_mul_nat]; unfold fx; norm_num; ring
  have hc := Piece.cosh_le_coshH h4
  rw [e] at hc
  have h0 : 0 ≤ Real.cosh (Real.log pc.pr.N / 16) := (Real.cosh_pos _).le
  unfold ch2 chq
  rw [sq]
  exact le_mulHi h0 h0 hc hc

/-- **`R*(e^b) ≤ Rhi b r`.** -/
theorem R_le (h : pc.ok = true) {b r : ℕ} (hr : rsqOk b r = true) :
    remainderRQ pc.pr.N pc.pr.δ (Real.exp (fx P b)) ≤ fx P (pc.Rhi b r) := by
  have hN := one_lt_N h
  have hL : 0 < Real.log pc.pr.N := Real.log_pos hN
  have hJ12 := rJ_le h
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
  have hJ1 : weightJ pc.pr.N pc.pr.δ 1 + weightJ pc.pr.N (pc.pr.δ + 3 / 4) 1 ≤
      fx P (pc.J1h + pc.Jb1h) := by
    rw [fx_add]; exact add_le_add (J1_le h) (Jb1_le h)
  have hch := cosh_sq_le h
  unfold remainderRQ Rhi
  set A := weightJ pc.pr.N pc.pr.δ (1 / 2) / 2 + weightJ pc.pr.N (pc.pr.δ + 3 / 4) (1 / 2) / 2 +
    0.675 * kappaQ pc.pr.N pc.pr.δ with hA
  set J := weightJ pc.pr.N pc.pr.δ 1 + weightJ pc.pr.N (pc.pr.δ + 3 / 4) 1 with hJdef
  have e1 : A / Real.sqrt (2 * Real.exp (fx P b) + 1) =
      A * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) := by ring
  have e2 : 4 * Real.cosh (Real.log pc.pr.N / 16) ^ 2 * J / Real.exp (fx P b) ^ 2 =
      4 * (Real.cosh (Real.log pc.pr.N / 16) ^ 2 * J * (1 / Real.exp (fx P b) ^ 2)) := by ring
  rw [e1, e2]
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ weightJ pc.pr.N pc.pr.δ (1 / 2) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun a ha ↦
        div_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans (δ_pos h) ha)) _) (sq_nonneg _)
    have h2 : 0 ≤ weightJ pc.pr.N (pc.pr.δ + 3 / 4) (1 / 2) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun a ha ↦
        div_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans (by linarith [δ_pos h]) ha)) _)
          (sq_nonneg _)
    have := (kappa_mem h).2.2
    positivity
  have hJ0 : 0 ≤ J := by
    have h1 : 0 ≤ weightJ pc.pr.N pc.pr.δ 1 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun a ha ↦
        div_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans (δ_pos h) ha)) _) (sq_nonneg _)
    have h2 : 0 ≤ weightJ pc.pr.N (pc.pr.δ + 3 / 4) 1 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun a ha ↦
        div_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans (by linarith [δ_pos h]) ha)) _)
          (sq_nonneg _)
    linarith
  have p1 : A * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) ≤ fx P (mulHi P pc.rJ r) := by
    have hs0 : 0 ≤ 1 / Real.sqrt (2 * Real.exp (fx P b) + 1) := by positivity
    calc A * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) ≤
          fx P pc.rJ * (1 / Real.sqrt (2 * Real.exp (fx P b) + 1)) :=
          mul_le_mul_of_nonneg_right hJ12 hs0
      _ ≤ fx P pc.rJ * fx P r := mul_le_mul_of_nonneg_left hsq (fx_nonneg _ _)
      _ ≤ fx P (mulHi P pc.rJ r) := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have p2 : Real.cosh (Real.log pc.pr.N / 16) ^ 2 * J * (1 / Real.exp (fx P b) ^ 2) ≤
      fx P (mulHi P (mulHi P pc.ch2 (pc.J1h + pc.Jb1h)) (expHi (-((2 * b : ℕ) : ℤ)))) := by
    have hc0 : 0 ≤ Real.cosh (Real.log pc.pr.N / 16) ^ 2 := sq_nonneg _
    have hi0 : 0 ≤ 1 / Real.exp (fx P b) ^ 2 := by positivity
    calc Real.cosh (Real.log pc.pr.N / 16) ^ 2 * J * (1 / Real.exp (fx P b) ^ 2) ≤
          fx P pc.ch2 * fx P (pc.J1h + pc.Jb1h) * (1 / Real.exp (fx P b) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hi0
          exact mul_le_mul hch hJ1 hJ0 (fx_nonneg _ _)
      _ ≤ fx P (mulHi P pc.ch2 (pc.J1h + pc.Jb1h)) * fx P (expHi (-((2 * b : ℕ) : ℤ))) :=
          mul_le_mul (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl) ht2 hi0
            (fx_nonneg _ _)
      _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  rw [fx_add, fx_mul_nat, Nat.cast_ofNat]
  linarith

/-- **`C_j ≤ cArg`**. -/
theorem C_le_cArg (h : pc.ok = true) : constCQ pc.pr.N pc.pr.δ (fx P pc.b) ≤ fz pc.cArg := by
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -, -, h14, -⟩ := ok_spec h
  have hκ := kappa_mem h
  have hR := R_le h h8
  unfold constCQ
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
      rw [fx_sub_of_le h14, fx_toNat l2pilo_nonneg]
    linarith [log_two_pi_ge]
  have hv0 : 0 ≤ fx P pc.vneg := fx_nonneg _ _
  have hm : fx P (mulLo P pc.kl pc.vneg) ≤ fx P pc.kl * fx P pc.vneg := mulLo_le le_rfl le_rfl
  have hκv : kappaQ pc.pr.N pc.pr.δ * Real.log ((1 + Real.exp (-fx P pc.b) / 2) / (2 * π)) ≤
      -(fx P pc.kl * fx P pc.vneg) := by
    calc kappaQ pc.pr.N pc.pr.δ * Real.log ((1 + Real.exp (-fx P pc.b) / 2) / (2 * π)) ≤
          kappaQ pc.pr.N pc.pr.δ * (-fx P pc.vneg) := mul_le_mul_of_nonneg_left hv hκ.2.2.le
      _ ≤ fx P pc.kl * (-fx P pc.vneg) := mul_le_mul_of_nonpos_right hκ.1 (by linarith)
      _ = _ := by ring
  unfold cArg
  rw [fz_sub, fz_natCast, fz_natCast]
  linarith

/-- **`C_j + Sm ≤ chi`.** -/
theorem C_le (h : pc.ok = true) :
    constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm ≤ fz pc.chi := by
  have := C_le_cArg h
  unfold chi; rw [fz_add, fz_natCast]; linarith

/-- **`M_σ ≤ e^{max(lz0, msArg)}`.** -/
theorem ms_le (h : pc.ok = true) :
    mSigma41Q pc.pr.N pc.pr.δ (fx P pc.S) ≤ Real.exp (fz (max lz0 pc.msArg)) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := ok_spec h
  have hκ := kappa_mem h
  have hz : (16.34 : ℝ) ≤ Real.exp (fz lz0) := by
    have hc : constsL = true := by decide +kernel
    simp only [constsL, Bool.and_eq_true] at hc
    exact z0_ge.trans (logUp_spec hc.2)
  unfold mSigma41Q
  rw [show fz (max lz0 pc.msArg) = max (fz lz0) (fz pc.msArg) by
    rcases le_total lz0 pc.msArg with e | e
    · rw [max_eq_right e, max_eq_right (fz_mono e)]
    · rw [max_eq_left e, max_eq_left (fz_mono e)]]
  refine max_le (hz.trans (Real.exp_le_exp.mpr (le_max_left _ _)))
    (le_trans ?_ (Real.exp_le_exp.mpr (le_max_right _ _)))
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hrp : (1 + 1 / (2 * Real.exp 2)) ^ kappaQ pc.pr.N pc.pr.δ ≤
      Real.exp (fx P (mulHi P pc.kh y2)) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hl : Real.log (1 + 1 / (2 * Real.exp 2)) ≤ 1 / (2 * Real.exp 2) := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (2 * Real.exp 2)) (by positivity)
      linarith
    have hl0 : 0 ≤ Real.log (1 + 1 / (2 * Real.exp 2)) :=
      Real.log_nonneg (by have : 0 ≤ 1 / (2 * Real.exp 2) := by positivity
                          linarith)
    calc Real.log (1 + 1 / (2 * Real.exp 2)) * kappaQ pc.pr.N pc.pr.δ ≤
          1 / (2 * Real.exp 2) * fx P pc.kh := mul_le_mul hl hκ.2.1 hκ.2.2.le (by positivity)
      _ ≤ fx P y2 * fx P pc.kh := mul_le_mul_of_nonneg_right y2_ge (fx_nonneg _ _)
      _ = fx P pc.kh * fx P y2 := by ring
      _ ≤ fx P (mulHi P pc.kh y2) := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have hR := R_le h h9
  have e2 : Real.exp (fx P (2 * one)) = Real.exp 2 := by rw [fx_nat_mul_one]; norm_num
  rw [e2] at hR
  calc (1 + 1 / (2 * Real.exp 2)) ^ kappaQ pc.pr.N pc.pr.δ *
        Real.exp (remainderRQ pc.pr.N pc.pr.δ (Real.exp 2) + fx P pc.S) ≤
        Real.exp (fx P (mulHi P pc.kh y2)) *
          Real.exp (fx P (pc.Rhi (2 * one) pc.r2) + fx P pc.S) :=
        mul_le_mul hrp (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (fz pc.msArg) := by
        rw [← Real.exp_add]; unfold msArg; rw [fz_add, fz_add, fz_natCast, fz_natCast, fz_natCast]
        ring_nf

/-- **`ω_j ≤ (Ā² - e^{2b}/T̄²) e^{omArg}`** (as `PieceL.omega_le`). -/
theorem omega_le (h : pc.ok = true) {A T : ℝ} (hT : 0 < T) {A2 : ℕ} (hA2 : A ^ 2 ≤ fx P A2)
    {lTH : ℤ} (hlT : Real.log T ≤ fz lTH) :
    (A ^ 2 - Real.exp (fx P pc.b) ^ 2 / T ^ 2) / Real.exp (fx P pc.b) *
      ampAQ pc.pr.N pc.pr.δ (Real.exp (fx P pc.b)) ≤
      fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH))) * Real.exp (fz pc.omArg) := by
  have hκ := kappa_mem h
  set b := fx P pc.b
  have heb := Real.exp_pos b
  have hamp : ampAQ pc.pr.N pc.pr.δ (Real.exp b) =
      Real.exp (constCQ pc.pr.N pc.pr.δ b + kappaQ pc.pr.N pc.pr.δ * b) := by
    unfold ampAQ constCQ
    have hbase : (Real.exp b + 1 / 2) / (2 * π) = Real.exp b * ((1 + Real.exp (-b) / 2) / (2 * π)) := by
      rw [Real.exp_neg]; field_simp
    have hpos : 0 < (1 + Real.exp (-b) / 2) / (2 * π) := by positivity
    rw [hbase, Real.mul_rpow heb.le hpos.le, Real.rpow_def_of_pos heb, Real.log_exp,
      Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  set κ := kappaQ pc.pr.N pc.pr.δ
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
  have hom : constCQ pc.pr.N pc.pr.δ b + κ * b - b ≤ fz pc.omArg := by
    unfold omArg
    rw [fz_sub, fz_add, fz_natCast, fz_natCast]
    linarith
  calc (A ^ 2 - Real.exp b ^ 2 / T ^ 2) / Real.exp b * ampAQ pc.pr.N pc.pr.δ (Real.exp b)
      = (A ^ 2 - Real.exp b ^ 2 / T ^ 2) * Real.exp (constCQ pc.pr.N pc.pr.δ b + κ * b - b) := by
        rw [hamp, Real.exp_sub]; ring
    _ ≤ fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH))) * Real.exp (fz pc.omArg) :=
        mul_le_mul hw (Real.exp_le_exp.mpr hom) (Real.exp_pos _).le (fx_nonneg _ _)

/-- **A piece below the top**, as `e^{chi + κb'} Y`. -/
theorem nonTop_le (h : pc.ok = true) (hbb : pc.b < pc.b') {A T : ℝ} {A2 : ℕ} {lTH : ℤ}
    (hT : 0 < T) (hA2 : A ^ 2 ≤ fx P A2) (hlT : Real.log T ≤ fz lTH)
    (htop : Real.exp (fx P pc.b') ≤ A * T) :
    0 ≤ (∫ t in Real.exp (fx P pc.b)..Real.exp (fx P pc.b'),
        (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappaQ pc.pr.N pc.pr.δ) ∧
      Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
          (∫ t in Real.exp (fx P pc.b)..Real.exp (fx P pc.b'),
            (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappaQ pc.pr.N pc.pr.δ) ≤
        Real.exp (fz (pc.chi + mulHi P pc.kh pc.b')) *
          fx P (mulHi P A2 pc.xh - mulLo P (expLo (-2 * (lTH - pc.b'))) pc.yl) := by
  obtain ⟨-, -, -, -, -, -, hkl, -⟩ := ok_spec h
  have hκ := kappa_mem h
  set κ := kappaQ pc.pr.N pc.pr.δ with hκdef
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
  have hE : Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * Real.exp (κ * fx P pc.b') ≤
      Real.exp (fz (pc.chi + mulHi P pc.kh pc.b')) := by
    rw [← Real.exp_add, fz_add, fz_natCast]
    exact Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * (Real.exp (κ * fx P pc.b') * β)
        = Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
            Real.exp (κ * fx P pc.b') * β := by ring
    _ ≤ Real.exp (fz (pc.chi + mulHi P pc.kh pc.b')) *
          fx P (mulHi P A2 pc.xh - mulLo P (expLo (-2 * (lTH - pc.b'))) pc.yl) :=
        mul_le_mul hE hβ1 hβ0 (Real.exp_pos _).le

/-- **The top piece**, as `e^{chi + tkArg} Y`. -/
theorem top_le (h : pc.ok = true) {A T : ℝ} {A2 : ℕ} {ltH ltL : ℤ}
    (hA : 0 < A) (hT : 0 < T) (hA2 : A ^ 2 ≤ fx P A2) (hL : fz ltL ≤ Real.log (A * T))
    (hH : Real.log (A * T) ≤ fz ltH) (hb : (pc.b : ℤ) < ltL) :
    0 ≤ (∫ t in Real.exp (fx P pc.b)..A * T,
        (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappaQ pc.pr.N pc.pr.δ) ∧
      Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) *
          (∫ t in Real.exp (fx P pc.b)..A * T,
            (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappaQ pc.pr.N pc.pr.δ) ≤
        Real.exp (fz (pc.chi + mulHi P pc.kh ltH.toNat)) * fx P (mulHi P A2
          (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ))) pc.ik2 -
            mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik)) := by
  obtain ⟨-, -, -, -, -, -, hkl, -, -, -, -, -, h13, -⟩ := ok_spec h
  have hκ := kappa_mem h
  set κ := kappaQ pc.pr.N pc.pr.δ with hκdef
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
    refine le_divHi h13 (by norm_num) (by rw [fx_nat_mul_one]; norm_num) ?_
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
  have hE : Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * Real.exp (κ * L) ≤
      Real.exp (fz (pc.chi + mulHi P pc.kh ltH.toNat)) := by
    rw [← Real.exp_add, fz_add, fz_natCast]
    exact Real.exp_le_exp.mpr (by linarith)
  set B := fx P (pc.d2 + mulHi P (expHi (-(mulLo P (pc.kl + 2 * one) (ltL - pc.b).toNat : ℤ)))
      pc.ik2 - mulLo P (expLo (-(mulHi P pc.kh (ltH - pc.b).toNat : ℤ))) pc.ik) with hB
  calc Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * (A ^ 2 * Real.exp (κ * L) * β)
        = (Real.exp (constCQ pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * Real.exp (κ * L)) *
            (A ^ 2 * β) := by ring
    _ ≤ Real.exp (fz (pc.chi + mulHi P pc.kh ltH.toNat)) * (fx P A2 * B) :=
        mul_le_mul hE (mul_le_mul hA2 hbr hβ0 (fx_nonneg _ _)) (by positivity) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
        (Real.exp_pos _).le

end PieceQ

end MertensNote.GBoundQ
