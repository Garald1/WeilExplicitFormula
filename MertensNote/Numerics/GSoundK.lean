/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.GSound
import MertensNote.Proofs.RhoBounds

/-!
# Soundness of the check of `G`: the pieces with `k_j ≥ 1`

For a piece that passes `Piece.ok`: `ϱ ≤ rhoH` (`rho_le`, with the tail bound for
`cosh V - P_k(V)` of `RhoBounds.lean` when `V²/((2k+3)(2k+4)) < 1`), `𝔐_j ≤ e^{Sm}` (`frakM_le`, from
bounds for `G(±1)` and `G(±λ_j)`), `𝔈_j ≤ e^{lE}` (`frakE_le`, from a bound for `σ̃_j`), and
`ω_j = w(e^{b_j}) A_j(e^{b_j}) ≤ (Ā² - e^{2b_j}/T̄²) e^{omArg}` (`omega_le`).
-/

namespace MertensNote.GBound

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq Real

lemma fx_div_nat_le (a m : ℕ) : fx P (a / m) ≤ fx P a / m := by
  unfold fx
  rw [div_div, mul_comm, ← div_div]
  gcongr
  exact Nat.cast_div_le

lemma fx_ceil_div_ge (a m : ℕ) (hm : 0 < m) : fx P a / m ≤ fx P ((a + (m - 1)) / m) := by
  unfold fx
  rw [div_div, mul_comm, ← div_div]
  gcongr
  exact div_le_ceilDiv _ _ hm

lemma exp_natCast_le {x : ℕ} (hx : x ≤ 2 ^ (P + nsq)) : Real.exp (fx P x) ≤ fx P (expHi x) := by
  have := expHi_spec (z := (x : ℤ)) (by exact_mod_cast hx)
  rwa [fz_natCast] at this

lemma exp_neg_natCast_le (x : ℕ) : Real.exp (-fx P x) ≤ fx P (expHi (-(x : ℤ))) := by
  have h0 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
  have := expHi_spec (z := -(x : ℤ)) (by omega)
  rwa [fz_neg, fz_natCast] at this

lemma fx_min (a b : ℕ) : fx P (min a b) = min (fx P a) (fx P b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (fx_mono h)]
  · rw [min_eq_right h, min_eq_right (fx_mono h)]

lemma fx_lt_fx' {a b : ℕ} (h : a < b) : fx P a < fx P b := by
  unfold fx; gcongr

lemma le_exp_natCast (x : ℕ) : fx P (expLo x) ≤ Real.exp (fx P x) := by
  have := expLo_spec (x : ℤ)
  rwa [fz_natCast] at this

namespace Piece

variable {pc : Piece}

lemma cosh_le_coshH {x : ℕ} (hx : x ≤ 2 ^ (P + nsq)) : Real.cosh (fx P x) ≤ fx P (coshH x) := by
  rw [Real.cosh_eq]
  have h1 := exp_natCast_le hx
  have h2 := exp_neg_natCast_le x
  have h3 := half_ceil_le (expHi x) (expHi (-(x : ℤ)))
  unfold coshH
  linarith

lemma sqrt_le_sqrtH (x : ℕ) : Real.sqrt (fx P x) ≤ fx P (sqrtH x) := by
  unfold sqrtH
  have h1 : x * one < (Nat.sqrt (x * one) + 1) * (Nat.sqrt (x * one) + 1) := Nat.lt_succ_sqrt _
  rw [Real.sqrt_le_left (fx_nonneg _ _)]
  unfold fx
  have h2 : ((x * one : ℕ) : ℝ) ≤ (((Nat.sqrt (x * one) + 1) * (Nat.sqrt (x * one) + 1) : ℕ) : ℝ) := by
    exact_mod_cast h1.le
  push_cast at h2
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : (x : ℝ) / 2 ^ P * (2 ^ P) ^ 2 = x * 2 ^ P := by field_simp
  rw [e, sq]
  push_cast
  linarith

lemma pkLo_le (x : ℕ) : ∀ k, fx P (pkLo x k) ≤ evenTaylor k (fx P x)
  | 0 => by simp [pkLo, evenTaylor, fx_one]
  | k + 1 => by
    have e : evenTaylor (k + 1) (fx P x) = evenTaylor k (fx P x) +
        fx P x ^ (2 * (k + 1)) / (2 * (k + 1)).factorial := by
      simp only [evenTaylor]; rw [Finset.sum_range_succ]
    rw [pkLo, fx_add, e]
    refine add_le_add (pkLo_le x k) ?_
    refine (fx_div_nat_le _ _).trans ?_
    exact div_le_div_of_nonneg_right (fx_powLo_le le_rfl _) (by positivity)

/-- The model bounds that a piece with `k_j ≥ 1` needs: `G(±1)`, `G(±λ_j)` and `σ̃_j`. -/
def ModelOK (pc : Piece) : Prop :=
  pc.k ≠ 0 → modelG pc.pr.N pc.pr.δ 1 ≤ fx P pc.g1 ∧ modelG pc.pr.N pc.pr.δ (-1) ≤ fx P pc.gm1 ∧
    modelG pc.pr.N pc.pr.δ (fx P pc.lamn) ≤ fx P pc.gl ∧
    modelG pc.pr.N pc.pr.δ (-fx P pc.lamn) ≤ fx P pc.gml ∧
    modelSigma pc.pr.N pc.pr.δ ≤ fx P pc.sg

/-- The facts of `mOk` for `k ≥ 1`. -/
lemma mOk_spec (h : pc.ok = true) (hk : pc.k ≠ 0) :
    0 < pc.lamn ∧ pc.kh < one ∧ 0 < mulLo P pc.sg pc.sg ∧ 0 < pc.denL ∧
      0 < min pc.aL pc.bL ∧ 0 < min pc.aL pc.b2L ∧
      pc.VH ≤ 2 ^ (P + nsq) ∧ mulHi P pc.lamn pc.cn ≤ 2 ^ (P + nsq) ∧
      pc.pr.lam / 2 ≤ 2 ^ (P + nsq) ∧
      mulHi P (sqrtH (min pc.aH pc.bH)) pc.cn ≤ 2 ^ (P + nsq) ∧
      mulHi P (sqrtH (min pc.aH pc.b2H)) pc.cn ≤ 2 ^ (P + nsq) ∧
      pc.eArg pc.bH ≤ 2 ^ (P + nsq) ∧ pc.eArg pc.b2H ≤ 2 ^ (P + nsq) ∧
      pc.Mb ≤ expLo pc.Sm ∧ pc.Eb ≤ expLo pc.lE ∧ pc.omArg + pc.lE ≤ 2 ^ (P + nsq) := by
  have hm := (ok_spec h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold mOk at hm
  rw [ite_eq_right hk] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩,
    h16⟩ := hm
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- The fact of `mOk` for `k = 0`: `S ≤ Sm`. -/
lemma mOk_zero (h : pc.ok = true) (hk : pc.k = 0) : pc.S ≤ pc.Sm := by
  have hm := (ok_spec h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold mOk at hm
  rw [ite_eq_left hk, decide_eq_true_eq] at hm
  exact hm

/-- **`ϱ ≤ rhoH`.** -/
theorem rho_le (h : pc.ok = true) (hk : pc.k ≠ 0) :
    rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) ≤ fx P pc.rhoH := by
  obtain ⟨-, -, -, hden, -, -, hV, -⟩ := mOk_spec h hk
  set V := fx P pc.S + fx P pc.cn with hVdef
  have hVe : V = fx P pc.VH := by unfold VH; rw [fx_add]
  have hV0 : 0 ≤ V := by rw [hVe]; exact fx_nonneg _ _
  have hnum : Real.cosh V - evenTaylor pc.k V ≤ fx P pc.numH := by
    have hcosh : Real.cosh V - evenTaylor pc.k V ≤ fx P (coshH pc.VH) :=
      calc Real.cosh V - evenTaylor pc.k V ≤ Real.cosh V := by
            linarith [evenTaylor_nonneg pc.k V]
        _ ≤ fx P (coshH pc.VH) := by rw [hVe]; exact cosh_le_coshH hV
    unfold numH
    split_ifs with hr
    · rw [fx_min]
      refine le_min ?_ hcosh
      have hq : (0 : ℝ) < ((2 * pc.k + 3) * (2 * pc.k + 4) : ℕ) := by positivity
      have hrV : V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4)) ≤ fx P pc.rH := by
        have h1 : V ^ 2 ≤ fx P (mulHi P pc.VH pc.VH) := by
          rw [sq, hVe]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
        have h2 := fx_ceil_div_ge (mulHi P pc.VH pc.VH) ((2 * pc.k + 3) * (2 * pc.k + 4))
          (by positivity)
        push_cast at h2
        unfold rH
        calc V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4))
            ≤ fx P (mulHi P pc.VH pc.VH) / ((2 * pc.k + 3) * (2 * pc.k + 4)) := by
              gcongr
          _ ≤ _ := h2
      have hr1' : fx P pc.rH < 1 := by
        have := fx_lt_fx' hr
        rwa [fx_one] at this
      have hr1 : V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4)) < 1 := lt_of_le_of_lt hrV hr1'
      have ht := cosh_sub_evenTaylor_le pc.k hr1
      have htail : V ^ (2 * pc.k + 2) / (2 * pc.k + 2).factorial ≤ fx P pc.tailH := by
        have h1 : V ^ (2 * pc.k + 2) ≤ fx P (IEval.powHi P pc.VH (2 * pc.k + 2)) := by
          rw [hVe]; exact IEval.le_powHi (fx_nonneg _ _) le_rfl _
        have h2 := fx_ceil_div_ge (IEval.powHi P pc.VH (2 * pc.k + 2)) (2 * pc.k + 2).factorial
          (Nat.factorial_pos _)
        unfold tailH
        calc V ^ (2 * pc.k + 2) / (2 * pc.k + 2).factorial
            ≤ fx P (IEval.powHi P pc.VH (2 * pc.k + 2)) / (2 * pc.k + 2).factorial := by
              gcongr
          _ ≤ _ := h2
      have hone : fx P (one - pc.rH) = 1 - fx P pc.rH := by
        rw [fx_sub_of_le hr.le, fx_one]
      have hpos : 0 < 1 - fx P pc.rH := by linarith
      calc Real.cosh V - evenTaylor pc.k V
          ≤ V ^ (2 * pc.k + 2) / (2 * pc.k + 2).factorial /
              (1 - V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4))) := ht
        _ ≤ fx P pc.tailH / (1 - fx P pc.rH) := by
            have h0 : 0 ≤ V ^ (2 * pc.k + 2) / (2 * pc.k + 2).factorial := by positivity
            calc V ^ (2 * pc.k + 2) / (2 * pc.k + 2).factorial /
                  (1 - V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4)))
                ≤ V ^ (2 * pc.k + 2) / (2 * pc.k + 2).factorial / (1 - fx P pc.rH) :=
                  div_le_div_of_nonneg_left h0 hpos (by linarith)
              _ ≤ fx P pc.tailH / (1 - fx P pc.rH) := div_le_div_of_nonneg_right htail hpos.le
        _ ≤ fx P (divHi P pc.tailH (one - pc.rH)) :=
            le_divHi (by omega) (fx_nonneg _ _) le_rfl hone.le
    · exact hcosh
  have hden' : fx P pc.denL ≤ evenTaylor pc.k (fx P pc.lamn * V) := by
    have h1 := pkLo_le (mulLo P pc.lamn pc.VH) pc.k
    have h2 : fx P (mulLo P pc.lamn pc.VH) ≤ fx P pc.lamn * V := by
      rw [hVe]; exact mulLo_le le_rfl le_rfl
    exact h1.trans (evenTaylor_mono _ (fx_nonneg _ _) h2)
  have hden0 : 0 < fx P pc.denL := fx_pos hden
  unfold rho33
  calc (Real.cosh V - evenTaylor pc.k V) / evenTaylor pc.k (fx P pc.lamn * V)
      ≤ fx P pc.numH / fx P pc.denL := by
        calc (Real.cosh V - evenTaylor pc.k V) / evenTaylor pc.k (fx P pc.lamn * V)
            ≤ (Real.cosh V - evenTaylor pc.k V) / fx P pc.denL :=
              div_le_div_of_nonneg_left (cosh_sub_evenTaylor_nonneg _ _) hden0 hden'
          _ ≤ fx P pc.numH / fx P pc.denL := div_le_div_of_nonneg_right hnum hden0.le
    _ ≤ fx P pc.rhoH := le_divHi hden (fx_nonneg _ _) le_rfl le_rfl

lemma rho_nonneg (k : ℕ) (S c lam : ℝ) : 0 ≤ rho33 k S c lam :=
  div_nonneg (cosh_sub_evenTaylor_nonneg _ _) (evenTaylor_nonneg _ _)

lemma modelG_nonneg (N δ lam : ℝ) : 0 ≤ modelG N δ lam :=
  MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- **`𝔐_j ≤ e^{Sm}`**, from bounds for `G(±1)` and `G(±λ_j)` when `k_j ≥ 1`. -/
theorem frakM_le (h : pc.ok = true) (hG : pc.ModelOK) :
    frakM pc.pr.N pc.pr.δ pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) ≤ Real.exp (fx P pc.Sm) := by
  unfold frakM
  split_ifs with hk
  · exact Real.exp_le_exp.mpr (fx_mono (mOk_zero h hk))
  obtain ⟨h1, h2, h3, h4, -⟩ := hG hk
  obtain ⟨-, -, -, -, -, -, -, hlc, -, -, -, -, -, hMb, -⟩ := mOk_spec h hk
  have hρ := rho_le h hk
  have hρ0 := rho_nonneg pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn)
  have hc0 := fx_nonneg P pc.cn
  have hl0 := fx_nonneg P pc.lamn
  have e2 : Real.exp (-2 * fx P pc.cn) ≤ fx P pc.e2c := by
    unfold e2c
    have := exp_neg_natCast_le (2 * pc.cn)
    rwa [fx_mul_nat, Nat.cast_ofNat, ← neg_mul] at this
  have e1 : Real.exp (-fx P pc.cn) ≤ fx P pc.ec1 := exp_neg_natCast_le pc.cn
  have el : Real.exp (fx P pc.lamn * fx P pc.cn) ≤ fx P pc.elc :=
    (Real.exp_le_exp.mpr (le_mulHi hl0 hc0 le_rfl le_rfl)).trans (exp_natCast_le hlc)
  have eml : Real.exp (-fx P pc.lamn * fx P pc.cn) ≤ fx P pc.emlc := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_natCast_le _)
    have := mulLo_le (P := P) (le_refl (fx P pc.lamn)) (le_refl (fx P pc.cn))
    linarith
  have hG0 := modelG_nonneg pc.pr.N pc.pr.δ
  have hA : modelG pc.pr.N pc.pr.δ 1 + Real.exp (-2 * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (-1) +
      Real.exp (-fx P pc.cn) * rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) *
        (Real.exp (fx P pc.lamn * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (fx P pc.lamn) +
          Real.exp (-fx P pc.lamn * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (-fx P pc.lamn)) ≤
      fx P pc.g1 + fx P pc.e2c * fx P pc.gm1 + fx P pc.ec1 * fx P pc.rhoH *
        (fx P pc.elc * fx P pc.gl + fx P pc.emlc * fx P pc.gml) := by
    have t2 := mul_le_mul e2 h2 (hG0 _) (fx_nonneg _ _)
    have t3 := mul_le_mul e1 hρ hρ0 (fx_nonneg _ _)
    have t4 := mul_le_mul el h3 (hG0 _) (fx_nonneg _ _)
    have t5 := mul_le_mul eml h4 (hG0 _) (fx_nonneg _ _)
    have t45 := add_le_add t4 t5
    have t6 := mul_le_mul t3 t45
      (add_nonneg (mul_nonneg (Real.exp_pos _).le (hG0 _)) (mul_nonneg (Real.exp_pos _).le (hG0 _)))
      (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))
    linarith
  have hB : fx P pc.g1 + fx P pc.e2c * fx P pc.gm1 + fx P pc.ec1 * fx P pc.rhoH *
      (fx P pc.elc * fx P pc.gl + fx P pc.emlc * fx P pc.gml) ≤ fx P pc.Mb := by
    unfold Mb
    rw [fx_add, fx_add]
    have u1 := le_mulHi (P := P) (fx_nonneg _ _) (fx_nonneg _ _) (le_refl (fx P pc.e2c))
      (le_refl (fx P pc.gm1))
    have u2 := le_mulHi (P := P) (fx_nonneg _ _) (fx_nonneg _ _) (le_refl (fx P pc.elc))
      (le_refl (fx P pc.gl))
    have u3 := le_mulHi (P := P) (fx_nonneg _ _) (fx_nonneg _ _) (le_refl (fx P pc.emlc))
      (le_refl (fx P pc.gml))
    have u4 := le_mulHi (P := P) (fx_nonneg _ _) (fx_nonneg _ _) (le_refl (fx P pc.ec1))
      (le_refl (fx P pc.rhoH))
    have u5 : fx P pc.elc * fx P pc.gl + fx P pc.emlc * fx P pc.gml ≤
        fx P (mulHi P pc.elc pc.gl + mulHi P pc.emlc pc.gml) := by rw [fx_add]; linarith
    have u6 := le_mulHi (P := P) (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))
      (add_nonneg (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))
        (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))) u4 u5
    linarith
  calc _ ≤ fx P pc.Mb := hA.trans hB
    _ ≤ fx P (expLo pc.Sm) := fx_mono hMb
    _ ≤ Real.exp (fx P pc.Sm) := le_exp_natCast _

/-- One term of `𝔈`: `(s/μ²)^k cosh(μc) e^{μ²σ̃²/2} ≤ eTerm sL sH` for `μ² = min(2k/σ̃², s)`. -/
theorem eTerm_ge (h : pc.ok = true) (hk : pc.k ≠ 0) {s : ℝ} {sL sH : ℕ}
    (hs : fx P sL ≤ s ∧ s ≤ fx P sH) (hpos : 0 < min pc.aL sL)
    (hsq : mulHi P (sqrtH (min pc.aH sH)) pc.cn ≤ 2 ^ (P + nsq))
    (hea : pc.eArg sH ≤ 2 ^ (P + nsq)) :
    let μ := Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2) s)
    (s / μ ^ 2) ^ pc.k * Real.cosh (μ * fx P pc.cn) * Real.exp (μ ^ 2 * fx P pc.sg ^ 2 / 2) ≤
      fx P (pc.eTerm sL sH) := by
  intro μ
  obtain ⟨-, -, hsg, -⟩ := mOk_spec h hk
  set σ := fx P pc.sg
  set a := 2 * (pc.k : ℝ) / σ ^ 2 with ha
  have hσ2 : 0 < σ ^ 2 := by
    have : 0 < fx P (mulLo P pc.sg pc.sg) := fx_pos hsg
    have h' : fx P (mulLo P pc.sg pc.sg) ≤ σ * σ := mulLo_le le_rfl le_rfl
    nlinarith
  have hσ2' : σ ^ 2 ≤ fx P (mulHi P pc.sg pc.sg) := by
    rw [sq]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have hσ2'' : fx P (mulLo P pc.sg pc.sg) ≤ σ ^ 2 := by rw [sq]; exact mulLo_le le_rfl le_rfl
  have hk2 : fx P (2 * pc.k * one) = 2 * pc.k := by rw [fx_mul_nat, fx_one]; push_cast; ring
  have haL : fx P pc.aL ≤ a := by
    unfold aL; rw [ha, ← hk2]; exact divLo_le le_rfl hσ2' hσ2
  have haH : a ≤ fx P pc.aH := by
    unfold aH; rw [ha, ← hk2]; exact le_divHi hsg (fx_nonneg _ _) le_rfl hσ2''
  set m := min a s with hm
  have hs0 : 0 ≤ s := (fx_nonneg _ _).trans hs.1
  have hm0 : 0 ≤ m := le_min (by positivity) hs0
  have hμ2 : μ ^ 2 = m := Real.sq_sqrt hm0
  have hmL : fx P (min pc.aL sL) ≤ m := by
    rw [fx_min]; exact min_le_min haL hs.1
  have hmH : m ≤ fx P (min pc.aH sH) := by
    rw [fx_min]; exact min_le_min haH hs.2
  have hmL0 : 0 < fx P (min pc.aL sL) := fx_pos hpos
  have hmpos : 0 < m := hmL0.trans_le hmL
  -- `(s/μ²)^k`
  have hq : (s / μ ^ 2) ^ pc.k ≤ fx P (IEval.powHi P (divHi P sH (min pc.aL sL)) pc.k) := by
    rw [hμ2]
    have h1 : s / m ≤ fx P (divHi P sH (min pc.aL sL)) := by
      calc s / m ≤ fx P sH / fx P (min pc.aL sL) := by
            calc s / m ≤ fx P sH / m := div_le_div_of_nonneg_right hs.2 hmpos.le
              _ ≤ fx P sH / fx P (min pc.aL sL) := div_le_div_of_nonneg_left (fx_nonneg _ _) hmL0 hmL
        _ ≤ _ := le_divHi hpos (fx_nonneg _ _) le_rfl le_rfl
    exact IEval.le_powHi (div_nonneg hs0 hmpos.le) h1 _
  -- `cosh(μc)`
  have hμ : μ ≤ fx P (sqrtH (min pc.aH sH)) :=
    (Real.sqrt_le_sqrt hmH).trans (sqrt_le_sqrtH _)
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hc0 := fx_nonneg P pc.cn
  have hy : μ * fx P pc.cn ≤ fx P (mulHi P (sqrtH (min pc.aH sH)) pc.cn) :=
    le_mulHi hμ0 hc0 hμ le_rfl
  have hcosh : Real.cosh (μ * fx P pc.cn) ≤ fx P (coshH (mulHi P (sqrtH (min pc.aH sH)) pc.cn)) := by
    refine le_trans ?_ (cosh_le_coshH hsq)
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hμ0 hc0), abs_of_nonneg (fx_nonneg _ _)]
    exact hy
  -- `e^{μ²σ²/2}`
  have hexp : Real.exp (μ ^ 2 * σ ^ 2 / 2) ≤ fx P (expHi (pc.eArg sH)) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (exp_natCast_le hea)
    rw [hμ2]
    have h1 : m * σ ^ 2 ≤ fx P (mulHi P (min pc.aH sH) (mulHi P pc.sg pc.sg)) :=
      le_mulHi hm0 (sq_nonneg _) hmH hσ2'
    have h2 := fx_ceil_div_ge (mulHi P (min pc.aH sH) (mulHi P pc.sg pc.sg)) 2 (by norm_num)
    unfold eArg
    push_cast at h2
    linarith
  unfold eTerm
  have hA0 : 0 ≤ (s / μ ^ 2) ^ pc.k := by positivity
  have hB0 : 0 ≤ Real.cosh (μ * fx P pc.cn) := (Real.cosh_pos _).le
  exact le_mulHi (mul_nonneg hA0 hB0) (Real.exp_pos _).le
    (le_mulHi hA0 hB0 hq hcosh) hexp

lemma fx_lam_half (pr : Pair) : fx P (pr.lam / 2) = Real.log pr.N / 2 := by
  rw [Pair.log_N]
  unfold Pair.lam fx
  rw [show pr.k * 2 ^ (P - 2) / 2 = pr.k * 2 ^ 61 by
    rw [Nat.mul_div_assoc _ (by norm_num : 2 ∣ 2 ^ (P - 2))]; norm_num]
  push_cast
  ring

/-- **`𝔈_j ≤ e^{lE}`**, from a bound `σ̃_j ≤ sg` (`σ̃_j = sg` is used as the parameter). -/
theorem frakE_le (h : pc.ok = true) :
    frakE pc.pr.N pc.k (fx P pc.S) (fx P pc.sg) (fx P pc.cn) (fx P pc.lamn) ≤
      Real.exp (fz pc.lE) := by
  unfold frakE
  split_ifs with hk
  · exact (Real.exp_pos _).le
  obtain ⟨-, -, -, -, hb, hb2, -, -, hlam2, hs1, hs2, he1, he2, -, hEb, -⟩ := mOk_spec h hk
  have hN := Pair.one_lt_N (ok_spec h).1
  have hNs : pc.pr.N ^ (1 / 2 : ℝ) = Real.exp (fx P (pc.pr.lam / 2)) := by
    rw [Real.rpow_def_of_pos (by linarith), fx_lam_half]; ring_nf
  have hbL : fx P pc.bL ≤ pc.pr.N ^ (1 / 2 : ℝ) := by rw [hNs]; exact le_exp_natCast _
  have hbH : pc.pr.N ^ (1 / 2 : ℝ) ≤ fx P pc.bH := by rw [hNs]; exact exp_natCast_le hlam2
  have hl0 := fx_nonneg P pc.lamn
  have hb2L : fx P pc.b2L ≤ fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ) := by
    rw [sq]; exact mulLo_le (mulLo_le le_rfl le_rfl) hbL
  have hb2H : fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ) ≤ fx P pc.b2H := by
    rw [sq]
    exact le_mulHi (mul_nonneg hl0 hl0) (by positivity) (le_mulHi hl0 hl0 le_rfl le_rfl) hbH
  have t1 := eTerm_ge h hk ⟨hbL, hbH⟩ hb hs1 he1
  have t2 := eTerm_ge h hk ⟨hb2L, hb2H⟩ hb2 hs2 he2
  dsimp only at t1 t2 ⊢
  have hρ := rho_le h hk
  have hρ0 := rho_nonneg pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn)
  have e1 : Real.exp (-fx P pc.cn) ≤ fx P pc.ec1 := exp_neg_natCast_le pc.cn
  have hpi : 12 * π ≤ fx P (12 * piHi) := by rw [fx_mul_nat]; push_cast; linarith [pi_mem.2]
  set X := (pc.pr.N ^ (1 / 2 : ℝ) / Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (pc.pr.N ^ (1 / 2 : ℝ))) ^ 2) ^ pc.k * Real.cosh (Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (pc.pr.N ^ (1 / 2 : ℝ))) * fx P pc.cn) * Real.exp (Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (pc.pr.N ^ (1 / 2 : ℝ))) ^ 2 * fx P pc.sg ^ 2 / 2) with hX
  set Y := (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ) / Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ))) ^ 2) ^ pc.k * Real.cosh (Real.sqrt
    (min (2 * pc.k / fx P pc.sg ^ 2) (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ))) * fx P pc.cn) *
    Real.exp (Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
      (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ))) ^ 2 * fx P pc.sg ^ 2 / 2) with hY
  have hX0 : 0 ≤ X := by
    rw [hX]; exact mul_nonneg (mul_nonneg (by positivity) (Real.cosh_pos _).le) (Real.exp_pos _).le
  have hY0 : 0 ≤ Y := by
    rw [hY]; exact mul_nonneg (mul_nonneg (by positivity) (Real.cosh_pos _).le) (Real.exp_pos _).le
  have hsum : X + rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) * Y ≤
      fx P (pc.eTerm pc.bL pc.bH + mulHi P pc.rhoH (pc.eTerm pc.b2L pc.b2H)) := by
    rw [fx_add]
    have := le_mulHi (P := P) hρ0 hY0 hρ t2
    linarith
  calc _ = 12 * π * Real.exp (-fx P pc.cn) *
        (X + rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) * Y) := by rw [hY]; ring
    _ ≤ fx P (mulHi P (12 * piHi) pc.ec1) *
          fx P (pc.eTerm pc.bL pc.bH + mulHi P pc.rhoH (pc.eTerm pc.b2L pc.b2H)) := by
        refine mul_le_mul ?_ hsum (by positivity) (fx_nonneg _ _)
        exact le_mulHi (by positivity) (Real.exp_pos _).le hpi e1
    _ ≤ fx P pc.Eb := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
    _ ≤ fx P (expLo pc.lE) := fx_mono hEb
    _ ≤ Real.exp (fz pc.lE) := expLo_spec _

/-- `C_j ≤ cArg`. -/
theorem C_le_cArg (h : pc.ok = true) : constC pc.pr.N pc.pr.δ (fx P pc.b) ≤ fz pc.cArg := by
  have h1 := C_le h
  have h2 : fz pc.chi = fz pc.cArg + fx P pc.Sm := by unfold chi; rw [fz_add, fz_natCast]
  linarith

/-- **`ω_j ≤ (Ā² - e^{2b}/T̄²) e^{omArg}`**: `w(e^b) A(e^b) = (Ā² - e^{2b}/T̄²) e^{C + κb - b}`, with
`e^{2b}/T̄² ≥ e^{2(b - lTH)}` for `log T̄ ≤ lTH`. -/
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
  have hamp0 : 0 ≤ ampA pc.pr.N pc.pr.δ (Real.exp b) := by rw [hamp]; exact (Real.exp_pos _).le
  -- `e^{2b}/T² ≥ e^{2(b - lTH)}`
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

lemma frakM_nonneg (N δ : ℝ) (k : ℕ) (S c lam : ℝ) : 0 ≤ frakM N δ k S c lam := by
  unfold frakM
  split_ifs
  · exact (Real.exp_pos _).le
  · have := modelG_nonneg N δ
    have := rho_nonneg k S c lam
    have h1 := modelG_nonneg N δ 1
    have h2 := modelG_nonneg N δ (-1)
    have h3 := modelG_nonneg N δ lam
    have h4 := modelG_nonneg N δ (-lam)
    have hr := rho_nonneg k S c lam
    positivity

lemma frakE_nonneg {N : ℝ} (hN : 0 ≤ N) (k : ℕ) (S σt c lam : ℝ) : 0 ≤ frakE N k S σt c lam := by
  unfold frakE
  split_ifs
  · exact le_rfl
  · dsimp only
    have hr := rho_nonneg k S c lam
    have hNs : 0 ≤ N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hN _
    have t1 : 0 ≤ (N ^ (1 / 2 : ℝ) / Real.sqrt (min (2 * k / σt ^ 2) (N ^ (1 / 2 : ℝ))) ^ 2) ^ k :=
      pow_nonneg (div_nonneg hNs (sq_nonneg _)) _
    have t2 : 0 ≤ (lam ^ 2 * N ^ (1 / 2 : ℝ) /
        Real.sqrt (min (2 * k / σt ^ 2) (lam ^ 2 * N ^ (1 / 2 : ℝ))) ^ 2) ^ k :=
      pow_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hNs) (sq_nonneg _)) _
    have c1 := Real.cosh_pos (Real.sqrt (min (2 * k / σt ^ 2) (N ^ (1 / 2 : ℝ))) * c)
    have c2 := Real.cosh_pos (Real.sqrt (min (2 * k / σt ^ 2) (lam ^ 2 * N ^ (1 / 2 : ℝ))) * c)
    positivity

/-- **The term of a piece** in `Σ`: for `e^{b} < ĀT̄` and the integral `I` of the piece, with
`e^{C + Sm} I ≤ X`: `e^C I 𝔐 + ω 𝔈 ≤ X + tE`, and it is nonnegative. -/
theorem term_le (h : pc.ok = true) (hG : pc.ModelOK) {A T : ℝ} (hT : 0 < T)
    {A2 : ℕ} (hA2 : A ^ 2 ≤ fx P A2) {lTH : ℤ} (hlT : Real.log T ≤ fz lTH)
    (hb : Real.exp (fx P pc.b) < A * T) {I : ℝ} (hI0 : 0 ≤ I)
    {X : ℝ} (hI : Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * I ≤ X) :
    let σt := if pc.k = 0 then max (modelSigma pc.pr.N pc.pr.δ) 1 else fx P pc.sg
    let lam := if pc.k = 0 then 1 else fx P pc.lamn
    let t := Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b)) * I *
          frakM pc.pr.N pc.pr.δ pc.k (fx P pc.S) (fx P pc.cn) lam +
        (A ^ 2 - Real.exp (fx P pc.b) ^ 2 / T ^ 2) / Real.exp (fx P pc.b) *
          ampA pc.pr.N pc.pr.δ (Real.exp (fx P pc.b)) *
          frakE pc.pr.N pc.k (fx P pc.S) σt (fx P pc.cn) lam
    0 ≤ t ∧ t ≤ X + fx P (if pc.k = 0 then 0 else
      mulHi P (A2 - expLo (2 * ((pc.b : ℤ) - lTH))) (expHi (pc.omArg + pc.lE))) := by
  intro σt lam t
  have hN := Pair.one_lt_N (ok_spec h).1
  have heb := Real.exp_pos (fx P pc.b)
  have hw0 : 0 ≤ (A ^ 2 - Real.exp (fx P pc.b) ^ 2 / T ^ 2) / Real.exp (fx P pc.b) := by
    refine div_nonneg ?_ heb.le
    have h1 : Real.exp (fx P pc.b) ^ 2 < (A * T) ^ 2 := pow_lt_pow_left₀ hb heb.le (by norm_num)
    have h2 : Real.exp (fx P pc.b) ^ 2 / T ^ 2 < A ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hamp0 : 0 ≤ ampA pc.pr.N pc.pr.δ (Real.exp (fx P pc.b)) := by
    unfold ampA
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hM0 := frakM_nonneg pc.pr.N pc.pr.δ pc.k (fx P pc.S) (fx P pc.cn) lam
  have hE0 := frakE_nonneg (by linarith : (0 : ℝ) ≤ pc.pr.N) pc.k (fx P pc.S) σt (fx P pc.cn) lam
  have hC := Real.exp_pos (constC pc.pr.N pc.pr.δ (fx P pc.b))
  have hMS : frakM pc.pr.N pc.pr.δ pc.k (fx P pc.S) (fx P pc.cn) lam ≤ Real.exp (fx P pc.Sm) := by
    by_cases hk : pc.k = 0
    · unfold frakM
      rw [ite_eq_left hk]
      exact Real.exp_le_exp.mpr (fx_mono (mOk_zero h hk))
    · have hlam : lam = fx P pc.lamn := ite_eq_right hk
      rw [hlam]
      exact frakM_le h hG
  have h1 : Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b)) * I *
      frakM pc.pr.N pc.pr.δ pc.k (fx P pc.S) (fx P pc.cn) lam ≤ X := by
    calc _ ≤ Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b)) * I * Real.exp (fx P pc.Sm) :=
          mul_le_mul_of_nonneg_left hMS (mul_nonneg hC.le hI0)
      _ = Real.exp (constC pc.pr.N pc.pr.δ (fx P pc.b) + fx P pc.Sm) * I := by
          rw [Real.exp_add]; ring
      _ ≤ X := hI
  have h2 : (A ^ 2 - Real.exp (fx P pc.b) ^ 2 / T ^ 2) / Real.exp (fx P pc.b) *
      ampA pc.pr.N pc.pr.δ (Real.exp (fx P pc.b)) *
      frakE pc.pr.N pc.k (fx P pc.S) σt (fx P pc.cn) lam ≤
      fx P (if pc.k = 0 then 0 else
        mulHi P (A2 - expLo (2 * ((pc.b : ℤ) - lTH))) (expHi (pc.omArg + pc.lE))) := by
    by_cases hk : pc.k = 0
    · have hE : frakE pc.pr.N pc.k (fx P pc.S) σt (fx P pc.cn) lam = 0 := by
        unfold frakE; exact ite_eq_left hk
      rw [hE, mul_zero, ite_eq_left hk, fx_zero]
    · have hlam : lam = fx P pc.lamn := ite_eq_right hk
      have hσt : σt = fx P pc.sg := ite_eq_right hk
      have hE := frakE_le h
      rw [← hlam, ← hσt] at hE
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hom⟩ := mOk_spec h hk
      have hexp : Real.exp (fz (pc.omArg + pc.lE)) ≤ fx P (expHi (pc.omArg + pc.lE)) :=
        expHi_spec hom
      rw [fz_add, Real.exp_add] at hexp
      have hw := omega_le h hT hA2 hlT
      rw [ite_eq_right hk]
      set W := fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH)))
      calc _ ≤ W * Real.exp (fz pc.omArg) * Real.exp (fz pc.lE) :=
            mul_le_mul hw hE hE0 (mul_nonneg (fx_nonneg _ _) (Real.exp_pos _).le)
        _ = W * (Real.exp (fz pc.omArg) * Real.exp (fz pc.lE)) := by ring
        _ ≤ W * fx P (expHi (pc.omArg + pc.lE)) :=
            mul_le_mul_of_nonneg_left hexp (fx_nonneg _ _)
        _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  refine ⟨?_, ?_⟩
  · show 0 ≤ _ + _
    exact add_nonneg (mul_nonneg (mul_nonneg hC.le hI0) hM0) (mul_nonneg (mul_nonneg hw0 hamp0) hE0)
  · show _ + _ ≤ _
    linarith

end Piece

end MertensNote.GBound
