/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.GSoundK
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Soundness of the check of `G`: an interval

For a set `s` with `s.ok` and an interval `iv` with `iv.check s`, the argument of the logarithm in
`G` (Lemma 4.4) is at most `iv.U s` (`Iv.U_le`), and `G ≤ c L₁/log L₁` for `c ≥ cn/2^64`
(`Iv.G_le`). With Lemma 4.4, `|M(x)| ≤ √x exp(c log x/log log x)` for `L₁ ≤ log x ≤ L₂`
(`Iv.mertens_le`).
-/

namespace MertensNote.GBound

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq Real

/-! ### The data of a set, as functions of `j` -/

namespace PSet

variable (s : PSet)

/-- `b_j`, `N_j`, `S_j`, `σ̃_j`, `c_j`, `λ_j`, `k_j` of the pieces of `s`; for `k_j = 0`,
`σ̃_j = max(σ̃, 1)` and `λ_j = 1` (they do not enter `G` then). -/
noncomputable def bF (j : ℕ) : ℝ := fx P (s.ps.getD j default).b
noncomputable def NF (j : ℕ) : ℝ := (s.ps.getD j default).pr.N
noncomputable def SF (j : ℕ) : ℝ := fx P (s.ps.getD j default).S
noncomputable def σF (j : ℕ) : ℝ := if (s.ps.getD j default).k = 0 then
  max (modelSigma (s.NF j) (fx P s.dn)) 1 else fx P (s.ps.getD j default).sg
noncomputable def cF (j : ℕ) : ℝ := fx P (s.ps.getD j default).cn
noncomputable def lamF (j : ℕ) : ℝ := if (s.ps.getD j default).k = 0 then 1 else
  fx P (s.ps.getD j default).lamn
def kF (j : ℕ) : ℕ := (s.ps.getD j default).k

variable {s}

lemma ok_spec (h : s.ok = true) :
    0 < s.dn ∧ s.dn ≤ 2 ^ (P - 2) ∧ 0 < s.ps.length ∧ (s.ps.headD default).b = 2 * one ∧
      chainOk s.ps = true ∧ (∀ pc ∈ s.ps, pc.pr.dn = s.dn ∧ pc.ok = true) ∧
      s.xa * s.xa + 2 ^ (2 * P) ≤ s.rr * s.rr ∧ logLe (s.xa + s.rr) s.la = true := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

lemma getD_mem {j : ℕ} (hj : j < s.ps.length) : s.ps.getD j default ∈ s.ps := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

lemma piece_ok (h : s.ok = true) {j : ℕ} (hj : j < s.ps.length) :
    (s.ps.getD j default).pr.dn = s.dn ∧ (s.ps.getD j default).ok = true :=
  (ok_spec h).2.2.2.2.2.1 _ (getD_mem hj)

lemma piece_δ (h : s.ok = true) {j : ℕ} (hj : j < s.ps.length) :
    (s.ps.getD j default).pr.δ = fx P s.dn := by
  rw [Pair.δ, (piece_ok h hj).1]

/-- Consecutive pieces. -/
lemma chain_spec : ∀ (ps : List Piece), chainOk ps = true → ∀ j, j + 1 < ps.length →
    (ps.getD j default).b' = (ps.getD (j + 1) default).b ∧
      (ps.getD j default).b < (ps.getD j default).b'
  | [], _, j, hj => by simp at hj
  | [_], _, j, hj => by simp at hj
  | p :: q :: rest, h, j, hj => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases j with _ | j
    · simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨h.1.1, h.1.2⟩
    · simp only [List.getD_cons_succ]
      have := chain_spec (q :: rest) h.2 j (by simp at hj ⊢; omega)
      simpa using this

lemma b_lt (h : s.ok = true) {j : ℕ} (hj : j + 1 < s.ps.length) :
    (s.ps.getD j default).b < (s.ps.getD (j + 1) default).b := by
  obtain ⟨e, l⟩ := chain_spec s.ps (ok_spec h).2.2.2.2.1 j hj
  rw [← e]; exact l

lemma b_mono (h : s.ok = true) {i j : ℕ} (hij : i ≤ j) (hj : j < s.ps.length) :
    (s.ps.getD i default).b ≤ (s.ps.getD j default).b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (b_lt h hj).le

end PSet

/-! ### Sums -/

lemma sum_le_split {J m : ℕ} (hm : m < J) {f g : ℕ → ℝ} {c : ℝ}
    (h1 : ∀ j < m, f j ≤ g j) (h2 : f m ≤ c) (h3 : ∀ j, m < j → j < J → f j = 0) :
    ∑ j ∈ Finset.range J, f j ≤ ∑ j ∈ Finset.range m, g j + c := by
  rw [← Finset.sum_range_add_sum_Ico f (show m + 1 ≤ J by omega), Finset.sum_range_succ]
  have e : ∑ j ∈ Finset.Ico (m + 1) J, f j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; exact h3 j (by omega) hj.2
  rw [e, add_zero]
  have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range m) ↦ h1 j (Finset.mem_range.mp hj)
  linarith

lemma fx_sumBelow (g : ℕ → ℕ) : ∀ n, fx P (Iv.sumBelow g n) = ∑ j ∈ Finset.range n, fx P (g j)
  | 0 => by simp [Iv.sumBelow, fx_zero]
  | n + 1 => by rw [Iv.sumBelow, fx_add, fx_sumBelow g n, Finset.sum_range_succ]

/-! ### An interval -/

namespace Iv

variable {s : PSet} {iv : Iv}

lemma check_spec (h : iv.check s = true) :
    iv.n1 % 2 = 0 ∧ iv.n2 % 2 = 0 ∧ iv.n1 < iv.n2 ∧ 3 * one ≤ iv.n1 ∧
      iv.nl + 10 * one ≤ iv.h1 + l8lo.toNat ∧ 0 ≤ l8lo ∧ iv.nl ≤ iv.h1 ∧
      iv.j0 < s.ps.length ∧ iv.m < s.ps.length ∧ logLe iv.n1 iv.lL = true ∧
      iv.nl ≤ 2 ^ (P + nsq) ∧ iv.ex2Arg ≤ 2 ^ (P + nsq) ∧ iv.R2Arg s ≤ 2 ^ (P + nsq) ∧
      iv.mxArg s ≤ 2 ^ (P + nsq) ∧ mulHi P s.dn iv.n2 ≤ 2 ^ (P + nsq) ∧
      iv.tkArg s ≤ 2 ^ (P + nsq) ∧ 0 ≤ iv.lR ∧ ((iv.pm s).b : ℤ) < iv.ltL ∧
      (iv.m + 1 = s.ps.length ∨ iv.ltH s ≤ ((iv.pm s).b' : ℤ)) ∧ iv.U s ≤ expLo iv.Lam := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- `L₁/2 - l` and `L₂/2 - l`. -/
lemma fx_a1 (h : iv.check s = true) : fx P iv.a1 = fx P iv.n1 / 2 - fx P iv.nl := by
  obtain ⟨he, -, -, -, -, -, h7, -⟩ := check_spec h
  unfold Iv.a1 Iv.h1 at *
  rw [fx_sub_of_le h7]
  have : iv.n1 = 2 * (iv.n1 / 2) := by omega
  conv_rhs => rw [this]
  rw [fx_mul_nat]; push_cast; ring

lemma fx_a2 (h : iv.check s = true) : fx P iv.a2 = fx P iv.n2 / 2 - fx P iv.nl := by
  obtain ⟨-, he2, h3, -, -, -, h7, -⟩ := check_spec h
  unfold Iv.a2 Iv.h2
  unfold Iv.h1 at h7
  rw [fx_sub_of_le (by omega)]
  have : iv.n2 = 2 * (iv.n2 / 2) := by omega
  conv_rhs => rw [this]
  rw [fx_mul_nat]; push_cast; ring

/-- `1/T ≤ iT` for `T = 8e^{a}`. -/
lemma inv_T_le (a : ℕ) : 1 / (8 * Real.exp (fx P a)) ≤ fx P ((expHi (-(a : ℤ)) + 7) / 8) := by
  have he := expHi_spec (z := -(a : ℤ)) (by
    have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
    omega)
  rw [fz_neg, fz_natCast] at he
  have e : 1 / (8 * Real.exp (fx P a)) = Real.exp (-fx P a) / 8 := by
    rw [Real.exp_neg]; field_simp
  rw [e]
  refine le_trans (div_le_div_of_nonneg_right he (by norm_num)) ?_
  unfold fx
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (expHi (-(a : ℤ)) : ℝ) ≤ 8 * (((expHi (-(a : ℤ)) + 7) / 8 : ℕ) : ℝ) := by
    have : expHi (-(a : ℤ)) ≤ 8 * ((expHi (-(a : ℤ)) + 7) / 8) := by omega
    exact_mod_cast this
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

lemma div64_ge (X : ℕ) : fx P X / 64 ≤ fx P ((X + 63) / 64) := by
  unfold fx
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (X : ℝ) ≤ 64 * (((X + 63) / 64 : ℕ) : ℝ) := by
    have : X ≤ 64 * ((X + 63) / 64) := by omega
    exact_mod_cast this
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

lemma exp_ten_ge : (100 : ℝ) ≤ Real.exp 10 := by
  have h5 : (18 : ℝ) ≤ Real.exp 5 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num); linarith
  have : Real.exp 10 = Real.exp 5 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
  nlinarith

lemma fx_σn : fx P s.σn = 1 / 2 + fx P s.dn := by
  unfold PSet.σn; rw [fx_add]; congr 1; unfold fx; norm_num

/-- `T₁ = 8e^{a1}`, `1/T₁ ≤ iT1`, `T₁ ≥ e^{10}`. -/
lemma T1_facts (h : iv.check s = true) :
    8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl) = 8 * Real.exp (fx P iv.a1) ∧
      1 / (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)) ≤ fx P iv.iT1 ∧
      Real.exp 10 ≤ 8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl) := by
  have ha := fx_a1 h
  refine ⟨by rw [ha], by rw [← ha]; exact inv_T_le _, ?_⟩
  obtain ⟨-, -, -, -, h5, h6, h7, -⟩ := check_spec h
  rw [← ha, show (8 : ℝ) = Real.exp (Real.log 8) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : fz l8lo ≤ Real.log 8 := log8_mem.1
  have h2 : (10 : ℝ) ≤ fz l8lo + fx P iv.a1 := by
    rw [← fx_toNat h6]
    unfold Iv.a1
    rw [fx_sub_of_le h7]
    have : fx P (iv.nl + 10 * one) ≤ fx P (iv.h1 + l8lo.toNat) := fx_mono h5
    rw [fx_add, fx_add, fx_nat_mul_one] at this
    push_cast at this
    linarith
  linarith

lemma T2_facts (h : iv.check s = true) :
    8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl) = 8 * Real.exp (fx P iv.a2) ∧
      1 / (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)) ≤ fx P iv.iT2 ∧
      Real.log (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)) = Real.log 8 + fx P iv.a2 := by
  have ha := fx_a2 h
  refine ⟨by rw [ha], by rw [← ha]; exact inv_T_le _, ?_⟩
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, ha]

/-- **`u_A ≤ uA`**, and `u_A > 0`. -/
theorem uA_le (h : iv.check s = true) :
    0 < Real.exp (fx P iv.nl) / 6 *
        (1 + eta41 (fx P iv.n1) (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl))) ∧
      Real.exp (fx P iv.nl) / 6 *
        (1 + eta41 (fx P iv.n1) (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl))) ≤ fx P iv.uA := by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, h11, -⟩ := check_spec h
  obtain ⟨hT1, hiT1, hT10⟩ := T1_facts h
  set T₁ := 8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl) with hT1def
  set L₁ := fx P iv.n1 with hL1
  have hL : 3 ≤ L₁ := by
    have := fx_mono (P := P) h4; rwa [fx_nat_mul_one] at this
  have hT : 0 < T₁ := by positivity
  have hTe : 100 ≤ T₁ := le_trans exp_ten_ge hT10
  -- `η ≥ 0` and `η ≤ etaH`
  have hc1 : 1 + 1 / L₁ ≤ 2 := by
    have : 1 / L₁ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hc1' : 0 < 1 + 1 / L₁ := by positivity
  have hlog0 : 0 ≤ Real.log (2 * T₁ / (1 + 1 / L₁)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hc1']; linarith
  have hlog : Real.log (2 * T₁ / (1 + 1 / L₁)) ≤ fx P (l16hi.toNat + iv.a1) := by
    have h1 : Real.log (2 * T₁ / (1 + 1 / L₁)) ≤ Real.log (2 * T₁) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hc1']
      have : 0 < 2 * T₁ := by positivity
      have : 0 ≤ 1 / L₁ := by positivity
      nlinarith
    have h2 : Real.log (2 * T₁) = Real.log 16 + fx P iv.a1 := by
      rw [hT1, ← mul_assoc, show (2 : ℝ) * 8 = 16 by norm_num,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h3 := log16_le
    have h4 := fz_le_fx_toNat l16hi
    rw [fx_add]
    linarith
  have heta : eta41 L₁ T₁ = (L₁ + 1) * Real.log (2 * T₁ / (1 + 1 / L₁)) * (1 / T₁) * (1 / π) := by
    unfold eta41
    have : L₁ ≠ 0 := by linarith
    field_simp
  have heta0 : 0 ≤ eta41 L₁ T₁ := by
    rw [heta]; have := Real.pi_pos; positivity
  have hetaH : eta41 L₁ T₁ ≤ fx P iv.etaH := by
    rw [heta]
    have hn : L₁ + 1 ≤ fx P (iv.n1 + one) := by rw [fx_add, fx_one]
    have a1 : (L₁ + 1) * Real.log (2 * T₁ / (1 + 1 / L₁)) ≤
        fx P (mulHi P (iv.n1 + one) (l16hi.toNat + iv.a1)) :=
      le_mulHi (by linarith) hlog0 hn hlog
    have a2 : 1 / T₁ * (1 / π) ≤ fx P (mulHi P iv.iT1 ipiH) :=
      le_mulHi (by positivity) (by have := Real.pi_pos; positivity) hiT1 ipiH_ge
    have := le_mulHi (by positivity) (by positivity) a1 a2
    unfold Iv.etaH
    calc (L₁ + 1) * Real.log (2 * T₁ / (1 + 1 / L₁)) * (1 / T₁) * (1 / π) =
          (L₁ + 1) * Real.log (2 * T₁ / (1 + 1 / L₁)) * (1 / T₁ * (1 / π)) := by ring
      _ ≤ _ := this
  have h11' : ((iv.nl : ℕ) : ℤ) ≤ 2 ^ (P + nsq) := by exact_mod_cast h11
  have hel : Real.exp (fx P iv.nl) ≤ fx P (expHi iv.nl) := by
    have := expHi_spec h11'; rwa [fz_natCast] at this
  have hel6 : Real.exp (fx P iv.nl) / 6 ≤ fx P (divHi P (expHi iv.nl) (6 * one)) :=
    le_divHi (by positivity) (Real.exp_pos _).le hel (by rw [fx_nat_mul_one]; norm_num)
  refine ⟨by positivity, ?_⟩
  unfold Iv.uA
  refine le_mulHi (by positivity) (by linarith) hel6 ?_
  rw [fx_add, fx_one]; linarith

lemma piLo_s999_pos : 0 < mulLo P piLo s999 := by unfold mulLo piLo s999; norm_num

lemma fx_h1 (h : iv.check s = true) : fx P iv.h1 = fx P iv.n1 / 2 := by
  obtain ⟨he, -⟩ := check_spec h
  unfold Iv.h1
  have : iv.n1 = 2 * (iv.n1 / 2) := by omega
  conv_rhs => rw [this]
  rw [fx_mul_nat]; push_cast; ring

/-- **`K' ≤ kp`**, `K' ≥ 0`. -/
lemma kPrime_le (h : iv.check s = true) (hs : s.ok = true) :
    0 ≤ kPrime41 (fx P iv.n1) (1 / 2 + fx P s.dn) (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)) ∧
      kPrime41 (fx P iv.n1) (1 / 2 + fx P s.dn) (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)) ≤
        fx P (iv.kp s) := by
  obtain ⟨-, -, -, h4, -⟩ := check_spec h
  obtain ⟨-, hdn, -⟩ := PSet.ok_spec hs
  obtain ⟨-, -, hT10⟩ := T1_facts h
  set T₁ := 8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)
  set L₁ := fx P iv.n1 with hL1
  have hL : 3 ≤ L₁ := by have := fx_mono (P := P) h4; rwa [fx_nat_mul_one] at this
  have hTe : 100 ≤ T₁ := le_trans exp_ten_ge hT10
  have hδ : fx P s.dn ≤ 1 / 4 := by
    have := fx_mono (P := P) hdn; refine this.trans (le_of_eq ?_); unfold fx; norm_num
  have hδ0 : 0 ≤ fx P s.dn := fx_nonneg _ _
  set c₁ := 1 + 1 / L₁ with hc1
  have hn1 : 0 < iv.n1 := lt_of_lt_of_le (by positivity) h4
  have hc1le : c₁ ≤ fx P iv.c1h := by
    unfold Iv.c1h; rw [fx_add, fx_one, hc1]
    have := le_divHi (P := P) (a := one) (b := iv.n1) (x := 1) (y := L₁) hn1 zero_le_one
      (by rw [fx_one]) le_rfl
    linarith
  have hc1ge : 1 ≤ c₁ := by have : 0 ≤ 1 / L₁ := by positivity
                            linarith
  have hc12 : c₁ ≤ 2 := by
    have : 1 / L₁ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hσn : s.σn ≤ iv.c1h := by
    unfold PSet.σn Iv.c1h
    have : 2 ^ (P - 2) + 2 ^ (P - 1) ≤ 2 ^ P := by norm_num
    have e : one = 2 ^ P := rfl
    omega
  have hnum : 2 * c₁ * (c₁ - (1 / 2 + fx P s.dn)) ≤
      fx P (mulHi P (2 * iv.c1h) (iv.c1h - s.σn)) := by
    have e : 2 * c₁ * (c₁ - (1 / 2 + fx P s.dn)) = (2 * c₁) * (c₁ - (1 / 2 + fx P s.dn)) := rfl
    rw [e]
    refine le_mulHi (by linarith) (by linarith) (by rw [fx_mul_nat]; push_cast; linarith) ?_
    rw [fx_sub_of_le hσn, fx_σn]; linarith
  have hsq : 0.999 ≤ Real.sqrt (1 - c₁ ^ 2 / T₁ ^ 2) := by
    have hq : c₁ ^ 2 / T₁ ^ 2 ≤ 0.0004 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hq0 : 0 ≤ c₁ ^ 2 / T₁ ^ 2 := by positivity
    have : (0.999 : ℝ) ≤ 1 - c₁ ^ 2 / T₁ ^ 2 := by linarith
    refine this.trans ?_
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith
  have hden : fx P (mulLo P piLo s999) ≤ π * Real.sqrt (1 - c₁ ^ 2 / T₁ ^ 2) :=
    mulLo_le pi_mem.1 (s999_le.trans hsq)
  have hden0 : 0 < π * Real.sqrt (1 - c₁ ^ 2 / T₁ ^ 2) := by
    have := Real.pi_pos; have : 0 < Real.sqrt (1 - c₁ ^ 2 / T₁ ^ 2) := by linarith
    positivity
  unfold kPrime41
  refine ⟨div_nonneg (by nlinarith) hden0.le, ?_⟩
  exact le_divHi piLo_s999_pos (by nlinarith) hnum hden

lemma p0_ok (h : iv.check s = true) (hs : s.ok = true) :
    (iv.p0 s).ok = true ∧ (iv.p0 s).pr.δ = fx P s.dn :=
  ⟨(PSet.piece_ok hs (check_spec h).2.2.2.2.2.2.2.1).2, PSet.piece_δ hs (check_spec h).2.2.2.2.2.2.2.1⟩

/-- **`((T₂ + 2π)/2π)^κ ≤ R2`.** -/
lemma R2_le (h : iv.check s = true) (hs : s.ok = true) :
    0 ≤ ((8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl) + 2 * π) / (2 * π)) ^
        kappa (iv.p0 s).pr.N (fx P s.dn) ∧
      ((8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl) + 2 * π) / (2 * π)) ^
        kappa (iv.p0 s).pr.N (fx P s.dn) ≤ fx P (iv.R2 s) := by
  obtain ⟨hp0, hδ0⟩ := p0_ok h hs
  have hκ := Piece.kappa_mem hp0
  rw [hδ0] at hκ
  obtain ⟨-, hiT2, hlogT2⟩ := T2_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -, -, -, h17, -⟩ := check_spec h
  set T₂ := 8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)
  have hT : 0 < T₂ := by positivity
  have hpi := Real.pi_pos
  have hb1 : 1 ≤ (T₂ + 2 * π) / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨Real.rpow_nonneg (by linarith) _, ?_⟩
  rw [Real.rpow_def_of_pos (by linarith)]
  have hlog0 : 0 ≤ Real.log ((T₂ + 2 * π) / (2 * π)) := Real.log_nonneg hb1
  have hlog : Real.log ((T₂ + 2 * π) / (2 * π)) ≤ fz iv.lR := by
    rw [Real.log_div (by positivity) (by positivity)]
    have e : T₂ + 2 * π = T₂ * (1 + 2 * π / T₂) := by field_simp
    rw [e, Real.log_mul hT.ne' (by positivity), hlogT2]
    have h1 : Real.log (1 + 2 * π / T₂) ≤ 2 * π / T₂ := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 2 * π / T₂) (by positivity); linarith
    have h2 : 2 * π / T₂ ≤ fx P (mulHi P (2 * piHi) iv.iT2) := by
      rw [div_eq_mul_one_div]
      refine le_mulHi (by positivity) (by positivity) ?_ hiT2
      rw [fx_mul_nat]; push_cast; linarith [pi_mem.2]
    have h3 := log8_mem.2
    have h4 := log_two_pi_ge
    unfold Iv.lR
    rw [fz_add, fz_sub, fz_add, fz_natCast, fz_natCast]
    linarith
  have hk : Real.log ((T₂ + 2 * π) / (2 * π)) * kappa (iv.p0 s).pr.N (fx P s.dn) ≤
      fx P (iv.R2Arg s) := by
    calc Real.log ((T₂ + 2 * π) / (2 * π)) * kappa (iv.p0 s).pr.N (fx P s.dn) ≤
          fx P iv.lR.toNat * fx P (iv.p0 s).kh :=
          mul_le_mul (hlog.trans (fz_le_fx_toNat _)) hκ.2.1 hκ.2.2.le (fx_nonneg _ _)
      _ = fx P (iv.p0 s).kh * fx P iv.lR.toNat := by ring
      _ ≤ fx P (iv.R2Arg s) := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have h13' : ((iv.R2Arg s : ℕ) : ℤ) ≤ 2 ^ (P + nsq) := by exact_mod_cast h13
  have := expHi_spec h13'
  rw [fz_natCast] at this
  exact (Real.exp_le_exp.mpr hk).trans this

lemma fz_ex2 (h : iv.check s = true) : fz iv.ex2Arg = 2 * fx P iv.nl - fx P iv.n1 / 2 := by
  unfold Iv.ex2Arg
  rw [fz_sub, ← fx_h1 h, fz_natCast]
  unfold fz fx; push_cast; ring

/-- **`u_B = e^{-L₁/2} Δ ≤ uB`**, and `u_B ≥ 0`. -/
theorem uB_le (h : iv.check s = true) (hs : s.ok = true) :
    0 ≤ Real.exp (-(fx P iv.n1 / 2)) * delta41 (Real.exp (fx P iv.n1)) (1 / 2 + fx P s.dn)
        (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)) (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl))
        (iv.p0 s).pr.N (fx P (iv.p0 s).S) ∧
      Real.exp (-(fx P iv.n1 / 2)) * delta41 (Real.exp (fx P iv.n1)) (1 / 2 + fx P s.dn)
        (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)) (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl))
        (iv.p0 s).pr.N (fx P (iv.p0 s).S) ≤ fx P (iv.uB s) := by
  obtain ⟨hp0, hδ0⟩ := p0_ok h hs
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, h12, -, h14, -⟩ := check_spec h
  obtain ⟨hK0, hK⟩ := kPrime_le h hs
  obtain ⟨hR0, hR⟩ := R2_le h hs
  have hM := Piece.ms_ge hp0
  rw [hδ0] at hM
  have hσ : 1 / 2 + fx P s.dn - 1 / 2 = fx P s.dn := by ring
  unfold delta41
  rw [Real.log_exp, hσ]
  set L₁ := fx P iv.n1 with hL1
  set l := fx P iv.nl with hl
  set δ := fx P s.dn with hδ
  set T₁ := 8 * Real.exp (L₁ / 2 - l) with hT1
  set T₂ := 8 * Real.exp (fx P iv.n2 / 2 - l)
  set K := kPrime41 L₁ (1 / 2 + δ) T₁
  set R := ((T₂ + 2 * π) / (2 * π)) ^ kappa (iv.p0 s).pr.N δ
  set M := mSigma41 (iv.p0 s).pr.N δ (fx P (iv.p0 s).S)
  have hL : 3 ≤ L₁ := by have := fx_mono (P := P) h4; rwa [fx_nat_mul_one] at this
  have hM0 : 0 ≤ M := (show (0 : ℝ) ≤ 16.34 by norm_num).trans (le_max_left _ _)
  have hT1sq : T₁ ^ 2 = 64 * Real.exp (L₁ - 2 * l) := by
    rw [hT1, mul_pow, ← Real.exp_nat_mul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  have hex2 := fz_ex2 h
  rw [← hL1, ← hl] at hex2
  have hq : Real.exp (-(L₁ / 2)) * Real.exp L₁ / T₁ ^ 2 = Real.exp (fz iv.ex2Arg) / 64 := by
    rw [hT1sq, ← Real.exp_add, mul_comm (64 : ℝ), ← div_div, ← Real.exp_sub, hex2]
    congr 2; ring
  have hX : Real.exp (-(L₁ / 2)) / T₁ ^ 2 * (M * Real.exp L₁ ^ (1 / 2 + δ)) =
      M * Real.exp (δ * L₁ + 2 * l - L₁) / 64 := by
    rw [hT1sq, ← Real.exp_mul]
    have : Real.exp (-(L₁ / 2)) / (64 * Real.exp (L₁ - 2 * l)) * Real.exp (L₁ * (1 / 2 + δ)) =
        Real.exp (-(L₁ / 2) + L₁ * (1 / 2 + δ) - (L₁ - 2 * l)) / 64 := by
      rw [Real.exp_sub (-(L₁ / 2) + L₁ * (1 / 2 + δ)) (L₁ - 2 * l), Real.exp_add]; field_simp
    rw [mul_comm M, ← mul_assoc, this]
    have e3 : -(L₁ / 2) + L₁ * (1 / 2 + δ) - (L₁ - 2 * l) = δ * L₁ + 2 * l - L₁ := by ring
    rw [e3]; ring
  have hY : Real.exp (-(L₁ / 2)) / T₁ ^ 2 * (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁) =
      Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64) := by
    rw [← hq]
    have : L₁ ≠ 0 := by linarith
    field_simp
  have hE0 := Real.exp_pos (-(L₁ / 2))
  have hT0 : 0 < T₁ := by positivity
  have e : Real.exp (-(L₁ / 2)) * (32 / (3 * π) + Real.exp 1 * ((1 / 2 + δ) ^ 2 + K) *
        ((1 + L₁) * Real.exp L₁ / T₁ ^ 2) + K / T₁ ^ 2 * R *
        max (M * Real.exp L₁ ^ (1 / 2 + δ)) (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁)) =
      Real.exp (-(L₁ / 2)) * (32 / (3 * π)) +
        Real.exp 1 * ((1 / 2 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (-(L₁ / 2)) * Real.exp L₁ / T₁ ^ 2) +
        K * R * max (Real.exp (-(L₁ / 2)) / T₁ ^ 2 * (M * Real.exp L₁ ^ (1 / 2 + δ)))
          (Real.exp (-(L₁ / 2)) / T₁ ^ 2 * (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁)) := by
    rw [← mul_max_of_nonneg _ _ (by positivity)]
    ring
  rw [e, hq, hX, hY]
  -- the three terms
  have hpi := Real.pi_pos
  have he1 := Real.exp_pos 1
  have hσ2 : (1 / 2 + δ) ^ 2 ≤ fx P (mulHi P s.σn s.σn) := by
    rw [← fx_σn, sq]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have hex2' : Real.exp (fz iv.ex2Arg) ≤ fx P iv.ex2 := expHi_spec h12
  have hn1 : L₁ + 1 ≤ fx P (iv.n1 + one) := by rw [fx_add, fx_one]
  have t1 : Real.exp (-(L₁ / 2)) * (32 / (3 * π)) ≤ fx P (mulHi P c32 (expHi (-(iv.h1 : ℤ)))) := by
    have : Real.exp (-(L₁ / 2)) ≤ fx P (expHi (-(iv.h1 : ℤ))) := by
      have h0 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
      have := expHi_spec (z := -(iv.h1 : ℤ)) (by omega)
      rwa [fz_neg, fz_natCast, fx_h1 h] at this
    rw [mul_comm]
    exact le_mulHi (by positivity) hE0.le c32_ge this
  have t2 : Real.exp 1 * ((1 / 2 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (fz iv.ex2Arg) / 64) ≤
      fx P ((mulHi P (mulHi P eHi (mulHi P s.σn s.σn + iv.kp s)) (mulHi P (iv.n1 + one) iv.ex2) +
        63) / 64) := by
    refine le_trans ?_ (div64_ge _)
    have a1 : Real.exp 1 * ((1 / 2 + δ) ^ 2 + K) ≤ fx P (mulHi P eHi (mulHi P s.σn s.σn + iv.kp s)) :=
      le_mulHi he1.le (by positivity) e_le (by rw [fx_add]; linarith)
    have a2 : (1 + L₁) * Real.exp (fz iv.ex2Arg) ≤ fx P (mulHi P (iv.n1 + one) iv.ex2) :=
      le_mulHi (by linarith) (Real.exp_pos _).le (by linarith) hex2'
    have := le_mulHi (by positivity) (by positivity) a1 a2
    calc Real.exp 1 * ((1 / 2 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (fz iv.ex2Arg) / 64) =
          Real.exp 1 * ((1 / 2 + δ) ^ 2 + K) * ((1 + L₁) * Real.exp (fz iv.ex2Arg)) / 64 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right this (by norm_num)
  have t3 : K * R * max (M * Real.exp (δ * L₁ + 2 * l - L₁) / 64)
      (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) ≤
      fx P ((mulHi P (mulHi P (iv.kp s) (iv.R2 s)) (iv.mx s) + 63) / 64) := by
    refine le_trans ?_ (div64_ge _)
    have hx : M * Real.exp (δ * L₁ + 2 * l - L₁) ≤ fx P (mulHi P (iv.p0 s).ms (expHi (iv.mxArg s))) := by
      refine le_mulHi hM0 (Real.exp_pos _).le hM ((Real.exp_le_exp.mpr ?_).trans (expHi_spec h14))
      unfold Iv.mxArg
      rw [fz_sub, fz_add, fz_natCast, fz_natCast]
      have : δ * L₁ ≤ fx P (mulHi P s.dn iv.n1) :=
        le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
      have e2 : fz (2 * (iv.nl : ℤ)) = 2 * l := by rw [hl]; unfold fz fx; push_cast; ring
      rw [e2]; linarith
    have hy : Real.exp 1 * (L₁ + 1) * Real.exp (fz iv.ex2Arg) ≤
        fx P (mulHi P (mulHi P eHi (iv.n1 + one)) iv.ex2) :=
      le_mulHi (by positivity) (Real.exp_pos _).le
        (le_mulHi he1.le (by linarith) e_le hn1) hex2'
    have hmx : max (M * Real.exp (δ * L₁ + 2 * l - L₁) / 64)
        (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) ≤ fx P (iv.mx s) / 64 := by
      unfold Iv.mx
      rw [fx_max, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 64)]
      refine max_le_max (div_le_div_of_nonneg_right hx (by norm_num)) ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hy (by norm_num)
    have hKR : K * R ≤ fx P (mulHi P (iv.kp s) (iv.R2 s)) := le_mulHi hK0 hR0 hK hR
    have hmx0 : 0 ≤ max (M * Real.exp (δ * L₁ + 2 * l - L₁) / 64)
        (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) :=
      le_max_of_le_right (by positivity)
    calc K * R * max (M * Real.exp (δ * L₁ + 2 * l - L₁) / 64)
          (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) ≤
          fx P (mulHi P (iv.kp s) (iv.R2 s)) * (fx P (iv.mx s) / 64) :=
          mul_le_mul hKR hmx hmx0 (fx_nonneg _ _)
      _ = fx P (mulHi P (iv.kp s) (iv.R2 s)) * fx P (iv.mx s) / 64 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl) (by norm_num)
  have hlast : Real.exp 1 * (1 + 1 / L₁) * L₁ = Real.exp 1 * (L₁ + 1) := by
    have : L₁ ≠ 0 := by linarith
    field_simp
  refine ⟨?_, ?_⟩
  · have : 0 ≤ max (M * Real.exp (δ * L₁ + 2 * l - L₁) / 64)
        (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) :=
      le_max_of_le_right (by positivity)
    have := mul_nonneg (mul_nonneg hK0 hR0) this
    have : 0 ≤ Real.exp 1 * ((1 / 2 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (fz iv.ex2Arg) / 64) := by
      positivity
    positivity
  · unfold Iv.uB
    rw [fx_add, fx_add]
    linarith

/-- `Ā ≤ Ah`, `Ā² ≤ A2`, `log T̄ ≤ lTH`, `log ĀT̄ ∈ [ltL, ltH]`. -/
lemma A_facts (h : iv.check s = true) :
    let A := 1 + (1 / 2 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl))
    let T := 8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)
    1 ≤ A ∧ 0 < T ∧ A ^ 2 ≤ fx P (iv.A2 s) ∧ Real.log T ≤ fz iv.lTH ∧
      fz iv.ltL ≤ Real.log (A * T) ∧ Real.log (A * T) ≤ fz (iv.ltH s) := by
  intro A T
  obtain ⟨-, hiT1, -⟩ := T1_facts h
  obtain ⟨-, -, hlogT⟩ := T2_facts h
  have hσ0 : 0 ≤ 1 / 2 + fx P s.dn := by have := fx_nonneg P s.dn; positivity
  have hq0 : 0 ≤ (1 / 2 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)) := by positivity
  have hq : (1 / 2 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)) ≤
      fx P (mulHi P s.σn iv.iT1) := by
    rw [div_eq_mul_one_div]
    exact le_mulHi hσ0 (by positivity) fx_σn.symm.le hiT1
  have hA1 : 1 ≤ A := by linarith
  have hT : 0 < T := by positivity
  have hAh : A ≤ fx P (iv.Ah s) := by unfold Iv.Ah; rw [fx_add, fx_one]; linarith
  have hl8 := log8_mem
  have hlT : Real.log T = Real.log 8 + fx P iv.a2 := hlogT
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hlogA : Real.log A ≤ fx P (mulHi P s.σn iv.iT1) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < A); linarith
  have e1 : fz iv.lTH = fz l8hi + fx P iv.a2 := by unfold Iv.lTH; rw [fz_add, fz_natCast]
  have e2 : fz (iv.ltH s) = fz iv.lTH + fx P (mulHi P s.σn iv.iT1) := by
    unfold Iv.ltH; rw [fz_add, fz_natCast]
  have e3 : fz iv.ltL = fz l8lo + fx P iv.a2 := by unfold Iv.ltL; rw [fz_add, fz_natCast]
  have hlogAT : Real.log (A * T) = Real.log A + Real.log T :=
    Real.log_mul (by linarith) hT.ne'
  refine ⟨hA1, hT, ?_, by rw [hlT, e1]; linarith [hl8.2], by rw [hlogAT, hlT, e3]; linarith [hl8.1],
    by rw [hlogAT, hlT, e2, e1]; linarith [hl8.2]⟩
  rw [sq]
  exact le_mulHi (by linarith) (by linarith) hAh hAh

/-- **`Σ ≤ sig`**, and `Σ ≥ 0`. -/
theorem pieceSum_le (h : iv.check s = true) (hs : s.ok = true) (hK : ∀ pc ∈ s.ps, pc.ModelOK) :
    0 ≤ pieceSum42 (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
        (1 + (1 / 2 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)))
        (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)) ∧
      pieceSum42 (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
        (1 + (1 / 2 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)))
        (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)) ≤ fx P (iv.sig s) := by
  obtain ⟨hA1, hT, hA2, hlT, hL, hH⟩ := A_facts h
  set A := 1 + (1 / 2 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl))
  set T := 8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)
  obtain ⟨-, -, -, -, -, -, -, -, hmJ, -, -, -, -, -, -, htk, -, hbm, hbm', -⟩ := check_spec h
  set J := s.ps.length
  have hA0 : 0 < A := by linarith
  have hAT : 0 < A * T := mul_pos hA0 hT
  -- the summand
  set hi : ℕ → ℝ := fun j ↦ if j + 1 < J then min (Real.exp (s.bF (j + 1))) (A * T) else A * T
    with hhi_def
  set f : ℕ → ℝ := fun j ↦ if Real.exp (s.bF j) < A * T then
      Real.exp (constC (s.NF j) (fx P s.dn) (s.bF j)) *
        (∫ t in Real.exp (s.bF j)..hi j,
          (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa (s.NF j) (fx P s.dn)) *
          frakM (s.NF j) (fx P s.dn) (s.kF j) (s.SF j) (s.cF j) (s.lamF j) +
        (A ^ 2 - Real.exp (s.bF j) ^ 2 / T ^ 2) / Real.exp (s.bF j) *
          ampA (s.NF j) (fx P s.dn) (Real.exp (s.bF j)) *
          frakE (s.NF j) (s.kF j) (s.SF j) (s.σF j) (s.cF j) (s.lamF j)
    else 0 with hf
  have hsum : pieceSum42 (fx P s.dn) J s.bF s.NF s.SF s.σF s.cF s.lamF s.kF A T =
      ∑ j ∈ Finset.range J, f j := by
    unfold pieceSum42
    rfl
  rw [hsum]
  have hbm_lt : fx P (iv.pm s).b < Real.log (A * T) := by
    refine lt_of_lt_of_le ?_ hL
    rw [← fz_natCast]; unfold fz; gcongr
  have htop_of : ∀ x : ℝ, x < Real.log (A * T) → Real.exp x < A * T := fun x hx ↦ by
    rw [← Real.exp_log hAT]; exact Real.exp_lt_exp.mpr hx
  -- a piece `j ≤ m`, as a term of `Piece.term_le`
  have hpiece : ∀ j, j < J → Real.exp (s.bF j) < A * T → ∀ {I X : ℝ}, 0 ≤ I →
      Real.exp (constC (s.ps.getD j default).pr.N (fx P s.dn) (fx P (s.ps.getD j default).b) +
        fx P (s.ps.getD j default).Sm) * I ≤ X →
      (∫ t in Real.exp (s.bF j)..hi j,
          (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappa (s.NF j) (fx P s.dn)) = I →
      0 ≤ f j ∧ f j ≤ X + fx P (iv.tE s (s.ps.getD j default)) := by
    intro j hjJ hbj I X hI0 hIX hIeq
    obtain ⟨-, hok⟩ := PSet.piece_ok hs hjJ
    have hδj := PSet.piece_δ hs hjJ
    set pc := s.ps.getD j default with hpc
    have key := Piece.term_le hok (hK pc (PSet.getD_mem hjJ)) hT hA2 hlT hbj hI0 (X := X)
      (by rw [hδj]; exact hIX)
    rw [hδj] at key
    have hfj : f j = Real.exp (constC pc.pr.N (fx P s.dn) (fx P pc.b)) * I *
          frakM pc.pr.N (fx P s.dn) pc.k (fx P pc.S) (fx P pc.cn)
            (if pc.k = 0 then 1 else fx P pc.lamn) +
        (A ^ 2 - Real.exp (fx P pc.b) ^ 2 / T ^ 2) / Real.exp (fx P pc.b) *
          ampA pc.pr.N (fx P s.dn) (Real.exp (fx P pc.b)) *
          frakE pc.pr.N pc.k (fx P pc.S)
            (if pc.k = 0 then max (modelSigma pc.pr.N (fx P s.dn)) 1 else fx P pc.sg)
            (fx P pc.cn) (if pc.k = 0 then 1 else fx P pc.lamn) := by
      rw [hf]; simp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbj), hIeq]
      rfl
    have htE : iv.tE s pc = if pc.k = 0 then 0 else
        mulHi P (iv.A2 s - expLo (2 * ((pc.b : ℤ) - iv.lTH))) (expHi (pc.omArg + pc.lE)) := rfl
    rw [hfj, htE]
    exact key
  -- `j < m`
  have h1 : ∀ j < iv.m, 0 ≤ f j ∧
      f j ≤ fx P (iv.tNon s (s.ps.getD j default)) + fx P (iv.tE s (s.ps.getD j default)) := by
    intro j hj
    have hjJ : j < J := by omega
    have hj1 : j + 1 < J := by omega
    obtain ⟨hdn, hok⟩ := PSet.piece_ok hs hjJ
    have hδj := PSet.piece_δ hs hjJ
    obtain ⟨hb', hbb⟩ := PSet.chain_spec s.ps (PSet.ok_spec hs).2.2.2.2.1 j hj1
    set pc := s.ps.getD j default
    have hbj1 : s.bF (j + 1) = fx P pc.b' := by unfold PSet.bF; rw [hb']
    have hle : fx P pc.b' ≤ fx P (iv.pm s).b := by
      rw [hb']; exact fx_mono (PSet.b_mono hs (by omega) hmJ)
    have htop' : Real.exp (fx P pc.b') ≤ A * T := (htop_of _ (by linarith)).le
    have hbj : Real.exp (s.bF j) < A * T := htop_of _ (by
      unfold PSet.bF; have := fx_mono (P := P) hbb.le; linarith)
    have key := Piece.nonTop_le hok hbb hA0 hT hA2 hlT htop'
    rw [hδj] at key
    refine hpiece j hjJ hbj key.1 key.2 ?_
    simp only [hhi_def]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj1), hbj1, min_eq_left htop']
    rfl
  -- `j = m`
  have h2 : 0 ≤ f iv.m ∧ f iv.m ≤ fx P (iv.tTop s) + fx P (iv.tE s (iv.pm s)) := by
    obtain ⟨hdn, hok⟩ := PSet.piece_ok hs hmJ
    have hδm := PSet.piece_δ hs hmJ
    have hbj : Real.exp (s.bF iv.m) < A * T := htop_of _ hbm_lt
    have hhi : hi iv.m = A * T := by
      simp only [hhi_def]
      split_ifs with hm1
      · refine min_eq_right ?_
        rcases hbm' with e | e
        · omega
        · have hb' := (PSet.chain_spec s.ps (PSet.ok_spec hs).2.2.2.2.1 iv.m hm1).1
          unfold PSet.bF
          rw [← hb', ← Real.exp_log hAT]
          apply Real.exp_le_exp.mpr
          refine hH.trans ?_
          rw [← fz_natCast]; exact fz_mono e
      · rfl
    have key := Piece.top_le hok hA0 hT hA2 hL hH hbm htk
    rw [hδm] at key
    exact hpiece iv.m hmJ hbj key.1 key.2 (by rw [hhi]; rfl)
  -- `j > m`
  have h3 : ∀ j, iv.m < j → j < J → f j = 0 := by
    intro j hj hjJ
    rw [hf]; simp only
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rcases hbm' with e | e
    · omega
    · have hb' := (PSet.chain_spec s.ps (PSet.ok_spec hs).2.2.2.2.1 iv.m (by omega)).1
      have hmono := PSet.b_mono hs (show iv.m + 1 ≤ j by omega) hjJ
      rw [not_lt, ← Real.exp_log hAT]
      apply Real.exp_le_exp.mpr
      refine hH.trans ?_
      unfold PSet.bF
      rw [← fz_natCast]
      refine fz_mono (e.trans ?_)
      unfold Iv.pm
      rw [hb']; exact_mod_cast hmono
  refine ⟨Finset.sum_nonneg fun j hj ↦ ?_, ?_⟩
  · have hj := Finset.mem_range.mp hj
    rcases lt_trichotomy j iv.m with hjm | rfl | hjm
    · exact (h1 j hjm).1
    · exact h2.1
    · exact (h3 j hjm hj).ge
  · refine (sum_le_split hmJ (fun j hj ↦ (h1 j hj).2) h2.2 h3).trans (le_of_eq ?_)
    unfold Iv.sig
    rw [fx_add, fx_add, fx_sumBelow]
    simp only [fx_add, Finset.sum_add_distrib]
    ring

/-- **`u_C ≤ uC`**, and `u_C ≥ 0`. -/
theorem uC_le (h : iv.check s = true) (hs : s.ok = true) (hK : ∀ pc ∈ s.ps, pc.ModelOK) :
    let σ := 1 / 2 + fx P s.dn
    let T₁ := 8 * Real.exp (fx P iv.n1 / 2 - fx P iv.nl)
    0 ≤ Real.exp (fx P s.dn * fx P iv.n2) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁) (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl))) ∧
      Real.exp (fx P s.dn * fx P iv.n2) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁) (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl))) ≤
        fx P (iv.uC s) := by
  intro σ T₁
  obtain ⟨hS0, hS⟩ := pieceSum_le h hs hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := check_spec h
  obtain ⟨hdn0, hdn, -, -, -, -, hrr, hla⟩ := PSet.ok_spec hs
  obtain ⟨-, -, hT10⟩ := T1_facts h
  have hδ0 : 0 ≤ fx P s.dn := fx_nonneg _ _
  have hδ : fx P s.dn ≤ 1 / 4 := by
    have := fx_mono (P := P) hdn; refine this.trans (le_of_eq ?_); unfold fx; norm_num
  have hσ : σ = fx P s.σn := fx_σn.symm
  have hσdef : σ = 1 / 2 + fx P s.dn := rfl
  have hσ0 : 0 < σ := by rw [hσdef]; positivity
  have hσ1 : σ ≤ 1 := by rw [hσdef]; linarith
  have he2 := e2_mem
  have he20 : 0 < Real.exp 2 := Real.exp_pos 2
  -- `arsinh(e²/σ) ≤ la`
  have hx : Real.exp 2 / σ ≤ fx P s.xa :=
    le_divHi (by unfold PSet.σn; positivity) he20.le he2.2 hσ.ge
  have hx0 : 0 ≤ Real.exp 2 / σ := by positivity
  have hsq : Real.sqrt (1 + (Real.exp 2 / σ) ^ 2) ≤ fx P s.rr := by
    rw [Real.sqrt_le_left (fx_nonneg _ _)]
    have h1 : 1 + fx P s.xa ^ 2 ≤ fx P s.rr ^ 2 := by
      unfold fx
      rw [div_pow, div_pow, ← sub_nonneg]
      have : ((s.xa * s.xa + 2 ^ (2 * P) : ℕ) : ℝ) ≤ ((s.rr * s.rr : ℕ) : ℝ) := by exact_mod_cast hrr
      push_cast at this
      have e : (s.rr : ℝ) ^ 2 / (2 ^ P) ^ 2 - (1 + (s.xa : ℝ) ^ 2 / (2 ^ P) ^ 2) =
          ((s.rr : ℝ) * s.rr - (s.xa * s.xa + 2 ^ (2 * P))) / (2 ^ P) ^ 2 := by
        rw [pow_mul]; field_simp; ring
      rw [e]
      exact div_nonneg (by linarith) (by positivity)
    have h2 : (Real.exp 2 / σ) ^ 2 ≤ fx P s.xa ^ 2 := pow_le_pow_left₀ hx0 hx 2
    linarith
  have hash : Real.arsinh (Real.exp 2 / σ) ≤ fz s.la := by
    unfold Real.arsinh
    have hpos : 0 < Real.exp 2 / σ + Real.sqrt (1 + (Real.exp 2 / σ) ^ 2) := by positivity
    rw [Real.log_le_iff_le_exp hpos]
    refine le_trans ?_ (logLe_spec hla)
    rw [fx_add]; linarith
  have hash0 : 0 ≤ Real.arsinh (Real.exp 2 / σ) := Real.arsinh_nonneg_iff.mpr hx0
  -- the small term
  have hT1 : 0 < T₁ := by positivity
  have hT2 : Real.exp 20 ≤ T₁ ^ 2 := by
    have : Real.exp 20 = Real.exp 10 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le hT10 2
  have hsm : Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) ≤ Real.exp 2 + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsmall : 16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 ≤
      fx P (mulHi P (mulHi P z0 (mulHi P e2hi (e2hi + one))) (expHi (-((20 * one : ℕ) : ℤ)))) := by
    have h20 : Real.exp (-20) ≤ fx P (expHi (-((20 * one : ℕ) : ℤ))) := by
      have h0 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
      have := expHi_spec (z := -((20 * one : ℕ) : ℤ)) (by omega)
      rwa [fz_neg, fz_natCast, fx_nat_mul_one, Nat.cast_ofNat] at this
    have hiT : 1 / T₁ ^ 2 ≤ Real.exp (-20) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) hT2
    have a1 : Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) ≤ fx P (mulHi P e2hi (e2hi + one)) :=
      le_mulHi he20.le (Real.sqrt_nonneg _) he2.2 (by rw [fx_add, fx_one]; linarith)
    have a2 : 16.34 * (Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2)) ≤
        fx P (mulHi P z0 (mulHi P e2hi (e2hi + one))) :=
      le_mulHi (by norm_num) (by positivity) z0_ge a1
    calc 16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 =
          16.34 * (Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2)) * (1 / T₁ ^ 2) := by ring
      _ ≤ _ := le_mulHi (by positivity) (by positivity) a2 (hiT.trans h20)
  have hV : 16.34 * Real.arsinh (Real.exp 2 / σ) +
      16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
      pieceSum42 (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁) (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)) ≤
      fx P (s.ash + iv.sig s) := by
    have a1 : 16.34 * Real.arsinh (Real.exp 2 / σ) ≤ fx P (mulHi P z0 s.la.toNat) :=
      le_mulHi (by norm_num) hash0 z0_ge (hash.trans (fz_le_fx_toNat _))
    unfold PSet.ash
    rw [fx_add, fx_add]
    linarith
  have hV0 : 0 ≤ 16.34 * Real.arsinh (Real.exp 2 / σ) +
      16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
      pieceSum42 (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁) (8 * Real.exp (fx P iv.n2 / 2 - fx P iv.nl)) := by
    have : 0 ≤ 16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 := by positivity
    have : 0 ≤ 16.34 * Real.arsinh (Real.exp 2 / σ) := by positivity
    linarith
  have hpi := Real.pi_pos
  have hD : Real.exp (fx P s.dn * fx P iv.n2) ≤ fx P (expHi (mulHi P s.dn iv.n2)) := by
    have h15' : ((mulHi P s.dn iv.n2 : ℕ) : ℤ) ≤ 2 ^ (P + nsq) := by exact_mod_cast h15
    refine le_trans (Real.exp_le_exp.mpr ?_) (expHi_spec h15')
    rw [fz_natCast]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  have hDp : Real.exp (fx P s.dn * fx P iv.n2) / π ≤ fx P (mulHi P (expHi (mulHi P s.dn iv.n2)) ipiH) := by
    rw [div_eq_mul_one_div]
    exact le_mulHi (Real.exp_pos _).le (by positivity) hD ipiH_ge
  refine ⟨by positivity, ?_⟩
  exact le_mulHi (by positivity) hV0 hDp hV

/-- **`G ≤ c L₁/log L₁`**: the argument of the logarithm in `G` (Lemma 4.4) is positive and at most
`exp(c L₁/log L₁)`. -/
theorem G_le (h : iv.check s = true) (hs : s.ok = true) (hK : ∀ pc ∈ s.ps, pc.ModelOK) {c : ℝ}
    (hc : fx P iv.cn ≤ c) :
    let L₁ := fx P iv.n1
    let L₂ := fx P iv.n2
    let l := fx P iv.nl
    let δ := fx P s.dn
    let σ := 1 / 2 + δ
    let T₁ := 8 * Real.exp (L₁ / 2 - l)
    let T₂ := 8 * Real.exp (L₂ / 2 - l)
    Real.log (Real.exp l / 6 * (1 + eta41 L₁ T₁) +
      Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) +
      Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
          (1 + σ / T₁) T₂)) ≤ c * (L₁ / Real.log L₁) := by
  intro L₁ L₂ l δ σ T₁ T₂
  obtain ⟨hA0, hA⟩ := uA_le h
  obtain ⟨hB0, hB⟩ := uB_le h hs
  obtain ⟨hC0, hC⟩ := uC_le h hs hK
  obtain ⟨-, -, -, h4, -, -, -, -, -, h10, -, -, -, -, -, -, -, -, -, h20⟩ := check_spec h
  have hL : 3 ≤ L₁ := by have := fx_mono (P := P) h4; rwa [fx_nat_mul_one] at this
  have hlogL : 0 < Real.log L₁ := Real.log_pos (by linarith)
  have hlL : Real.log L₁ ≤ fx P iv.lL := by
    have := logLe_spec h10
    rw [fz_natCast] at this
    rw [Real.log_le_iff_le_exp (by linarith)]; exact this
  set U := Real.exp l / 6 * (1 + eta41 L₁ T₁) +
      Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) +
      Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
          (1 + σ / T₁) T₂) with hU
  have hδL : δ * L₂ = fx P s.dn * fx P iv.n2 := rfl
  have hU0 : 0 < U := by
    have : 0 ≤ Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
          (1 + σ / T₁) T₂) := hC0
    have : 0 ≤ Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) := hB0
    have : 0 < Real.exp l / 6 * (1 + eta41 L₁ T₁) := hA0
    linarith
  have hUle : U ≤ fx P (iv.U s) := by
    have hB' : Real.exp (-(L₁ / 2)) * delta41 (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) ≤
        fx P (iv.uB s) := hB
    have hC' : Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42 δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
          (1 + σ / T₁) T₂) ≤ fx P (iv.uC s) := hC
    have hA' : Real.exp l / 6 * (1 + eta41 L₁ T₁) ≤ fx P iv.uA := hA
    unfold Iv.U
    rw [fx_add, fx_add]
    linarith
  have hLam : fx P iv.Lam ≤ c * (L₁ / Real.log L₁) := by
    unfold Iv.Lam
    have h1 : fx P (divLo P iv.n1 iv.lL) ≤ L₁ / Real.log L₁ := divLo_le le_rfl hlL hlogL
    have h2 := mulLo_le (P := P) hc h1
    exact h2
  calc Real.log U ≤ Real.log (Real.exp (fx P iv.Lam)) := by
        apply Real.log_le_log hU0
        refine hUle.trans ((fx_mono h20).trans ?_)
        have := expLo_spec (iv.Lam : ℤ)
        rwa [fz_natCast] at this
    _ = fx P iv.Lam := Real.log_exp _
    _ ≤ c * (L₁ / Real.log L₁) := hLam

end Iv

lemma fx_lt_fx {a b : ℕ} (h : a < b) : fx P a < fx P b := by
  unfold fx; gcongr

lemma div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have h := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
  have he : 1 < Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  simp only at h
  rw [div_le_div_iff₀ hla hlb]
  rw [div_le_div_iff₀ (by linarith) ha0] at h
  linarith

namespace Iv

variable {s : PSet} {iv : Iv}

/-- **`|M(x)| ≤ √x exp(c log x/log log x)`** for `L₁ ≤ log x ≤ L₂`, from Lemma 4.4 (and Lemma 3.4 (i)
for the hypothesis on `σ̃`). -/
theorem mertens_le (hG : lemma_4_4) (hσ : lemma_3_4_i) (hRH : RiemannHypothesis)
    (hs : s.ok = true) (hS : ∀ pc ∈ s.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S)
    (hK : ∀ pc ∈ s.ps, pc.ModelOK)
    (h : iv.check s = true) {c : ℝ} (hc : fx P iv.cn ≤ c) (hc0 : 0 ≤ c)
    {x : ℝ} (hx1 : fx P iv.n1 ≤ Real.log x) (hx2 : Real.log x ≤ fx P iv.n2) :
    |mertens x| ≤ bound c x := by
  obtain ⟨hdn0, hdn, hJ, hb0, -, -, -, -⟩ := PSet.ok_spec hs
  obtain ⟨-, -, h3, h4, -, -, -, hj0, -⟩ := check_spec h
  obtain ⟨-, -, hT10⟩ := T1_facts h
  have hL : 3 ≤ fx P iv.n1 := by have := fx_mono (P := P) h4; rwa [fx_nat_mul_one] at this
  have he3 : Real.exp 1 < 3 := (Real.exp_one_lt_d9).trans (by norm_num)
  have hadm : Admissible42 (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF := by
    refine ⟨fx_pos hdn0, ?_, hJ, ?_, fun j hj ↦ fx_lt_fx (PSet.b_lt hs hj), fun j hj ↦ ?_⟩
    · have := fx_mono (P := P) hdn; refine this.trans (le_of_eq ?_); unfold fx; norm_num
    · have e : s.ps.getD 0 default = s.ps.headD default := by cases s.ps <;> rfl
      unfold PSet.bF; rw [e, hb0, fx_nat_mul_one]; norm_num
    · obtain ⟨-, hok⟩ := PSet.piece_ok hs hj
      have hpr := (Piece.ok_spec hok).1
      have hN := Pair.one_lt_N hpr
      have hδj := PSet.piece_δ hs hj
      have hKj := hK _ (PSet.getD_mem hj)
      refine ⟨hN, fun θ ↦ ?_, ?_, fun μ ↦ ?_, fx_nonneg _ _, ?_, fun hk ↦ ?_⟩
      · have := hS _ (PSet.getD_mem hj) θ
        rw [hδj] at this; exact this
      · unfold PSet.σF
        split_ifs with hk
        · exact lt_max_of_lt_right one_pos
        · obtain ⟨-, -, hsg, -⟩ := Piece.mOk_spec hok hk
          exact fx_pos (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hsg; simp [mulLo] at hsg)
      · have h1 := (hσ (s.NF j) (fx P s.dn) hN (fx_pos hdn0)).2 μ
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have h0 : 0 ≤ modelSigma (s.NF j) (fx P s.dn) :=
          Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        have hle : modelSigma (s.NF j) (fx P s.dn) ≤ s.σF j := by
          unfold PSet.σF
          split_ifs with hk
          · exact le_max_left _ _
          · have := (hKj hk).2.2.2.2
            unfold PSet.NF
            rw [← hδj]; exact this
        have h2 : modelSigma (s.NF j) (fx P s.dn) ^ 2 ≤ s.σF j ^ 2 := pow_le_pow_left₀ h0 hle 2
        have := sq_nonneg μ
        nlinarith
      · unfold PSet.lamF
        split_ifs with hk
        · exact one_pos
        · exact fx_pos (Piece.mOk_spec hok hk).1
      · have hk' : (s.ps.getD j default).k ≠ 0 := by unfold PSet.kF at hk; omega
        obtain ⟨-, hkh, -⟩ := Piece.mOk_spec hok hk'
        have hκ := Piece.kappa_mem hok
        unfold PSet.NF
        rw [← hδj]
        have : fx P (s.ps.getD j default).kh < 1 := by
          have := fx_lt_fx hkh; rwa [fx_one] at this
        linarith [hκ.2.1]
  have hG' := hG hRH (fx P iv.n1) (fx P iv.n2) (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF
    s.cF s.lamF s.kF iv.j0 (fx P iv.nl) (by linarith) (fx_lt_fx h3) hadm hj0
    hT10
  have key := (hG' x hx1 hx2).1
  have hGle := G_le h hs hK hc
  unfold bound
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
  refine le_trans hGle ?_
  exact mul_le_mul_of_nonneg_left (div_log_mono (by linarith) hx1) hc0

end Iv

/-! ### Chains of intervals -/

/-- Consecutive intervals overlap: `L₁` of the next is at most `L₂` of the previous. -/
def chainOkL : List (PSet × Iv) → Bool
  | a :: b :: rest => b.2.n1 ≤ a.2.n2 && chainOkL (b :: rest)
  | _ => true

/-- A chain of intervals covers `[L₁ of the first, L₂ of the last]`. -/
lemma cover : ∀ (L : List (PSet × Iv)) (y : ℝ), chainOkL L = true → L ≠ [] →
    (∀ p ∈ L.head?, fx P p.2.n1 ≤ y) → (∀ p ∈ L.getLast?, y ≤ fx P p.2.n2) →
    ∃ p ∈ L, fx P p.2.n1 ≤ y ∧ y ≤ fx P p.2.n2
  | [], _, _, hne, _, _ => absurd rfl hne
  | [a], y, _, _, h1, h2 => ⟨a, List.mem_singleton_self a, h1 a rfl, h2 a rfl⟩
  | a :: b :: rest, y, hc, _, h1, h2 => by
    simp only [chainOkL, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_or_gt y (fx P a.2.n2) with hy | hy
    · exact ⟨a, List.mem_cons_self .., h1 a rfl, hy⟩
    · obtain ⟨p, hp, hp1, hp2⟩ := cover (b :: rest) y hc.2 (List.cons_ne_nil _ _)
        (fun p hp ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp; exact (fx_mono hc.1).trans hy.le)
        (fun p hp ↦ h2 p (by simpa [List.getLast?_cons_cons] using hp))
      exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩

lemma opt_all {α : Type*} {f : α → Bool} {o : Option α} (h : o.all f = true) :
    ∀ a ∈ o, f a = true := by
  cases o <;> simp_all

/-- If every piece of every set of `L` has `k = 0`, the hypothesis `ModelOK` of `chain_bound` holds
(trivially). -/
lemma modelOK_of_kZero {L : List (PSet × Iv)} (h : L.all (fun p ↦ p.1.ps.all (·.k == 0)) = true) :
    ∀ p ∈ L, ∀ pc ∈ p.1.ps, pc.ModelOK := by
  intro p hp pc hpc hk
  have := List.all_eq_true.mp (List.all_eq_true.mp h p hp) pc hpc
  exact absurd (beq_iff_eq.mp this) hk

/-- **The bound on a chain.** If every interval of a chain passes its check (with sets that pass
theirs, bounds `S ≥ max X`, and the model bounds of the pieces with `k_j ≥ 1`), with constants
`cn ≤ c`, then (1.4) holds with `c` for `L₁ ≤ log x ≤ L₂` of the chain. -/
theorem chain_bound (hG : lemma_4_4) (hσ : lemma_3_4_i) (hRH : RiemannHypothesis)
    (L : List (PSet × Iv)) (hL : ∀ p ∈ L, p.1.ok = true ∧
      (∀ pc ∈ p.1.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true)
    (hK : ∀ p ∈ L, ∀ pc ∈ p.1.ps, pc.ModelOK)
    (hch : chainOkL L = true) (hne : L ≠ []) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ p ∈ L, fx P p.2.cn ≤ c) {x : ℝ}
    (h1 : ∀ p ∈ L.head?, fx P p.2.n1 ≤ Real.log x) (h2 : ∀ p ∈ L.getLast?, Real.log x ≤ fx P p.2.n2) :
    |mertens x| ≤ bound c x := by
  obtain ⟨p, hp, hp1, hp2⟩ := cover L (Real.log x) hch hne h1 h2
  obtain ⟨hs, hS, hiv⟩ := hL p hp
  exact Iv.mertens_le hG hσ hRH hs hS (hK p hp) hiv (hc p hp) hc0 hp1 hp2

end MertensNote.GBound
