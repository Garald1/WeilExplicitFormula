/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.GSoundQK
import MertensNote.Numerics.GInterval

/-!
# Soundness of the check of `G` under QRH: an interval

As `GIntervalL.lean` (RH), for `IvQ`: with `σ = 7/8 + δ`, `T_i = 8e^{L_i/8 - l}` and
`Δ₁ = e^{-7L₁/8} Δ`, `u_A ≤ e^{l} uAY` (`uA_le`), `u_B` is at most three terms (`uB_le`), and
`u_C` at most the terms of `ash` and of `Σ` (`uC_le`, with `pieceSum_le`); then `G ≤ c L₁/log L₁`
(`G_le`) and `|M(x)| ≤ x^{7/8} exp(c log x/log log x)` on `[L₁, L₂]` (`mertens_le`, from
`lemma_4_4_qrh`). `chain_bound` covers a chain of intervals.
-/

namespace MertensNote.GBoundQ

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.GBound MertensNote.GBoundL
  MertensNote.QRHNum Real

/-! ### The data of a set, as functions of `j` -/

namespace PSetQ

variable (s : PSetQ)

noncomputable def bF (j : ℕ) : ℝ := fx P (s.ps.getD j default).b
noncomputable def NF (j : ℕ) : ℝ := (s.ps.getD j default).pr.N
noncomputable def SF (j : ℕ) : ℝ := fx P (s.ps.getD j default).S
noncomputable def σF (j : ℕ) : ℝ := if (s.ps.getD j default).k = 0 then
  max (modelSigmaQ (s.NF j) (fx P s.dn)) 1 else fx P (s.ps.getD j default).sg
noncomputable def cF (j : ℕ) : ℝ := fx P (s.ps.getD j default).cn
noncomputable def lamF (j : ℕ) : ℝ := if (s.ps.getD j default).k = 0 then 1 else
  fx P (s.ps.getD j default).lamn
def kF (j : ℕ) : ℕ := (s.ps.getD j default).k

variable {s}

lemma ok_spec (h : s.ok = true) :
    0 < s.dn ∧ s.dn ≤ 2 ^ (P - 4) ∧ 0 < s.ps.length ∧ (s.ps.headD default).b = 2 * one ∧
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

lemma chain_spec : ∀ (ps : List PieceQ), chainOk ps = true → ∀ j, j + 1 < ps.length →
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

lemma fx_σn : fx P s.σn = 7 / 8 + fx P s.dn := by
  unfold σn; rw [fx_add]; congr 1; unfold fx; norm_num

end PSetQ

/-! ### Sums over lists -/

lemma rsum_map_range (F : ℕ → ℤ × ℕ) : ∀ n,
    rsum ((List.range n).map F) = ∑ j ∈ Finset.range n, Real.exp (fz (F j).1) * fx P (F j).2
  | 0 => by simp [rsum]
  | n + 1 => by
    rw [List.range_succ, List.map_append, rsum_append, rsum_map_range F n, Finset.sum_range_succ]
    simp [rsum]

/-- The real value of an optional term. -/
noncomputable def oval : Option (ℤ × ℕ) → ℝ
  | none => 0
  | some t => Real.exp (fz t.1) * fx P t.2

lemma rsum_filterMap_range (G : ℕ → Option (ℤ × ℕ)) : ∀ n,
    rsum ((List.range n).filterMap G) = ∑ j ∈ Finset.range n, oval (G j)
  | 0 => by simp [rsum]
  | n + 1 => by
    rw [List.range_succ, List.filterMap_append, rsum_append, rsum_filterMap_range G n,
      Finset.sum_range_succ]
    congr 1
    cases hG : G n with
    | none => simp [List.filterMap, hG, rsum, oval]
    | some t => simp [List.filterMap, hG, rsum, oval]

/-- Shifting and scaling a list of terms. -/
lemma rsum_scale (a b : ℤ) (c : ℕ) (ts : List (ℤ × ℕ)) :
    Real.exp (fz a - fz b) * fx P c * rsum ts ≤
      rsum (ts.map fun t ↦ (a + t.1 - b, mulHi P c t.2)) := by
  induction ts with
  | nil => simp [rsum]
  | cons t ts ih =>
    rw [List.map_cons, rsum_cons, rsum_cons, mul_add]
    refine add_le_add ?_ ih
    simp only
    rw [fz_sub, fz_add]
    have := le_mulHi (P := P) (fx_nonneg P c) (fx_nonneg P t.2) (le_refl (fx P c)) le_rfl
    calc Real.exp (fz a - fz b) * fx P c * (Real.exp (fz t.1) * fx P t.2)
        = Real.exp (fz a + fz t.1 - fz b) * (fx P c * fx P t.2) := by
          rw [show fz a + fz t.1 - fz b = (fz a - fz b) + fz t.1 by ring, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-! ### An interval -/

namespace IvQ

variable {s : PSetQ} {iv : IvQ}

lemma check_spec (h : iv.check s = true) :
    iv.n1 % 8 = 0 ∧ iv.n2 % 8 = 0 ∧ iv.n1 < iv.n2 ∧ 16 * one ≤ iv.n1 ∧
      iv.nl + 10 * one ≤ iv.h1 + l8lo.toNat ∧ 0 ≤ l8lo ∧ iv.nl ≤ iv.h1 ∧
      iv.j0 < s.ps.length ∧ iv.m < s.ps.length ∧ logUp iv.n1 iv.lL = true ∧ 0 < iv.lL ∧
      rangeOk [iv.etaArg] = true ∧ 0 ≤ iv.lR ∧ ((iv.pm s).b : ℤ) < iv.ltL ∧
      (iv.m + 1 = s.ps.length ∨ iv.ltH s ≤ ((iv.pm s).b' : ℤ)) ∧
      rangeOk ((iv.terms s).map (·.1)) = true ∧ scSum (iv.terms s) ≤ one := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

lemma fx_h1 (h : iv.check s = true) : fx P iv.h1 = fx P iv.n1 / 8 := by
  obtain ⟨he, -⟩ := check_spec h
  unfold IvQ.h1
  have : iv.n1 = 8 * (iv.n1 / 8) := by omega
  conv_rhs => rw [this]
  rw [fx_mul_nat]; push_cast; ring

lemma fx_a1 (h : iv.check s = true) : fx P iv.a1 = fx P iv.n1 / 8 - fx P iv.nl := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := check_spec h
  unfold IvQ.a1
  rw [fx_sub_of_le h7, fx_h1 h]

lemma fx_a2 (h : iv.check s = true) : fx P iv.a2 = fx P iv.n2 / 8 - fx P iv.nl := by
  obtain ⟨-, he2, h3, -, -, -, h7, -⟩ := check_spec h
  unfold IvQ.a2 IvQ.h2
  unfold IvQ.h1 at h7
  rw [fx_sub_of_le (by omega)]
  have : iv.n2 = 8 * (iv.n2 / 8) := by omega
  conv_rhs => rw [this]
  rw [fx_mul_nat]; push_cast; ring

lemma T1_facts (h : iv.check s = true) :
    8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl) = 8 * Real.exp (fx P iv.a1) ∧
      1 / (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)) ≤ fx P iv.iT1 ∧
      Real.exp 10 ≤ 8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl) := by
  have ha := fx_a1 h
  refine ⟨by rw [ha], by rw [← ha]; exact GBound.Iv.inv_T_le _, ?_⟩
  obtain ⟨-, -, -, -, h5, h6, h7, -⟩ := check_spec h
  rw [← ha, show (8 : ℝ) = Real.exp (Real.log 8) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : fz l8lo ≤ Real.log 8 := log8_mem.1
  have h2 : (10 : ℝ) ≤ fz l8lo + fx P iv.a1 := by
    rw [← fx_toNat h6]
    unfold IvQ.a1
    rw [fx_sub_of_le h7]
    have : fx P (iv.nl + 10 * one) ≤ fx P (iv.h1 + l8lo.toNat) := fx_mono h5
    rw [fx_add, fx_add, fx_nat_mul_one] at this
    push_cast at this
    linarith
  linarith

lemma T2_facts (h : iv.check s = true) :
    8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl) = 8 * Real.exp (fx P iv.a2) ∧
      1 / (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)) ≤ fx P iv.iT2 ∧
      Real.log (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)) = Real.log 8 + fx P iv.a2 := by
  have ha := fx_a2 h
  refine ⟨by rw [ha], by rw [← ha]; exact GBound.Iv.inv_T_le _, ?_⟩
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, ha]

/-- `log L₁ ≤ lL`, `log(L₁ + 1) ≤ lL1`, `L₁ ≥ 16`. -/
lemma L_facts (h : iv.check s = true) :
    16 ≤ fx P iv.n1 ∧ Real.log (fx P iv.n1) ≤ fx P iv.lL ∧ Real.log (fx P iv.n1 + 1) ≤ fz iv.lL1 := by
  obtain ⟨-, -, -, h4, h5, h6, h7, -, -, h10, -⟩ := check_spec h
  have hL16 : 16 ≤ fx P iv.n1 := by
    have := fx_mono (P := P) h4; rwa [fx_nat_mul_one] at this
  have hlog : Real.log (fx P iv.n1) ≤ fx P iv.lL := by
    rw [Real.log_le_iff_le_exp (by linarith), ← fz_natCast]; exact logUp_spec h10
  refine ⟨hL16, hlog, ?_⟩
  have hn0 : 0 < iv.n1 := lt_of_lt_of_le (by positivity) h4
  have hi : 1 / fx P iv.n1 ≤ fx P (divHi P one iv.n1) :=
    le_divHi hn0 zero_le_one (by rw [fx_one]) le_rfl
  have hL0 : 0 < fx P iv.n1 := by linarith
  have e : Real.log (fx P iv.n1 + 1) = Real.log (fx P iv.n1) + Real.log (1 + 1 / fx P iv.n1) := by
    rw [← Real.log_mul hL0.ne' (by positivity)]; congr 1; field_simp
  have hl1 : Real.log (1 + 1 / fx P iv.n1) ≤ 1 / fx P iv.n1 := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / fx P iv.n1) (by positivity); linarith
  unfold IvQ.lL1
  rw [fz_add, fz_natCast, fz_natCast, e]
  linarith

/-- **`u_A ≤ e^{l} uAY`.** -/
theorem uA_le (h : iv.check s = true) :
    0 < Real.exp (fx P iv.nl) / 6 *
        (1 + eta41 (fx P iv.n1) (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl))) ∧
      Real.exp (fx P iv.nl) / 6 *
        (1 + eta41 (fx P iv.n1) (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl))) ≤
        Real.exp (fz (iv.nl : ℤ)) * fx P iv.uAY := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, -, -, h12, -⟩ := check_spec h
  obtain ⟨hT1, -, hT10⟩ := T1_facts h
  obtain ⟨hL16, hlL, hlL1⟩ := L_facts h
  set T₁ := 8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl) with hT1def
  set L₁ := fx P iv.n1 with hL1
  have hT : 0 < T₁ := by positivity
  have hc1 : 1 + 1 / L₁ ≤ 2 := by
    have : 1 / L₁ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hc1' : 0 < 1 + 1 / L₁ := by positivity
  have hTe : 100 ≤ T₁ := le_trans GBound.Iv.exp_ten_ge hT10
  have hlog0 : 0 ≤ Real.log (2 * T₁ / (1 + 1 / L₁)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hc1']; linarith
  -- `log(2T₁/(1 + 1/L₁)) ≤ log 16 + a₁ ≤ L₁`
  have ha1 := fx_a1 h
  have hlog : Real.log (2 * T₁ / (1 + 1 / L₁)) ≤ L₁ := by
    have h1 : Real.log (2 * T₁ / (1 + 1 / L₁)) ≤ Real.log (2 * T₁) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hc1']
      have : 0 < 2 * T₁ := by positivity
      have : 0 ≤ 1 / L₁ := by positivity
      nlinarith
    have h2 : Real.log (2 * T₁) = Real.log 16 + fx P iv.a1 := by
      rw [hT1, ← mul_assoc, show (2 : ℝ) * 8 = 16 by norm_num,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h3 : Real.log 16 < 2.8 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_two_lt_d9]
    have h4 : fx P iv.a1 ≤ L₁ / 8 := by rw [ha1]; linarith [fx_nonneg P iv.nl]
    linarith
  have heta : eta41 L₁ T₁ = (L₁ + 1) * Real.log (2 * T₁ / (1 + 1 / L₁)) * (1 / T₁) * (1 / π) := by
    unfold eta41
    have : L₁ ≠ 0 := by linarith
    field_simp
  have heta0 : 0 ≤ eta41 L₁ T₁ := by
    rw [heta]; have := Real.pi_pos; positivity
  -- `η ≤ e^{etaArg}`
  have hetaE : eta41 L₁ T₁ ≤ Real.exp (fz iv.etaArg) := by
    rw [heta]
    have hpi := Real.pi_pos
    have hlog8 := log8_mem.1
    have hlpi : fz lpilo ≤ Real.log π := consts.2.2.1
    have e1 : (L₁ + 1) * Real.log (2 * T₁ / (1 + 1 / L₁)) * (1 / T₁) * (1 / π) ≤
        Real.exp (Real.log (L₁ + 1) + Real.log L₁ - fx P iv.a1 - Real.log 8 - Real.log π) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (by linarith),
        Real.exp_log (by linarith), Real.exp_log (by norm_num), Real.exp_log hpi]
      have hT1' : T₁ = 8 * Real.exp (fx P iv.a1) := by rw [hT1def, ha1]
      rw [hT1']
      have : (L₁ + 1) * Real.log (2 * (8 * Real.exp (fx P iv.a1)) / (1 + 1 / L₁)) ≤ (L₁ + 1) * L₁ := by
        rw [← hT1']; exact mul_le_mul_of_nonneg_left hlog (by linarith)
      have he := Real.exp_pos (fx P iv.a1)
      calc (L₁ + 1) * Real.log (2 * (8 * Real.exp (fx P iv.a1)) / (1 + 1 / L₁)) *
            (1 / (8 * Real.exp (fx P iv.a1))) * (1 / π)
          = (L₁ + 1) * Real.log (2 * (8 * Real.exp (fx P iv.a1)) / (1 + 1 / L₁)) /
              (8 * Real.exp (fx P iv.a1) * π) := by field_simp
        _ ≤ (L₁ + 1) * L₁ / (8 * Real.exp (fx P iv.a1) * π) :=
            div_le_div_of_nonneg_right this (by positivity)
        _ = _ := by field_simp
    refine e1.trans (Real.exp_le_exp.mpr ?_)
    unfold IvQ.etaArg
    rw [fz_sub, fz_sub, fz_sub, fz_add, fz_natCast, fz_natCast]
    linarith [hlL, hlL1, log8_mem.1]
  have h12' := (rangeOk_cons h12).1
  have hetaH : eta41 L₁ T₁ ≤ fx P (expHi iv.etaArg) := hetaE.trans (expHi_spec h12')
  refine ⟨by positivity, ?_⟩
  unfold IvQ.uAY
  rw [fz_natCast]
  have h6 : (1 + eta41 L₁ T₁) / 6 ≤ fx P (divHi P (one + expHi iv.etaArg) (6 * one)) :=
    le_divHi (by positivity) (by linarith) (by rw [fx_add, fx_one]; linarith)
      (by rw [fx_nat_mul_one]; norm_num)
  calc Real.exp (fx P iv.nl) / 6 * (1 + eta41 L₁ T₁) =
        Real.exp (fx P iv.nl) * ((1 + eta41 L₁ T₁) / 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le

lemma piLo_s999_pos : 0 < mulLo P piLo s999 := by unfold mulLo piLo s999; norm_num

/-- **`K' ≤ kp`**, `K' ≥ 0`. -/
lemma kPrime_le (h : iv.check s = true) (hs : s.ok = true) :
    0 ≤ kPrime41 (fx P iv.n1) (7 / 8 + fx P s.dn) (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)) ∧
      kPrime41 (fx P iv.n1) (7 / 8 + fx P s.dn) (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)) ≤
        fx P (iv.kp s) := by
  obtain ⟨-, -, -, h4, -⟩ := check_spec h
  obtain ⟨-, hdn, -⟩ := PSetQ.ok_spec hs
  obtain ⟨-, -, hT10⟩ := T1_facts h
  set T₁ := 8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)
  set L₁ := fx P iv.n1 with hL1
  have hL : 3 ≤ L₁ := by
    have := fx_mono (P := P) h4; rw [fx_nat_mul_one] at this; push_cast at this; linarith
  have hTe : 100 ≤ T₁ := le_trans GBound.Iv.exp_ten_ge hT10
  have hδ : fx P s.dn ≤ 1 / 16 := by
    have := fx_mono (P := P) hdn; refine this.trans (le_of_eq ?_); unfold fx; norm_num
  have hδ0 : 0 ≤ fx P s.dn := fx_nonneg _ _
  set c₁ := 1 + 1 / L₁ with hc1
  have hn1 : 0 < iv.n1 := lt_of_lt_of_le (by positivity) h4
  have hc1le : c₁ ≤ fx P iv.c1h := by
    unfold IvQ.c1h; rw [fx_add, fx_one, hc1]
    have := le_divHi (P := P) (a := one) (b := iv.n1) (x := 1) (y := L₁) hn1 zero_le_one
      (by rw [fx_one]) le_rfl
    linarith
  have hc1ge : 1 ≤ c₁ := by have : 0 ≤ 1 / L₁ := by positivity
                            linarith
  have hc12 : c₁ ≤ 2 := by
    have : 1 / L₁ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hσn : s.σn ≤ iv.c1h := by
    unfold PSetQ.σn IvQ.c1h
    have : 7 * 2 ^ (P - 3) + 2 ^ (P - 4) ≤ 2 ^ P := by norm_num
    have e : one = 2 ^ P := rfl
    omega
  have hnum : 2 * c₁ * (c₁ - (7 / 8 + fx P s.dn)) ≤
      fx P (mulHi P (2 * iv.c1h) (iv.c1h - s.σn)) := by
    have e : 2 * c₁ * (c₁ - (7 / 8 + fx P s.dn)) = (2 * c₁) * (c₁ - (7 / 8 + fx P s.dn)) := rfl
    rw [e]
    refine le_mulHi (by linarith) (by linarith) (by rw [fx_mul_nat]; push_cast; linarith) ?_
    rw [fx_sub_of_le hσn, PSetQ.fx_σn]; linarith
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
  ⟨(PSetQ.piece_ok hs (check_spec h).2.2.2.2.2.2.2.1).2,
    PSetQ.piece_δ hs (check_spec h).2.2.2.2.2.2.2.1⟩

/-- **`((T₂ + 2π)/2π)^κ ≤ e^{R2Arg}`.** -/
lemma R2_le (h : iv.check s = true) (hs : s.ok = true) :
    0 ≤ ((8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl) + 2 * π) / (2 * π)) ^
        kappaQ (iv.p0 s).pr.N (fx P s.dn) ∧
      ((8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl) + 2 * π) / (2 * π)) ^
        kappaQ (iv.p0 s).pr.N (fx P s.dn) ≤ Real.exp (fx P (iv.R2Arg s)) := by
  obtain ⟨hp0, hδ0⟩ := p0_ok h hs
  have hκ := PieceQ.kappa_mem hp0
  rw [hδ0] at hκ
  obtain ⟨-, hiT2, hlogT2⟩ := T2_facts h
  set T₂ := 8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)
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
    unfold IvQ.lR
    rw [fz_add, fz_sub, fz_add, fz_natCast, fz_natCast]
    linarith
  calc Real.exp (Real.log ((T₂ + 2 * π) / (2 * π)) * kappaQ (iv.p0 s).pr.N (fx P s.dn)) ≤
        Real.exp (fx P iv.lR.toNat * fx P (iv.p0 s).kh) :=
        Real.exp_le_exp.mpr (mul_le_mul (hlog.trans (fz_le_fx_toNat _)) hκ.2.1 hκ.2.2.le
          (fx_nonneg _ _))
    _ ≤ Real.exp (fx P (iv.R2Arg s)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm]
        exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl

lemma fz_ex2 (h : iv.check s = true) : fz iv.ex2Arg = 2 * fx P iv.nl - fx P iv.n1 / 8 := by
  unfold IvQ.ex2Arg
  rw [fz_sub, ← fx_h1 h, fz_natCast]
  unfold fz fx; push_cast; ring

/-- The three terms of `u_B`, before scaling. -/
def uBterms (s : PSetQ) (iv : IvQ) : List (ℤ × ℕ) :=
  [(-((7 * iv.h1 : ℕ) : ℤ), c32),
    ((one : ℤ) + iv.lL1 + iv.ex2Arg, (mulHi P s.σn s.σn + iv.kp s + 63) / 64),
    ((iv.R2Arg s : ℤ) + iv.lmx s, (iv.kp s + 63) / 64)]

/-- **`u_B = e^{-L₁/2} Δ`** is at most the three terms. -/
theorem uB_le (h : iv.check s = true) (hs : s.ok = true) :
    0 ≤ Real.exp (-(7 * fx P iv.n1 / 8)) * delta41Q (Real.exp (fx P iv.n1)) (7 / 8 + fx P s.dn)
        (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)) (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl))
        (iv.p0 s).pr.N (fx P (iv.p0 s).S) ∧
      Real.exp (-(7 * fx P iv.n1 / 8)) * delta41Q (Real.exp (fx P iv.n1)) (7 / 8 + fx P s.dn)
        (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)) (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl))
        (iv.p0 s).pr.N (fx P (iv.p0 s).S) ≤ rsum (uBterms s iv) := by
  obtain ⟨hp0, hδ0⟩ := p0_ok h hs
  obtain ⟨-, -, -, h4, -⟩ := check_spec h
  obtain ⟨hL16, -, hlL1⟩ := L_facts h
  obtain ⟨hK0, hK⟩ := kPrime_le h hs
  obtain ⟨hR0, hR⟩ := R2_le h hs
  have hM := PieceQ.ms_le hp0
  rw [hδ0] at hM
  have hσ : 7 / 8 + fx P s.dn - 7 / 8 = fx P s.dn := by ring
  unfold delta41Q
  rw [Real.log_exp, hσ]
  set L₁ := fx P iv.n1 with hL1
  set l := fx P iv.nl with hl
  set δ := fx P s.dn with hδ
  set T₁ := 8 * Real.exp (L₁ / 8 - l) with hT1
  set T₂ := 8 * Real.exp (fx P iv.n2 / 8 - l)
  set K := kPrime41 L₁ (7 / 8 + δ) T₁
  set R := ((T₂ + 2 * π) / (2 * π)) ^ kappaQ (iv.p0 s).pr.N δ
  set M := mSigma41Q (iv.p0 s).pr.N δ (fx P (iv.p0 s).S)
  have hL : 3 ≤ L₁ := by
    have := fx_mono (P := P) h4; rw [fx_nat_mul_one] at this; push_cast at this; linarith
  have hM0 : 0 ≤ M := (show (0 : ℝ) ≤ 16.34 by norm_num).trans (le_max_left _ _)
  have hT1sq : T₁ ^ 2 = 64 * Real.exp (L₁ / 4 - 2 * l) := by
    rw [hT1, mul_pow, ← Real.exp_nat_mul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  have hex2 := fz_ex2 h
  rw [← hL1, ← hl] at hex2
  have hq : Real.exp (-(7 * L₁ / 8)) * Real.exp L₁ / T₁ ^ 2 = Real.exp (fz iv.ex2Arg) / 64 := by
    rw [hT1sq, ← Real.exp_add, mul_comm (64 : ℝ), ← div_div, ← Real.exp_sub, hex2]
    congr 2; ring
  have hX : Real.exp (-(7 * L₁ / 8)) / T₁ ^ 2 * (M * Real.exp L₁ ^ (7 / 8 + δ)) =
      M * Real.exp (δ * L₁ + 2 * l - L₁ / 4) / 64 := by
    rw [hT1sq, ← Real.exp_mul]
    have : Real.exp (-(7 * L₁ / 8)) / (64 * Real.exp (L₁ / 4 - 2 * l)) * Real.exp (L₁ * (7 / 8 + δ)) =
        Real.exp (-(7 * L₁ / 8) + L₁ * (7 / 8 + δ) - (L₁ / 4 - 2 * l)) / 64 := by
      rw [Real.exp_sub (-(7 * L₁ / 8) + L₁ * (7 / 8 + δ)) (L₁ / 4 - 2 * l), Real.exp_add]; field_simp
    rw [mul_comm M, ← mul_assoc, this]
    have e3 : -(7 * L₁ / 8) + L₁ * (7 / 8 + δ) - (L₁ / 4 - 2 * l) = δ * L₁ + 2 * l - L₁ / 4 := by ring
    rw [e3]; ring
  have hY : Real.exp (-(7 * L₁ / 8)) / T₁ ^ 2 * (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁) =
      Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64) := by
    rw [← hq]
    have : L₁ ≠ 0 := by linarith
    field_simp
  have hE0 := Real.exp_pos (-(7 * L₁ / 8))
  have hT0 : 0 < T₁ := by positivity
  have e : Real.exp (-(7 * L₁ / 8)) * (32 / (3 * π) + Real.exp 1 * ((7 / 8 + δ) ^ 2 + K) *
        ((1 + L₁) * Real.exp L₁ / T₁ ^ 2) + K / T₁ ^ 2 * R *
        max (M * Real.exp L₁ ^ (7 / 8 + δ)) (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁)) =
      Real.exp (-(7 * L₁ / 8)) * (32 / (3 * π)) +
        Real.exp 1 * ((7 / 8 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (-(7 * L₁ / 8)) * Real.exp L₁ / T₁ ^ 2) +
        K * R * max (Real.exp (-(7 * L₁ / 8)) / T₁ ^ 2 * (M * Real.exp L₁ ^ (7 / 8 + δ)))
          (Real.exp (-(7 * L₁ / 8)) / T₁ ^ 2 * (Real.exp 1 * (1 + 1 / L₁) * L₁ * Real.exp L₁)) := by
    rw [← mul_max_of_nonneg _ _ (by positivity)]
    ring
  rw [e, hq, hX, hY]
  have hpi := Real.pi_pos
  have he1 := Real.exp_pos 1
  have hσ2 : (7 / 8 + δ) ^ 2 ≤ fx P (mulHi P s.σn s.σn) := by
    rw [← PSetQ.fx_σn, sq]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  -- `e (L₁ + 1) ≤ e^{1 + lL1}`
  have hL1e : Real.exp 1 * (L₁ + 1) ≤ Real.exp (1 + fz iv.lL1) := by
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ he1.le
    rw [← Real.exp_log (by linarith : 0 < L₁ + 1)]
    exact Real.exp_le_exp.mpr hlL1
  have t1 : Real.exp (-(7 * L₁ / 8)) * (32 / (3 * π)) ≤
      Real.exp (fz (-((7 * iv.h1 : ℕ) : ℤ))) * fx P c32 := by
    have e : fz (-((7 * iv.h1 : ℕ) : ℤ)) = -(7 * L₁ / 8) := by
      rw [fz_neg, fz_natCast, fx_mul_nat, fx_h1 h]; push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left c32_ge hE0.le
  have t2 : Real.exp 1 * ((7 / 8 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (fz iv.ex2Arg) / 64) ≤
      Real.exp (fz ((one : ℤ) + iv.lL1 + iv.ex2Arg)) *
        fx P ((mulHi P s.σn s.σn + iv.kp s + 63) / 64) := by
    have a1 : ((7 / 8 + δ) ^ 2 + K) / 64 ≤ fx P ((mulHi P s.σn s.σn + iv.kp s + 63) / 64) := by
      refine le_trans ?_ (GBound.Iv.div64_ge _)
      rw [fx_add]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    rw [fz_add, fz_add, fz_one, Real.exp_add, Real.exp_add]
    have hle := mul_le_mul_of_nonneg_right hL1e (Real.exp_pos (fz iv.ex2Arg)).le
    rw [Real.exp_add] at hle
    calc Real.exp 1 * ((7 / 8 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (fz iv.ex2Arg) / 64)
        = (Real.exp 1 * (L₁ + 1) * Real.exp (fz iv.ex2Arg)) * (((7 / 8 + δ) ^ 2 + K) / 64) := by
          ring
      _ ≤ (Real.exp 1 * Real.exp (fz iv.lL1) * Real.exp (fz iv.ex2Arg)) *
          fx P ((mulHi P s.σn s.σn + iv.kp s + 63) / 64) :=
          mul_le_mul hle a1 (by positivity) (by positivity)
  have t3 : K * R * max (M * Real.exp (δ * L₁ + 2 * l - L₁ / 4) / 64)
      (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) ≤
      Real.exp (fz ((iv.R2Arg s : ℤ) + iv.lmx s)) * fx P ((iv.kp s + 63) / 64) := by
    have hx : M * Real.exp (δ * L₁ + 2 * l - L₁ / 4) ≤
        Real.exp (fz (max lz0 (iv.p0 s).msArg + iv.mxArg s)) := by
      rw [fz_add, Real.exp_add]
      refine mul_le_mul hM (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
      unfold IvQ.mxArg
      rw [fz_sub, fz_add, fz_natCast]
      have : δ * L₁ ≤ fx P (mulHi P s.dn iv.n1) :=
        le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
      have e2 : fz (2 * (iv.nl : ℤ)) = 2 * l := by rw [hl]; unfold fz fx; push_cast; ring
      have e3 : fz (2 * (iv.h1 : ℤ)) = L₁ / 4 := by
        have : fz (2 * (iv.h1 : ℤ)) = 2 * fx P iv.h1 := by unfold fz fx; push_cast; ring
        rw [this, fx_h1 h]; ring
      rw [e2, e3]; linarith
    have hy : Real.exp 1 * (L₁ + 1) * Real.exp (fz iv.ex2Arg) ≤
        Real.exp (fz ((one : ℤ) + iv.lL1 + iv.ex2Arg)) := by
      rw [fz_add, fz_add, fz_one, Real.exp_add (1 + fz iv.lL1)]
      exact mul_le_mul_of_nonneg_right hL1e (Real.exp_pos _).le
    have hmx : max (M * Real.exp (δ * L₁ + 2 * l - L₁ / 4) / 64)
        (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) ≤ Real.exp (fz (iv.lmx s)) / 64 := by
      unfold IvQ.lmx
      rw [fz_max, Real.exp_monotone.map_max, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 64)]
      refine max_le_max (div_le_div_of_nonneg_right hx (by norm_num)) ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hy (by norm_num)
    have hKq : K / 64 ≤ fx P ((iv.kp s + 63) / 64) :=
      (div_le_div_of_nonneg_right hK (by norm_num)).trans (GBound.Iv.div64_ge _)
    have hmx0 : 0 ≤ max (M * Real.exp (δ * L₁ + 2 * l - L₁ / 4) / 64)
        (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) :=
      le_max_of_le_right (by positivity)
    rw [fz_add, fz_natCast, Real.exp_add]
    calc K * R * max (M * Real.exp (δ * L₁ + 2 * l - L₁ / 4) / 64)
          (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) ≤
          K * Real.exp (fx P (iv.R2Arg s)) * (Real.exp (fz (iv.lmx s)) / 64) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR hK0) hmx hmx0 (by positivity)
      _ = Real.exp (fx P (iv.R2Arg s)) * Real.exp (fz (iv.lmx s)) * (K / 64) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKq (by positivity)
  have hlast : Real.exp 1 * (1 + 1 / L₁) * L₁ = Real.exp 1 * (L₁ + 1) := by
    have : L₁ ≠ 0 := by linarith
    field_simp
  refine ⟨?_, ?_⟩
  · have : 0 ≤ max (M * Real.exp (δ * L₁ + 2 * l - L₁ / 4) / 64)
        (Real.exp 1 * (L₁ + 1) * (Real.exp (fz iv.ex2Arg) / 64)) :=
      le_max_of_le_right (by positivity)
    have := mul_nonneg (mul_nonneg hK0 hR0) this
    have : 0 ≤ Real.exp 1 * ((7 / 8 + δ) ^ 2 + K) * (1 + L₁) * (Real.exp (fz iv.ex2Arg) / 64) := by
      positivity
    positivity
  · unfold uBterms
    simp only [rsum_cons, rsum_nil, add_zero]
    linarith

/-- `Ā ≤ Ah`, `Ā² ≤ A2`, `log T̄ ≤ lTH`, `log ĀT̄ ∈ [ltL, ltH]`. -/
lemma A_facts (h : iv.check s = true) :
    let A := 1 + (7 / 8 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl))
    let T := 8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)
    1 ≤ A ∧ 0 < T ∧ A ^ 2 ≤ fx P (iv.A2 s) ∧ Real.log T ≤ fz iv.lTH ∧
      fz iv.ltL ≤ Real.log (A * T) ∧ Real.log (A * T) ≤ fz (iv.ltH s) := by
  intro A T
  obtain ⟨-, hiT1, -⟩ := T1_facts h
  obtain ⟨-, -, hlogT⟩ := T2_facts h
  have hσ0 : 0 ≤ 7 / 8 + fx P s.dn := by have := fx_nonneg P s.dn; positivity
  have hq : (7 / 8 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)) ≤
      fx P (mulHi P s.σn iv.iT1) := by
    rw [div_eq_mul_one_div]
    exact le_mulHi hσ0 (by positivity) PSetQ.fx_σn.symm.le hiT1
  have hq0 : 0 ≤ (7 / 8 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)) := by positivity
  have hA1 : 1 ≤ A := by linarith
  have hT : 0 < T := by positivity
  have hAh : A ≤ fx P (iv.Ah s) := by unfold IvQ.Ah; rw [fx_add, fx_one]; linarith
  have hl8 := log8_mem
  have hlT : Real.log T = Real.log 8 + fx P iv.a2 := hlogT
  have hlogA : Real.log A ≤ fx P (mulHi P s.σn iv.iT1) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < A); linarith
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have e1 : fz iv.lTH = fz l8hi + fx P iv.a2 := by unfold IvQ.lTH; rw [fz_add, fz_natCast]
  have e2 : fz (iv.ltH s) = fz iv.lTH + fx P (mulHi P s.σn iv.iT1) := by
    unfold IvQ.ltH; rw [fz_add, fz_natCast]
  have e3 : fz iv.ltL = fz l8lo + fx P iv.a2 := by unfold IvQ.ltL; rw [fz_add, fz_natCast]
  have hlogAT : Real.log (A * T) = Real.log A + Real.log T :=
    Real.log_mul (by linarith) hT.ne'
  refine ⟨hA1, hT, ?_, by rw [hlT, e1]; linarith [hl8.2], by rw [hlogAT, hlT, e3]; linarith [hl8.1],
    by rw [hlogAT, hlT, e2, e1]; linarith [hl8.2]⟩
  rw [sq]
  exact le_mulHi (by linarith) (by linarith) hAh hAh

/-- The real value of the term `ω_j 𝔈_j` of a piece (`0` for `k_j = 0`). -/
noncomputable def tEr (s : PSetQ) (iv : IvQ) (pc : PieceQ) : ℝ :=
  if pc.k = 0 then 0 else Real.exp (fz (pc.omArg + pc.lE)) * fx P (iv.tEY s pc)

lemma tEr_nonneg (pc : PieceQ) : 0 ≤ tEr s iv pc := by
  unfold tEr; split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (fx_nonneg _ _)

lemma rsum_sigTerms : rsum (iv.sigTerms s) =
    ∑ j ∈ Finset.range iv.m, Real.exp (fz ((s.ps.getD j default).chi +
        mulHi P (s.ps.getD j default).kh (s.ps.getD j default).b')) *
      fx P (iv.tNonY s (s.ps.getD j default)) +
    Real.exp (fz ((iv.pm s).chi + iv.tkArg s)) * fx P (iv.tTopY s) +
    ∑ j ∈ Finset.range (iv.m + 1), tEr s iv (s.ps.getD j default) := by
  unfold IvQ.sigTerms
  rw [rsum_append, rsum_append, rsum_map_range, rsum_filterMap_range]
  simp only [rsum_cons, rsum_nil, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold tEr oval
  split_ifs <;> rfl

/-- **`Σ ≤ rsum sigTerms`**, and `Σ ≥ 0`. -/
theorem pieceSum_le (h : iv.check s = true) (hs : s.ok = true) (hK : ∀ pc ∈ s.ps, pc.ModelOK) :
    0 ≤ pieceSum42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
        (1 + (7 / 8 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)))
        (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)) ∧
      pieceSum42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
        (1 + (7 / 8 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)))
        (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)) ≤ rsum (iv.sigTerms s) := by
  obtain ⟨hA1, hT, hA2, hlT, hL, hH⟩ := A_facts h
  set A := 1 + (7 / 8 + fx P s.dn) / (8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl))
  set T := 8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)
  obtain ⟨-, -, -, -, -, -, -, -, hmJ, -, -, -, -, hbm, hbm', -⟩ := check_spec h
  set J := s.ps.length
  have hA0 : 0 < A := by linarith
  have hAT : 0 < A * T := mul_pos hA0 hT
  set hi : ℕ → ℝ := fun j ↦ if j + 1 < J then min (Real.exp (s.bF (j + 1))) (A * T) else A * T
    with hhi_def
  set f : ℕ → ℝ := fun j ↦ if Real.exp (s.bF j) < A * T then
      Real.exp (constCQ (s.NF j) (fx P s.dn) (s.bF j)) *
        (∫ t in Real.exp (s.bF j)..hi j,
          (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappaQ (s.NF j) (fx P s.dn)) *
          frakMQ (s.NF j) (fx P s.dn) (s.kF j) (s.SF j) (s.cF j) (s.lamF j) +
        (A ^ 2 - Real.exp (s.bF j) ^ 2 / T ^ 2) / Real.exp (s.bF j) *
          ampAQ (s.NF j) (fx P s.dn) (Real.exp (s.bF j)) *
          frakE (s.NF j) (s.kF j) (s.SF j) (s.σF j) (s.cF j) (s.lamF j)
    else 0 with hf
  have hsum : pieceSum42Q (fx P s.dn) J s.bF s.NF s.SF s.σF s.cF s.lamF s.kF A T =
      ∑ j ∈ Finset.range J, f j := by
    unfold pieceSum42Q
    rfl
  rw [hsum]
  have hbm_lt : fx P (iv.pm s).b < Real.log (A * T) := by
    refine lt_of_lt_of_le ?_ hL
    rw [← fz_natCast]; unfold fz; gcongr
  have htop_of : ∀ x : ℝ, x < Real.log (A * T) → Real.exp x < A * T := fun x hx ↦ by
    rw [← Real.exp_log hAT]; exact Real.exp_lt_exp.mpr hx
  have hpiece : ∀ j, j < J → Real.exp (s.bF j) < A * T → ∀ {I X : ℝ}, 0 ≤ I →
      Real.exp (constCQ (s.ps.getD j default).pr.N (fx P s.dn) (fx P (s.ps.getD j default).b) +
        fx P (s.ps.getD j default).Sm) * I ≤ X →
      (∫ t in Real.exp (s.bF j)..hi j,
          (A ^ 2 - t ^ 2 / T ^ 2) / t * t ^ kappaQ (s.NF j) (fx P s.dn)) = I →
      0 ≤ f j ∧ f j ≤ X + tEr s iv (s.ps.getD j default) := by
    intro j hjJ hbj I X hI0 hIX hIeq
    obtain ⟨-, hok⟩ := PSetQ.piece_ok hs hjJ
    have hδj := PSetQ.piece_δ hs hjJ
    set pc := s.ps.getD j default with hpc
    have key := PieceQ.term_le hok (hK pc (PSetQ.getD_mem hjJ)) hT hA2 hlT hbj hI0 (X := X)
      (by rw [hδj]; exact hIX)
    rw [hδj] at key
    have hfj : f j = Real.exp (constCQ pc.pr.N (fx P s.dn) (fx P pc.b)) * I *
          frakMQ pc.pr.N (fx P s.dn) pc.k (fx P pc.S) (fx P pc.cn)
            (if pc.k = 0 then 1 else fx P pc.lamn) +
        (A ^ 2 - Real.exp (fx P pc.b) ^ 2 / T ^ 2) / Real.exp (fx P pc.b) *
          ampAQ pc.pr.N (fx P s.dn) (Real.exp (fx P pc.b)) *
          frakE pc.pr.N pc.k (fx P pc.S)
            (if pc.k = 0 then max (modelSigmaQ pc.pr.N (fx P s.dn)) 1 else fx P pc.sg)
            (fx P pc.cn) (if pc.k = 0 then 1 else fx P pc.lamn) := by
      rw [hf]; simp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbj), hIeq]
      rfl
    have htE : tEr s iv pc = if pc.k = 0 then 0 else
        Real.exp (fz (pc.omArg + pc.lE)) * fx P (iv.A2 s - expLo (2 * ((pc.b : ℤ) - iv.lTH))) := rfl
    rw [hfj, htE]
    exact key
  have h1 : ∀ j < iv.m, 0 ≤ f j ∧
      f j ≤ Real.exp (fz ((s.ps.getD j default).chi +
          mulHi P (s.ps.getD j default).kh (s.ps.getD j default).b')) *
        fx P (iv.tNonY s (s.ps.getD j default)) + tEr s iv (s.ps.getD j default) := by
    intro j hj
    have hjJ : j < J := by omega
    have hj1 : j + 1 < J := by omega
    obtain ⟨hdn, hok⟩ := PSetQ.piece_ok hs hjJ
    have hδj := PSetQ.piece_δ hs hjJ
    obtain ⟨hb', hbb⟩ := PSetQ.chain_spec s.ps (PSetQ.ok_spec hs).2.2.2.2.1 j hj1
    set pc := s.ps.getD j default
    have hbj1 : s.bF (j + 1) = fx P pc.b' := by unfold PSetQ.bF; rw [hb']
    have hle : fx P pc.b' ≤ fx P (iv.pm s).b := by
      rw [hb']; exact fx_mono (PSetQ.b_mono hs (by omega) hmJ)
    have htop' : Real.exp (fx P pc.b') ≤ A * T := (htop_of _ (by linarith)).le
    have hbj : Real.exp (s.bF j) < A * T := htop_of _ (by
      unfold PSetQ.bF; have := fx_mono (P := P) hbb.le; linarith)
    have key := PieceQ.nonTop_le hok hbb hT hA2 hlT htop'
    rw [hδj] at key
    refine hpiece j hjJ hbj key.1 key.2 ?_
    simp only [hhi_def]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj1), hbj1, min_eq_left htop']
    rfl
  have h2 : 0 ≤ f iv.m ∧ f iv.m ≤ Real.exp (fz ((iv.pm s).chi + iv.tkArg s)) * fx P (iv.tTopY s) +
      tEr s iv (iv.pm s) := by
    obtain ⟨hdn, hok⟩ := PSetQ.piece_ok hs hmJ
    have hδm := PSetQ.piece_δ hs hmJ
    have hbj : Real.exp (s.bF iv.m) < A * T := htop_of _ hbm_lt
    have hhi : hi iv.m = A * T := by
      simp only [hhi_def]
      split_ifs with hm1
      · refine min_eq_right ?_
        rcases hbm' with e | e
        · omega
        · have hb' := (PSetQ.chain_spec s.ps (PSetQ.ok_spec hs).2.2.2.2.1 iv.m hm1).1
          unfold PSetQ.bF
          rw [← hb', ← Real.exp_log hAT]
          apply Real.exp_le_exp.mpr
          refine hH.trans ?_
          rw [← fz_natCast]; exact fz_mono e
      · rfl
    have key := PieceQ.top_le hok hA0 hT hA2 hL hH hbm
    rw [hδm] at key
    exact hpiece iv.m hmJ hbj key.1 key.2 (by rw [hhi]; rfl)
  have h3 : ∀ j, iv.m < j → j < J → f j = 0 := by
    intro j hj hjJ
    rw [hf]; simp only
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rcases hbm' with e | e
    · omega
    · have hb' := (PSetQ.chain_spec s.ps (PSetQ.ok_spec hs).2.2.2.2.1 iv.m (by omega)).1
      have hmono := PSetQ.b_mono hs (show iv.m + 1 ≤ j by omega) hjJ
      rw [not_lt, ← Real.exp_log hAT]
      apply Real.exp_le_exp.mpr
      refine hH.trans ?_
      unfold PSetQ.bF
      rw [← fz_natCast]
      refine fz_mono (e.trans ?_)
      unfold IvQ.pm
      rw [hb']; exact_mod_cast hmono
  refine ⟨Finset.sum_nonneg fun j hj ↦ ?_, ?_⟩
  · have hj := Finset.mem_range.mp hj
    rcases lt_trichotomy j iv.m with hjm | rfl | hjm
    · exact (h1 j hjm).1
    · exact h2.1
    · exact (h3 j hjm hj).ge
  · refine (GBound.sum_le_split hmJ (fun j hj ↦ (h1 j hj).2) h2.2 h3).trans (le_of_eq ?_)
    rw [rsum_sigTerms, Finset.sum_add_distrib, Finset.sum_range_succ]
    unfold IvQ.pm
    ring

/-- **`u_C`** is at most the terms of `ash` and of `Σ`, multiplied by `e^{δL₂}/π`. -/
theorem uC_le (h : iv.check s = true) (hs : s.ok = true) (hK : ∀ pc ∈ s.ps, pc.ModelOK) :
    let σ := 7 / 8 + fx P s.dn
    let T₁ := 8 * Real.exp (fx P iv.n1 / 8 - fx P iv.nl)
    0 ≤ Real.exp (fx P s.dn * fx P iv.n2) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁)
          (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl))) ∧
      Real.exp (fx P s.dn * fx P iv.n2) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁)
          (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl))) ≤
        Real.exp (fz (mulHi P s.dn iv.n2 : ℤ)) * fx P (mulHi P ipiH s.ash) +
          Real.exp (fz (mulHi P s.dn iv.n2 : ℤ)) * fx P ipiH * rsum (iv.sigTerms s) := by
  intro σ T₁
  obtain ⟨hS0, hS⟩ := pieceSum_le h hs hK
  obtain ⟨hdn0, hdn, -, -, -, -, hrr, hla⟩ := PSetQ.ok_spec hs
  obtain ⟨-, -, hT10⟩ := T1_facts h
  have hδ0 : 0 ≤ fx P s.dn := fx_nonneg _ _
  have hσ : σ = fx P s.σn := PSetQ.fx_σn.symm
  have hσdef : σ = 7 / 8 + fx P s.dn := rfl
  have hσ0 : 0 < σ := by rw [hσdef]; positivity
  have he2 := e2_mem
  have he20 : 0 < Real.exp 2 := Real.exp_pos 2
  have hx : Real.exp 2 / σ ≤ fx P s.xa :=
    le_divHi (by unfold PSetQ.σn; positivity) he20.le he2.2 hσ.ge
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
  have hT1 : 0 < T₁ := by positivity
  have hT2 : Real.exp 20 ≤ T₁ ^ 2 := by
    have : Real.exp 20 = Real.exp 10 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le hT10 2
  have hsm : Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) ≤ Real.exp 2 + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hδ : fx P s.dn ≤ 1 / 16 := by
      have := fx_mono (P := P) hdn; refine this.trans (le_of_eq ?_); unfold fx; norm_num
    have hσ1 : σ ≤ 1 := by rw [hσdef]; linarith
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
  have hV1 : 16.34 * Real.arsinh (Real.exp 2 / σ) +
      16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 ≤ fx P s.ash := by
    have a1 : 16.34 * Real.arsinh (Real.exp 2 / σ) ≤ fx P (mulHi P z0 s.la.toNat) :=
      le_mulHi (by norm_num) hash0 z0_ge (hash.trans (fz_le_fx_toNat _))
    unfold PSetQ.ash
    rw [fx_add]
    linarith
  have hV10 : 0 ≤ 16.34 * Real.arsinh (Real.exp 2 / σ) +
      16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 := by positivity
  have hpi := Real.pi_pos
  have hD : Real.exp (fx P s.dn * fx P iv.n2) ≤ Real.exp (fz (mulHi P s.dn iv.n2 : ℤ)) := by
    rw [fz_natCast]
    exact Real.exp_le_exp.mpr (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
  have hDp : Real.exp (fx P s.dn * fx P iv.n2) / π ≤
      Real.exp (fz (mulHi P s.dn iv.n2 : ℤ)) * fx P ipiH := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hD ipiH_ge (by positivity) (Real.exp_pos _).le
  have hDp0 : 0 ≤ Real.exp (fx P s.dn * fx P iv.n2) / π := by positivity
  refine ⟨by positivity, ?_⟩
  have hS' : pieceSum42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁)
      (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)) ≤ rsum (iv.sigTerms s) := hS
  have hS0' : 0 ≤ pieceSum42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
      (1 + σ / T₁) (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)) := hS0
  set D := Real.exp (fz (mulHi P s.dn iv.n2 : ℤ))
  have hash' : fx P ipiH * fx P s.ash ≤ fx P (mulHi P ipiH s.ash) :=
    le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  calc Real.exp (fx P s.dn * fx P iv.n2) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁)
          (8 * Real.exp (fx P iv.n2 / 8 - fx P iv.nl)))
      ≤ D * fx P ipiH * (fx P s.ash + rsum (iv.sigTerms s)) :=
        mul_le_mul hDp (by linarith) (by linarith) (mul_nonneg (Real.exp_pos _).le (fx_nonneg _ _))
    _ = D * (fx P ipiH * fx P s.ash) + D * fx P ipiH * rsum (iv.sigTerms s) := by ring
    _ ≤ D * fx P (mulHi P ipiH s.ash) + D * fx P ipiH * rsum (iv.sigTerms s) := by
        have := mul_le_mul_of_nonneg_left hash' (Real.exp_pos (fz (mulHi P s.dn iv.n2 : ℤ))).le
        linarith

/-- **`G ≤ c L₁/log L₁`**: the argument of the logarithm in `G` (Lemma 4.4) is positive and at most
`exp(c L₁/log L₁)`. -/
theorem G_le (h : iv.check s = true) (hs : s.ok = true) (hK : ∀ pc ∈ s.ps, pc.ModelOK) {c : ℝ}
    (hc : fx P iv.cn ≤ c) :
    let L₁ := fx P iv.n1
    let L₂ := fx P iv.n2
    let l := fx P iv.nl
    let δ := fx P s.dn
    let σ := 7 / 8 + δ
    let T₁ := 8 * Real.exp (L₁ / 8 - l)
    let T₂ := 8 * Real.exp (L₂ / 8 - l)
    Real.log (Real.exp l / 6 * (1 + eta41 L₁ T₁) +
      Real.exp (-(7 * L₁ / 8)) * delta41Q (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) +
      Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
          (1 + σ / T₁) T₂)) ≤ c * (L₁ / Real.log L₁) := by
  intro L₁ L₂ l δ σ T₁ T₂
  obtain ⟨hA0, hA⟩ := uA_le h
  obtain ⟨hB0, hB⟩ := uB_le h hs
  obtain ⟨hC0, hC⟩ := uC_le h hs hK
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, hlL0, -, -, -, -, hr, hsc⟩ := check_spec h
  obtain ⟨hL16, hlL, -⟩ := L_facts h
  have hlogL : 0 < Real.log L₁ := Real.log_pos (by linarith)
  set U := Real.exp l / 6 * (1 + eta41 L₁ T₁) +
      Real.exp (-(7 * L₁ / 8)) * delta41Q (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) +
      Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
          (1 + σ / T₁) T₂) with hU
  have hU0 : 0 < U := by
    have : 0 ≤ Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF
          (1 + σ / T₁) T₂) := hC0
    have : 0 ≤ Real.exp (-(7 * L₁ / 8)) * delta41Q (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) := hB0
    have : 0 < Real.exp l / 6 * (1 + eta41 L₁ T₁) := hA0
    linarith
  -- `U ≤ e^Λ ∑ e^{x_i - Λ} Y_i`
  set L := (iv.Lam : ℤ) with hLdef
  set dL := (mulHi P s.dn iv.n2 : ℤ) with hdL
  have hterms : iv.terms s = [((iv.nl : ℤ) - L, iv.uAY)] ++ ((uBterms s iv).map fun t ↦ (t.1 - L, t.2)) ++
      [(dL - L, mulHi P ipiH s.ash)] ++ (iv.sigTerms s).map fun t ↦ (dL + t.1 - L, mulHi P ipiH t.2) := by
    simp [IvQ.terms, uBterms, hLdef, hdL]
  have hsum : Real.exp (-fz L) * U ≤ rsum (iv.terms s) := by
    rw [hterms, rsum_append, rsum_append, rsum_append, rsum_shift]
    simp only [rsum_cons, rsum_nil, add_zero]
    have hsig := rsum_scale dL L ipiH (iv.sigTerms s)
    have hB' : Real.exp (-(7 * L₁ / 8)) * delta41Q (Real.exp L₁) σ T₁ T₂ (s.NF iv.j0) (s.SF iv.j0) ≤
        rsum (uBterms s iv) := hB
    have hA' : Real.exp l / 6 * (1 + eta41 L₁ T₁) ≤ Real.exp (fz (iv.nl : ℤ)) * fx P iv.uAY := hA
    have hC' : Real.exp (δ * L₂) / π * (16.34 * Real.arsinh (Real.exp 2 / σ) +
        16.34 * Real.exp 2 * Real.sqrt (σ ^ 2 + Real.exp 2 ^ 2) / T₁ ^ 2 +
        pieceSum42Q δ s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF (1 + σ / T₁) T₂) ≤
        Real.exp (fz dL) * fx P (mulHi P ipiH s.ash) +
          Real.exp (fz dL) * fx P ipiH * rsum (iv.sigTerms s) := hC
    have e1 : Real.exp (fz ((iv.nl : ℤ) - L)) = Real.exp (-fz L) * Real.exp (fz (iv.nl : ℤ)) := by
      rw [fz_sub, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (fz (dL - L)) = Real.exp (-fz L) * Real.exp (fz dL) := by
      rw [fz_sub, ← Real.exp_add]; ring_nf
    have e3 : Real.exp (fz dL - fz L) = Real.exp (-fz L) * Real.exp (fz dL) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]
    rw [e3] at hsig
    have hE := (Real.exp_pos (-fz L)).le
    have t1 := mul_le_mul_of_nonneg_left hA' hE
    have t2 := mul_le_mul_of_nonneg_left hB' hE
    have t3 := mul_le_mul_of_nonneg_left hC' hE
    rw [hU]
    nlinarith
  have hscale : rsum (iv.terms s) ≤ 1 := by
    have := rsum_le_scSum (iv.terms s) hr
    have h1 := fx_mono (P := P) hsc
    rw [fx_one] at h1
    linarith
  have hUle : U ≤ Real.exp (fz L) := by
    have hE := Real.exp_pos (-fz L)
    have : Real.exp (-fz L) * U ≤ 1 := hsum.trans hscale
    rw [Real.exp_neg] at this
    have hpos := Real.exp_pos (fz L)
    rw [inv_mul_le_iff₀ hpos, mul_one] at this
    exact this
  have hLam : fx P iv.Lam ≤ c * (L₁ / Real.log L₁) := by
    unfold IvQ.Lam
    have h1 : fx P (divLo P iv.n1 iv.lL) ≤ L₁ / Real.log L₁ := by
      exact divLo_le le_rfl hlL hlogL
    exact mulLo_le hc h1
  calc Real.log U ≤ Real.log (Real.exp (fz L)) := Real.log_le_log hU0 hUle
    _ = fx P iv.Lam := by rw [Real.log_exp, hLdef, fz_natCast]
    _ ≤ c * (L₁ / Real.log L₁) := hLam

/-- **`|M(x)| ≤ x^{7/8} exp(c log x/log log x)`** for `L₁ ≤ log x ≤ L₂`. -/
theorem mertens_le (hG : lemma_4_4_qrh) (hσ : lemma_3_4_i_qrh) (hRH : QuasiRH (7 / 8))
    (hs : s.ok = true) (hS : ∀ pc ∈ s.ps, ∀ θ, modelXQ pc.pr.N pc.pr.δ θ ≤ fx P pc.S)
    (hK : ∀ pc ∈ s.ps, pc.ModelOK)
    (h : iv.check s = true) {c : ℝ} (hc : fx P iv.cn ≤ c) (hc0 : 0 ≤ c)
    {x : ℝ} (hx0 : 0 < x) (hx1 : fx P iv.n1 ≤ Real.log x) (hx2 : Real.log x ≤ fx P iv.n2) :
    |mertens x| ≤ boundQ c x := by
  obtain ⟨hdn0, hdn, hJ, hb0, -, -, -, -⟩ := PSetQ.ok_spec hs
  obtain ⟨-, -, h3, h4, -, -, -, hj0, -⟩ := check_spec h
  obtain ⟨-, -, hT10⟩ := T1_facts h
  have hL : 3 ≤ fx P iv.n1 := by
    have := fx_mono (P := P) h4; rw [fx_nat_mul_one] at this; push_cast at this; linarith
  have he3 : Real.exp 1 < 3 := (Real.exp_one_lt_d9).trans (by norm_num)
  have hadm : Admissible42Q (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF s.cF s.lamF s.kF := by
    refine ⟨fx_pos hdn0, ?_, hJ, ?_, fun j hj ↦ GBound.fx_lt_fx (PSetQ.b_lt hs hj), fun j hj ↦ ?_⟩
    · have := fx_mono (P := P) hdn; refine this.trans (le_of_eq ?_); unfold fx; norm_num
    · have e : s.ps.getD 0 default = s.ps.headD default := by cases s.ps <;> rfl
      unfold PSetQ.bF; rw [e, hb0, fx_nat_mul_one]; norm_num
    · obtain ⟨-, hok⟩ := PSetQ.piece_ok hs hj
      have hN := PieceQ.one_lt_N hok
      have hδj := PSetQ.piece_δ hs hj
      have hKj := hK _ (PSetQ.getD_mem hj)
      refine ⟨hN, fun θ ↦ ?_, ?_, fun μ ↦ ?_, fx_nonneg _ _, ?_, fun hk ↦ ?_⟩
      · have := hS _ (PSetQ.getD_mem hj) θ
        rw [hδj] at this; exact this
      · unfold PSetQ.σF
        split_ifs with hk
        · exact lt_max_of_lt_right one_pos
        · obtain ⟨-, -, hsg, -⟩ := PieceQ.mOk_spec hok hk
          exact fx_pos (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hsg; simp [mulLo] at hsg)
      · have h1 := (hσ (s.NF j) (fx P s.dn) hN (fx_pos hdn0)).2 μ
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have h0 : 0 ≤ modelSigmaQ (s.NF j) (fx P s.dn) :=
          Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
        have hle : modelSigmaQ (s.NF j) (fx P s.dn) ≤ s.σF j := by
          unfold PSetQ.σF
          split_ifs with hk
          · exact le_max_left _ _
          · have := (hKj hk).2.2.2.2
            unfold PSetQ.NF
            rw [← hδj]; exact this
        have h2 : modelSigmaQ (s.NF j) (fx P s.dn) ^ 2 ≤ s.σF j ^ 2 := pow_le_pow_left₀ h0 hle 2
        have := sq_nonneg μ
        nlinarith
      · unfold PSetQ.lamF
        split_ifs with hk
        · exact one_pos
        · exact fx_pos (PieceQ.mOk_spec hok hk).1
      · have hk' : (s.ps.getD j default).k ≠ 0 := by unfold PSetQ.kF at hk; omega
        obtain ⟨-, hkh, -⟩ := PieceQ.mOk_spec hok hk'
        have hκ := PieceQ.kappa_mem hok
        unfold PSetQ.NF
        rw [← hδj]
        have : fx P (s.ps.getD j default).kh < 1 := by
          have := GBound.fx_lt_fx hkh; rwa [fx_one] at this
        linarith [hκ.2.1]
  have hG' := hG hRH (fx P iv.n1) (fx P iv.n2) (fx P s.dn) s.ps.length s.bF s.NF s.SF s.σF
    s.cF s.lamF s.kF iv.j0 (fx P iv.nl) (L_facts h).1 (GBound.fx_lt_fx h3) hadm hj0
    hT10
  have key := (hG' x hx0 hx1 hx2).1
  have hGle := G_le h hs hK hc
  unfold boundQ
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg hx0.le _))
  refine le_trans hGle ?_
  exact mul_le_mul_of_nonneg_left (GBound.div_log_mono (by linarith) hx1) hc0

end IvQ

/-! ### Chains of intervals -/

def chainOkQ : List (PSetQ × IvQ) → Bool
  | a :: b :: rest => b.2.n1 ≤ a.2.n2 && chainOkQ (b :: rest)
  | _ => true

lemma cover : ∀ (L : List (PSetQ × IvQ)) (y : ℝ), chainOkQ L = true → L ≠ [] →
    (∀ p ∈ L.head?, fx P p.2.n1 ≤ y) → (∀ p ∈ L.getLast?, y ≤ fx P p.2.n2) →
    ∃ p ∈ L, fx P p.2.n1 ≤ y ∧ y ≤ fx P p.2.n2
  | [], _, _, hne, _, _ => absurd rfl hne
  | [a], y, _, _, h1, h2 => ⟨a, List.mem_singleton_self a, h1 a rfl, h2 a rfl⟩
  | a :: b :: rest, y, hc, _, h1, h2 => by
    simp only [chainOkQ, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases le_or_gt y (fx P a.2.n2) with hy | hy
    · exact ⟨a, List.mem_cons_self .., h1 a rfl, hy⟩
    · obtain ⟨p, hp, hp1, hp2⟩ := cover (b :: rest) y hc.2 (List.cons_ne_nil _ _)
        (fun p hp ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp; exact (fx_mono hc.1).trans hy.le)
        (fun p hp ↦ h2 p (by simpa [List.getLast?_cons_cons] using hp))
      exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩

/-- **The bound on a chain**, as `GBound.chain_bound`. -/
theorem chain_bound (hG : lemma_4_4_qrh) (hσ : lemma_3_4_i_qrh) (hRH : QuasiRH (7 / 8))
    (L : List (PSetQ × IvQ)) (hL : ∀ p ∈ L, p.1.ok = true ∧
      (∀ pc ∈ p.1.ps, ∀ θ, modelXQ pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true)
    (hK : ∀ p ∈ L, ∀ pc ∈ p.1.ps, pc.ModelOK)
    (hch : chainOkQ L = true) (hne : L ≠ []) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ p ∈ L, fx P p.2.cn ≤ c) {x : ℝ} (hx0 : 0 < x)
    (h1 : ∀ p ∈ L.head?, fx P p.2.n1 ≤ Real.log x) (h2 : ∀ p ∈ L.getLast?, Real.log x ≤ fx P p.2.n2) :
    |mertens x| ≤ boundQ c x := by
  obtain ⟨p, hp, hp1, hp2⟩ := cover L (Real.log x) hch hne h1 h2
  obtain ⟨hs, hS, hiv⟩ := hL p hp
  exact IvQ.mertens_le hG hσ hRH hs hS (hK p hp) hiv (hc p hp) hc0 hx0 hp1 hp2

end MertensNote.GBoundQ
