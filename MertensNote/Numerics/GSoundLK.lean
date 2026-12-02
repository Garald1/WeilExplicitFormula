/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.GSoundL
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Soundness of the scaled check of `G`: `ϱ`, `𝔐_j` and `𝔈_j` in logarithms

For a piece with `k_j ≥ 1` that passes `PieceL.ok`: `ϱ ≤ e^{lr}` (`rho_le`), with Stirling's
bounds `n log n - n + (1/2) log(2πn) ≤ log n! ≤ n log n - n + (1/2) log n + 1`
(`Stirling.le_log_factorial_stirling`, and `n! ≤ e√n (n/e)^n` from the monotonicity of the
Stirling sequence); `𝔐_j ≤ e^{Sm}` (`frakM_le`) from bounds `log G(±1)`, `log G(±λ_j)`; and
`𝔈_j ≤ e^{lE}` (`frakE_le`) from a bound for `σ̃_j`.
-/

namespace MertensNote.GBoundL

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.GBound Real

/-! ### Stirling -/

/-- `n! ≤ e √n (n/e)^n` for `n ≥ 1`. -/
lemma factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at h1
  unfold Stirling.stirlingSeq at h1
  have hpos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- `log n! ≤ n log n - n + (1/2) log n + 1` for `n ≥ 1`. -/
lemma log_factorial_le {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  have h := factorial_le_stirling hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ) ≤ Real.log (Real.exp 1 * Real.sqrt n * (n / Real.exp 1) ^ n) :=
        Real.log_le_log hf h
    _ = n * Real.log n - n + Real.log n / 2 + 1 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_exp, Real.log_sqrt hn0.le, Real.log_pow, Real.log_div hn0.ne' (by positivity),
          Real.log_exp]
        ring

lemma fz_ediv_two_le (a : ℤ) : fz (a / 2) ≤ fz a / 2 := by
  unfold fz
  have h : 2 * (a / 2) ≤ a := Int.mul_ediv_self_le (by norm_num)
  have h' : ((2 * (a / 2) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

lemma fz_half_le_ediv (a : ℤ) : fz a / 2 ≤ fz ((a + 1) / 2) := by
  unfold fz
  have h : a ≤ 2 * ((a + 1) / 2) := by omega
  have h' : (a : ℝ) ≤ ((2 * ((a + 1) / 2) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

lemma fz_one : fz (one : ℤ) = 1 := by rw [fz_natCast, fx_one]

/-- **`lfLo n l ≤ log n!`** for `l ≤ log n`. -/
theorem lfLo_le {n : ℕ} (hn : n ≠ 0) {l : ℤ} (hl : fz l ≤ Real.log n) :
    fz (PieceL.lfLo n l) ≤ Real.log (n.factorial : ℝ) := by
  have hS := Stirling.le_log_factorial_stirling hn
  have h2pi := log_two_pi_ge
  have hd := fz_ediv_two_le (l + l2pilo)
  unfold PieceL.lfLo
  rw [fz_add, fz_sub] at *
  have e1 : fz ((n : ℤ) * l) = n * fz l := by unfold fz; push_cast; ring
  have e2 : fz ((n : ℤ) * (one : ℤ)) = n := by
    have : ((n : ℤ) * (one : ℤ)) = ((n * one : ℕ) : ℤ) := by push_cast; ring
    rw [this, fz_natCast, fx_nat_mul_one]
  rw [e1, e2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm := mul_le_mul_of_nonneg_left hl hn0
  linarith

/-- **`log n! ≤ lfHi n l`** for `log n ≤ l`. -/
theorem le_lfHi {n : ℕ} (hn : n ≠ 0) {l : ℤ} (hl : Real.log n ≤ fz l) :
    Real.log (n.factorial : ℝ) ≤ fz (PieceL.lfHi n l) := by
  have hS := log_factorial_le hn
  have hd := fz_half_le_ediv l
  unfold PieceL.lfHi
  rw [fz_add, fz_add, fz_sub, fz_one]
  have e1 : fz ((n : ℤ) * l) = n * fz l := by unfold fz; push_cast; ring
  have e2 : fz ((n : ℤ) * (one : ℤ)) = n := by
    have : ((n : ℤ) * (one : ℤ)) = ((n * one : ℕ) : ℤ) := by push_cast; ring
    rw [this, fz_natCast, fx_nat_mul_one]
  rw [e1, e2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm := mul_le_mul_of_nonneg_left hl hn0
  linarith

lemma fz_zero' : fz 0 = 0 := by simp [fz]

lemma fz_max (a b : ℤ) : fz (max a b) = max (fz a) (fz b) := by
  rcases le_total a b with e | e
  · rw [max_eq_right e, max_eq_right (fz_mono e)]
  · rw [max_eq_left e, max_eq_left (fz_mono e)]

lemma fz_min (a b : ℤ) : fz (min a b) = min (fz a) (fz b) := by
  rcases le_total a b with e | e
  · rw [min_eq_left e, min_eq_left (fz_mono e)]
  · rw [min_eq_right e, min_eq_right (fz_mono e)]

lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- `cosh V ≤ e^{V - log 2 + e^{-2V}}`. -/
lemma cosh_le_exp_aux (V : ℝ) : Real.cosh V ≤ Real.exp (V - Real.log 2 + Real.exp (-(2 * V))) := by
  have hc : Real.cosh V = Real.exp V * (1 + Real.exp (-(2 * V))) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]; ring_nf
  have h2 : 1 + Real.exp (-(2 * V)) ≤ Real.exp (Real.exp (-(2 * V))) := by
    have := Real.add_one_le_exp (Real.exp (-(2 * V))); linarith
  rw [hc, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num)]
  have := Real.exp_pos V
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

/-! ### The model bounds of a piece -/

namespace PieceL

variable {pc : PieceL}

/-- The model bounds that a piece with `k_j ≥ 1` needs: `G(±1)`, `G(±λ_j)` (as logarithms) and
`σ̃_j`. -/
def ModelOK (pc : PieceL) : Prop :=
  pc.k ≠ 0 → modelG pc.pr.N pc.pr.δ 1 ≤ Real.exp (fz pc.lg1) ∧
    modelG pc.pr.N pc.pr.δ (-1) ≤ Real.exp (fz pc.lgm1) ∧
    modelG pc.pr.N pc.pr.δ (fx P pc.lamn) ≤ Real.exp (fz pc.lgl) ∧
    modelG pc.pr.N pc.pr.δ (-fx P pc.lamn) ≤ Real.exp (fz pc.lgml) ∧
    modelSigma pc.pr.N pc.pr.δ ≤ fx P pc.sg

lemma mOk_spec (h : pc.ok = true) (hk : pc.k ≠ 0) :
    0 < pc.lamn ∧ pc.kh < one ∧ 0 < mulLo P pc.sg pc.sg ∧ pc.i ≤ pc.k ∧
      logUp pc.VH pc.lV = true ∧ logDn ((2 * pc.k + 2) * one) pc.ln2 = true ∧
      (pc.i = 0 ∨ (logDn (mulLo P pc.lamn pc.VH) pc.ly = true ∧ logUp (2 * pc.i * one) pc.li = true)) ∧
      logDn pc.aL pc.la = true ∧ logUp pc.lamn pc.llh = true ∧
      pc.pr.lam / 2 ≤ 2 ^ (P + nsq) ∧ rangeOk pc.mTerms = true ∧ rangeOk pc.eTerms = true ∧
      scSum (pc.mTerms.map (·, one)) ≤ one ∧ scSum (pc.eTerms.map (·, one)) ≤ one := by
  have hm := (ok_spec h).2.2.2.2.2.2.2.2.2.2.2.2
  unfold mOk at hm
  rw [ite_eq_right hk] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := hm
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

lemma mOk_zero (h : pc.ok = true) (hk : pc.k = 0) : pc.S ≤ pc.Sm := by
  have hm := (ok_spec h).2.2.2.2.2.2.2.2.2.2.2.2
  unfold mOk at hm
  rw [ite_eq_left hk, decide_eq_true_eq] at hm
  exact hm

/-- A term of `P_k`. -/
lemma term_le_evenTaylor (k : ℕ) {i : ℕ} (hi : i ≤ k) (y : ℝ) :
    y ^ (2 * i) / (2 * i).factorial ≤ evenTaylor k y := by
  unfold evenTaylor
  refine Finset.single_le_sum (f := fun j ↦ y ^ (2 * j) / (2 * j).factorial)
    (fun j _ ↦ div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg y) j) (by positivity))
    (Finset.mem_range.mpr (show i < k + 1 by omega))

lemma one_le_evenTaylor (k : ℕ) (y : ℝ) : 1 ≤ evenTaylor k y := by
  have := term_le_evenTaylor k (Nat.zero_le k) y
  simpa using this

/-- **`ϱ ≤ e^{lr}`.** -/
theorem rho_le (h : pc.ok = true) (hk : pc.k ≠ 0) :
    rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) ≤ Real.exp (fz pc.lr) := by
  obtain ⟨hlam, -, -, hik, hlV, hln2, hiy, -⟩ := mOk_spec h hk
  set V := fx P pc.S + fx P pc.cn with hVdef
  have hVe : V = fx P pc.VH := by unfold VH; rw [fx_add]
  have hV0 : 0 ≤ V := by rw [hVe]; exact fx_nonneg _ _
  -- the numerator
  have hnum0 : 0 ≤ Real.cosh V - evenTaylor pc.k V := cosh_sub_evenTaylor_nonneg _ _
  have hcosh : Real.cosh V - evenTaylor pc.k V ≤ Real.exp (fz pc.lcosh) := by
    have h1 : Real.cosh V - evenTaylor pc.k V ≤ Real.cosh V := by
      linarith [evenTaylor_nonneg pc.k V]
    refine h1.trans ?_
    have he : Real.exp (-(2 * V)) ≤ fx P (expHi (-((2 * pc.VH : ℕ) : ℤ))) := by
      have h0 : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
      have := expHi_spec (z := -((2 * pc.VH : ℕ) : ℤ)) (by omega)
      have e : fz (-((2 * pc.VH : ℕ) : ℤ)) = -(2 * V) := by
        rw [fz_neg, fz_natCast, fx_mul_nat, hVe]; push_cast; ring
      rwa [e] at this
    have hl2 := log2_mem.1
    refine (cosh_le_exp_aux V).trans (Real.exp_le_exp.mpr ?_)
    unfold lcosh
    rw [fz_add, fz_sub, fz_natCast, fz_natCast, ← hVe]
    linarith
  have hnum : Real.cosh V - evenTaylor pc.k V ≤ Real.exp (fz pc.lnum) := by
    unfold lnum
    split_ifs with hr
    · rw [fz_min]
      rw [show Real.exp (min (fz pc.lcosh) (fz pc.ltail)) =
          min (Real.exp (fz pc.lcosh)) (Real.exp (fz pc.ltail)) from
          Real.exp_monotone.map_min]
      refine le_min hcosh ?_
      -- the tail
      have hq : (0 : ℝ) < ((2 * pc.k + 3) * (2 * pc.k + 4) : ℕ) := by positivity
      have hrV : V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4)) ≤ fx P pc.rH := by
        have h1 : V ^ 2 ≤ fx P (mulHi P pc.VH pc.VH) := by
          rw [sq, hVe]; exact le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
        have h2 := fx_ceil_div_ge (mulHi P pc.VH pc.VH) ((2 * pc.k + 3) * (2 * pc.k + 4))
          (by positivity)
        push_cast at h2
        unfold rH
        calc V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4))
            ≤ fx P (mulHi P pc.VH pc.VH) / ((2 * pc.k + 3) * (2 * pc.k + 4)) := by gcongr
          _ ≤ _ := h2
      have hr1' : fx P pc.rH < 1 := by
        have := fx_lt_fx' hr
        rwa [fx_one] at this
      set r := V ^ 2 / ((2 * pc.k + 3) * (2 * pc.k + 4)) with hr_def
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := lt_of_le_of_lt hrV hr1'
      have ht := cosh_sub_evenTaylor_le pc.k hr1
      -- `V^{2k+2} ≤ e^{(2k+2) lV}`
      have hVl : V ≤ Real.exp (fz pc.lV) := by rw [hVe]; exact logUp_spec hlV
      have hpow : V ^ (2 * pc.k + 2) ≤ Real.exp (((2 * pc.k + 2 : ℕ) : ℝ) * fz pc.lV) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ hV0 hVl _
      -- `(2k+2)! ≥ e^{lfLo}`
      have hn2 : fz pc.ln2 ≤ Real.log ((2 * pc.k + 2 : ℕ) : ℝ) := by
        have := logDn_spec hln2
        rw [fx_nat_mul_one] at this
        rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
        exact this
      have hfact := lfLo_le (n := 2 * pc.k + 2) (by omega) hn2
      have hfpos : (0 : ℝ) < ((2 * pc.k + 2).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
      have hfe : Real.exp (fz (lfLo (2 * pc.k + 2) pc.ln2)) ≤ ((2 * pc.k + 2).factorial : ℝ) := by
        rw [← Real.exp_log hfpos]; exact Real.exp_le_exp.mpr hfact
      -- `1/(1 - r) ≤ e^{r/(1 - r)}`
      have hone : fx P (one - pc.rH) = 1 - fx P pc.rH := by rw [fx_sub_of_le hr.le, fx_one]
      have hpos : 0 < 1 - fx P pc.rH := by linarith
      have hq1 : r / (1 - r) ≤ fx P (divHi P pc.rH (one - pc.rH)) := by
        have h1 : r / (1 - r) ≤ fx P pc.rH / (1 - fx P pc.rH) := by
          rw [div_le_div_iff₀ (by linarith) hpos]; nlinarith
        exact h1.trans (le_divHi (by omega) (fx_nonneg _ _) le_rfl hone.le)
      have hinv : 1 / (1 - r) ≤ Real.exp (r / (1 - r)) := by
        have h1 : Real.log (1 - r) ≥ 1 - 1 / (1 - r) := by
          have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 - r)
          rw [one_div]; linarith
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / (1 - r))]
        apply Real.exp_le_exp.mpr
        rw [one_div, Real.log_inv]
        have hne : 1 - r ≠ 0 := by linarith
        have : 1 - 1 / (1 - r) = -(r / (1 - r)) := by field_simp; ring
        linarith
      calc Real.cosh V - evenTaylor pc.k V
          ≤ V ^ (2 * pc.k + 2) / (2 * pc.k + 2).factorial / (1 - r) := ht
        _ = V ^ (2 * pc.k + 2) * (1 / ((2 * pc.k + 2).factorial : ℝ)) * (1 / (1 - r)) := by ring
        _ ≤ Real.exp (((2 * pc.k + 2 : ℕ) : ℝ) * fz pc.lV) *
              Real.exp (-fz (lfLo (2 * pc.k + 2) pc.ln2)) *
              Real.exp (fx P (divHi P pc.rH (one - pc.rH))) := by
            refine mul_le_mul (mul_le_mul hpow ?_ (by positivity) (Real.exp_pos _).le)
              (hinv.trans (Real.exp_le_exp.mpr hq1)) (by positivity) (by positivity)
            rw [Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos _) hfe
        _ = Real.exp (fz pc.ltail) := by
            rw [← Real.exp_add, ← Real.exp_add]
            unfold ltail
            rw [fz_add, fz_sub, fz_natCast]
            congr 1
            have : fz (((2 * pc.k + 2 : ℕ) : ℤ) * pc.lV) = ((2 * pc.k + 2 : ℕ) : ℝ) * fz pc.lV := by
              unfold fz; push_cast; ring
            rw [this]; ring
    · exact hcosh
  -- the denominator
  have hden : Real.exp (fz pc.lden) ≤ evenTaylor pc.k (fx P pc.lamn * V) := by
    have hy0 : 0 ≤ fx P pc.lamn * V := mul_nonneg (fx_nonneg _ _) hV0
    unfold lden
    split_ifs with hi
    · rw [show fz 0 = 0 by simp [fz], Real.exp_zero]; exact one_le_evenTaylor _ _
    · rcases hiy with hi0 | ⟨hly, hli⟩
      · exact absurd hi0 hi
      rw [fz_max, fz_zero']
      rw [show Real.exp (max 0 (fz (((2 * pc.i : ℕ) : ℤ) * pc.ly - lfHi (2 * pc.i) pc.li))) =
          max (Real.exp 0) (Real.exp (fz (((2 * pc.i : ℕ) : ℤ) * pc.ly - lfHi (2 * pc.i) pc.li))) from
          Real.exp_monotone.map_max, Real.exp_zero]
      refine max_le (one_le_evenTaylor _ _) ?_
      refine le_trans ?_ (term_le_evenTaylor pc.k hik _)
      -- `y ≥ e^{ly}`, `(2i)! ≤ e^{lfHi}`
      have hy : Real.exp (fz pc.ly) ≤ fx P pc.lamn * V := by
        refine (logDn_spec hly).trans ?_
        rw [hVe]; exact mulLo_le le_rfl le_rfl
      have hli' : Real.log ((2 * pc.i : ℕ) : ℝ) ≤ fz pc.li := by
        have := logUp_spec hli
        have e : fx P (2 * pc.i * one) = ((2 * pc.i : ℕ) : ℝ) := by rw [fx_nat_mul_one]
        rw [e] at this
        have hp : (0 : ℝ) < ((2 * pc.i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * pc.i)
        rw [Real.log_le_iff_le_exp hp]; exact this
      have hf := le_lfHi (n := 2 * pc.i) (by omega) hli'
      have hfpos : (0 : ℝ) < ((2 * pc.i).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
      have hfe : ((2 * pc.i).factorial : ℝ) ≤ Real.exp (fz (lfHi (2 * pc.i) pc.li)) := by
        rw [← Real.exp_log hfpos]; exact Real.exp_le_exp.mpr hf
      have hpow : Real.exp (((2 * pc.i : ℕ) : ℝ) * fz pc.ly) ≤ (fx P pc.lamn * V) ^ (2 * pc.i) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hy _
      have e1 : fz (((2 * pc.i : ℕ) : ℤ) * pc.ly - lfHi (2 * pc.i) pc.li) =
          ((2 * pc.i : ℕ) : ℝ) * fz pc.ly - fz (lfHi (2 * pc.i) pc.li) := by
        rw [fz_sub]; unfold fz; push_cast; ring
      rw [e1, Real.exp_sub]
      exact div_le_div₀ (by positivity) hpow hfpos hfe
  have hden0 : 0 < evenTaylor pc.k (fx P pc.lamn * V) :=
    lt_of_lt_of_le one_pos (one_le_evenTaylor _ _)
  unfold rho33
  rw [← hVdef]
  calc (Real.cosh V - evenTaylor pc.k V) / evenTaylor pc.k (fx P pc.lamn * V)
      ≤ Real.exp (fz pc.lnum) / Real.exp (fz pc.lden) :=
        div_le_div₀ (Real.exp_pos _).le hnum (Real.exp_pos _) hden
    _ = Real.exp (fz pc.lr) := by rw [← Real.exp_sub]; unfold lr; rw [fz_sub]

lemma rho_nonneg' (k : ℕ) (S c lam : ℝ) : 0 ≤ rho33 k S c lam :=
  div_nonneg (cosh_sub_evenTaylor_nonneg _ _) (evenTaylor_nonneg _ _)

/-- Four or two terms: `∑ e^{u_i} ≤ e^{m}` from `∑ e^{u_i - m} ≤ 1`. -/
lemma sum_exp_le {us : List ℤ} {m : ℤ} (hr : rangeOk (us.map (· - m)) = true)
    (h : scSum ((us.map (· - m)).map (·, one)) ≤ one) :
    (us.map fun u ↦ Real.exp (fz u)).sum ≤ Real.exp (fz m) := by
  have h1 := sum_exp_le_one hr h
  rw [List.map_map] at h1
  have e : (us.map fun u ↦ Real.exp (fz u)).sum =
      Real.exp (fz m) * (us.map ((fun x ↦ Real.exp (fz x)) ∘ (· - m))).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun u _ ↦ ?_
    simp only [Function.comp_apply]
    rw [fz_sub, ← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos (fz m)
  nlinarith

/-- **`𝔐_j ≤ e^{Sm}`.** -/
theorem frakM_le (h : pc.ok = true) (hG : pc.ModelOK) :
    frakM pc.pr.N pc.pr.δ pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) ≤ Real.exp (fx P pc.Sm) := by
  unfold frakM
  split_ifs with hk
  · exact Real.exp_le_exp.mpr (fx_mono (mOk_zero h hk))
  obtain ⟨h1, h2, h3, h4, -⟩ := hG hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrm, -, hsm, -⟩ := mOk_spec h hk
  have hρ := rho_le h hk
  have hρ0 := rho_nonneg' pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn)
  have hc0 := fx_nonneg P pc.cn
  have hl0 := fx_nonneg P pc.lamn
  have hG0 := GBound.Piece.modelG_nonneg pc.pr.N pc.pr.δ
  -- the four exponents
  have hsum := sum_exp_le (us := [pc.lg1, pc.lgm1 - 2 * (pc.cn : ℤ),
      -(pc.cn : ℤ) + pc.lr + mulHi P pc.lamn pc.cn + pc.lgl,
      -(pc.cn : ℤ) + pc.lr - mulLo P pc.lamn pc.cn + pc.lgml]) (m := pc.Sm)
    (by simpa [mTerms] using hrm) (by simpa [mTerms] using hsm)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  rw [fz_natCast] at hsum
  have e2 : fz (pc.lgm1 - 2 * (pc.cn : ℤ)) = fz pc.lgm1 - 2 * fx P pc.cn := by
    rw [fz_sub]; unfold fz fx; push_cast; ring
  have e3 : fz (-(pc.cn : ℤ) + pc.lr + mulHi P pc.lamn pc.cn + pc.lgl) =
      -fx P pc.cn + fz pc.lr + fx P (mulHi P pc.lamn pc.cn) + fz pc.lgl := by
    rw [fz_add, fz_add, fz_add, fz_neg, fz_natCast, fz_natCast]
  have e4 : fz (-(pc.cn : ℤ) + pc.lr - mulLo P pc.lamn pc.cn + pc.lgml) =
      -fx P pc.cn + fz pc.lr - fx P (mulLo P pc.lamn pc.cn) + fz pc.lgml := by
    rw [fz_add, fz_sub, fz_add, fz_neg, fz_natCast, fz_natCast]
  rw [e2, e3, e4] at hsum
  have hlc : fx P pc.lamn * fx P pc.cn ≤ fx P (mulHi P pc.lamn pc.cn) :=
    le_mulHi hl0 hc0 le_rfl le_rfl
  have hlc' : fx P (mulLo P pc.lamn pc.cn) ≤ fx P pc.lamn * fx P pc.cn := mulLo_le le_rfl le_rfl
  have t2 : Real.exp (-2 * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (-1) ≤
      Real.exp (fz pc.lgm1 - 2 * fx P pc.cn) := by
    rw [show fz pc.lgm1 - 2 * fx P pc.cn = -2 * fx P pc.cn + fz pc.lgm1 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have t3 : Real.exp (-fx P pc.cn) * rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) *
      (Real.exp (fx P pc.lamn * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (fx P pc.lamn) +
        Real.exp (-fx P pc.lamn * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (-fx P pc.lamn)) ≤
      Real.exp (-fx P pc.cn + fz pc.lr + fx P (mulHi P pc.lamn pc.cn) + fz pc.lgl) +
        Real.exp (-fx P pc.cn + fz pc.lr - fx P (mulLo P pc.lamn pc.cn) + fz pc.lgml) := by
    have a1 : Real.exp (fx P pc.lamn * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (fx P pc.lamn) ≤
        Real.exp (fx P (mulHi P pc.lamn pc.cn) + fz pc.lgl) := by
      rw [Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr hlc) h3 (hG0 _) (Real.exp_pos _).le
    have a2 : Real.exp (-fx P pc.lamn * fx P pc.cn) * modelG pc.pr.N pc.pr.δ (-fx P pc.lamn) ≤
        Real.exp (-fx P (mulLo P pc.lamn pc.cn) + fz pc.lgml) := by
      rw [Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h4 (hG0 _) (Real.exp_pos _).le
    have a3 : Real.exp (-fx P pc.cn) * rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) ≤
        Real.exp (-fx P pc.cn + fz pc.lr) := by
      rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le
    have := mul_le_mul a3 (add_le_add a1 a2)
      (add_nonneg (mul_nonneg (Real.exp_pos _).le (hG0 _)) (mul_nonneg (Real.exp_pos _).le (hG0 _)))
      (Real.exp_pos _).le
    refine this.trans (le_of_eq ?_)
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  linarith

/-- One term of `𝔈`, as a logarithm: `(s/μ²)^k cosh(μc) e^{μ²σ̃²/2}` with `μ² = min(2k/σ̃², s)`,
`log s ≤ ls`, `s ≤ sH`. -/
theorem eTerm_le (h : pc.ok = true) (hk : pc.k ≠ 0) {s : ℝ} {ls : ℤ} {sH : ℕ} (hs0 : 0 < s)
    (hls : Real.log s ≤ fz ls) (hsH : s ≤ fx P sH) :
    let μ := Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2) s)
    (s / μ ^ 2) ^ pc.k * Real.cosh (μ * fx P pc.cn) * Real.exp (μ ^ 2 * fx P pc.sg ^ 2 / 2) ≤
      Real.exp (fz ((pc.k : ℤ) * max (ls - pc.la) 0 +
        mulHi P (GBound.Piece.sqrtH (min pc.aH sH)) pc.cn + pc.eArg sH)) := by
  intro μ
  obtain ⟨-, -, hsg, -, -, -, -, hla, -⟩ := mOk_spec h hk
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
  have hla' : Real.exp (fz pc.la) ≤ a := (logDn_spec hla).trans haL
  have ha0 : 0 < a := (Real.exp_pos _).trans_le hla'
  have hlog_a : fz pc.la ≤ Real.log a := by
    rw [← Real.exp_le_exp, Real.exp_log ha0]; exact hla'
  set m := min a s with hm
  have hm0 : 0 < m := lt_min ha0 hs0
  have hμ2 : μ ^ 2 = m := Real.sq_sqrt hm0.le
  have hmH : m ≤ fx P (min pc.aH sH) := by
    rw [fx_min]; exact min_le_min haH hsH
  -- `(s/μ²)^k`
  have hq : (s / μ ^ 2) ^ pc.k ≤ Real.exp (fz ((pc.k : ℤ) * max (ls - pc.la) 0)) := by
    rw [hμ2]
    have hsm : 0 < s / m := div_pos hs0 hm0
    have hl : Real.log (s / m) ≤ max (fz ls - fz pc.la) 0 := by
      rw [Real.log_div hs0.ne' hm0.ne']
      rcases le_total a s with e | e
      · rw [hm, min_eq_left e]
        exact le_max_of_le_left (by linarith)
      · rw [hm, min_eq_right e, sub_self]
        exact le_max_right _ _
    have e : fz ((pc.k : ℤ) * max (ls - pc.la) 0) = pc.k * max (fz ls - fz pc.la) 0 := by
      have : fz (max (ls - pc.la) 0) = max (fz ls - fz pc.la) 0 := by
        rw [fz_max, fz_sub, fz_zero']
      rw [← this]; unfold fz; push_cast; ring
    rw [e, ← Real.exp_log (pow_pos hsm _), Real.log_pow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  -- `cosh(μc) ≤ e^{μc}`
  have hμ : μ ≤ fx P (GBound.Piece.sqrtH (min pc.aH sH)) :=
    (Real.sqrt_le_sqrt hmH).trans (GBound.Piece.sqrt_le_sqrtH _)
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hc0 := fx_nonneg P pc.cn
  have hcosh : Real.cosh (μ * fx P pc.cn) ≤
      Real.exp (fx P (mulHi P (GBound.Piece.sqrtH (min pc.aH sH)) pc.cn)) := by
    refine (cosh_le_exp_of_nonneg (mul_nonneg hμ0 hc0)).trans (Real.exp_le_exp.mpr ?_)
    exact le_mulHi hμ0 hc0 hμ le_rfl
  -- `e^{μ²σ²/2}`
  have hexp : Real.exp (μ ^ 2 * σ ^ 2 / 2) ≤ Real.exp (fx P (pc.eArg sH)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hμ2]
    have h1 : m * σ ^ 2 ≤ fx P (mulHi P (min pc.aH sH) (mulHi P pc.sg pc.sg)) :=
      le_mulHi hm0.le (sq_nonneg _) hmH hσ2'
    have h2 := fx_ceil_div_ge (mulHi P (min pc.aH sH) (mulHi P pc.sg pc.sg)) 2 (by norm_num)
    unfold eArg
    push_cast at h2
    linarith
  rw [fz_add, fz_add, fz_natCast, fz_natCast, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hq hcosh (Real.cosh_pos _).le (Real.exp_pos _).le) hexp
    (Real.exp_pos _).le (by positivity)

/-- **`𝔈_j ≤ e^{lE}`.** -/
theorem frakE_le (h : pc.ok = true) :
    frakE pc.pr.N pc.k (fx P pc.S) (fx P pc.sg) (fx P pc.cn) (fx P pc.lamn) ≤
      Real.exp (fz pc.lE) := by
  unfold frakE
  split_ifs with hk
  · exact (Real.exp_pos _).le
  obtain ⟨hlam, -, -, -, -, -, -, -, hllh, hlam2, -, hre, -, hse⟩ := mOk_spec h hk
  have hN := one_lt_N h
  have hN0 : 0 < pc.pr.N := by linarith
  have hNs : pc.pr.N ^ (1 / 2 : ℝ) = Real.exp (fx P (pc.pr.lam / 2)) := by
    rw [Real.rpow_def_of_pos hN0, GBound.Piece.fx_lam_half]; ring_nf
  have hlam2' : ((pc.pr.lam / 2 : ℕ) : ℤ) ≤ 2 ^ (P + nsq) := by exact_mod_cast hlam2
  have hbH : pc.pr.N ^ (1 / 2 : ℝ) ≤ fx P pc.bH := by
    rw [hNs]; have := expHi_spec hlam2'; rwa [fz_natCast] at this
  have hl0 := fx_nonneg P pc.lamn
  have hlpos : 0 < fx P pc.lamn := fx_pos hlam
  have hb2H : fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ) ≤ fx P pc.b2H := by
    rw [sq]
    exact le_mulHi (mul_nonneg hl0 hl0) (by positivity) (le_mulHi hl0 hl0 le_rfl le_rfl) hbH
  have hls1 : Real.log (pc.pr.N ^ (1 / 2 : ℝ)) ≤ fz ((pc.pr.lam / 2 : ℕ) : ℤ) := by
    rw [hNs, Real.log_exp, fz_natCast]
  have hlogl : Real.log (fx P pc.lamn) ≤ fz pc.llh := by
    rw [Real.log_le_iff_le_exp hlpos]; exact logUp_spec hllh
  have hls2 : Real.log (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ)) ≤
      fz (2 * pc.llh + ((pc.pr.lam / 2 : ℕ) : ℤ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, fz_add]
    have h2 : fz (2 * pc.llh) = 2 * fz pc.llh := by unfold fz; push_cast; ring
    have h2' : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2, h2']
    linarith
  have t1 := eTerm_le h hk (by positivity) hls1 hbH
  have t2 := eTerm_le h hk (by positivity) hls2 hb2H
  dsimp only at t1 t2 ⊢
  have hρ := rho_le h hk
  have hρ0 := rho_nonneg' pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn)
  have hpi : 12 * π ≤ Real.exp (fz l12pi) := by
    have hc : constsL = true := by decide +kernel
    simp only [constsL, Bool.and_eq_true] at hc
    refine le_trans ?_ (logUp_spec hc.1)
    rw [fx_mul_nat]; push_cast; linarith [pi_mem.2]
  -- the two exponents
  have hsum := sum_exp_le (us := [l12pi - pc.cn + pc.lE1, l12pi - pc.cn + pc.lr + pc.lE2])
    (m := pc.lE) (by simpa [eTerms] using hre) (by simpa [eTerms] using hse)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  set X := (pc.pr.N ^ (1 / 2 : ℝ) / Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (pc.pr.N ^ (1 / 2 : ℝ))) ^ 2) ^ pc.k * Real.cosh (Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (pc.pr.N ^ (1 / 2 : ℝ))) * fx P pc.cn) * Real.exp (Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (pc.pr.N ^ (1 / 2 : ℝ))) ^ 2 * fx P pc.sg ^ 2 / 2) with hX
  set Y := (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ) / Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
    (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ))) ^ 2) ^ pc.k * Real.cosh (Real.sqrt
    (min (2 * pc.k / fx P pc.sg ^ 2) (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ))) * fx P pc.cn) *
    Real.exp (Real.sqrt (min (2 * pc.k / fx P pc.sg ^ 2)
      (fx P pc.lamn ^ 2 * pc.pr.N ^ (1 / 2 : ℝ))) ^ 2 * fx P pc.sg ^ 2 / 2) with hY
  have hY0 : 0 ≤ Y := by
    rw [hY]; exact mul_nonneg (mul_nonneg (by positivity) (Real.cosh_pos _).le) (Real.exp_pos _).le
  have hX' : X ≤ Real.exp (fz pc.lE1) := t1
  have hY' : Y ≤ Real.exp (fz pc.lE2) := t2
  have e1 : fz (l12pi - pc.cn + pc.lE1) = fz l12pi - fx P pc.cn + fz pc.lE1 := by
    rw [fz_add, fz_sub, fz_natCast]
  have e2 : fz (l12pi - pc.cn + pc.lr + pc.lE2) = fz l12pi - fx P pc.cn + fz pc.lr + fz pc.lE2 := by
    rw [fz_add, fz_add, fz_sub, fz_natCast]
  rw [e1, e2] at hsum
  have hc : 12 * π * Real.exp (-fx P pc.cn) ≤ Real.exp (fz l12pi - fx P pc.cn) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le
  have hc0 : 0 ≤ 12 * π * Real.exp (-fx P pc.cn) := by have := Real.pi_pos; positivity
  calc _ = 12 * π * Real.exp (-fx P pc.cn) * X +
        12 * π * Real.exp (-fx P pc.cn) * (rho33 pc.k (fx P pc.S) (fx P pc.cn) (fx P pc.lamn) * Y) := by
        rw [hY]; ring
    _ ≤ Real.exp (fz l12pi - fx P pc.cn) * Real.exp (fz pc.lE1) +
        Real.exp (fz l12pi - fx P pc.cn) * (Real.exp (fz pc.lr) * Real.exp (fz pc.lE2)) := by
        refine add_le_add (mul_le_mul hc hX' (by rw [hX]; positivity) (Real.exp_pos _).le)
          (mul_le_mul hc (mul_le_mul hρ hY' hY0 (Real.exp_pos _).le)
            (mul_nonneg hρ0 hY0) (Real.exp_pos _).le)
    _ = Real.exp (fz l12pi - fx P pc.cn + fz pc.lE1) +
        Real.exp (fz l12pi - fx P pc.cn + fz pc.lr + fz pc.lE2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := hsum

lemma frakE_nonneg' {N : ℝ} (hN : 0 ≤ N) (k : ℕ) (S σt c lam : ℝ) : 0 ≤ frakE N k S σt c lam :=
  GBound.Piece.frakE_nonneg hN k S σt c lam

/-- **The term of a piece** in `Σ`: for `e^{b} < ĀT̄`, the integral `I` of the piece with
`e^{C + Sm} I ≤ X`: `e^C I 𝔐 + ω 𝔈 ≤ X + e^{omArg + lE} Y_E` (`0` for `k_j = 0`). -/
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
    0 ≤ t ∧ t ≤ X + (if pc.k = 0 then 0 else
      Real.exp (fz (pc.omArg + pc.lE)) * fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH)))) := by
  intro σt lam t
  have hN := one_lt_N h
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
  have hM0 := GBound.Piece.frakM_nonneg pc.pr.N pc.pr.δ pc.k (fx P pc.S) (fx P pc.cn) lam
  have hE0 := frakE_nonneg' (by linarith : (0 : ℝ) ≤ pc.pr.N) pc.k (fx P pc.S) σt (fx P pc.cn) lam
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
      (if pc.k = 0 then 0 else
        Real.exp (fz (pc.omArg + pc.lE)) * fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH)))) := by
    by_cases hk : pc.k = 0
    · have hE : frakE pc.pr.N pc.k (fx P pc.S) σt (fx P pc.cn) lam = 0 := by
        unfold frakE; exact ite_eq_left hk
      rw [hE, mul_zero, ite_eq_left hk]
    · have hlam : lam = fx P pc.lamn := ite_eq_right hk
      have hσt : σt = fx P pc.sg := ite_eq_right hk
      have hE := frakE_le h
      rw [← hlam, ← hσt] at hE
      have hw := omega_le h hT hA2 hlT
      rw [ite_eq_right hk, fz_add, Real.exp_add]
      set W := fx P (A2 - expLo (2 * ((pc.b : ℤ) - lTH)))
      calc _ ≤ W * Real.exp (fz pc.omArg) * Real.exp (fz pc.lE) :=
            mul_le_mul hw hE hE0 (mul_nonneg (fx_nonneg _ _) (Real.exp_pos _).le)
        _ = _ := by ring
  refine ⟨?_, ?_⟩
  · show 0 ≤ _ + _
    exact add_nonneg (mul_nonneg (mul_nonneg hC.le hI0) hM0) (mul_nonneg (mul_nonneg hw0 hamp0) hE0)
  · show _ + _ ≤ _
    linarith

end PieceL

end MertensNote.GBoundL
