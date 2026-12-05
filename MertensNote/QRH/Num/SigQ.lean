/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.BigQ
import MertensNote.Numerics.ModelL

/-!
# `σ̃*` for a pair (QRH)

`σ̃* = ∑_j √W_j`, `W_j = (1/2) ∑_{p^j < N} (a*_{p^j})² p^{j/2}`. For the primes `p < 1000` the
bounds `a_j ≥ a*_{p^j}`, `u_j ≥ (a*_{p^j})² p^{j/2}`, `j ≤ h`, are computed along a list
(`SQ.bnds`): `a_j = aH_j` (the enclosures of the certificate) and `u_j = a_j² th^{4j}` for
`j ≤ hx`; beyond, `a_j = lh·IsH·rH^j` (`SQ.coeff_tail_le`) and `u_j = (lh·IsH·rH^j)² th^{4j}`,
carried along as one number. For the primes `p ≥ 1000`,
`∑ (a*_p)² p^{1/2} ≤ Wb` (`SCertQ.big_le`) and, for `j ≥ 2`,
`(a*_{p^j})² p^{j/2} ≤ 4·1000^{-5(j-1)/4} (a*_p)² p^{1/2}` (`coeffAQ_pow_sq_le`), with
`1000^{-5/4} ≤ q54`. `SigQ.sound` gives `σ̃* ≤ ∑_j t_j` from `W_j ≤ t_j²`.
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval MertensNote.ModelL
  Finset

/-! ### The powers of the primes `p ≥ 1000` -/

/-- `1000^{-5/4} ≤ q54/2^64` (`1000^{5/4} ≥ 5623`), `1000^{-7/4} ≤ q74/2^64` (`1000^{7/4} ≥ 177827`). -/
def q54 : ℕ := (2 ^ P + 5622) / 5623
def q74 : ℕ := (2 ^ P + 177826) / 177827

lemma q54_ge : (1000 : ℝ) ^ (-(5 / 4) : ℝ) ≤ fx P q54 := by
  have h1 : (5623 : ℝ) ≤ (1000 : ℝ) ^ (5 / 4 : ℝ) := by
    rw [show (5623 : ℝ) = ((5623 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    rw [show (1000 : ℝ) ^ (5 / 4 : ℝ) = ((1000 : ℝ) ^ (5 : ℝ)) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  rw [Real.rpow_neg (by norm_num)]
  refine (inv_anti₀ (by norm_num) h1).trans ?_
  have := fx_div_le_divNatHi (2 ^ P) 5623 (by norm_num)
  rw [fx_two_pow] at this
  unfold divNatHi at this
  rw [inv_eq_one_div]
  exact this

lemma q74_ge : (1000 : ℝ) ^ (-(7 / 4) : ℝ) ≤ fx P q74 := by
  have h1 : (177827 : ℝ) ≤ (1000 : ℝ) ^ (7 / 4 : ℝ) := by
    rw [show (177827 : ℝ) = ((177827 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    rw [show (1000 : ℝ) ^ (7 / 4 : ℝ) = ((1000 : ℝ) ^ (7 : ℝ)) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  rw [Real.rpow_neg (by norm_num)]
  refine (inv_anti₀ (by norm_num) h1).trans ?_
  have := fx_div_le_divNatHi (2 ^ P) 177827 (by norm_num)
  rw [fx_two_pow] at this
  unfold divNatHi at this
  rw [inv_eq_one_div]
  exact this

/-- For `p ≥ 1000`: `(a*_{p^j})² p^{j/2} ≤ 4 (1000^{-5/4})^{j-1} (a*_p)² p^{1/2}` and
`(a*_{p^j})² ≤ 4 (1000^{-7/4})^{j-1} (a*_p)²`. -/
lemma coeffAQ_pow_sq_le {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) {p j : ℕ} (hp : p.Prime)
    (hp1000 : 1000 ≤ p) (hj : 1 ≤ j) (hpj : ((p ^ j : ℕ) : ℝ) < N) :
    coeffAQ N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) ≤
        4 * ((1000 : ℝ) ^ (-(5 / 4) : ℝ)) ^ (j - 1) * (coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ)) ∧
      coeffAQ N δ (p ^ j) ^ 2 ≤ 4 * ((1000 : ℝ) ^ (-(7 / 4) : ℝ)) ^ (j - 1) * coeffAQ N δ p ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1000' : (1000 : ℝ) ≤ p := by exact_mod_cast hp1000
  have hpN : (p : ℝ) < N := by
    have : (p : ℝ) ≤ ((p ^ j : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow (by omega) p
    linarith
  have hle := coeffAQ_pow_le hN hδ hp hj hpj
  have hj0 := QRH.coeffAQ_nonneg (by linarith) hδ hpj.le
  have ha0 := QRH.coeffAQ_nonneg (by linarith) hδ hpN.le
  set r : ℝ := (p : ℝ) ^ (-(7 / 8) * (j - 1 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
  have hsq : coeffAQ N δ (p ^ j) ^ 2 ≤ 4 * r ^ 2 * coeffAQ N δ p ^ 2 := by
    have := pow_le_pow_left₀ hj0 hle 2
    nlinarith
  have hjr : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj]; simp
  -- `r² p^{(j-1)/2} = (p^{-5/4})^{j-1}`, `r² = (p^{-7/4})^{j-1}`
  have e1 : r ^ 2 * (p : ℝ) ^ (((j : ℝ) - 1) / 2) = ((p : ℝ) ^ (-(5 / 4) : ℝ)) ^ (j - 1) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0,
      ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, hjr]
    congr 1; ring
  have e2 : r ^ 2 = ((p : ℝ) ^ (-(7 / 4) : ℝ)) ^ (j - 1) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hp0.le, hjr]
    congr 1; ring
  have e3 : ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (((j : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
    congr 1; ring
  have m54 : ((p : ℝ) ^ (-(5 / 4) : ℝ)) ^ (j - 1) ≤ ((1000 : ℝ) ^ (-(5 / 4) : ℝ)) ^ (j - 1) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _)
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hp1000' (by norm_num)) _
  have m74 : ((p : ℝ) ^ (-(7 / 4) : ℝ)) ^ (j - 1) ≤ ((1000 : ℝ) ^ (-(7 / 4) : ℝ)) ^ (j - 1) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _)
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hp1000' (by norm_num)) _
  have hs0 : 0 ≤ (p : ℝ) ^ (((j : ℝ) - 1) / 2) := Real.rpow_nonneg hp0.le _
  have hs1 : 0 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hp0.le _
  constructor
  · rw [e3]
    calc coeffAQ N δ (p ^ j) ^ 2 * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (((j : ℝ) - 1) / 2))
        ≤ 4 * r ^ 2 * coeffAQ N δ p ^ 2 * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (((j : ℝ) - 1) / 2)) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg hs1 hs0)
      _ = 4 * (r ^ 2 * (p : ℝ) ^ (((j : ℝ) - 1) / 2)) * (coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ)) := by
          ring
      _ ≤ _ := by
          rw [e1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m54 (by norm_num))
            (mul_nonneg (sq_nonneg _) hs1)
  · rw [e2] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m74 (by norm_num))
      (sq_nonneg _))

/-- `[x, xq, xq², …]` (`n` terms), rounded up. -/
def geoL (q : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => x :: geoL q n (mulHi P x q)

lemma geoL_length (q : ℕ) : ∀ (n x : ℕ), (geoL q n x).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [geoL, List.length_cons, geoL_length q n]

lemma geoL_getD (q : ℕ) : ∀ (n x i : ℕ), i < n → fx P x * fx P q ^ i ≤ fx P ((geoL q n x).getD i 0)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x, 0, _ => by simp [geoL]
  | n + 1, x, i + 1, h => by
    rw [geoL, List.getD_cons_succ]
    refine le_trans ?_ (geoL_getD q n (mulHi P x q) i (by omega))
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
      (pow_nonneg (fx_nonneg _ _) _)

/-- The bounds for `j = 1, …, n`: `W`, then `4Wq`, `4Wq²`, … . -/
def bigList (W q : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => W :: geoL q n (4 * mulHi P W q)

lemma bigList_length (W q : ℕ) : ∀ n, (bigList W q n).length = n
  | 0 => rfl
  | n + 1 => by rw [bigList, List.length_cons, geoL_length]

lemma bigList_getD (W q : ℕ) {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (if j = 1 then fx P W else 4 * fx P q ^ (j - 1) * fx P W) ≤ fx P ((bigList W q n).getD (j - 1) 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  split_ifs with h1
  · subst h1; simp [bigList]
  · have hidx : j - 1 = (j - 2) + 1 := by omega
    rw [bigList, hidx, List.getD_cons_succ]
    refine le_trans ?_ (geoL_getD q m _ (j - 2) (by omega))
    have h4 : 4 * (fx P W * fx P q) ≤ fx P (4 * mulHi P W q) := by
      rw [fx_mul_nat]; push_cast
      exact mul_le_mul_of_nonneg_left (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
        (by norm_num)
    calc 4 * fx P q ^ (j - 2 + 1) * fx P W = 4 * (fx P W * fx P q) * fx P q ^ (j - 2) := by
          rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (pow_nonneg (fx_nonneg _ _) _)

/-! ### The primes below `1000` -/

/-- The bounds `(a_j, u_j)`, `j = j₀, …, j₀ + n - 1`: while the list `as` lasts, `a_j` its next
claimed `aH` and `u_j = a_j² S` with `S ≥ p^{j/2}`; beyond, `a_j = T` (`T ≥ lh IsH rH^j`) and
`u_j = U` (`U ≥ (lh IsH rH^j)² p^{j/2}`, carried along with the factor `R ≥ rH² p^{1/2}`: computing
`T² S` would underflow). -/
def bWalk (rH th4 R : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _, _ => []
  | n + 1, [], T, S, U =>
      (T, U) :: bWalk rH th4 R n [] (mulHi P T rH) (mulHi P S th4) (mulHi P U R)
  | n + 1, a :: as, T, S, U =>
      (a.2, mulHi P (mulHi P a.2 a.2) S) ::
        bWalk rH th4 R n as (mulHi P T rH) (mulHi P S th4) (mulHi P U R)

lemma bWalk_length (rH th4 R : ℕ) : ∀ (n : ℕ) (as : List (ℕ × ℕ)) (T S U : ℕ),
    (bWalk rH th4 R n as T S U).length = n
  | 0, _, _, _, _ => rfl
  | n + 1, [], T, S, U => by rw [bWalk, List.length_cons, bWalk_length rH th4 R n]
  | n + 1, _ :: as, T, S, U => by rw [bWalk, List.length_cons, bWalk_length rH th4 R n]

namespace SQ

variable (sp : SQ)

/-- `th⁴ ≥ p^{1/2}`. -/
def th4 : ℕ := IEval.powHi P sp.th 4

/-- `lh IsH rH`, rounded up. -/
def T0 : ℕ := mulHi P sp.lh (mulHi P sp.IsH sp.rH)

/-- The bounds `(a_j, u_j)`, `j = 1, …, h`. -/
def bnds : List (ℕ × ℕ) :=
  bWalk sp.rH sp.th4 (mulHi P (mulHi P sp.rH sp.rH) sp.th4) sp.h sp.as sp.T0 sp.th4
    (mulHi P (mulHi P sp.T0 sp.T0) sp.th4)

variable {qp : QPair} {sp}

lemma bnds_length : sp.bnds.length = sp.h := bWalk_length _ _ _ _ _ _ _ _

/-- **The bounds of the list.** -/
theorem bnds_le (hq : qp.ok = true) (h : sp.ok qp = true) (hp : sp.p.Prime) {j : ℕ} (hj : 1 ≤ j)
    (hjh : j ≤ sp.h) :
    coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) ≤ fx P (sp.bnds.getD (j - 1) (0, 0)).1 ∧
      coeffAQ qp.pr.N qp.pr.δ (sp.p ^ j) ^ 2 * ((sp.p : ℝ) ^ j) ^ (1 / 2 : ℝ) ≤
        fx P (sp.bnds.getD (j - 1) (0, 0)).2 := by
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hp2, -⟩ := ok_spec h
  have hp0 : (0 : ℝ) < sp.p := by exact_mod_cast (by omega : 0 < sp.p)
  have hth4 : (sp.p : ℝ) ^ (1 / 2 : ℝ) ≤ fx P sp.th4 := by
    have ht := (pow_mem (root_mem' h) 4).2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le] at ht
    norm_num at ht
    exact ht
  set R := mulHi P (mulHi P sp.rH sp.rH) sp.th4 with hRdef
  have hR : fx P sp.rH ^ 2 * (sp.p : ℝ) ^ (1 / 2 : ℝ) ≤ fx P R := by
    rw [sq]
    exact le_mulHi (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _)) (Real.rpow_nonneg hp0.le _)
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl) hth4
  set g : ℕ → ℝ := fun i ↦ fx P sp.lh * fx P sp.IsH * fx P sp.rH ^ i with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i ↦ by
    simp only [hg]; exact mul_nonneg (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _))
      (pow_nonneg (fx_nonneg _ _) _)
  have hsq : ∀ i, ((sp.p : ℝ) ^ (i + 1 + 1)) ^ (1 / 2 : ℝ) =
      ((sp.p : ℝ) ^ (i + 1)) ^ (1 / 2 : ℝ) * (sp.p : ℝ) ^ (1 / 2 : ℝ) := fun i ↦ by
    rw [pow_succ, Real.mul_rpow (by positivity) hp0.le]
  -- the walk, with its invariants
  have key : ∀ (n i : ℕ) (as : List (ℕ × ℕ)) (T S U : ℕ), i + n ≤ sp.h →
      as = sp.as.drop i → g (i + 1) ≤ fx P T →
      ((sp.p : ℝ) ^ (i + 1)) ^ (1 / 2 : ℝ) ≤ fx P S →
      g (i + 1) ^ 2 * ((sp.p : ℝ) ^ (i + 1)) ^ (1 / 2 : ℝ) ≤ fx P U →
      ∀ k < n, coeffAQ qp.pr.N qp.pr.δ (sp.p ^ (i + k + 1)) ≤
          fx P ((bWalk sp.rH sp.th4 R n as T S U).getD k (0, 0)).1 ∧
        coeffAQ qp.pr.N qp.pr.δ (sp.p ^ (i + k + 1)) ^ 2 * ((sp.p : ℝ) ^ (i + k + 1)) ^ (1 / 2 : ℝ) ≤
          fx P ((bWalk sp.rH sp.th4 R n as T S U).getD k (0, 0)).2 := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ _ _ _ k hk; omega
    | succ n ih =>
      intro i as T S U hin has hT hS hU k hk
      have ha0 : 0 ≤ coeffAQ qp.pr.N qp.pr.δ (sp.p ^ (i + 1)) := by
        obtain ⟨-, hyN, -⟩ := pow_facts h (j := i + 1) (by omega) (by omega)
        exact QRH.coeffAQ_nonneg (by linarith) hδ hyN.le
      -- the invariants for the next step
      have hT' : g (i + 1 + 1) ≤ fx P (mulHi P T sp.rH) := by
        have e : g (i + 1 + 1) = g (i + 1) * fx P sp.rH := by simp only [hg]; ring
        rw [e]; exact le_mulHi (hg0 _) (fx_nonneg _ _) hT le_rfl
      have hS' : ((sp.p : ℝ) ^ (i + 1 + 1)) ^ (1 / 2 : ℝ) ≤ fx P (mulHi P S sp.th4) := by
        rw [hsq]
        exact le_mulHi (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hp0.le _) hS hth4
      have hU' : g (i + 1 + 1) ^ 2 * ((sp.p : ℝ) ^ (i + 1 + 1)) ^ (1 / 2 : ℝ) ≤
          fx P (mulHi P U R) := by
        have e : g (i + 1 + 1) ^ 2 * ((sp.p : ℝ) ^ (i + 1 + 1)) ^ (1 / 2 : ℝ) =
            (g (i + 1) ^ 2 * ((sp.p : ℝ) ^ (i + 1)) ^ (1 / 2 : ℝ)) *
              (fx P sp.rH ^ 2 * (sp.p : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [hsq]; simp only [hg]; ring
        rw [e]
        exact le_mulHi (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hp0.le _)) hU hR
      cases as with
      | nil =>
        have hix : sp.hx ≤ i := by
          have h0 : sp.as.drop i = [] := has.symm
          rw [List.drop_eq_nil_iff] at h0; unfold hx; omega
        have hc := coeff_tail_le hq h hp (j := i + 1) (by omega) (by omega)
        rcases k with _ | k
        · simp only [bWalk, List.getD_cons_zero, Nat.add_zero]
          refine ⟨hc.trans hT, ?_⟩
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)) hU
          exact pow_le_pow_left₀ ha0 hc 2
        · simp only [bWalk, List.getD_cons_succ]
          have := ih (i + 1) [] (mulHi P T sp.rH) (mulHi P S sp.th4) (mulHi P U R) (by omega)
            (by rw [eq_comm, List.drop_eq_nil_iff]; rw [eq_comm, List.drop_eq_nil_iff] at has; omega) hT' hS' hU'
            k (by omega)
          rwa [show i + 1 + k + 1 = i + (k + 1) + 1 by ring] at this
      | cons x xs =>
        have hix : i < sp.hx := by
          by_contra hge
          have h0 : sp.as.drop i = [] := by rw [List.drop_eq_nil_iff]; unfold hx at hge; omega
          rw [h0] at has; exact List.cons_ne_nil _ _ has
        have hget : sp.as.getD i (0, 0) = x := by
          have : (sp.as.drop i).headD (0, 0) = x := by rw [← has]; rfl
          rw [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD] at this
          exact this
        have hfirst : coeffAQ qp.pr.N qp.pr.δ (sp.p ^ (i + 1)) ≤ fx P x.2 := by
          have := (as_mem hq h hp (j := i + 1) (by omega) (by omega)).2
          unfold aH at this
          rwa [Nat.add_sub_cancel, hget] at this
        rcases k with _ | k
        · simp only [bWalk, List.getD_cons_zero, Nat.add_zero]
          refine ⟨hfirst, ?_⟩
          rw [sq]
          exact le_mulHi (mul_nonneg ha0 ha0) (Real.rpow_nonneg (by positivity) _)
            (le_mulHi ha0 ha0 hfirst hfirst) hS
        · simp only [bWalk, List.getD_cons_succ]
          have hxs : xs = sp.as.drop (i + 1) := by
            rw [← List.drop_drop, ← has]; rfl
          have := ih (i + 1) xs (mulHi P T sp.rH) (mulHi P S sp.th4) (mulHi P U R) (by omega)
            hxs hT' hS' hU' k (by omega)
          rwa [show i + 1 + k + 1 = i + (k + 1) + 1 by ring] at this
  have hT0 : g (0 + 1) ≤ fx P sp.T0 := by
    simp only [hg, zero_add, pow_one, mul_assoc]
    exact le_mulHi (fx_nonneg _ _) (mul_nonneg (fx_nonneg _ _) (fx_nonneg _ _)) le_rfl
      (le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl)
  have hU0 : g (0 + 1) ^ 2 * ((sp.p : ℝ) ^ (0 + 1)) ^ (1 / 2 : ℝ) ≤
      fx P (mulHi P (mulHi P sp.T0 sp.T0) sp.th4) := by
    rw [zero_add, pow_one, sq]
    rw [zero_add] at hT0
    exact le_mulHi (mul_nonneg (hg0 _) (hg0 _)) (Real.rpow_nonneg hp0.le _)
      (le_mulHi (hg0 _) (hg0 _) hT0 hT0) hth4
  have := key sp.h 0 sp.as sp.T0 sp.th4 _ (by omega) (by simp) hT0
    (by rw [zero_add, pow_one]; exact hth4) hU0 (j - 1) (by omega)
  rw [show 0 + (j - 1) + 1 = j by omega] at this
  exact this

end SQ

/-! ### Sums over the primes below `N` -/

/-- **The primes below `1000`**: for `j ≥ 1`, a sum over the primes `p < 1000` below `N` with
`p^j < N` is the sum over the certificates with `j ≤ h`. -/
lemma small_sum {qp : QPair} {l : List SQ} {m₀ llm : ℕ} (hl : smallsOk qp l m₀ llm = true) {j : ℕ}
    (hj : 1 ≤ j) (F : ℕ → ℝ) :
    ∑ n ∈ (primesBelow qp.pr.N).filter (fun n ↦ n < 1000 ∧ j ∈ powersBelow qp.pr.N n), F n =
      (l.map fun sp ↦ if j ≤ sp.h then F sp.p else 0).sum := by
  obtain ⟨-, hok, -⟩ := smallsOk_spec hl
  have hset : (primesBelow qp.pr.N).filter (· < 1000) = (l.map (·.p)).toFinset := by
    ext n
    rw [mem_filter, List.mem_toFinset, mem_smalls hl, primesBelow, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3, Nat.lt_ceil.mp h1⟩
    · rintro ⟨h2, h3, h1⟩; exact ⟨⟨Nat.lt_ceil.mpr h1, h2⟩, h3⟩
  have e1 : (primesBelow qp.pr.N).filter (fun n ↦ n < 1000 ∧ j ∈ powersBelow qp.pr.N n) =
      ((primesBelow qp.pr.N).filter (· < 1000)).filter (fun n ↦ j ∈ powersBelow qp.pr.N n) := by
    rw [Finset.filter_filter]
  rw [e1, Finset.sum_filter, hset, List.sum_toFinset _ (nodup_smalls hl), List.map_map]
  congr 1
  refine List.map_congr_left fun sp hsp ↦ ?_
  simp only [Function.comp, SQ.powersBelow_eq (hok sp hsp), mem_Icc, hj, true_and]

/-- `j ∈ powersBelow N p` only for `j ≤ h₂`, the number of harmonics of `2`. -/
lemma powers_le {qp : QPair} {l : List SQ} {m₀ llm : ℕ} (hl : smallsOk qp l m₀ llm = true) {n : ℕ}
    (hh : ∀ sp ∈ l, sp.h ≤ n) {p j : ℕ} (hp : p ∈ primesBelow qp.pr.N) (hj : j ∈ powersBelow qp.pr.N p) :
    j ≤ n := by
  obtain ⟨-, hok, -⟩ := smallsOk_spec hl
  rw [primesBelow, mem_filter, mem_range] at hp
  rw [powersBelow, mem_filter, mem_range] at hj
  obtain ⟨-, hj1, hpj⟩ := hj
  have hpN : (p : ℝ) < qp.pr.N := Nat.lt_ceil.mp hp.1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  have h2 : (2 : ℕ) ∈ l.map (·.p) := (mem_smalls hl 2).mpr ⟨Nat.prime_two, by norm_num, by
    push_cast; linarith⟩
  obtain ⟨sp, hsp, hsp2⟩ := List.mem_map.mp h2
  by_contra hjn
  push Not at hjn
  have hNle := SQ.N_le_pow (hok sp hsp) (j := j) (by have := hh sp hsp; omega)
  rw [hsp2] at hNle
  have : (2 : ℝ) ^ j ≤ (p : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) hp2 j
  push_cast at hNle
  linarith

/-- **The primes `p ≥ 1000`**, for `σ̃*`: the `j`-th sum is at most the `j`-th entry of `bigList`. -/
lemma big_pow_W (hRS : Inputs.PsiBoundRS62) {c : SCertQ} (hc : c.check = true)
    (hbig : c.bigOk = true) {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∑ p ∈ (primesBelow c.qp.pr.N).filter (fun p ↦ ¬ p < 1000 ∧ j ∈ powersBelow c.qp.pr.N p),
        coeffAQ c.qp.pr.N c.qp.pr.δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) ≤
      fx P ((bigList c.Wb q54 n).getD (j - 1) 0) := by
  have hq := (SCertQ.check_spec hc).1
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  have hW := (SCertQ.big_le hRS hc hbig).1
  refine le_trans ?_ (bigList_getD c.Wb q54 hj hjn)
  have hsub : (primesBelow c.qp.pr.N).filter (fun p ↦ ¬ p < 1000 ∧ j ∈ powersBelow c.qp.pr.N p) ⊆
      (primesBelow c.qp.pr.N).filter (fun p ↦ ¬ p < 1000) := fun p hp ↦ by
    rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hF0 : ∀ p ∈ primesBelow c.qp.pr.N,
      0 ≤ coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := fun p _ ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  split_ifs with h1
  · subst h1
    simp only [pow_one]
    exact (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hF0 p (mem_filter.mp hp).1).trans hW
  · have hterm : ∀ p ∈ (primesBelow c.qp.pr.N).filter
        (fun p ↦ ¬ p < 1000 ∧ j ∈ powersBelow c.qp.pr.N p),
        coeffAQ c.qp.pr.N c.qp.pr.δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) ≤
          4 * fx P q54 ^ (j - 1) * (coeffAQ c.qp.pr.N c.qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ)) := by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨hpb, hp1000, hpj⟩ := hp
      have hpp := (mem_filter.mp hpb).2
      rw [powersBelow, mem_filter] at hpj
      have hpjN : ((p ^ j : ℕ) : ℝ) < c.qp.pr.N := by push_cast; exact hpj.2.2
      refine ((coeffAQ_pow_sq_le hN hδ hpp (by omega) hj hpjN).1).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) q54_ge _) (by norm_num)) (hF0 p hpb)
    refine (sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (pow_nonneg (fx_nonneg _ _) _))
    exact (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hF0 p (mem_filter.mp hp).1).trans hW

/-! ### The certificate for `σ̃*` -/

/-- `∑_{sp, j ≤ h} u_j`, for `j = 1, 2, …`. -/
def smallWQ (l : List SQ) : List ℕ := colSum (l.map fun sp ↦ sp.bnds.map (·.2))

/-- A certificate for `σ̃*`: the bounds `t_j ≥ √W_j`. -/
structure SigQ where
  ts : List ℕ
  deriving Repr

namespace SigQ

def check (c : SCertQ) (s : SigQ) : Bool :=
  c.bigOk && (c.sm.all fun sp ↦ sp.h ≤ s.ts.length) &&
    tWalk (smallWQ c.sm) ((bigList c.Wb q54 s.ts.length).map BigCert.halfHi) s.ts

/-- **`σ̃* ≤ ∑_j t_j`.** -/
theorem sound (hRS : Inputs.PsiBoundRS62) {c : SCertQ} (hc : c.check = true) {s : SigQ}
    (hs : s.check c = true) : modelSigmaQ c.qp.pr.N c.qp.pr.δ ≤ fx P s.ts.sum := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hbig, hh⟩, htw⟩ := hs
  have hWt := tWalk_spec _ _ _ htw
  obtain ⟨hq, hsm, -⟩ := SCertQ.check_spec hc
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hlp, hok, -⟩ := smallsOk_spec hsm
  set n := s.ts.length
  set N := c.qp.pr.N
  set δ := c.qp.pr.δ
  set F : ℕ → ℕ → ℝ := fun j p ↦ coeffAQ N δ (p ^ j) ^ 2 * ((p : ℝ) ^ j) ^ (1 / 2 : ℝ) with hF
  have hsig : modelSigmaQ N δ = ∑ j ∈ Finset.range ⌈N⌉₊,
      Real.sqrt (1 / 2 * ∑ p ∈ (primesBelow N).filter (fun p ↦ j ∈ powersBelow N p), F j p) := by
    unfold modelSigmaQ
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_subtype_filter (fun p ↦ j ∈ powersBelow N p) (F j)]
  have hterm : ∀ j, Real.sqrt (1 / 2 * ∑ p ∈ (primesBelow N).filter
      (fun p ↦ j ∈ powersBelow N p), F j p) ≤
        if 1 ≤ j ∧ j ≤ n then fx P (s.ts.getD (j - 1) 0) else 0 := by
    intro j
    split_ifs with hjn
    · have hWj := hWt (j - 1) (by omega)
      -- small and big primes
      have hsplit : ∑ p ∈ (primesBelow N).filter (fun p ↦ j ∈ powersBelow N p), F j p =
          ∑ p ∈ (primesBelow N).filter (fun p ↦ p < 1000 ∧ j ∈ powersBelow N p), F j p +
            ∑ p ∈ (primesBelow N).filter (fun p ↦ ¬ p < 1000 ∧ j ∈ powersBelow N p), F j p := by
        have e1 : ((primesBelow N).filter (fun p ↦ j ∈ powersBelow N p)).filter (· < 1000) =
            (primesBelow N).filter (fun p ↦ p < 1000 ∧ j ∈ powersBelow N p) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun p _ ↦ and_comm
        have e2 : ((primesBelow N).filter (fun p ↦ j ∈ powersBelow N p)).filter
            (fun p ↦ ¬ p < 1000) =
              (primesBelow N).filter (fun p ↦ ¬ p < 1000 ∧ j ∈ powersBelow N p) := by
          rw [Finset.filter_filter]; exact Finset.filter_congr fun p _ ↦ and_comm
        rw [← Finset.sum_filter_add_sum_filter_not _ (· < 1000), e1, e2]
      have hsmall : ∑ p ∈ (primesBelow N).filter (fun p ↦ p < 1000 ∧ j ∈ powersBelow N p), F j p ≤
          fx P ((smallWQ c.sm).getD (j - 1) 0) := by
        rw [small_sum hsm hjn.1 (F j), smallWQ, colSum_getD, fx_list_sum, List.map_map,
          List.map_map]
        refine List.sum_le_sum fun sp hsp ↦ ?_
        simp only [Function.comp]
        have hgd : (sp.bnds.map (·.2)).getD (j - 1) 0 = (sp.bnds.getD (j - 1) (0, 0)).2 :=
          List.getD_map _ ((0 : ℕ), (0 : ℕ)) (fun b : ℕ × ℕ ↦ b.2)
        rw [hgd]
        split_ifs with hjh
        · have hp := ((mem_smalls hsm sp.p).mp (List.mem_map_of_mem hsp)).1
          exact (SQ.bnds_le hq (hok sp hsp) hp hjn.1 hjh).2
        · exact fx_nonneg _ _
      have hbigj := big_pow_W hRS hc hbig hjn.1 hjn.2
      have hgdb : ((bigList c.Wb q54 n).map BigCert.halfHi).getD (j - 1) 0 =
          BigCert.halfHi ((bigList c.Wb q54 n).getD (j - 1) 0) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, bigList_length]; omega),
          List.getElem_map, List.getD_eq_getElem _ _ (by rw [bigList_length]; omega)]
      rw [hgdb] at hWj
      have h1 : 1 / 2 * ∑ p ∈ (primesBelow N).filter (fun p ↦ j ∈ powersBelow N p), F j p ≤
          fx P (BigCert.halfHi ((smallWQ c.sm).getD (j - 1) 0) +
            BigCert.halfHi ((bigList c.Wb q54 n).getD (j - 1) 0)) := by
        have h2 := BigCert.fx_half_le ((smallWQ c.sm).getD (j - 1) 0)
        have h3 := BigCert.fx_half_le ((bigList c.Wb q54 n).getD (j - 1) 0)
        rw [hsplit, fx_add]
        linarith
      exact (Real.sqrt_le_sqrt h1).trans (sqrt_fx_le hWj)
    · -- no terms
      have he : (primesBelow N).filter (fun p ↦ j ∈ powersBelow N p) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_filter] at hp
        have hj1 : 1 ≤ j := by
          have := hp.2; rw [powersBelow, mem_filter] at this; exact this.2.1
        exact hjn ⟨hj1, powers_le hsm (fun sp hsp ↦ hh sp hsp) hp.1 hp.2⟩
      rw [he, Finset.sum_empty, mul_zero, Real.sqrt_zero]
  rw [hsig]
  calc ∑ j ∈ Finset.range ⌈N⌉₊, Real.sqrt (1 / 2 * ∑ p ∈ (primesBelow N).filter
          (fun p ↦ j ∈ powersBelow N p), F j p)
      ≤ ∑ j ∈ Finset.range ⌈N⌉₊, (if 1 ≤ j ∧ j ≤ n then fx P (s.ts.getD (j - 1) 0) else 0) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ∑ j ∈ Finset.Icc 1 n, fx P (s.ts.getD (j - 1) 0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ fx_nonneg _ _
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Icc.mpr hj.2
    _ = fx P s.ts.sum := by
        rw [← fx_sum_range_getD, ← Finset.Ico_add_one_right_eq_Icc,
          Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel_left]

end SigQ

end MertensNote.QRHNum
