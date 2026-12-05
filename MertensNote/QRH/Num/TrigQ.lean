/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SBound

/-!
# `max_θ (-∑_{j ≤ h} b_j cos jθ)` from fixed-point enclosures of the `b_j`

The four bounds of `SBound.PrimeCert` (one harmonic; `b₁ - b₂ + ∑_{j ≥ 3} b_j` when
`b₁ ≥ 4b₂ ≥ 0`; the quadratic `b₂ + b₁²/(8b₂) + ∑_{j ≥ 3} b_j`; the node bound of `TrigMax` at
`2(q + 1)` nodes), for any coefficients `b_j ∈ [aL j, aH j]/2^64`, `1 ≤ j ≤ h`: the functions `aL`,
`aH` replace the coefficients that `SBound.PrimeCert` computes. `trigY_le_bound` is the result.
-/

namespace MertensNote.QRHNum.TrigQ

open MertensNote.Fixed MertensNote.SBound

variable (aL aH : ℕ → ℕ)

/-- `∑_{3 ≤ j ≤ n} aH j`. -/
def tailH : ℕ → ℕ
  | 0 => 0
  | j + 1 => tailH j + if 3 ≤ j + 1 then aH (j + 1) else 0

/-- The node loop (as `SBound.PrimeCert.nodeAcc`). -/
def nodeAcc (a D : ℤ) (sgn : Bool) : ℕ → ℕ → ℤ × ℤ → ℤ → ℤ → ℤ
  | 0, _, _, _, acc => acc
  | n + 1, j, UU, Dj, acc =>
    nodeAcc a D sgn n (j + 1) (UU.2, 2 * a * UU.2 - D ^ 2 * UU.1) (Dj * D)
      (acc + PrimeCert.term (aL j) (aH j)
        (if sgn && j % 2 == 1 then -(UU.1 * 2 ^ Q / Dj) - 1 else UU.1 * 2 ^ Q / Dj))

/-- `2^{P+Q}` times an upper bound for `Y` at the node `2 arctan(i/q)` (or `π -` it). -/
def nodeVal (h i : ℕ) (sgn : Bool) : ℤ :=
  nodeAcc aL aH ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn h 1
    (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) 1)
    ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) 0

/-- All nodes `i < n`. -/
def nodesOk (h Mn : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => nodesOk h Mn n && nodeVal aL aH h n false ≤ (Mn : ℤ) * 2 ^ Q &&
      nodeVal aL aH h n true ≤ (Mn : ℤ) * 2 ^ Q

/-- `∑_{j ≤ n} ⌈aH j (2qj² + j³)/(4q³)⌉`. -/
def nodeErr : ℕ → ℕ
  | 0 => 0
  | j + 1 => nodeErr j + (aH (j + 1) * (2 * q * (j + 1) ^ 2 + (j + 1) ^ 3) + (4 * q ^ 3 - 1)) / (4 * q ^ 3)

/-- The bound for `max_θ Y` by the method `meth`. -/
def bound (h meth Mn : ℕ) : ℕ :=
  match meth with
  | 0 => aH 1
  | 1 => aH 1 + tailH aH h - aL 2
  | 2 => aH 2 + divHi P (mulHi P (aH 1) (aH 1)) (8 * aL 2) + tailH aH h
  | _ => Mn + nodeErr aH h

/-- The checks of the method. -/
def methOk (h meth Mn : ℕ) : Bool :=
  match meth with
  | 0 => h == 1
  | 1 => 2 ≤ h && 4 * aH 2 ≤ aL 1
  | 2 => 2 ≤ h && 0 < aL 2
  | _ => h ≤ q && nodesOk aL aH h Mn (q + 1)

variable {aL aH}

lemma fx_tailH : ∀ n, fx P (tailH aH n) = ∑ j ∈ Finset.Icc 3 n, fx P (aH j)
  | 0 => by simp [tailH, fx]
  | n + 1 => by
    rw [tailH, fx_add, fx_tailH n]
    split_ifs with h
    · rw [Finset.sum_Icc_succ_top h]
    · have : Finset.Icc 3 (n + 1) = Finset.Icc 3 n := by
        ext j; simp only [Finset.mem_Icc]; omega
      rw [this]; simp [fx]

lemma nodeAcc_spec {h : ℕ} {i : ℕ} (hi : i ≤ q) (sgn : Bool) (b : ℕ → ℝ)
    (hB : ∀ j, 1 ≤ j → j ≤ h → fx P (aL j) ≤ b j ∧ b j ≤ fx P (aH j)) :
    ∀ n j (acc : ℤ), 1 ≤ j → j + n ≤ h + 1 →
      (acc : ℝ) / 2 ^ (P + Q) - ∑ j' ∈ Finset.Ico j (j + n), b j' *
          Real.cos (j' * (if sgn then Real.pi - 2 * Real.arctan (i / q) else 2 * Real.arctan (i / q))) ≤
        (nodeAcc aL aH ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn n j
          (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j)
          (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j) acc : ℝ) / 2 ^ (P + Q)
  | 0, j, acc, _, _ => by simp [nodeAcc]
  | n + 1, j, acc, hj, hjn => by
    have hD : (0 : ℤ) < (q : ℤ) ^ 2 + (i : ℤ) ^ 2 := by positivity
    have hDj : (0 : ℤ) < ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j := pow_pos hD j
    obtain ⟨hfl1, hfl2⟩ := PrimeCert.floor_bounds
      (U := (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j).1) hDj
    have hcos : Real.cos (j * (2 * Real.arctan (i / q))) =
        ((TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j).1 : ℝ) /
          ((((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j : ℤ) : ℝ) := by
      rw [PrimeCert.cos_node_eq hi j, Int.cast_pow]
    set U := (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j).1
      with hU
    set Dj := ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ j with hDjdef
    set t := U * 2 ^ Q / Dj with ht
    have hterm : -(b j * Real.cos (j *
        (if sgn then Real.pi - 2 * Real.arctan (i / q) else 2 * Real.arctan (i / q)))) ≤
          (PrimeCert.term (aL j) (aH j) (if sgn && j % 2 == 1 then -t - 1 else t) : ℝ) /
            2 ^ (P + Q) := by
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
        refine PrimeCert.term_le hb.1 hb.2 ?_ ?_ <;> rw [hc] <;>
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
        exact PrimeCert.term_le hb.1 hb.2 (by rw [hc]; exact hfl1) (by rw [hc]; exact hfl2)
    have ih := nodeAcc_spec hi sgn b hB n (j + 1)
      (acc + PrimeCert.term (aL j) (aH j) (if sgn && j % 2 == 1 then -t - 1 else t))
      (by omega) (by omega)
    have hstep : nodeAcc aL aH ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn (n + 1) j
        (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) j) Dj acc =
        nodeAcc aL aH ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) ((q : ℤ) ^ 2 + (i : ℤ) ^ 2) sgn n (j + 1)
          (TrigMax.chebPair ((q : ℤ) ^ 2 - (i : ℤ) ^ 2) (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ 2) (j + 1))
          (((q : ℤ) ^ 2 + (i : ℤ) ^ 2) ^ (j + 1))
          (acc + PrimeCert.term (aL j) (aH j) (if sgn && j % 2 == 1 then -t - 1 else t)) := by
      rw [nodeAcc, hDjdef, ← pow_succ]
      rfl
    rw [hstep]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j + (n + 1)),
      show j + (n + 1) = j + 1 + n by ring]
    have e : ((acc + PrimeCert.term (aL j) (aH j) (if sgn && j % 2 == 1 then -t - 1 else t) : ℤ) :
        ℝ) / 2 ^ (P + Q) = (acc : ℝ) / 2 ^ (P + Q) + (PrimeCert.term (aL j) (aH j)
          (if sgn && j % 2 == 1 then -t - 1 else t) : ℝ) / 2 ^ (P + Q) := by
      push_cast; ring
    rw [e] at ih
    linarith

lemma nodesOk_spec {h Mn : ℕ} : ∀ n, nodesOk aL aH h Mn n = true → ∀ i < n,
    nodeVal aL aH h i false ≤ (Mn : ℤ) * 2 ^ Q ∧ nodeVal aL aH h i true ≤ (Mn : ℤ) * 2 ^ Q
  | 0, _, i, hi => by omega
  | n + 1, hn, i, hi => by
    simp only [nodesOk, Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases Nat.lt_or_ge i n with hin | hin
    · exact nodesOk_spec n hn.1.1 i hin
    · have : i = n := by omega
      subst this; exact ⟨hn.1.2, hn.2⟩

lemma nodeErr_spec (b : ℕ → ℝ) :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → 0 ≤ b j ∧ b j ≤ fx P (aH j)) →
      ∑ j ∈ Finset.Icc 1 n, |b j| * (((j : ℝ) / q) ^ 2 / 2 + ((j : ℝ) / q) ^ 3 / 4) ≤
        fx P (nodeErr aH n)
  | 0, _ => by simp [nodeErr, fx]
  | n + 1, hB => by
    rw [Finset.sum_Icc_succ_top (by omega), nodeErr, fx_add]
    refine add_le_add (nodeErr_spec b n fun j h1 h2 ↦ hB j h1 (by omega)) ?_
    obtain ⟨hb0, hb⟩ := hB (n + 1) (by omega) le_rfl
    rw [abs_of_nonneg hb0]
    have hq : (0 : ℝ) < q := by norm_num
    have e : (((n + 1 : ℕ) : ℝ) / q) ^ 2 / 2 + (((n + 1 : ℕ) : ℝ) / q) ^ 3 / 4 =
        ((2 * q * (n + 1) ^ 2 + (n + 1) ^ 3 : ℕ) : ℝ) / ((4 * q ^ 3 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e]
    calc b (n + 1) * (((2 * q * (n + 1) ^ 2 + (n + 1) ^ 3 : ℕ) : ℝ) / ((4 * q ^ 3 : ℕ) : ℝ))
        ≤ fx P (aH (n + 1)) * (((2 * q * (n + 1) ^ 2 + (n + 1) ^ 3 : ℕ) : ℝ) /
            ((4 * q ^ 3 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((aH (n + 1) * (2 * q * (n + 1) ^ 2 + (n + 1) ^ 3) : ℕ) : ℝ) /
            ((4 * q ^ 3 : ℕ) : ℝ) / 2 ^ P := by unfold fx; push_cast; field_simp
      _ ≤ _ := by
          unfold fx
          gcongr
          exact div_le_ceilDiv _ _ (by norm_num)

/-- **`max_θ (-∑_{j ≤ h} b_j cos jθ) ≤ bound`** for enclosures `b_j ∈ [aL j, aH j]/2^64`. -/
theorem trigY_le_bound {h meth Mn : ℕ} (hh : 1 ≤ h) (hm : methOk aL aH h meth Mn = true)
    {b : ℕ → ℝ} (hB : ∀ j, 1 ≤ j → j ≤ h → fx P (aL j) ≤ b j ∧ b j ≤ fx P (aH j)) (θ : ℝ) :
    TrigMax.trigY (Finset.Icc 1 h) b θ ≤ fx P (bound aL aH h meth Mn) := by
  have hb0 : ∀ j, 1 ≤ j → j ≤ h → 0 ≤ b j := fun j h1 h2 ↦ (fx_nonneg _ _).trans (hB j h1 h2).1
  have htail : ∑ j ∈ Finset.Icc 3 h, |b j| ≤ fx P (tailH aH h) := by
    rw [fx_tailH]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [abs_of_nonneg (hb0 j (by omega) hj.2)]
    exact (hB j (by omega) hj.2).2
  obtain hm' | hm' | hm' | ⟨m, hm'⟩ : meth = 0 ∨ meth = 1 ∨ meth = 2 ∨ ∃ m, meth = m + 3 := by
    rcases meth with _ | _ | _ | m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨m, rfl⟩))
  · -- one harmonic
    subst hm'
    simp only [methOk, beq_iff_eq] at hm
    simp only [bound]
    refine (TrigMax.trigY_le_sum_abs _ _ θ).trans ?_
    rw [hm, Finset.Icc_self, Finset.sum_singleton, abs_of_nonneg (hb0 1 le_rfl (by omega))]
    exact (hB 1 le_rfl (by omega)).2
  · -- `a - b`
    subst hm'
    simp only [methOk, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hh2, h4⟩ := hm
    simp only [bound]
    have hB1 := hB 1 le_rfl (by omega)
    have hB2 := hB 2 (by omega) hh2
    have h4r : 4 * b 2 ≤ b 1 := by
      have : fx P (4 * aH 2) ≤ fx P (aL 1) := fx_mono h4
      rw [fx_mul_nat] at this
      push_cast at this
      linarith [hB2.2, hB1.1]
    have hle := TrigMax.trigY_le_sub b hh2 (hb0 2 (by omega) hh2) h4r θ
    have hsub : aL 2 ≤ aH 1 + tailH aH h := by
      have a1 : aL 1 ≤ aH 1 := fx_le_fx_iff.mp (hB1.1.trans hB1.2)
      have a2 : aL 2 ≤ aH 2 := fx_le_fx_iff.mp (hB2.1.trans hB2.2)
      omega
    have e : fx P (aH 1 + tailH aH h - aL 2) = fx P (aH 1) + fx P (tailH aH h) - fx P (aL 2) := by
      unfold fx; rw [Nat.cast_sub hsub]; push_cast; ring
    rw [e]
    linarith [hB1.2, hB2.1]
  · -- the quadratic
    subst hm'
    simp only [methOk, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hh2, hpos⟩ := hm
    simp only [bound]
    have hB1 := hB 1 le_rfl (by omega)
    have hB2 := hB 2 (by omega) hh2
    have hb2 : 0 < b 2 := (fx_pos hpos).trans_le hB2.1
    have hle := TrigMax.trigY_le_quad b hh2 hb2 θ
    have hq : b 1 ^ 2 / (8 * b 2) ≤ fx P (divHi P (mulHi P (aH 1) (aH 1)) (8 * aL 2)) := by
      have hb1 : 0 ≤ b 1 := hb0 1 le_rfl (by omega)
      have hsq : b 1 ^ 2 ≤ fx P (mulHi P (aH 1) (aH 1)) := by
        rw [sq]; exact le_mulHi hb1 hb1 hB1.2 hB1.2
      refine le_divHi (by omega) (by positivity) hsq ?_
      rw [fx_mul_nat]; push_cast; linarith [hB2.1]
    rw [fx_add, fx_add]
    linarith [hB2.2]
  · -- nodes
    subst hm'
    simp only [methOk, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hhq, hnodes⟩ := hm
    simp only [bound]
    have hM : ∀ i ≤ q, TrigMax.trigY (Finset.Icc 1 h) b (2 * Real.arctan (i / q)) ≤ fx P Mn ∧
        TrigMax.trigY (Finset.Icc 1 h) b (Real.pi - 2 * Real.arctan (i / q)) ≤ fx P Mn := by
      intro i hi
      have hn := nodesOk_spec (q + 1) hnodes i (by omega)
      have key : ∀ sgn : Bool, TrigMax.trigY (Finset.Icc 1 h) b
          (if sgn then Real.pi - 2 * Real.arctan (i / q) else 2 * Real.arctan (i / q)) ≤
            (nodeVal aL aH h i sgn : ℝ) / 2 ^ (P + Q) := by
        intro sgn
        have h' := nodeAcc_spec hi sgn b hB h 1 0 le_rfl (by omega)
        rw [show 1 + h = h + 1 by ring, Finset.Ico_add_one_right_eq_Icc, pow_one] at h'
        simp only [Int.cast_zero, zero_div, zero_sub] at h'
        exact h'
      have hMQ : ∀ z : ℤ, z ≤ (Mn : ℤ) * 2 ^ Q → (z : ℝ) / 2 ^ (P + Q) ≤ fx P Mn := by
        intro z hz
        have : (z : ℝ) ≤ (Mn : ℝ) * 2 ^ Q := by exact_mod_cast hz
        unfold fx
        rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]
      have k0 := key false
      have k1 := key true
      simp only [Bool.false_eq_true, ite_false, ite_true] at k0 k1
      exact ⟨k0.trans (hMQ _ hn.1), k1.trans (hMQ _ hn.2)⟩
    have hs : ∀ j ∈ Finset.Icc 1 h, j ≤ q := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; omega
    refine (TrigMax.trigY_le_of_nodes _ b (by norm_num) hs hM θ).trans ?_
    rw [fx_add]
    exact add_le_add le_rfl (nodeErr_spec b h fun j h1 h2 ↦ ⟨hb0 j h1 h2, (hB j h1 h2).2⟩)

end MertensNote.QRHNum.TrigQ
