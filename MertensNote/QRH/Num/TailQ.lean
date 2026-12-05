/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.BinsQ
import MertensNote.Proofs.PartialSummation

/-!
# The primes `Y < p < N` of the QRH model

Beyond the last end `Y` of the bins of a pair, the sums over the primes `Y < p < N` of
`a*_p ≤ (log p) f(p)`, `f(y) = Ĩ(y) y^{-7/8}`, of `(a*_p)² p^{1/2} ≤ (log p) f₂(p)`,
`f₂(y) = (log y) Ĩ(y)² y^{-5/4}`, and of `(a*_p)² ≤ (log p) f₃(p)`, `f₃(y) = (log y) Ĩ(y)² y^{-7/4}`,
are bounded by Lemma 3.4 (iii) with `θ` (`proof_lemma_3_4_iii`):
`∑ (log p) f(p) ≤ c₀ ∫_Y^N f + (c₀Y - θ(Y)) f(Y)`, `c₀ = 1.03883`. The integrals are bounded by
chords of the convex functions `s ↦ Ĩ(e^s)` and `s ↦ Ĩ(e^s)²` between nodes `s₀ ≤ log Y < s₁ < ⋯ <
s_m = log N`: for `φ ∘ exp` convex on `[a, b]` with `φ(e^a) ≤ C_a`, `φ(e^b) ≤ C_b`,
`∫_{e^a}^{e^b} φ(y) y^{c-1} dy ≤ C_a K_a + C_b K_b` (`integral_le_chordC`), where
`K_a = -e^{ca}/c + (e^{cb} - e^{ca})/(c²(b - a))` and `K_b = e^{cb}/c - (e^{cb} - e^{ca})/(c²(b - a))`
are nonnegative; in `f₂`, `f₃` the factor `log y` is bounded by `b`.
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval Finset Set Real

/-! ### The chord integral -/

/-- The weights of the chord integral. -/
noncomputable def Ka (c a b : ℝ) : ℝ :=
  -Real.exp (c * a) / c + (Real.exp (c * b) - Real.exp (c * a)) / (c ^ 2 * (b - a))
noncomputable def Kb (c a b : ℝ) : ℝ :=
  Real.exp (c * b) / c - (Real.exp (c * b) - Real.exp (c * a)) / (c ^ 2 * (b - a))

lemma Ka_nonneg {c a b : ℝ} (hc : c ≠ 0) (hab : a < b) : 0 ≤ Ka c a b := by
  unfold Ka
  have hba : 0 < b - a := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have h := Real.add_one_le_exp (c * (b - a))
  have e : Real.exp (c * b) = Real.exp (c * a) * Real.exp (c * (b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have hea := Real.exp_pos (c * a)
  rw [e, show -(Real.exp (c * a)) / c = -(Real.exp (c * a) * c * (b - a)) / (c ^ 2 * (b - a)) by
    field_simp]
  rw [← add_div]
  apply div_nonneg _ (by positivity)
  nlinarith

lemma Kb_nonneg {c a b : ℝ} (hc : c ≠ 0) (hab : a < b) : 0 ≤ Kb c a b := by
  unfold Kb
  have hba : 0 < b - a := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have h := Real.add_one_le_exp (-(c * (b - a)))
  have e : Real.exp (c * a) = Real.exp (c * b) * Real.exp (-(c * (b - a))) := by
    rw [← Real.exp_add]; ring_nf
  have heb := Real.exp_pos (c * b)
  rw [e, show Real.exp (c * b) / c = Real.exp (c * b) * c * (b - a) / (c ^ 2 * (b - a)) by
    field_simp]
  rw [← sub_div]
  apply div_nonneg _ (by positivity)
  nlinarith

/-- A primitive of `(α + β log y) y^{c-1}` on `(0, ∞)`. -/
lemma hasDerivAt_primC {c : ℝ} (hc : c ≠ 0) (α β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y ↦ y ^ c * ((α + β * Real.log y) / c - β / c ^ 2))
      ((α + β * Real.log y) * y ^ (c - 1)) y := by
  have hr := Real.hasDerivAt_rpow_const (p := c) (Or.inl hy.ne')
  have hl := ((Real.hasDerivAt_log hy.ne').const_mul β).const_add α
  have h := hr.mul ((hl.div_const c).sub_const (β / c ^ 2))
  refine h.congr_deriv ?_
  have e : y ^ (c - 1) = y ^ c / y := Real.rpow_sub_one hy.ne' _
  rw [e]
  field_simp
  ring

lemma integral_chordC {c : ℝ} (hc : c ≠ 0) {a b : ℝ} (hab : a ≤ b) (α β : ℝ) :
    ∫ y in Real.exp a..Real.exp b, (α + β * Real.log y) * y ^ (c - 1) =
      Real.exp (c * b) * ((α + β * b) / c - β / c ^ 2) -
        Real.exp (c * a) * ((α + β * a) / c - β / c ^ 2) := by
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hpos : ∀ x ∈ uIcc (Real.exp a) (Real.exp b), 0 < x := fun x hx ↦ by
    rw [uIcc_of_le hab'] at hx
    exact (Real.exp_pos a).trans_le hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_primC hc α β (hpos x hx))]
  · simp only [Real.log_exp]
    rw [← Real.exp_log (Real.exp_pos a), ← Real.exp_log (Real.exp_pos b)]
    simp only [Real.log_exp]
    rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.rpow_def_of_pos (Real.exp_pos b),
      Real.log_exp, Real.log_exp, mul_comm a c, mul_comm b c]
  · refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx0 := hpos x hx
    exact ((continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log hx0.ne'))).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne'))).continuousWithinAt

/-- **The chord bound**: for `φ ∘ exp` convex on `[a, b]`, `φ(e^a) ≤ C_a`, `φ(e^b) ≤ C_b`,
`∫_{e^a}^{e^b} φ(y) y^{c-1} dy ≤ C_a K_a + C_b K_b`. -/
theorem integral_le_chordC {c a b Ca Cb : ℝ} (hc : c ≠ 0) (hab : a < b) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc a b) (fun s ↦ φ (Real.exp s))) (ha : φ (Real.exp a) ≤ Ca)
    (hb : φ (Real.exp b) ≤ Cb)
    (hint : IntervalIntegrable (fun y ↦ φ y * y ^ (c - 1)) MeasureTheory.volume
      (Real.exp a) (Real.exp b)) :
    ∫ y in Real.exp a..Real.exp b, φ y * y ^ (c - 1) ≤ Ca * Ka c a b + Cb * Kb c a b := by
  have hba : 0 < b - a := by linarith
  have hab' : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab.le
  set α := (b * Ca - a * Cb) / (b - a) with hα
  set β := (Cb - Ca) / (b - a) with hβ
  have hpt : ∀ y ∈ Icc (Real.exp a) (Real.exp b),
      φ y * y ^ (c - 1) ≤ (α + β * Real.log y) * y ^ (c - 1) := by
    intro y hy
    have hy0 : 0 < y := (Real.exp_pos a).trans_le hy.1
    have hs : Real.log y ∈ Icc a b :=
      ⟨by rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) hy.1,
        by rw [← Real.log_exp b]; exact Real.log_le_log hy0 hy.2⟩
    have hch := Convexity.chord_le hconv hab hs
    simp only [Real.exp_log hy0] at hch
    have hchord : φ y ≤ α + β * Real.log y := by
      have e : α + β * Real.log y = ((b - Real.log y) * Ca + (Real.log y - a) * Cb) / (b - a) := by
        rw [hα, hβ]; field_simp; ring
      rw [e]
      refine hch.trans (div_le_div_of_nonneg_right ?_ hba.le)
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by linarith [hs.2]))
        (mul_le_mul_of_nonneg_left hb (by linarith [hs.1]))
    exact mul_le_mul_of_nonneg_right hchord (Real.rpow_nonneg hy0.le _)
  have hgint : IntervalIntegrable (fun y ↦ (α + β * Real.log y) * y ^ (c - 1)) MeasureTheory.volume
      (Real.exp a) (Real.exp b) := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le hab'] at hx
    have hx0 : 0 < x := (Real.exp_pos a).trans_le hx.1
    exact ((continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_log hx0.ne'))).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne'))).continuousWithinAt
  refine (intervalIntegral.integral_mono_on hab' hint hgint hpt).trans_eq ?_
  rw [integral_chordC hc hab.le, hα, hβ]
  unfold Ka Kb
  field_simp
  ring

/-! ### Along nodes -/

lemma fz_mul_nat' (k : ℕ) (z : ℤ) : fz ((k : ℤ) * z) = k * fz z := by
  unfold fz; push_cast; ring

lemma fz_le_toNat (z : ℤ) : fz z ≤ fx P z.toNat := by
  rw [← fz_natCast]; exact fz_mono (Int.self_le_toNat z)

/-- `∑_i (C_i KaH(s_i, s_{i+1}) + C_{i+1} KbH(s_i, s_{i+1}))` over nodes `u_i`, `s_i = u_i.1`,
`C_i = val u_i`. -/
def nodeWalk (val : ℕ × ℕ → ℕ) (KaH KbH : ℕ → ℕ → ℤ) : List (ℕ × ℕ) → ℕ
  | u :: v :: rest =>
    mulHi P (val u) (KaH u.1 v.1).toNat + mulHi P (val v) (KbH u.1 v.1).toNat +
      nodeWalk val KaH KbH (v :: rest)
  | _ => 0

/-- Consecutive nodes increase. -/
def nodesInc : List (ℕ × ℕ) → Bool
  | u :: v :: rest => u.1 < v.1 && nodesInc (v :: rest)
  | _ => true

/-- Every node is at most the last. -/
lemma nodesInc_le_mem : ∀ (L : List (ℕ × ℕ)), nodesInc L = true → ∀ u ∈ L, u.1 ≤ (L.getLastD (0, 0)).1
  | [], _, u, hu => by simp at hu
  | [w], _, u, hu => by simp at hu; subst hu; rfl
  | w :: v :: rest, h, u, hu => by
    simp only [nodesInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl : List.getLastD (w :: v :: rest) (0, 0) = List.getLastD (v :: rest) (0, 0) := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    rw [hl]
    rcases List.mem_cons.mp hu with rfl | hu'
    · have := nodesInc_le_mem (v :: rest) h.2 v (List.mem_cons_self ..); omega
    · exact nodesInc_le_mem (v :: rest) h.2 u hu'

lemma nodesInc_le : ∀ (L : List (ℕ × ℕ)), nodesInc L = true →
    (L.headD (0, 0)).1 ≤ (L.getLastD (0, 0)).1
  | [], _ => le_rfl
  | [u], _ => le_rfl
  | u :: v :: rest, h => by
    simp only [nodesInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := nodesInc_le (v :: rest) h.2
    have hl : List.getLastD (u :: v :: rest) (0, 0) = List.getLastD (v :: rest) (0, 0) := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    simp only [List.headD_cons] at ih ⊢
    rw [hl]; omega

/-- **The chord bounds along the nodes.** -/
theorem nodeWalk_spec {c : ℝ} (hc : c ≠ 0) {φ : ℝ → ℝ} {val : ℕ × ℕ → ℕ} {KaH KbH : ℕ → ℕ → ℤ} {Q : ℕ → Prop}
    (hK : ∀ a b : ℕ, Q a → Q b → a < b → Ka c (fx P a) (fx P b) ≤ fz (KaH a b) ∧
      Kb c (fx P a) (fx P b) ≤ fz (KbH a b)) :
    ∀ (L : List (ℕ × ℕ)), (∀ u ∈ L, Q u.1) → nodesInc L = true →
      ConvexOn ℝ (Icc (fx P (L.headD (0, 0)).1) (fx P (L.getLastD (0, 0)).1))
        (fun s ↦ φ (Real.exp s)) →
      (∀ u ∈ L, φ (Real.exp (fx P u.1)) ≤ fx P (val u)) →
      (∀ a b : ℝ, fx P (L.headD (0, 0)).1 ≤ a → a ≤ b → b ≤ fx P (L.getLastD (0, 0)).1 →
        IntervalIntegrable (fun y ↦ φ y * y ^ (c - 1)) MeasureTheory.volume
          (Real.exp a) (Real.exp b)) →
      ∫ y in Real.exp (fx P (L.headD (0, 0)).1)..Real.exp (fx P (L.getLastD (0, 0)).1),
        φ y * y ^ (c - 1) ≤ fx P (nodeWalk val KaH KbH L)
  | [], _, _, _, _, _ => by simp [nodeWalk, fx]
  | [u], _, _, _, _, _ => by simp [nodeWalk, fx]
  | u :: v :: rest, hQ, hinc, hconv, hC, hint => by
    simp only [nodesInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
    obtain ⟨huv, hinc'⟩ := hinc
    have hl : List.getLastD (u :: v :: rest) (0, 0) = List.getLastD (v :: rest) (0, 0) := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    simp only [List.headD_cons, hl] at hconv hint ⊢
    have hvl := nodesInc_le (v :: rest) hinc'
    simp only [List.headD_cons] at hvl
    have huv' : fx P u.1 < fx P v.1 := fx_lt_fx huv
    have hvl' : fx P v.1 ≤ fx P (List.getLastD (v :: rest) (0, 0)).1 := fx_mono hvl
    have ih := nodeWalk_spec hc hK (v :: rest) (fun w hw ↦ hQ w (List.mem_cons_of_mem _ hw)) hinc'
      (hconv.subset (Icc_subset_Icc huv'.le le_rfl) (convex_Icc _ _))
      (fun w hw ↦ hC w (List.mem_cons_of_mem _ hw))
      (fun a b ha hab hb ↦ hint a b (huv'.le.trans ha) hab hb)
    simp only [List.headD_cons] at ih
    have hint1 := hint (fx P u.1) (fx P v.1) le_rfl huv'.le hvl'
    have hint2 := hint (fx P v.1) (fx P (List.getLastD (v :: rest) (0, 0)).1) huv'.le hvl' le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have h1 := integral_le_chordC hc huv'
      (hconv.subset (Icc_subset_Icc le_rfl hvl') (convex_Icc _ _))
      (hC u (List.mem_cons_self ..)) (hC v (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hint1
    obtain ⟨hKa, hKb⟩ := hK u.1 v.1 (hQ u (List.mem_cons_self ..))
      (hQ v (List.mem_cons_of_mem _ (List.mem_cons_self ..))) huv
    have hKa0 := Ka_nonneg hc huv'
    have hKb0 := Kb_nonneg hc huv'
    have t1 : fx P (val u) * Ka c (fx P u.1) (fx P v.1) ≤ fx P (mulHi P (val u) (KaH u.1 v.1).toNat) :=
      le_mulHi (fx_nonneg _ _) hKa0 le_rfl (hKa.trans (fz_le_toNat _))
    have t2 : fx P (val v) * Kb c (fx P u.1) (fx P v.1) ≤ fx P (mulHi P (val v) (KbH u.1 v.1).toNat) :=
      le_mulHi (fx_nonneg _ _) hKb0 le_rfl (hKb.trans (fz_le_toNat _))
    have h1' : ∫ y in Real.exp (fx P u.1)..Real.exp (fx P v.1), φ y * y ^ (c - 1) ≤
        fx P (val u) * Ka c (fx P u.1) (fx P v.1) + fx P (val v) * Kb c (fx P u.1) (fx P v.1) := by
      refine h1.trans (add_le_add ?_ ?_)
      · exact le_refl _
      · exact le_refl _
    rw [nodeWalk, fx_add, fx_add]
    linarith

/-- **The chord bounds along the nodes, with a factor `log y ≤ b`**: for `φ ≥ 0`,
`∫_{e^{s₀}}^{e^{s_m}} (log y) φ(y) y^{c-1} dy ≤ ∑_i s_{i+1} (C_i K_a + C_{i+1} K_b)`. -/
theorem nodeWalkLog_spec {c : ℝ} (hc : c ≠ 0) {φ : ℝ → ℝ} {val : ℕ × ℕ → ℕ} {KaH KbH : ℕ → ℕ → ℤ} {Q : ℕ → Prop}
    (hK : ∀ a b : ℕ, Q a → Q b → a < b → fx P b * Ka c (fx P a) (fx P b) ≤ fz (KaH a b) ∧
      fx P b * Kb c (fx P a) (fx P b) ≤ fz (KbH a b)) :
    ∀ (L : List (ℕ × ℕ)), (∀ u ∈ L, Q u.1) → nodesInc L = true → 0 < (L.headD (0, 0)).1 →
      ConvexOn ℝ (Icc (fx P (L.headD (0, 0)).1) (fx P (L.getLastD (0, 0)).1))
        (fun s ↦ φ (Real.exp s)) →
      (∀ y, Real.exp (fx P (L.headD (0, 0)).1) ≤ y → y ≤ Real.exp (fx P (L.getLastD (0, 0)).1) →
        0 ≤ φ y) →
      (∀ u ∈ L, φ (Real.exp (fx P u.1)) ≤ fx P (val u)) →
      (∀ a b : ℝ, fx P (L.headD (0, 0)).1 ≤ a → a ≤ b → b ≤ fx P (L.getLastD (0, 0)).1 →
        IntervalIntegrable (fun y ↦ φ y * y ^ (c - 1)) MeasureTheory.volume
          (Real.exp a) (Real.exp b) ∧
        IntervalIntegrable (fun y ↦ Real.log y * φ y * y ^ (c - 1)) MeasureTheory.volume
          (Real.exp a) (Real.exp b)) →
      ∫ y in Real.exp (fx P (L.headD (0, 0)).1)..Real.exp (fx P (L.getLastD (0, 0)).1),
        Real.log y * φ y * y ^ (c - 1) ≤ fx P (nodeWalk val KaH KbH L)
  | [], _, _, _, _, _, _, _ => by simp [nodeWalk, fx]
  | [u], _, _, _, _, _, _, _ => by simp [nodeWalk, fx]
  | u :: v :: rest, hQ, hinc, hpos, hconv, hφ0, hC, hint => by
    simp only [nodesInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
    obtain ⟨huv, hinc'⟩ := hinc
    have hl : List.getLastD (u :: v :: rest) (0, 0) = List.getLastD (v :: rest) (0, 0) := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    simp only [List.headD_cons, hl] at hconv hint hφ0 hpos ⊢
    have hvl := nodesInc_le (v :: rest) hinc'
    simp only [List.headD_cons] at hvl
    have huv' : fx P u.1 < fx P v.1 := fx_lt_fx huv
    have hvl' : fx P v.1 ≤ fx P (List.getLastD (v :: rest) (0, 0)).1 := fx_mono hvl
    have ih := nodeWalkLog_spec hc hK (v :: rest) (fun w hw ↦ hQ w (List.mem_cons_of_mem _ hw)) hinc'
      (by simp only [List.headD_cons]; omega)
      (hconv.subset (Icc_subset_Icc huv'.le le_rfl) (convex_Icc _ _))
      (fun y hy1 hy2 ↦ hφ0 y ((Real.exp_le_exp.mpr huv'.le).trans hy1) hy2)
      (fun w hw ↦ hC w (List.mem_cons_of_mem _ hw))
      (fun a b ha hab hb ↦ hint a b (huv'.le.trans ha) hab hb)
    simp only [List.headD_cons] at ih
    have hint1 := hint (fx P u.1) (fx P v.1) le_rfl huv'.le hvl'
    have hint2 := hint (fx P v.1) (fx P (List.getLastD (v :: rest) (0, 0)).1) huv'.le hvl' le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1.2 hint2.2]
    have h1 := integral_le_chordC hc huv'
      (hconv.subset (Icc_subset_Icc le_rfl hvl') (convex_Icc _ _))
      (hC u (List.mem_cons_self ..)) (hC v (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hint1.1
    -- `log y ≤ b` on `[e^a, e^b]`
    have hu0 : 0 < fx P u.1 := fx_pos hpos
    have hea : Real.exp (fx P u.1) ≤ Real.exp (fx P v.1) := Real.exp_le_exp.mpr huv'.le
    have hlog : ∫ y in Real.exp (fx P u.1)..Real.exp (fx P v.1), Real.log y * φ y * y ^ (c - 1) ≤
        fx P v.1 * ∫ y in Real.exp (fx P u.1)..Real.exp (fx P v.1), φ y * y ^ (c - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hea hint1.2 (hint1.1.const_mul _) fun y hy ↦ ?_
      have hy0 : 0 < y := (Real.exp_pos _).trans_le hy.1
      have hφy : 0 ≤ φ y := hφ0 y hy.1 (hy.2.trans (Real.exp_le_exp.mpr hvl'))
      have hly : Real.log y ≤ fx P v.1 := by
        rw [Real.log_le_iff_le_exp hy0]; exact hy.2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hly (mul_nonneg hφy (Real.rpow_nonneg hy0.le _))
    obtain ⟨hKa, hKb⟩ := hK u.1 v.1 (hQ u (List.mem_cons_self ..))
      (hQ v (List.mem_cons_of_mem _ (List.mem_cons_self ..))) huv
    have hKa0 := Ka_nonneg hc huv'
    have hKb0 := Kb_nonneg hc huv'
    have hv0 : 0 ≤ fx P v.1 := fx_nonneg _ _
    have t1 : fx P (val u) * (fx P v.1 * Ka c (fx P u.1) (fx P v.1)) ≤
        fx P (mulHi P (val u) (KaH u.1 v.1).toNat) :=
      le_mulHi (fx_nonneg _ _) (mul_nonneg hv0 hKa0) le_rfl (hKa.trans (fz_le_toNat _))
    have t2 : fx P (val v) * (fx P v.1 * Kb c (fx P u.1) (fx P v.1)) ≤
        fx P (mulHi P (val v) (KbH u.1 v.1).toNat) :=
      le_mulHi (fx_nonneg _ _) (mul_nonneg hv0 hKb0) le_rfl (hKb.trans (fz_le_toNat _))
    have h2 : fx P v.1 * ∫ y in Real.exp (fx P u.1)..Real.exp (fx P v.1), φ y * y ^ (c - 1) ≤
        fx P v.1 * (fx P (val u) * Ka c (fx P u.1) (fx P v.1) + fx P (val v) * Kb c (fx P u.1) (fx P v.1)) :=
      mul_le_mul_of_nonneg_left h1 hv0
    rw [nodeWalk, fx_add, fx_add]
    nlinarith

/-! ### The weights in fixed point -/

/-- The exponents at a node `s` (`8 ∣ s`): `s/8` (`c = 1/8`), `-s/4` (`c = -1/4`), `-3s/4`
(`c = -3/4`). -/
def zS (s : ℕ) : ℤ := ((s / 8 : ℕ) : ℤ)
def zG (s : ℕ) : ℤ := -((s / 4 : ℕ) : ℤ)
def zV (s : ℕ) : ℤ := -((3 * s / 4 : ℕ) : ℤ)

lemma fz_zS {s : ℕ} (h : s % 8 = 0) : fz (zS s) = 1 / 8 * fx P s := by
  unfold zS; rw [fz_natCast]
  have : s = 8 * (s / 8) := by omega
  conv_rhs => rw [this]
  rw [fx_mul_nat]; push_cast; ring

lemma fz_zG {s : ℕ} (h : s % 8 = 0) : fz (zG s) = -(1 / 4) * fx P s := by
  unfold zG; rw [fz_neg, fz_natCast]
  have : s = 4 * (s / 4) := by omega
  conv_rhs => rw [this]
  rw [fx_mul_nat]; push_cast; ring

lemma fz_zV {s : ℕ} (h : s % 8 = 0) : fz (zV s) = -(3 / 4) * fx P s := by
  unfold zV; rw [fz_neg, fz_natCast]
  have this : 3 * s = 4 * (3 * s / 4) := by omega
  have e : (3 : ℝ) * fx P s = 4 * fx P (3 * s / 4) := by
    have h1 := fx_mul_nat P 3 s
    have h2 := fx_mul_nat P 4 (3 * s / 4)
    push_cast at h1 h2
    rw [← h1, ← h2, ← this]
  linarith

/-- Enclosures of `e^{fz z}`. -/
lemma exp_mem {z : ℤ} (hz : z ≤ 2 ^ (P + nsq)) :
    fx P (expLo z) ≤ Real.exp (fz z) ∧ Real.exp (fz z) ≤ fx P (expHi z) :=
  ⟨expLo_spec z, expHi_spec hz⟩

/-- `K_a`, `K_b` for `c = 1/8`: `-8E_a + 64D`, `8E_b - 64D`, `D = (E_b - E_a)/(b - a)`. -/
def KaS (a b : ℕ) : ℤ :=
  64 * (divHi P (expHi (zS b) - expLo (zS a)) (b - a) : ℤ) - 8 * (expLo (zS a) : ℤ)
def KbS (a b : ℕ) : ℤ :=
  8 * (expHi (zS b) : ℤ) - 64 * (divLo P (expLo (zS b) - expHi (zS a)) (b - a) : ℤ)

/-- `K_a`, `K_b` for `c = -1/4` (times `b`): `4E_a - 16D'`, `16D' - 4E_b`, `D' = (E_a - E_b)/(b - a)`. -/
def KaQ1 (a b : ℕ) : ℤ :=
  4 * (expHi (zG a) : ℤ) - 16 * (divLo P (expLo (zG a) - expHi (zG b)) (b - a) : ℤ)
def KbQ1 (a b : ℕ) : ℤ :=
  16 * (divHi P (expHi (zG a) - expLo (zG b)) (b - a) : ℤ) - 4 * (expLo (zG b) : ℤ)
def KaG (a b : ℕ) : ℤ := (mulHi P b (KaQ1 a b).toNat : ℤ)
def KbG (a b : ℕ) : ℤ := (mulHi P b (KbQ1 a b).toNat : ℤ)

/-- `K_a`, `K_b` for `c = -3/4` (times `b`): `(4/3)E_a - (16/9)D'`, `(16/9)D' - (4/3)E_b`. -/
def KaQ3 (a b : ℕ) : ℤ :=
  ((4 * expHi (zV a) + 2) / 3 : ℕ) - ((16 * divLo P (expLo (zV a) - expHi (zV b)) (b - a)) / 9 : ℕ)
def KbQ3 (a b : ℕ) : ℤ :=
  ((16 * divHi P (expHi (zV a) - expLo (zV b)) (b - a) + 8) / 9 : ℕ) - ((4 * expLo (zV b)) / 3 : ℕ)
def KaV (a b : ℕ) : ℤ := (mulHi P b (KaQ3 a b).toNat : ℤ)
def KbV (a b : ℕ) : ℤ := (mulHi P b (KbQ3 a b).toNat : ℤ)

/-- `fx (b - a) = fx b - fx a`. -/
lemma fx_sub' {a b : ℕ} (h : a ≤ b) : fx P (b - a) = fx P b - fx P a := by
  unfold fx; rw [Nat.cast_sub h]; ring

lemma fz_nat_sub_le {x y : ℕ} : fx P x - fx P y ≤ fx P (x - y) := by
  unfold fx
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]; ring_nf; rfl
  · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero, zero_div]
    rw [sub_nonpos]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- A difference quotient `(x - y)/(b - a)` from above and below. -/
lemma dq_mem {a b : ℕ} (hab : a < b) {x y : ℝ} {xH yL xL yH : ℕ} (hx : fx P xL ≤ x ∧ x ≤ fx P xH)
    (hy : fx P yL ≤ y ∧ y ≤ fx P yH) (hxy : y ≤ x) :
    fx P (divLo P (xL - yH) (b - a)) ≤ (x - y) / (fx P b - fx P a) ∧
      (x - y) / (fx P b - fx P a) ≤ fx P (divHi P (xH - yL) (b - a)) := by
  have hba : 0 < b - a := by omega
  have hd : fx P (b - a) = fx P b - fx P a := fx_sub' hab.le
  have hd0 : 0 < fx P b - fx P a := by rw [← hd]; exact fx_pos hba
  constructor
  · rcases le_total yH xL with h | h
    · refine divLo_le ?_ hd.ge hd0
      rw [fx_sub' h]; linarith [hx.1, hy.2]
    · rw [Nat.sub_eq_zero_of_le h]
      unfold divLo; simp only [zero_mul, Nat.zero_div]
      rw [show fx P 0 = 0 by simp [fx]]
      exact div_nonneg (by linarith) hd0.le
  · have hle : yL ≤ xH := by
      have : fx P yL ≤ fx P xH := by linarith [hx.2, hy.1]
      exact fx_le_fx_iff.mp this
    refine le_divHi hba (by linarith) ?_ hd.le
    rw [fx_sub' hle]; linarith [hx.2, hy.1]

/-- **The weights for `c = 1/8`.** -/
theorem KS_le {a b : ℕ} (hab : a < b) (ha : a % 8 = 0) (hb : b % 8 = 0)
    (hbz : zS b ≤ 2 ^ (P + nsq)) :
    Ka (1 / 8) (fx P a) (fx P b) ≤ fz (KaS a b) ∧ Kb (1 / 8) (fx P a) (fx P b) ≤ fz (KbS a b) := by
  have haz : zS a ≤ 2 ^ (P + nsq) := by
    refine le_trans ?_ hbz; unfold zS; exact_mod_cast Nat.div_le_div_right hab.le
  have hEa := exp_mem haz
  have hEb := exp_mem hbz
  rw [fz_zS ha] at hEa
  rw [fz_zS hb] at hEb
  have hmono : Real.exp (1 / 8 * fx P a) ≤ Real.exp (1 / 8 * fx P b) :=
    Real.exp_le_exp.mpr (by have := fx_lt_fx hab; linarith)
  obtain ⟨hDL, hDH⟩ := dq_mem hab hEb hEa hmono
  have e1 : Ka (1 / 8) (fx P a) (fx P b) = -8 * Real.exp (1 / 8 * fx P a) +
      64 * ((Real.exp (1 / 8 * fx P b) - Real.exp (1 / 8 * fx P a)) / (fx P b - fx P a)) := by
    unfold Ka; field_simp; ring
  have e2 : Kb (1 / 8) (fx P a) (fx P b) = 8 * Real.exp (1 / 8 * fx P b) -
      64 * ((Real.exp (1 / 8 * fx P b) - Real.exp (1 / 8 * fx P a)) / (fx P b - fx P a)) := by
    unfold Kb; field_simp; ring
  have f1 : fz (KaS a b) = 64 * fx P (divHi P (expHi (zS b) - expLo (zS a)) (b - a)) -
      8 * fx P (expLo (zS a)) := by unfold KaS fz fx; push_cast; ring
  have f2 : fz (KbS a b) = 8 * fx P (expHi (zS b)) -
      64 * fx P (divLo P (expLo (zS b) - expHi (zS a)) (b - a)) := by unfold KbS fz fx; push_cast; ring
  rw [e1, e2, f1, f2]
  constructor
  · linarith [hEa.1]
  · linarith [hEb.2]

lemma fx_ceil_frac {n d X : ℕ} (hd : 0 < d) : (n : ℝ) / d * fx P X ≤ fx P ((n * X + (d - 1)) / d) := by
  unfold fx
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := Nat.lt_div_mul_add (a := n * X + (d - 1)) hd
  have h2 : n * X ≤ (n * X + (d - 1)) / d * d := by
    generalize (n * X + (d - 1)) / d * d = Y at h1; omega
  have : (n : ℝ) * X ≤ (((n * X + (d - 1)) / d : ℕ) : ℝ) * d := by exact_mod_cast h2
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

lemma fx_floor_frac {n d X : ℕ} (hd : 0 < d) : fx P ((n * X) / d) ≤ (n : ℝ) / d * fx P X := by
  unfold fx
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (n * X) / d * d ≤ n * X := Nat.div_mul_le_self _ _
  have : (((n * X) / d : ℕ) : ℝ) * d ≤ (n : ℝ) * X := by exact_mod_cast h2
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

/-- **The weights for `c = -1/4`, times `b`.** -/
theorem KG_le {a b : ℕ} (hab : a < b) (ha : a % 8 = 0) (hb : b % 8 = 0) :
    fx P b * Ka (-(1 / 4)) (fx P a) (fx P b) ≤ fz (KaG a b) ∧
      fx P b * Kb (-(1 / 4)) (fx P a) (fx P b) ≤ fz (KbG a b) := by
  have hz : ∀ s : ℕ, zG s ≤ 2 ^ (P + nsq) := fun s ↦ by
    unfold zG; have := Int.natCast_nonneg (s / 4)
    have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
    omega
  have hEa := exp_mem (hz a)
  have hEb := exp_mem (hz b)
  rw [fz_zG ha] at hEa
  rw [fz_zG hb] at hEb
  have hmono : Real.exp (-(1 / 4) * fx P b) ≤ Real.exp (-(1 / 4) * fx P a) :=
    Real.exp_le_exp.mpr (by have := fx_lt_fx hab; linarith)
  obtain ⟨hDL, hDH⟩ := dq_mem hab hEa hEb hmono
  have e1 : Ka (-(1 / 4)) (fx P a) (fx P b) = 4 * Real.exp (-(1 / 4) * fx P a) -
      16 * ((Real.exp (-(1 / 4) * fx P a) - Real.exp (-(1 / 4) * fx P b)) / (fx P b - fx P a)) := by
    unfold Ka; field_simp; ring
  have e2 : Kb (-(1 / 4)) (fx P a) (fx P b) = 16 * ((Real.exp (-(1 / 4) * fx P a) -
      Real.exp (-(1 / 4) * fx P b)) / (fx P b - fx P a)) - 4 * Real.exp (-(1 / 4) * fx P b) := by
    unfold Kb; field_simp; ring
  have f1 : fz (KaQ1 a b) = 4 * fx P (expHi (zG a)) -
      16 * fx P (divLo P (expLo (zG a) - expHi (zG b)) (b - a)) := by unfold KaQ1 fz fx; push_cast; ring
  have f2 : fz (KbQ1 a b) = 16 * fx P (divHi P (expHi (zG a) - expLo (zG b)) (b - a)) -
      4 * fx P (expLo (zG b)) := by unfold KbQ1 fz fx; push_cast; ring
  have k1 : Ka (-(1 / 4)) (fx P a) (fx P b) ≤ fz (KaQ1 a b) := by rw [e1, f1]; linarith [hEa.2]
  have k2 : Kb (-(1 / 4)) (fx P a) (fx P b) ≤ fz (KbQ1 a b) := by rw [e2, f2]; linarith [hEb.1]
  have hb0 := fx_nonneg P b
  constructor
  · unfold KaG; rw [fz_natCast]
    exact (mul_le_mul_of_nonneg_left (k1.trans (fz_le_toNat _)) hb0).trans
      (le_mulHi hb0 (fx_nonneg _ _) le_rfl le_rfl)
  · unfold KbG; rw [fz_natCast]
    exact (mul_le_mul_of_nonneg_left (k2.trans (fz_le_toNat _)) hb0).trans
      (le_mulHi hb0 (fx_nonneg _ _) le_rfl le_rfl)

/-- **The weights for `c = -3/4`, times `b`.** -/
theorem KV_le {a b : ℕ} (hab : a < b) (ha : a % 8 = 0) (hb : b % 8 = 0) :
    fx P b * Ka (-(3 / 4)) (fx P a) (fx P b) ≤ fz (KaV a b) ∧
      fx P b * Kb (-(3 / 4)) (fx P a) (fx P b) ≤ fz (KbV a b) := by
  have hz : ∀ s : ℕ, zV s ≤ 2 ^ (P + nsq) := fun s ↦ by
    unfold zV; have := Int.natCast_nonneg (3 * s / 4)
    have : (0 : ℤ) ≤ 2 ^ (P + nsq) := by positivity
    omega
  have hEa := exp_mem (hz a)
  have hEb := exp_mem (hz b)
  rw [fz_zV ha] at hEa
  rw [fz_zV hb] at hEb
  have hmono : Real.exp (-(3 / 4) * fx P b) ≤ Real.exp (-(3 / 4) * fx P a) :=
    Real.exp_le_exp.mpr (by have := fx_lt_fx hab; linarith)
  obtain ⟨hDL, hDH⟩ := dq_mem hab hEa hEb hmono
  have e1 : Ka (-(3 / 4)) (fx P a) (fx P b) = 4 / 3 * Real.exp (-(3 / 4) * fx P a) -
      16 / 9 * ((Real.exp (-(3 / 4) * fx P a) - Real.exp (-(3 / 4) * fx P b)) / (fx P b - fx P a)) := by
    unfold Ka; field_simp; ring
  have e2 : Kb (-(3 / 4)) (fx P a) (fx P b) = 16 / 9 * ((Real.exp (-(3 / 4) * fx P a) -
      Real.exp (-(3 / 4) * fx P b)) / (fx P b - fx P a)) - 4 / 3 * Real.exp (-(3 / 4) * fx P b) := by
    unfold Kb; field_simp; ring
  have c1 := fx_ceil_frac (n := 4) (d := 3) (X := expHi (zV a)) (by norm_num)
  have c2 := fx_floor_frac (n := 16) (d := 9)
    (X := divLo P (expLo (zV a) - expHi (zV b)) (b - a)) (by norm_num)
  have c3 := fx_ceil_frac (n := 16) (d := 9)
    (X := divHi P (expHi (zV a) - expLo (zV b)) (b - a)) (by norm_num)
  have c4 := fx_floor_frac (n := 4) (d := 3) (X := expLo (zV b)) (by norm_num)
  norm_num at c1 c2 c3 c4
  have f1 : fz (KaQ3 a b) = fx P ((4 * expHi (zV a) + 2) / 3) -
      fx P (16 * divLo P (expLo (zV a) - expHi (zV b)) (b - a) / 9) := by
    unfold KaQ3; rw [fz_sub, fz_natCast, fz_natCast]
  have f2 : fz (KbQ3 a b) = fx P ((16 * divHi P (expHi (zV a) - expLo (zV b)) (b - a) + 8) / 9) -
      fx P (4 * expLo (zV b) / 3) := by
    unfold KbQ3; rw [fz_sub, fz_natCast, fz_natCast]
  have k1 : Ka (-(3 / 4)) (fx P a) (fx P b) ≤ fz (KaQ3 a b) := by
    rw [e1, f1]; nlinarith [hEa.2]
  have k2 : Kb (-(3 / 4)) (fx P a) (fx P b) ≤ fz (KbQ3 a b) := by
    rw [e2, f2]; nlinarith [hEb.1]
  have hb0 := fx_nonneg P b
  constructor
  · unfold KaV; rw [fz_natCast]
    exact (mul_le_mul_of_nonneg_left (k1.trans (fz_le_toNat _)) hb0).trans
      (le_mulHi hb0 (fx_nonneg _ _) le_rfl le_rfl)
  · unfold KbV; rw [fz_natCast]
    exact (mul_le_mul_of_nonneg_left (k2.trans (fz_le_toNat _)) hb0).trans
      (le_mulHi hb0 (fx_nonneg _ _) le_rfl le_rfl)

/-! ### The tail of a pair -/

/-- A node `(s, C)`: `8 ∣ s`, and `Ĩ(e^s) ≤ C` (checked), unless `s = log N`. -/
def nodeOk (qp : QPair) (u : ℕ × ℕ) : Bool :=
  u.1 % 8 == 0 && (u.1 == qp.pr.lam ||
    (u.1 < qp.pr.lam && qp.pr.pointOk u.1 u.1 && IhiF qp.pr u.1 + QP.Ibhi qp.pr qp.Jb u.1 ≤ u.2))

/-- The nodes from `s₀ ≤ ll` (`ll ≤ log Y`) to `s_m = log N`, with `C_m = 0`. -/
def tailOk (qp : QPair) (ll : ℕ) (ns : List (ℕ × ℕ)) : Bool :=
  nodesInc ns && 2 ^ P ≤ (ns.headD (0, 0)).1 && (ns.headD (0, 0)).1 ≤ ll &&
    (ns.getLastD (0, 0)).1 == qp.pr.lam && (ns.getLastD (0, 0)).2 == 0 && ns.all (nodeOk qp) &&
    zS qp.pr.lam ≤ 2 ^ (P + nsq)

def tailS (ns : List (ℕ × ℕ)) : ℕ := nodeWalk (·.2) KaS KbS ns
def tailG (ns : List (ℕ × ℕ)) : ℕ := nodeWalk (fun u ↦ mulHi P u.2 u.2) KaG KbG ns
def tailV (ns : List (ℕ × ℕ)) : ℕ := nodeWalk (fun u ↦ mulHi P u.2 u.2) KaV KbV ns

/-- `s ↦ Ĩ(e^s)` is convex on `[a, b]`, `0 < a`, `b ≤ log N`. -/
lemma convexOn_Isum_exp {N δ a b : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : 0 < a) (hb : b ≤ Real.log N) :
    ConvexOn ℝ (Icc a b) (fun s ↦ Isum N δ (Real.exp s)) :=
  (ConvexityLog.convexOn_weightI_exp hN hδ ha hb).add
    (ConvexityLog.convexOn_weightI_exp hN (by linarith) ha hb)

lemma convexOn_Isum_exp_sq {N δ a b : ℝ} (hN : 1 < N) (hδ : 0 < δ) (ha : 0 < a)
    (hb : b ≤ Real.log N) :
    ConvexOn ℝ (Icc a b) (fun s ↦ Isum N δ (Real.exp s) ^ 2) := by
  have h := (convexOn_Isum_exp hN hδ ha hb).pow (fun s hs ↦ Isum_nonneg hN hδ (Real.exp_pos _)
    ((Real.exp_le_exp.mpr (hs.2.trans hb)).trans (Real.exp_log (by linarith : (0 : ℝ) < N)).le)) 2
  exact h.congr fun s _ ↦ by simp [Pi.pow_apply]

/-- The facts of a tail certificate. -/
lemma tailOk_spec {qp : QPair} (hq : qp.ok = true) {ll : ℕ} {ns : List (ℕ × ℕ)}
    (h : tailOk qp ll ns = true) :
    nodesInc ns = true ∧ 1 ≤ fx P (ns.headD (0, 0)).1 ∧ (ns.headD (0, 0)).1 ≤ ll ∧
      fx P (ns.getLastD (0, 0)).1 = Real.log qp.pr.N ∧
      (∀ u ∈ ns, u.1 % 8 = 0 ∧ Isum qp.pr.N qp.pr.δ (Real.exp (fx P u.1)) ≤ fx P u.2) ∧
      (∀ a b : ℕ, a < b → b ≤ (ns.getLastD (0, 0)).1 → zS b ≤ 2 ^ (P + nsq)) := by
  simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hinc, h1⟩, hll⟩, hlam⟩, hC0⟩, hall⟩, hz⟩ := h
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  have hlamN : fx P (ns.getLastD (0, 0)).1 = Real.log qp.pr.N := by rw [hlam, Pair.fx_lam]
  have hs0 : 1 ≤ fx P (ns.headD (0, 0)).1 := by rw [← fx_two_pow P]; exact fx_mono h1
  refine ⟨hinc, hs0, hll, hlamN, fun u hu ↦ ?_, fun a b hab hb ↦ ?_⟩
  · have hu' := hall u hu
    simp only [nodeOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hu'
    obtain ⟨h8, hcase⟩ := hu'
    refine ⟨h8, ?_⟩
    rcases hcase with hl | ⟨⟨hlt, hpt⟩, hI⟩
    all_goals try rw [IhiF_eq] at hI
    · rw [hl, Pair.fx_lam, Real.exp_log (by linarith), Isum_self _ _ (by linarith)]
      exact fx_nonneg _ _
    · have hpos : 0 < u.1 := by
        simp only [Pair.pointOk, Bool.and_eq_true, decide_eq_true_eq] at hpt; exact hpt.1.1.1
      have hy1 : 1 < Real.exp (fx P u.1) := Real.one_lt_exp_iff.mpr (fx_pos hpos)
      have hyN : Real.exp (fx P u.1) < qp.pr.N := by
        rw [← Real.exp_log (by linarith : 0 < qp.pr.N), ← Pair.fx_lam]
        exact Real.exp_lt_exp.mpr (fx_lt_fx hlt)
      obtain ⟨hI1, hI2⟩ := QPair.I_mem hq hy1 hyN (by rw [Real.log_exp]; exact ⟨le_rfl, le_rfl⟩) hpt
      unfold Isum
      have := fx_mono (P := P) hI
      rw [fx_add] at this
      linarith [hI1.2, hI2.2]
  · rw [← hlam] at hz
    refine le_trans ?_ hz
    unfold zS; exact_mod_cast Nat.div_le_div_right hb

/-! ### The three tails -/

lemma rpow_antitone {a : ℝ} (ha : a ≤ 0) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : y ^ a ≤ x ^ a :=
  Real.rpow_le_rpow_of_nonpos hx hxy ha

/-- A product of two nonnegative non-increasing functions is non-increasing. -/
lemma antitoneOn_mul' {f g : ℝ → ℝ} {s : Set ℝ} (hf : AntitoneOn f s) (hg : AntitoneOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x) : AntitoneOn (fun x ↦ f x * g x) s :=
  fun x hx y hy hxy ↦ mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)

/-- The facts on `[e^{s₀}, N]` that the three tails use: `Ĩ` and `Ĩ²` non-increasing, nonnegative. -/
lemma Isum_facts {N δ A : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hA : 1 < A) :
    AntitoneOn (Isum N δ) (Icc A N) ∧ (∀ y ∈ Icc A N, 0 ≤ Isum N δ y) ∧
      AntitoneOn (fun y ↦ Isum N δ y ^ 2) (Icc A N) := by
  have h1 : AntitoneOn (Isum N δ) (Icc A N) :=
    (antitoneOn_Isum hN hδ).mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have h0 : ∀ y ∈ Icc A N, 0 ≤ Isum N δ y := fun y hy ↦ Isum_nonneg hN hδ (by linarith [hy.1]) hy.2
  refine ⟨h1, h0, ?_⟩
  have := antitoneOn_mul' h1 h1 h0 h0
  exact fun x hx y hy hxy ↦ by have := this hx hy hxy; simpa [sq] using this

/-- **The tail for `max X*`.** -/
theorem tail_S_le (hRS : Inputs.PsiBoundRS62) {qp : QPair} (hq : qp.ok = true) {ll : ℕ}
    {ns : List (ℕ × ℕ)} (ht : tailOk qp ll ns = true) {Y : ℕ} (hY2 : 2 ≤ Y)
    (hll : fx P ll ≤ Real.log Y) (hYN : (Y : ℝ) < qp.pr.N) :
    ∑ p ∈ (Finset.Ioo Y ⌈qp.pr.N⌉₊).filter Nat.Prime, coeffAQ qp.pr.N qp.pr.δ p ≤
      1.03883 * fx P (tailS ns) + (1.03883 * Y - Chebyshev.theta Y) *
        (Isum qp.pr.N qp.pr.δ Y * (Y : ℝ) ^ (-(7 / 8) : ℝ)) := by
  set N := qp.pr.N with hNdef
  set δ := qp.pr.δ
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hinc, hs01, hs0ll, hlast, hnodes, hz⟩ := tailOk_spec hq ht
  set s0 := fx P (ns.headD (0, 0)).1 with hs0
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hY0 : (0 : ℝ) < Y := by linarith
  have he0 : Real.exp s0 ≤ Y := by
    rw [← Real.exp_log hY0]; exact Real.exp_le_exp.mpr ((fx_mono hs0ll).trans hll)
  have he1 : 1 < Real.exp s0 := Real.one_lt_exp_iff.mpr (by linarith)
  have hNe : Real.exp (fx P (ns.getLastD (0, 0)).1) = N := by rw [hlast, Real.exp_log (by linarith)]
  obtain ⟨hIm, hI0, -⟩ := Isum_facts hN hδ he1
  set f : ℝ → ℝ := fun y ↦ Isum N δ y * y ^ (-(7 / 8) : ℝ) with hf
  have hfm : AntitoneOn f (Icc (Real.exp s0) N) :=
    antitoneOn_mul' hIm (fun x hx y hy hxy ↦ rpow_antitone (by norm_num) (by linarith [hx.1]) hxy)
      hI0 (fun y hy ↦ Real.rpow_nonneg (by linarith [hy.1]) _)
  have hf0 : ∀ y ∈ Icc (Real.exp s0) N, 0 ≤ f y := fun y hy ↦
    mul_nonneg (hI0 y hy) (Real.rpow_nonneg (by linarith [hy.1]) _)
  have hfN : f N = 0 := by simp only [hf]; rw [Isum_self _ _ (by linarith), zero_mul]
  -- Lemma 3.4 (iii)
  have hRSl := (proof_lemma_3_4_iii hRS (Y : ℝ) N f hY1.le hYN
    (hfm.mono (Icc_subset_Icc he0 le_rfl)) (fun y hy ↦ hf0 y ⟨he0.trans hy.1, hy.2⟩) hfN).2
  rw [Nat.floor_natCast] at hRSl
  -- `a*_p ≤ (log p) f(p)`
  have hpt : ∀ p ∈ (Finset.Ioo Y ⌈N⌉₊).filter Nat.Prime, coeffAQ N δ p ≤ Real.log p * f p := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioo] at hp
    have hpp := hp.2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpN : (p : ℝ) < N := Nat.lt_ceil.mp hp.1.2
    have e := coeffAQ_prime_pow (N := N) (δ := δ) hpp (j := 1) le_rfl
    rw [pow_one] at e
    rw [e]
    have hw := wq_le hp0
    have hI := Isum_nonneg hN hδ hp0 hpN.le
    calc Real.log p * (weightI N δ (p : ℝ) + weightI N (δ + 3 / 4) (p : ℝ)) * wq p
        = Real.log p * Isum N δ p * wq p := rfl
      _ ≤ Real.log p * Isum N δ p * (p : ℝ) ^ (-(7 / 8) : ℝ) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) hI)
      _ = Real.log p * f p := by simp only [hf]; ring
  -- the integral
  have hint : ∫ y in (Y : ℝ)..N, f y ≤ fx P (tailS ns) := by
    have hfi : ∀ a b : ℝ, Real.exp s0 ≤ a → a ≤ b → b ≤ N →
        IntervalIntegrable f MeasureTheory.volume a b := fun a b ha hab hb ↦ by
      refine AntitoneOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact hfm.mono (Icc_subset_Icc ha hb)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfi _ _ le_rfl he0 hYN.le) (hfi _ _ he0 hYN.le le_rfl)
    have hpos : 0 ≤ ∫ y in Real.exp s0..(Y : ℝ), f y :=
      intervalIntegral.integral_nonneg he0 fun y hy ↦ hf0 y ⟨hy.1, hy.2.trans hYN.le⟩
    have hwalk := nodeWalk_spec (c := 1 / 8) (by norm_num) (φ := Isum N δ) (val := (·.2))
      (Q := fun s ↦ s % 8 = 0 ∧ s ≤ (ns.getLastD (0, 0)).1)
      (fun a b ha hb hab ↦ KS_le hab ha.1 hb.1 (hz a b hab hb.2)) ns
      (fun u hu ↦ ⟨(hnodes u hu).1, nodesInc_le_mem ns hinc u hu⟩) hinc
      (by rw [← hs0]; exact convexOn_Isum_exp hN hδ (by linarith) (le_of_eq hlast))
      (fun u hu ↦ (hnodes u hu).2)
      (fun a b ha hab hb ↦ by
        have e78 : ((1 : ℝ) / 8 - 1) = -(7 / 8) := by norm_num
        rw [e78]
        refine hfi _ _ (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hab) ?_
        rw [← hNe]; exact Real.exp_le_exp.mpr hb)
    have e78 : ((1 : ℝ) / 8 - 1) = -(7 / 8) := by norm_num
    rw [e78, hNe] at hwalk
    unfold tailS
    have : ∫ y in (Y : ℝ)..N, f y ≤ ∫ y in Real.exp s0..N, f y := by linarith
    exact this.trans hwalk
  calc ∑ p ∈ (Finset.Ioo Y ⌈N⌉₊).filter Nat.Prime, coeffAQ N δ p
      ≤ ∑ p ∈ (Finset.Ioo Y ⌈N⌉₊).filter Nat.Prime, Real.log p * f p := sum_le_sum hpt
    _ ≤ 1.03883 * (∫ y in (Y : ℝ)..N, f y) + (1.03883 * Y - Chebyshev.theta Y) * f Y := hRSl
    _ ≤ 1.03883 * fx P (tailS ns) + (1.03883 * Y - Chebyshev.theta Y) * f Y := by
        have := mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 1.03883); linarith

/-- **The tails with `(log y) Ĩ(y)² y^{c-1}`**, `c < 0`, for any walk satisfying the chord bounds. -/
theorem tail_log_le (hRS : Inputs.PsiBoundRS62) {qp : QPair} (hq : qp.ok = true) {ll : ℕ}
    {ns : List (ℕ × ℕ)} (ht : tailOk qp ll ns = true) {Y : ℕ} (hY2 : 2 ≤ Y)
    (hll : fx P ll ≤ Real.log Y) (hYN : (Y : ℝ) < qp.pr.N) {c : ℝ} (hc : c < 0)
    {KaH KbH : ℕ → ℕ → ℤ}
    (hK : ∀ a b : ℕ, a % 8 = 0 → b % 8 = 0 → a < b →
      fx P b * Ka c (fx P a) (fx P b) ≤ fz (KaH a b) ∧ fx P b * Kb c (fx P a) (fx P b) ≤ fz (KbH a b)) :
    ∑ p ∈ (Finset.Ioo Y ⌈qp.pr.N⌉₊).filter Nat.Prime,
        Real.log p * (Real.log p * Isum qp.pr.N qp.pr.δ p ^ 2 * (p : ℝ) ^ (c - 1)) ≤
      1.03883 * fx P (nodeWalk (fun u ↦ mulHi P u.2 u.2) KaH KbH ns) +
        (1.03883 * Y - Chebyshev.theta Y) *
          (Real.log Y * Isum qp.pr.N qp.pr.δ Y ^ 2 * (Y : ℝ) ^ (c - 1)) := by
  set N := qp.pr.N with hNdef
  set δ := qp.pr.δ
  have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
  have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
  obtain ⟨hinc, hs01, hs0ll, hlast, hnodes, -⟩ := tailOk_spec hq ht
  set s0 := fx P (ns.headD (0, 0)).1 with hs0
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hY0 : (0 : ℝ) < Y := by linarith
  have he0 : Real.exp s0 ≤ Y := by
    rw [← Real.exp_log hY0]; exact Real.exp_le_exp.mpr ((fx_mono hs0ll).trans hll)
  have he1 : 1 < Real.exp s0 := Real.one_lt_exp_iff.mpr (by linarith)
  have hNe : Real.exp (fx P (ns.getLastD (0, 0)).1) = N := by rw [hlast, Real.exp_log (by linarith)]
  obtain ⟨-, hI0, hI2m⟩ := Isum_facts hN hδ he1
  have hc1 : c - 1 < 0 := by linarith
  -- `(log y) y^{c-1}` non-increasing for `log y ≥ 1`
  have hlogm : AntitoneOn (logPowA (1 - c)) (Icc (Real.exp s0) N) :=
    antitoneOn_logPowA (by linarith) (by linarith) (by
      rw [Real.log_exp]; refine le_trans ?_ hs01
      rw [div_le_one (by linarith)]; linarith)
  set f : ℝ → ℝ := fun y ↦ Real.log y * Isum N δ y ^ 2 * y ^ (c - 1) with hf
  have hf' : ∀ y, f y = logPowA (1 - c) y * Isum N δ y ^ 2 := fun y ↦ by
    simp only [hf, logPowA]; rw [show -(1 - c) = c - 1 by ring]; ring
  have hlog0 : ∀ y ∈ Icc (Real.exp s0) N, 0 ≤ logPowA (1 - c) y := fun y hy ↦
    logPowA_nonneg _ (by linarith [hy.1])
  have hfm : AntitoneOn f (Icc (Real.exp s0) N) := by
    have := antitoneOn_mul' hlogm hI2m hlog0 (fun y hy ↦ sq_nonneg _)
    intro x hx y hy hxy; rw [hf', hf']; exact this hx hy hxy
  have hf0 : ∀ y ∈ Icc (Real.exp s0) N, 0 ≤ f y := fun y hy ↦ by
    rw [hf']; exact mul_nonneg (hlog0 y hy) (sq_nonneg _)
  have hfN : f N = 0 := by simp only [hf]; rw [Isum_self _ _ (by linarith)]; ring
  have hRSl := (proof_lemma_3_4_iii hRS (Y : ℝ) N f hY1.le hYN
    (hfm.mono (Icc_subset_Icc he0 le_rfl)) (fun y hy ↦ hf0 y ⟨he0.trans hy.1, hy.2⟩) hfN).2
  rw [Nat.floor_natCast] at hRSl
  -- the integral
  have hint : ∫ y in (Y : ℝ)..N, f y ≤ fx P (nodeWalk (fun u ↦ mulHi P u.2 u.2) KaH KbH ns) := by
    have hgm : AntitoneOn (fun y ↦ Isum N δ y ^ 2 * y ^ (c - 1)) (Icc (Real.exp s0) N) :=
      antitoneOn_mul' hI2m (fun x hx y hy hxy ↦ rpow_antitone hc1.le (by linarith [hx.1]) hxy)
        (fun y hy ↦ sq_nonneg _) (fun y hy ↦ Real.rpow_nonneg (by linarith [hy.1]) _)
    have hfi : ∀ a b : ℝ, Real.exp s0 ≤ a → a ≤ b → b ≤ N →
        IntervalIntegrable f MeasureTheory.volume a b ∧
        IntervalIntegrable (fun y ↦ Isum N δ y ^ 2 * y ^ (c - 1)) MeasureTheory.volume a b :=
      fun a b ha hab hb ↦ by
        constructor <;> refine AntitoneOn.intervalIntegrable ?_ <;> rw [uIcc_of_le hab]
        · exact hfm.mono (Icc_subset_Icc ha hb)
        · exact hgm.mono (Icc_subset_Icc ha hb)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfi _ _ le_rfl he0 hYN.le).1 (hfi _ _ he0 hYN.le le_rfl).1
    have hpos : 0 ≤ ∫ y in Real.exp s0..(Y : ℝ), f y :=
      intervalIntegral.integral_nonneg he0 fun y hy ↦ hf0 y ⟨hy.1, hy.2.trans hYN.le⟩
    have hwalk := nodeWalkLog_spec (c := c) hc.ne (φ := fun y ↦ Isum N δ y ^ 2)
      (val := fun u ↦ mulHi P u.2 u.2) (KaH := KaH) (KbH := KbH) (Q := fun s ↦ s % 8 = 0)
      (fun a b ha hb hab ↦ hK a b ha hb hab) ns (fun u hu ↦ (hnodes u hu).1) hinc
      (by have := fx_mono (P := P) (le_refl (ns.headD (0, 0)).1)
          have h1 : (0 : ℝ) < fx P (ns.headD (0, 0)).1 := by linarith
          by_contra h0; push Not at h0
          have : (ns.headD (0, 0)).1 = 0 := by omega
          rw [this] at h1; simp [fx] at h1)
      (by rw [← hs0]; exact convexOn_Isum_exp_sq hN hδ (by linarith) (le_of_eq hlast))
      (fun y hy1 hy2 ↦ sq_nonneg _)
      (fun u hu ↦ by
        have hC := (hnodes u hu).2
        have h0 := Isum_nonneg hN hδ (Real.exp_pos (fx P u.1))
          ((Real.exp_le_exp.mpr ((fx_mono (nodesInc_le_mem ns hinc u hu)).trans_eq hlast)).trans_eq
            (Real.exp_log (by linarith)))
        exact sq_le_mulHi h0 hC)
      (fun a b ha hab hb ↦ by
        have h := hfi _ _ (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hab)
          (by rw [← hNe]; exact Real.exp_le_exp.mpr hb)
        exact ⟨h.2, h.1⟩)
    rw [hNe] at hwalk
    have hfeq : ∫ y in Real.exp s0..N, Real.log y * Isum N δ y ^ 2 * y ^ (c - 1) =
        ∫ y in Real.exp s0..N, f y := rfl
    rw [hfeq] at hwalk
    have : ∫ y in (Y : ℝ)..N, f y ≤ ∫ y in Real.exp s0..N, f y := by linarith
    exact this.trans hwalk
  calc ∑ p ∈ (Finset.Ioo Y ⌈N⌉₊).filter Nat.Prime, Real.log p * (Real.log p * Isum N δ p ^ 2 *
          (p : ℝ) ^ (c - 1))
      = ∑ p ∈ (Finset.Ioo Y ⌈N⌉₊).filter Nat.Prime, Real.log p * f p := rfl
    _ ≤ 1.03883 * (∫ y in (Y : ℝ)..N, f y) + (1.03883 * Y - Chebyshev.theta Y) * f Y := hRSl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 1.03883); linarith

end MertensNote.QRHNum
