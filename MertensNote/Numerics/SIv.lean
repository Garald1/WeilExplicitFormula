/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.ExpSq

/-!
# Signed intervals in fixed point

`I` is an interval `[lo/2^64, hi/2^64]` with `lo hi : ℤ`; `I.mem a x` says that `x` lies in it.
Addition, subtraction, doubling and multiplication (rounded outwards) preserve membership.
-/

namespace MertensNote.SIv

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq

/-- `⌊z/2^64⌋` and `⌈z/2^64⌉`. -/
def dFl (z : ℤ) : ℤ := z / 2 ^ P
def dCe (z : ℤ) : ℤ := -((-z) / 2 ^ P)

lemma fz_dFl_le (z : ℤ) : fz (dFl z) ≤ (z : ℝ) / 2 ^ P / 2 ^ P := by
  unfold fz dFl
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := Int.ediv_mul_le z (show (2 : ℤ) ^ P ≠ 0 by positivity)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast h

lemma le_fz_dCe (z : ℤ) : (z : ℝ) / 2 ^ P / 2 ^ P ≤ fz (dCe z) := by
  have h := fz_dFl_le (-z)
  unfold dFl at h
  unfold dCe
  rw [fz_neg]
  push_cast at h
  have e : (-(z : ℝ)) / 2 ^ P / 2 ^ P = -((z : ℝ) / 2 ^ P / 2 ^ P) := by ring
  rw [e] at h
  linarith

/-- A signed interval. -/
structure I where
  lo : ℤ
  hi : ℤ
  deriving Repr

namespace I

/-- `x ∈ [lo, hi]/2^64`. -/
def mem (a : I) (x : ℝ) : Prop := fz a.lo ≤ x ∧ x ≤ fz a.hi

def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : I) : I := ⟨a.lo - b.hi, a.hi - b.lo⟩
def two (a : I) : I := ⟨2 * a.lo, 2 * a.hi⟩
def mul (a b : I) : I :=
  ⟨dFl (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))),
    dCe (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))⟩

/-- A point. -/
def pt (z : ℤ) : I := ⟨z, z⟩

lemma mem_pt (z : ℤ) : (pt z).mem (fz z) := ⟨le_rfl, le_rfl⟩

lemma mem_add {a b : I} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (a.add b).mem (x + y) := by
  unfold mem add at *; simp only [fz_add]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma mem_sub {a b : I} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (a.sub b).mem (x - y) := by
  unfold mem sub at *; simp only [fz_sub]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma mem_two {a : I} {x : ℝ} (ha : a.mem x) : a.two.mem (2 * x) := by
  unfold mem two at *
  have e : ∀ z : ℤ, fz (2 * z) = 2 * fz z := fun z ↦ by unfold fz; push_cast; ring
  simp only [e]; constructor <;> linarith [ha.1, ha.2]

/-- `x y` lies between the least and the greatest of the four products of end points. -/
lemma mul_bounds {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy0)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy0)⟩
  have h2 : ∀ u : ℝ, min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hy.1 hu),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hu)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hy.2 hu),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hu)⟩
  constructor
  · rcases min_choice (a * y) (b * y) with h | h
    · rw [h] at h1
      exact le_trans (min_le_of_left_le (h2 a).1) h1.1
    · rw [h] at h1
      exact le_trans (min_le_of_right_le (h2 b).1) h1.1
  · rcases max_choice (a * y) (b * y) with h | h
    · rw [h] at h1
      exact le_trans h1.2 (le_max_of_le_left (h2 a).2)
    · rw [h] at h1
      exact le_trans h1.2 (le_max_of_le_right (h2 b).2)

lemma fz_mul_fz (u v : ℤ) : fz u * fz v = ((u * v : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by
  unfold fz; push_cast; ring

lemma mem_mul {a b : I} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (a.mul b).mem (x * y) := by
  have hm := mul_bounds ha hb
  simp only [fz_mul_fz] at hm
  have cast_min : ∀ u v : ℤ, ((min u v : ℤ) : ℝ) / 2 ^ P / 2 ^ P =
      min ((u : ℝ) / 2 ^ P / 2 ^ P) ((v : ℝ) / 2 ^ P / 2 ^ P) := fun u v ↦ by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left]
      have : (u : ℝ) ≤ v := by exact_mod_cast h
      gcongr
    · rw [min_eq_right h, min_eq_right]
      have : (v : ℝ) ≤ u := by exact_mod_cast h
      gcongr
  have cast_max : ∀ u v : ℤ, ((max u v : ℤ) : ℝ) / 2 ^ P / 2 ^ P =
      max ((u : ℝ) / 2 ^ P / 2 ^ P) ((v : ℝ) / 2 ^ P / 2 ^ P) := fun u v ↦ by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right]
      have : (u : ℝ) ≤ v := by exact_mod_cast h
      gcongr
    · rw [max_eq_left h, max_eq_left]
      have : (v : ℝ) ≤ u := by exact_mod_cast h
      gcongr
  constructor
  · refine (fz_dFl_le _).trans ?_
    rw [cast_min, cast_min, cast_min]
    exact hm.1
  · refine le_trans ?_ (le_fz_dCe _)
    rw [cast_max, cast_max, cast_max]
    exact hm.2

end I

end MertensNote.SIv
