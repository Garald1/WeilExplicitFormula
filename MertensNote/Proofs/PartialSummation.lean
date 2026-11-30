/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Results
import MertensNote.Inputs

/-!
# Lemma 3.4 (iii): summation by parts against `ψ(y) < c₀ y`

The note proves Lemma 3.4 (iii) "by partial summation". Here the summation by parts is done over the
integers, which needs only that `f` be non-increasing. If `A(y) = ∑_{0 ≤ n ≤ y} a_n ≤ c y` on
`[Y, N]`, then the potential `Φ(u) = (A(u) - c u) f(u) + c ∫_Y^u f` increases by at least
`(A(w) - A(z)) f(w)` from `z` to `w` (`pot_step`). Summing over `Y < n₁ < n₁ + 1 < ⋯ < N` gives
`∑_{Y<n<N} a_n f(n) ≤ Φ(N) - Φ(Y)` (`sum_mul_le_of_antitoneOn`), which is the lemma when `f(N) = 0`.
The only input is Rosser and Schoenfeld's `ψ(x) < 1.03883 x` (`Inputs.PsiBoundRS62`).
-/

open Finset Real MeasureTheory

namespace MertensNote

/-- `A(y) = ∑_{0 ≤ n ≤ y} a_n`. -/
noncomputable def cumSum (a : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊y⌋₊, a n

/-- The potential `Φ(u) = (A(u) - c u) f(u) + c ∫_Y^u f`. -/
noncomputable def pot (a : ℕ → ℝ) (c Y : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (cumSum a u - c * u) * f u + c * ∫ y in Y..u, f y

/-- One step of the summation by parts: if `Y ≤ z ≤ w ≤ N` and `A(z) ≤ c z`, then
`(A(w) - A(z)) f(w) ≤ Φ(w) - Φ(z)`. -/
lemma pot_step {a : ℕ → ℝ} {c Y N z w : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hYz : Y ≤ z)
    (hzw : z ≤ w) (hwN : w ≤ N) (hf : AntitoneOn f (Set.Icc Y N)) (hAz : cumSum a z ≤ c * z) :
    (cumSum a w - cumSum a z) * f w ≤ pot a c Y f w - pot a c Y f z := by
  have hint : ∀ u v, Y ≤ u → u ≤ v → v ≤ N → IntervalIntegrable f volume u v :=
    fun u v hu huv hv ↦ (hf.mono (by
      rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hu hv)).intervalIntegrable
  have hsplit : (∫ y in Y..w, f y) - ∫ y in Y..z, f y = ∫ y in z..w, f y :=
    intervalIntegral.integral_interval_sub_left (hint Y w le_rfl (hYz.trans hzw) hwN)
      (hint Y z le_rfl hYz (hzw.trans hwN))
  have hwmem : w ∈ Set.Icc Y N := ⟨hYz.trans hzw, hwN⟩
  have hlow : (w - z) * f w ≤ ∫ y in z..w, f y := by
    have h := intervalIntegral.integral_mono_on hzw intervalIntegrable_const
      (hint z w hYz hzw hwN) (fun y hy ↦ hf ⟨hYz.trans hy.1, hy.2.trans hwN⟩ hwmem hy.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  have hfzw : f w ≤ f z := hf ⟨hYz, hzw.trans hwN⟩ hwmem hzw
  have key : pot a c Y f w - pot a c Y f z - (cumSum a w - cumSum a z) * f w =
      (c * z - cumSum a z) * (f z - f w) + c * ((∫ y in z..w, f y) - (w - z) * f w) := by
    unfold pot
    rw [← hsplit]
    ring
  have : 0 ≤ (c * z - cumSum a z) * (f z - f w) + c * ((∫ y in z..w, f y) - (w - z) * f w) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hc (by linarith))
  linarith

/-- Summation by parts over the integers in `(Y, N)`: if `f` is non-increasing on `[Y, N]` with
`f(N) = 0`, and `A(y) ≤ c y` on `[Y, N]`, then
`∑_{Y<n<N} a_n f(n) ≤ c ∫_Y^N f + (c Y - A(Y)) f(Y)`. -/
theorem sum_mul_le_of_antitoneOn {a : ℕ → ℝ} {c Y N : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hY : 0 ≤ Y)
    (hYN : Y ≤ N) (hf : AntitoneOn f (Set.Icc Y N)) (hfN : f N = 0)
    (hA : ∀ y ∈ Set.Icc Y N, cumSum a y ≤ c * y) :
    ∑ n ∈ Ioo ⌊Y⌋₊ ⌈N⌉₊, a n * f n ≤ c * (∫ y in Y..N, f y) + (c * Y - cumSum a Y) * f Y := by
  have hN : 0 ≤ N := hY.trans hYN
  have hYfl : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY
  have hYlt : Y < ⌊Y⌋₊ + 1 := Nat.lt_floor_add_one Y
  have htot : pot a c Y f N - pot a c Y f Y =
      c * (∫ y in Y..N, f y) + (c * Y - cumSum a Y) * f Y := by
    simp only [pot, hfN, intervalIntegral.integral_same]
    ring
  -- the last step, from `z` to `N`
  have hlast : ∀ z, Y ≤ z → z ≤ N → pot a c Y f z ≤ pot a c Y f N := by
    intro z hYz hzN
    have := pot_step hc hYz hzN le_rfl hf (hA z ⟨hYz, hzN⟩)
    rw [hfN, mul_zero] at this
    linarith
  -- the steps through the integers
  have claim : ∀ m : ℕ, ⌊Y⌋₊ ≤ m → (m : ℝ) < N →
      ∑ n ∈ Ioc ⌊Y⌋₊ m, a n * f n ≤ pot a c Y f (max Y m) - pot a c Y f Y := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; simp [max_eq_left hYfl]
    | succ m hm ih =>
      intro hmN
      have hmN' : (m : ℝ) < N := by push_cast at hmN; linarith
      have hmR : (⌊Y⌋₊ : ℝ) ≤ m := by exact_mod_cast hm
      have hz : max Y (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        push_cast
        exact max_le (by linarith) (by linarith)
      have hfloor : ⌊max Y (m : ℝ)⌋₊ = m := by
        rcases le_total Y m with h | h
        · rw [max_eq_right h, Nat.floor_natCast]
        · rw [max_eq_left h]
          exact le_antisymm hm (Nat.le_floor h)
      have hcum : cumSum a ((m + 1 : ℕ) : ℝ) - cumSum a (max Y (m : ℝ)) = a (m + 1) := by
        unfold cumSum
        rw [hfloor, Nat.floor_natCast, Finset.sum_Icc_succ_top (Nat.zero_le _)]
        ring
      have hstep := pot_step hc (le_max_left Y (m : ℝ)) hz hmN.le hf
        (hA _ ⟨le_max_left _ _, max_le hYN hmN'.le⟩)
      rw [hcum] at hstep
      have hmax : max Y ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        max_eq_right (by push_cast; linarith)
      rw [Finset.sum_Ioc_succ_top hm, hmax]
      linarith [ih hmN']
  rcases Nat.lt_or_ge (⌊Y⌋₊ + 1) ⌈N⌉₊ with h | h
  · -- there are integers in `(Y, N)`
    obtain ⟨m, hm⟩ : ∃ m, ⌈N⌉₊ = m + 1 := ⟨⌈N⌉₊ - 1, by omega⟩
    have hmN : (m : ℝ) < N := by
      have := Nat.ceil_lt_add_one hN
      rw [hm] at this
      push_cast at this
      linarith
    rw [hm, Finset.Ioo_add_one_right_eq_Ioc]
    have h1 := claim m (by omega) hmN
    have h2 := hlast (max Y m) (le_max_left _ _) (max_le hYN hmN.le)
    linarith
  · -- there are none
    have hzero : ∑ n ∈ Ioo ⌊Y⌋₊ ⌈N⌉₊, a n * f n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Ioo] at hn
      exfalso
      omega
    rw [hzero]
    have := hlast Y le_rfl hYN
    linarith

lemma cumSum_vonMangoldt (y : ℝ) :
    cumSum (fun n ↦ ArithmeticFunction.vonMangoldt n) y = Chebyshev.psi y := by
  rw [Chebyshev.psi_eq_sum_Icc]
  rfl

lemma cumSum_primeLog (y : ℝ) :
    cumSum (fun n ↦ if n.Prime then Real.log n else 0) y = Chebyshev.theta y := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

/-- **Lemma 3.4 (iii)**, from Rosser and Schoenfeld's `ψ(x) < 1.03883 x`. -/
theorem proof_lemma_3_4_iii (hRS : Inputs.PsiBoundRS62) : lemma_3_4_iii := by
  intro Y N f hY hYN hf _ hfN
  have hc : (0 : ℝ) ≤ 1.03883 := by norm_num
  have hY0 : 0 ≤ Y := by linarith
  have hpsi : ∀ y ∈ Set.Icc Y N, Chebyshev.psi y ≤ 1.03883 * y :=
    fun y hy ↦ (hRS y (by linarith [hy.1])).le
  constructor
  · have h := sum_mul_le_of_antitoneOn (a := fun n ↦ ArithmeticFunction.vonMangoldt n) hc hY0
      hYN.le hf hfN (fun y hy ↦ by rw [cumSum_vonMangoldt]; exact hpsi y hy)
    rwa [cumSum_vonMangoldt] at h
  · have h := sum_mul_le_of_antitoneOn (a := fun n ↦ if n.Prime then Real.log n else 0) hc hY0
      hYN.le hf hfN
      (fun y hy ↦ by rw [cumSum_primeLog]; exact (Chebyshev.theta_le_psi y).trans (hpsi y hy))
    rw [cumSum_primeLog] at h
    calc ∑ p ∈ (Ioo ⌊Y⌋₊ ⌈N⌉₊).filter Nat.Prime, Real.log p * f p
        = ∑ n ∈ Ioo ⌊Y⌋₊ ⌈N⌉₊, (if n.Prime then Real.log n else 0) * f n := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
      _ ≤ _ := h

end MertensNote
