/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Discharge
import MertensNote.Statement
import MertensNote.Numerics.AvData.Chains

/-!
# Theorem 1.1 up to `10^219` (`theorem_1_1_low`)

Under RH, `|M(x)| ≤ √x exp(c log x/log log x)` for `10^12 ≤ x ≤ 10^219`, with `c = 0.93` from
`10^12`, `0.85` from `10^16`, `0.8` from `10^19`, `0.7` from `10^28`, `0.6` from `10^42` and `0.5`
from `10^73`: sets 0–5 of the note's small certificate, checked by the kernel, from Lemma 4.4.

* `SMData/`, `SigData/`, `GMData/`, `GTData/`: for the 71 pairs `(N, δ)` of these sets, bounds for
  `max X`, `σ̃` and `G(λ)` (`λ = ±1, ±λ_j`);
* `AvData/`: the 6 sets of pieces (66 of the 86 pieces have `k_j ≥ 1`, with `𝔐_j ≤ e^{Sm}` and
  `𝔈_j ≤ e^{lE}` checked by `Piece.mOk`, from the bounds above through `Piece.modelOK_of`) and the
  52 intervals `[L₁, L₂]` with their `l`, each checked by `Iv.check`;
* `chain_bound`: chained intervals cover `[k log 10, 219 log 10]` for `k = 12, 16, 19, 28, 42, 73`.

The intervals are those of the certificate, except the last, which ends just above `219 log 10`
instead of at the double just below it (the certificate continues with set 6).

What remains as hypotheses are the IEANTN nodes `ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1`
(E3), as in `Discharge.lean`.
-/

namespace MertensNote

open MertensNote.GBound MertensNote.GBound.AvData MertensNote.Fixed MertensNote.SBound

/-- **Theorem 1.1 up to `10^219`**, from `ZetaHadamard.v1` and `WeilExplicitFormula.v1`. -/
theorem theorem_1_1_low_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula) :
    theorem_1_1_low := by
  intro hRH
  have hG := lemma_4_4_of hE2 hE3
  have hσ := lemma_3_4_i_holds
  obtain ⟨hl1, hl2⟩ := log_mem (by norm_num) l10_ok
  rw [Nat.cast_ofNat] at hl1 hl2
  have lower : ∀ (k n : ℕ) (x : ℝ), (10 : ℝ) ^ k ≤ x → n ≤ k * l10lo → fx P n ≤ Real.log x := by
    intro k n x hx hn
    calc fx P n ≤ fx P (k * l10lo) := fx_mono hn
      _ = k * fx P l10lo := fx_mul_nat _ _ _
      _ ≤ k * Real.log 10 := mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg _)
      _ = Real.log ((10 : ℝ) ^ k) := by rw [Real.log_pow]
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx
  have upper : ∀ (n : ℕ) (x : ℝ), 0 < x → x ≤ (10 : ℝ) ^ 219 → 219 * l10hi ≤ n →
      Real.log x ≤ fx P n := by
    intro n x hx0 hx hn
    calc Real.log x ≤ Real.log ((10 : ℝ) ^ 219) := Real.log_le_log hx0 hx
      _ = 219 * Real.log 10 := by rw [Real.log_pow]; norm_num
      _ ≤ 219 * fx P l10hi := by linarith
      _ = fx P (219 * l10hi) := by rw [fx_mul_nat]; norm_num
      _ ≤ fx P n := fx_mono hn
  have hc0 : fx P cA0 ≤ 0.93 := by unfold fx cA0; norm_num
  have hc1 : fx P cA1 ≤ 0.85 := by unfold fx cA1; norm_num
  have hc2 : fx P cA2 ≤ 0.8 := by unfold fx cA2; norm_num
  have hc3 : fx P cA3 ≤ 0.7 := by unfold fx cA3; norm_num
  have hc4 : fx P cA4 ≤ 0.6 := by unfold fx cA4; norm_num
  have hc5 : fx P cA5 ≤ 0.5 := by unfold fx cA5; norm_num
  refine ⟨fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_,
    fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    exact chain_bound hG hσ hRH fromA0 fromA0_spec fromA0_K fromA0_chain fromA0_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromA0_c p hp)).trans hc0)
      (fun p hp ↦ lower 12 _ x hx1 (by simpa using opt_all fromA0_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all fromA0_last p hp))
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    exact chain_bound hG hσ hRH fromA1 fromA1_spec fromA1_K fromA1_chain fromA1_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromA1_c p hp)).trans hc1)
      (fun p hp ↦ lower 16 _ x hx1 (by simpa using opt_all fromA1_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all fromA1_last p hp))
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    exact chain_bound hG hσ hRH fromA2 fromA2_spec fromA2_K fromA2_chain fromA2_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromA2_c p hp)).trans hc2)
      (fun p hp ↦ lower 19 _ x hx1 (by simpa using opt_all fromA2_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all fromA2_last p hp))
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    exact chain_bound hG hσ hRH fromA3 fromA3_spec fromA3_K fromA3_chain fromA3_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromA3_c p hp)).trans hc3)
      (fun p hp ↦ lower 28 _ x hx1 (by simpa using opt_all fromA3_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all fromA3_last p hp))
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    exact chain_bound hG hσ hRH fromA4 fromA4_spec fromA4_K fromA4_chain fromA4_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromA4_c p hp)).trans hc4)
      (fun p hp ↦ lower 42 _ x hx1 (by simpa using opt_all fromA4_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all fromA4_last p hp))
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    exact chain_bound hG hσ hRH fromA5 fromA5_spec fromA5_K fromA5_chain fromA5_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp fromA5_c p hp)).trans hc5)
      (fun p hp ↦ lower 73 _ x hx1 (by simpa using opt_all fromA5_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all fromA5_last p hp))

end MertensNote
