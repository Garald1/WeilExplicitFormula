/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Discharge
import MertensNote.Statement
import MertensNote.Numerics.GData.Chains

/-!
# Table 2, last column, up to `10^1260` (`pointwise_low`)

Under RH, `|M(x)| ≤ √x exp(c log x/log log x)` with `c = 0.95` for `10^16 ≤ x ≤ 10^1260`, `0.85` for
`10^93 ≤ x ≤ 10^1260` and `0.8` for `10^188 ≤ x ≤ 10^1260`: the certificate without averaging of
§4.2, checked by the kernel, from Lemma 4.4.

* `SPairs.lean`: `S_j ≥ max X` for the 27 pairs `(N, δ)` (`Cert.sound`);
* `GData/`: the 4 sets of pieces and the 229 intervals `[L₁, L₂]` with their `l`, each checked by
  `Iv.check` (`GBound.lean`), which computes an upper bound `U` for the argument of the logarithm in
  `G` and checks `U ≤ e^Λ` with `Λ ≤ c L₁/log L₁`;
* `Iv.mertens_le` (`GInterval.lean`): a checked interval gives (1.4) on it, by Lemma 4.4;
* `chain_bound`: chained intervals cover `[16 log 10, 1260 log 10]`, `[93 log 10, …]` and
  `[188 log 10, …]`.

The intervals are those of the note's certificate (`cert_pw.json`), except the last, which ends
just above `1260 log 10` instead of at the double just below it.

What remains as hypotheses are the IEANTN nodes `ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1`
(E3), as in `Discharge.lean`.
-/

namespace MertensNote

open MertensNote.GBound MertensNote.GBound.Data MertensNote.Fixed MertensNote.SBound

/-- **Table 2, last column, up to `10^1260`**, from `ZetaHadamard.v1` and
`WeilExplicitFormula.v1`. -/
theorem pointwise_low_of (hE2 : Inputs.ZetaPartialFractions) (hE3 : Inputs.WeilExplicitFormula) :
    pointwise_low := by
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
  have upper : ∀ (n : ℕ) (x : ℝ), 0 < x → x ≤ (10 : ℝ) ^ 1260 → 1260 * l10hi ≤ n →
      Real.log x ≤ fx P n := by
    intro n x hx0 hx hn
    calc Real.log x ≤ Real.log ((10 : ℝ) ^ 1260) := Real.log_le_log hx0 hx
      _ = 1260 * Real.log 10 := by rw [Real.log_pow]; norm_num
      _ ≤ 1260 * fx P l10hi := by linarith
      _ = fx P (1260 * l10hi) := by rw [fx_mul_nat]; norm_num
      _ ≤ fx P n := fx_mono hn
  have hc95 : fx P c95 ≤ 0.95 := by unfold fx c95; norm_num
  have hc85 : fx P c85 ≤ 0.85 := by unfold fx c85; norm_num
  have hc80 : fx P c80 ≤ 0.8 := by unfold fx c80; norm_num
  refine ⟨fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    refine chain_bound hG hσ hRH allIvs allIvs_spec (modelOK_of_kZero (by decide +kernel))
      allIvs_chain allIvs_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp allIvs_c p hp)).trans hc95)
      (fun p hp ↦ lower 16 _ x hx1 (by simpa using opt_all allIvs_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all allIvs_last p hp))
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    refine chain_bound hG hσ hRH from1 from1_spec (modelOK_of_kZero (by decide +kernel))
      from1_chain from1_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp from1_c p hp)).trans hc85)
      (fun p hp ↦ lower 93 _ x hx1 (by simpa using opt_all from1_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all from1_last p hp))
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
    refine chain_bound hG hσ hRH from2 from2_spec (modelOK_of_kZero (by decide +kernel))
      from2_chain from2_ne (by norm_num)
      (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp from2_c p hp)).trans hc80)
      (fun p hp ↦ lower 188 _ x hx1 (by simpa using opt_all from2_head p hp))
      (fun p hp ↦ upper _ x hx0 hx2 (by simpa using opt_all from2_last p hp))

end MertensNote
