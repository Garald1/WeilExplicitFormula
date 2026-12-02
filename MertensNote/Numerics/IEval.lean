/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Proofs.Convexity
import MertensNote.Numerics.Fixed

/-!
# Fixed-point enclosures of `I(y)`

From the truncated series (2.3) (`ISeries.weightI_le`, `ISeries.le_weightI`): with `ℓ = log y`,
`Λ = log N`, `u = e^{-δΛ}`, `E = e^{-δℓ}` and `F = e^{-δ(2Λ - ℓ)}`,

  `I(y) = ∑_j (j + 1) (E u^j/(ℓ + jΛ) - F u^j/((j + 2)Λ - ℓ))`.

The four sums `∑_{j<J}` are computed in fixed point by `sumLoop`, rounding so as to bound them
from above or below (`sumLoop_upper`, `sumLoop_lower`), and the tails are bounded through
`R(u) = u^J (J + 1 - Ju)/(1 - u)²` (`rBound`). `weightI_mem` packages the result: given
fixed-point enclosures of `ℓ`, `E`, `F`, `u` and the exact `Λ`, `weightI N δ y` lies between
`fx P (lowI …)` and `fx P (highI …)`.
-/

namespace MertensNote.IEval

open MertensNote.Fixed MertensNote.ISeries Finset

/-- `s + ∑_{j ≤ i < j + k} step i U_i`, with `U_{i+1} = next U_i`. -/
def sumLoop (step : ℕ → ℕ → ℕ) (next : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | k + 1, j, U, s => sumLoop step next k (j + 1) (next U) (s + step j U)

theorem sumLoop_upper {P : ℕ} (step : ℕ → ℕ → ℕ) (next : ℕ → ℕ) (g t : ℕ → ℝ)
    (hstep : ∀ j U, g j ≤ fx P U → t j ≤ fx P (step j U))
    (hnext : ∀ j U, g j ≤ fx P U → g (j + 1) ≤ fx P (next U)) :
    ∀ k j U s, g j ≤ fx P U → ∑ i ∈ range j, t i ≤ fx P s →
      ∑ i ∈ range (j + k), t i ≤ fx P (sumLoop step next k j U s)
  | 0, j, U, s, _, hs => by simpa [sumLoop] using hs
  | k + 1, j, U, s, hU, hs => by
    rw [show j + (k + 1) = (j + 1) + k by ring]
    refine sumLoop_upper step next g t hstep hnext k (j + 1) (next U) (s + step j U)
      (hnext j U hU) ?_
    rw [Finset.sum_range_succ, fx_add]
    exact add_le_add hs (hstep j U hU)

theorem sumLoop_lower {P : ℕ} (step : ℕ → ℕ → ℕ) (next : ℕ → ℕ) (g t : ℕ → ℝ)
    (hstep : ∀ j U, fx P U ≤ g j → fx P (step j U) ≤ t j)
    (hnext : ∀ j U, fx P U ≤ g j → fx P (next U) ≤ g (j + 1)) :
    ∀ k j U s, fx P U ≤ g j → fx P s ≤ ∑ i ∈ range j, t i →
      fx P (sumLoop step next k j U s) ≤ ∑ i ∈ range (j + k), t i
  | 0, j, U, s, _, hs => by simpa [sumLoop] using hs
  | k + 1, j, U, s, hU, hs => by
    rw [show j + (k + 1) = (j + 1) + k by ring]
    refine sumLoop_lower step next g t hstep hnext k (j + 1) (next U) (s + step j U)
      (hnext j U hU) ?_
    rw [Finset.sum_range_succ, fx_add]
    exact add_le_add hs (hstep j U hU)

/-- `x^J`, rounded up. -/
def powHi (P x : ℕ) : ℕ → ℕ
  | 0 => 2 ^ P
  | k + 1 => mulHi P (powHi P x k) x

lemma le_powHi {P x : ℕ} {u : ℝ} (hu : 0 ≤ u) (hx : u ≤ fx P x) :
    ∀ k, u ^ k ≤ fx P (powHi P x k)
  | 0 => by simp [powHi, fx_two_pow]
  | k + 1 => by
    rw [pow_succ, powHi]
    exact le_mulHi (pow_nonneg hu k) hu (le_powHi hu hx k) hx

/-- An upper bound for `R(u) = u^J (J + 1 - Ju)/(1 - u)²`, for `fx ul ≤ u ≤ fx uh < 1`. -/
def rBound (P ul uh J : ℕ) : ℕ :=
  divHi P (mulHi P (powHi P uh J) ((J + 1) * 2 ^ P - J * ul)) (mulLo P (2 ^ P - uh) (2 ^ P - uh))

lemma rBound_spec {P ul uh J : ℕ} {u : ℝ} (hul : fx P ul ≤ u) (huh : u ≤ fx P uh)
    (huh1 : uh ≤ 2 ^ P) (hul1 : ul ≤ 2 ^ P) (hden : 0 < mulLo P (2 ^ P - uh) (2 ^ P - uh)) :
    u ^ J * ((J : ℝ) + 1 - J * u) / (1 - u) ^ 2 ≤ fx P (rBound P ul uh J) := by
  have hu0 : 0 ≤ u := (fx_nonneg _ _).trans hul
  have hu1 : u ≤ 1 := huh.trans (by rw [← fx_two_pow P]; exact fx_mono huh1)
  have h1 : (1 : ℝ) - fx P uh = fx P (2 ^ P - uh) := by
    unfold fx; rw [Nat.cast_sub huh1]; push_cast; field_simp
  have hlin : (J : ℝ) + 1 - J * u ≤ fx P ((J + 1) * 2 ^ P - J * ul) := by
    have hle : J * ul ≤ (J + 1) * 2 ^ P := by nlinarith
    unfold fx at hul ⊢
    rw [Nat.cast_sub hle]
    push_cast
    rw [sub_div, show ((J : ℝ) + 1) * 2 ^ P / 2 ^ P = J + 1 by field_simp,
      show (J : ℝ) * ul / 2 ^ P = J * (ul / 2 ^ P) by ring]
    have : (J : ℝ) * (ul / 2 ^ P) ≤ J * u := mul_le_mul_of_nonneg_left hul (by positivity)
    linarith
  have hlin0 : 0 ≤ (J : ℝ) + 1 - J * u := by nlinarith
  have hnum := le_mulHi (pow_nonneg hu0 J) hlin0 (le_powHi hu0 huh J) hlin
  have hd : fx P (mulLo P (2 ^ P - uh) (2 ^ P - uh)) ≤ (1 - u) ^ 2 := by
    rw [sq]
    have : fx P (2 ^ P - uh) ≤ 1 - u := by rw [← h1]; linarith
    exact mulLo_le this this
  exact le_divHi hden (mul_nonneg (pow_nonneg hu0 J) hlin0) hnum hd

lemma exp_termA {N δ y : ℝ} (j : ℕ) :
    Real.exp (-δ * (Real.log y + j * Real.log N)) =
      Real.exp (-δ * Real.log y) * Real.exp (-δ * Real.log N) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

lemma exp_termB {N δ y : ℝ} (j : ℕ) :
    Real.exp (-δ * ((j + 2) * Real.log N - Real.log y)) =
      Real.exp (-δ * (2 * Real.log N - Real.log y)) * Real.exp (-δ * Real.log N) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- The upper bound for `I(y)`. -/
def highI (P lam ll eah fbl ul uh RH J : ℕ) : ℕ :=
  ((sumLoop (fun j U ↦ divHi P ((j + 1) * U) (ll + j * lam)) (fun U ↦ mulHi P U uh) J 0 eah 0 : ℤ) +
    (divHi P (mulHi P eah RH) (ll + J * lam) : ℤ) -
    (sumLoop (fun j V ↦ divLo P ((j + 1) * V) ((j + 2) * lam - ll)) (fun V ↦ mulLo P V ul)
      J 0 fbl 0 : ℤ)).toNat

/-- The lower bound for `I(y)`. -/
def lowI (P lam lh eal fbh ul uh RH J : ℕ) : ℕ :=
  ((sumLoop (fun j U ↦ divLo P ((j + 1) * U) (lh + j * lam)) (fun U ↦ mulLo P U ul) J 0 eal 0 : ℤ) -
    (sumLoop (fun j V ↦ divHi P ((j + 1) * V) ((j + 2) * lam - lh)) (fun V ↦ mulHi P V uh)
      J 0 fbh 0 : ℤ) -
    (divHi P (mulHi P fbh RH) ((J + 2) * lam - lh) : ℤ)).toNat

/-- **Enclosure of `I(y)`.** -/
theorem weightI_mem {N δ y : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hy : 1 < y) (hyN : y < N)
    {P lam ll lh eal eah fbl fbh ul uh RH J : ℕ}
    (hlam : fx P lam = Real.log N) (hll : fx P ll ≤ Real.log y) (hlh : Real.log y ≤ fx P lh)
    (hll0 : 0 < ll) (hlh2 : lh < 2 * lam)
    (heal : fx P eal ≤ Real.exp (-δ * Real.log y)) (heah : Real.exp (-δ * Real.log y) ≤ fx P eah)
    (hfbl : fx P fbl ≤ Real.exp (-δ * (2 * Real.log N - Real.log y)))
    (hfbh : Real.exp (-δ * (2 * Real.log N - Real.log y)) ≤ fx P fbh)
    (hul : fx P ul ≤ Real.exp (-δ * Real.log N)) (huh : Real.exp (-δ * Real.log N) ≤ fx P uh)
    (hRH : Real.exp (-δ * Real.log N) ^ J * ((J : ℝ) + 1 - J * Real.exp (-δ * Real.log N)) /
      (1 - Real.exp (-δ * Real.log N)) ^ 2 ≤ fx P RH) :
    fx P (lowI P lam lh eal fbh ul uh RH J) ≤ weightI N δ y ∧
      weightI N δ y ≤ fx P (highI P lam ll eah fbl ul uh RH J) := by
  have hN0 : 0 < N := by linarith
  have hy0 : 0 < y := by linarith
  set ℓ := Real.log y with hℓ
  set Λ := Real.log N with hΛ
  set u := Real.exp (-δ * Λ) with hu
  set E := Real.exp (-δ * ℓ) with hE
  set F := Real.exp (-δ * (2 * Λ - ℓ)) with hF
  have hl0 : 0 < ℓ := Real.log_pos hy
  have hL0 : 0 < Λ := Real.log_pos hN
  have hlL : ℓ < Λ := Real.log_lt_log hy0 hyN
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hF0 : 0 ≤ F := (Real.exp_pos _).le
  have hfl : ∀ j : ℕ, fx P (ll + j * lam) ≤ ℓ + j * Λ := fun j ↦ by
    rw [fx_add, fx_mul_nat, hlam]; linarith
  have hfl' : ∀ j : ℕ, ℓ + j * Λ ≤ fx P (lh + j * lam) := fun j ↦ by
    rw [fx_add, fx_mul_nat, hlam]; linarith
  have hlh2' : lh ≤ 2 * lam := hlh2.le
  have hll2 : ll ≤ 2 * lam := by
    have : fx P ll ≤ fx P lh := hll.trans hlh
    have : ll ≤ lh := by
      unfold fx at this; exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp this
    omega
  have hgl : ∀ j : ℕ, (j + 2) * Λ - ℓ ≤ fx P ((j + 2) * lam - ll) := fun j ↦ by
    have hle : ll ≤ (j + 2) * lam := by nlinarith
    unfold fx at hll hlam ⊢
    rw [Nat.cast_sub hle, sub_div]
    push_cast
    rw [show ((j : ℝ) + 2) * lam / 2 ^ P = (j + 2) * (lam / 2 ^ P) by ring, hlam]
    linarith
  have hgh : ∀ j : ℕ, fx P ((j + 2) * lam - lh) ≤ (j + 2) * Λ - ℓ := fun j ↦ by
    have hle : lh ≤ (j + 2) * lam := by nlinarith
    unfold fx at hlh hlam ⊢
    rw [Nat.cast_sub hle, sub_div]
    push_cast
    rw [show ((j : ℝ) + 2) * lam / 2 ^ P = (j + 2) * (lam / 2 ^ P) by ring, hlam]
    linarith
  have hgpos : ∀ j : ℕ, 0 < (j + 2) * lam - lh := fun j ↦ by
    have : 2 * lam ≤ (j + 2) * lam := by nlinarith
    omega
  -- the four sums
  have tA : ∀ j : ℕ, ((j : ℝ) + 1) * termA N δ y j = ((j : ℝ) + 1) * (E * u ^ j) / (ℓ + j * Λ) := by
    intro j; unfold termA; rw [exp_termA]; ring
  have tB : ∀ j : ℕ, ((j : ℝ) + 1) * termB N δ y j =
      ((j : ℝ) + 1) * (F * u ^ j) / ((j + 2) * Λ - ℓ) := by
    intro j; unfold termB; rw [exp_termB]; ring
  have hAhi := sumLoop_upper (P := P) (fun j U ↦ divHi P ((j + 1) * U) (ll + j * lam))
    (fun U ↦ mulHi P U uh) (fun j ↦ E * u ^ j) (fun j ↦ ((j : ℝ) + 1) * termA N δ y j)
    (fun j U hU ↦ by
      rw [tA]
      refine le_divHi (by positivity) (by positivity) ?_ (hfl j)
      rw [fx_mul_nat]; push_cast; exact mul_le_mul_of_nonneg_left hU (by positivity))
    (fun j U hU ↦ by
      rw [pow_succ, ← mul_assoc]
      exact le_mulHi (by positivity) hu0 hU huh)
    J 0 eah 0 (by simpa using heah) (by simp [fx])
  have hAlo := sumLoop_lower (P := P) (fun j U ↦ divLo P ((j + 1) * U) (lh + j * lam))
    (fun U ↦ mulLo P U ul) (fun j ↦ E * u ^ j) (fun j ↦ ((j : ℝ) + 1) * termA N δ y j)
    (fun j U hU ↦ by
      rw [tA]
      refine divLo_le ?_ (hfl' j) (by positivity)
      rw [fx_mul_nat]; push_cast; exact mul_le_mul_of_nonneg_left hU (by positivity))
    (fun j U hU ↦ by
      rw [pow_succ, ← mul_assoc]
      exact mulLo_le hU hul)
    J 0 eal 0 (by simpa using heal) (by simp [fx])
  have hBhi := sumLoop_upper (P := P) (fun j V ↦ divHi P ((j + 1) * V) ((j + 2) * lam - lh))
    (fun V ↦ mulHi P V uh) (fun j ↦ F * u ^ j) (fun j ↦ ((j : ℝ) + 1) * termB N δ y j)
    (fun j V hV ↦ by
      rw [tB]
      refine le_divHi (hgpos j) (by positivity) ?_ (hgh j)
      rw [fx_mul_nat]; push_cast; exact mul_le_mul_of_nonneg_left hV (by positivity))
    (fun j V hV ↦ by
      rw [pow_succ, ← mul_assoc]
      exact le_mulHi (by positivity) hu0 hV huh)
    J 0 fbh 0 (by simpa using hfbh) (by simp [fx])
  have hBlo := sumLoop_lower (P := P) (fun j V ↦ divLo P ((j + 1) * V) ((j + 2) * lam - ll))
    (fun V ↦ mulLo P V ul) (fun j ↦ F * u ^ j) (fun j ↦ ((j : ℝ) + 1) * termB N δ y j)
    (fun j V hV ↦ by
      rw [tB]
      have hpos : (0 : ℝ) < (j + 2) * Λ - ℓ := by nlinarith
      refine divLo_le ?_ (hgl j) hpos
      rw [fx_mul_nat]; push_cast; exact mul_le_mul_of_nonneg_left hV (by positivity))
    (fun j V hV ↦ by
      rw [pow_succ, ← mul_assoc]
      exact mulLo_le hV hul)
    J 0 fbl 0 (by simpa using hfbl) (by simp [fx])
  simp only [zero_add] at hAhi hAlo hBhi hBlo
  have hsplit : ∑ j ∈ range J, ((j : ℝ) + 1) * (termA N δ y j - termB N δ y j) =
      ∑ j ∈ range J, ((j : ℝ) + 1) * termA N δ y j - ∑ j ∈ range J, ((j : ℝ) + 1) * termB N δ y j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- the tails
  have hR0 : 0 ≤ u ^ J * ((J : ℝ) + 1 - J * u) / (1 - u) ^ 2 := by
    have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have : 0 ≤ (J : ℝ) + 1 - J * u := by nlinarith
    positivity
  have htA : E / (ℓ + J * Λ) * (u ^ J * ((J : ℝ) + 1 - J * u) / (1 - u) ^ 2) ≤
      fx P (divHi P (mulHi P eah RH) (ll + J * lam)) := by
    rw [div_mul_eq_mul_div]
    exact le_divHi (by positivity) (by positivity) (le_mulHi hE0 hR0 heah hRH) (hfl J)
  have hFeq : Real.exp (δ * ℓ) * u ^ 2 = F := by
    rw [hF, hu, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have htB : Real.exp (δ * ℓ) * u ^ 2 / ((J + 2) * Λ - ℓ) *
      (u ^ J * ((J : ℝ) + 1 - J * u) / (1 - u) ^ 2) ≤
      fx P (divHi P (mulHi P fbh RH) ((J + 2) * lam - lh)) := by
    rw [hFeq, div_mul_eq_mul_div]
    exact le_divHi (hgpos J) (by positivity) (le_mulHi hF0 hR0 hfbh hRH) (hgh J)
  have hup := weightI_le hN hδ hy hyN J
  have hlo := le_weightI hN hδ hy hyN J
  rw [hsplit] at hup hlo
  refine ⟨?_, ?_⟩
  · unfold lowI
    set z := ((sumLoop (fun j U ↦ divLo P ((j + 1) * U) (lh + j * lam)) (fun U ↦ mulLo P U ul) J 0
        eal 0 : ℤ) - (sumLoop (fun j V ↦ divHi P ((j + 1) * V) ((j + 2) * lam - lh))
        (fun V ↦ mulHi P V uh) J 0 fbh 0 : ℤ) -
        (divHi P (mulHi P fbh RH) ((J + 2) * lam - lh) : ℤ)) with hz
    have hz' : (z : ℝ) / 2 ^ P ≤ weightI N δ y := by
      rw [hz]; push_cast
      unfold fx at hAlo hBhi htB
      rw [sub_div, sub_div]
      linarith
    rcases le_or_gt 0 z with h0 | h0
    · unfold fx
      have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      rw [this]; exact hz'
    · unfold fx
      rw [Int.toNat_of_nonpos h0.le]
      simp only [Nat.cast_zero, zero_div]
      exact MertensNote.Convexity.weightI_nonneg hN hδ hy0 hyN
  · unfold highI
    set z := ((sumLoop (fun j U ↦ divHi P ((j + 1) * U) (ll + j * lam)) (fun U ↦ mulHi P U uh) J 0
        eah 0 : ℤ) + (divHi P (mulHi P eah RH) (ll + J * lam) : ℤ) -
        (sumLoop (fun j V ↦ divLo P ((j + 1) * V) ((j + 2) * lam - ll)) (fun V ↦ mulLo P V ul)
          J 0 fbl 0 : ℤ)) with hz
    have hz' : weightI N δ y ≤ (z : ℝ) / 2 ^ P := by
      rw [hz]; push_cast
      unfold fx at hAhi hBlo htA
      rw [sub_div, add_div]
      linarith
    unfold fx
    refine hz'.trans ?_
    gcongr
    exact_mod_cast Int.self_le_toNat z

end MertensNote.IEval
