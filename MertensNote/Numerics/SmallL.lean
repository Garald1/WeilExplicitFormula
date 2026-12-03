/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SRS
import MertensNote.Numerics.SigBound
import MertensNote.Proofs.Elementary
import Mathlib.Tactic.NormNum.Prime

/-!
# The primes `p < 1000` for pairs without `⌈N⌉`

For a pair checked by `Pair.okL` (no `M = ⌈N⌉₊`), the certificate of a prime `p` (`SP`) is a
`PrimeCert` (`p`, `ll ≤ log p ≤ lh`, `h`, `p^{-j/2} ∈ [rl_j, rh_j]`) and a list `cs` of upper bounds
for `I(p^j)`, `j ≤ J0 = |cs|`, checked through `Pair.Ihi` (`okP`). `h·lh < log N ≤ (h + 1)·ll` gives
`p^h < N ≤ p^{h+1}`, so `powersBelow N p = {1, …, h}` (`powersBelow_eq`).

The bounds for `a_{p^j} = (log p) p^{-j/2} I(p^j)` and for `a_{p^j}² p^{j/2}`, `1 ≤ j ≤ h`
(`bounds`), go through `cs_j` for `j ≤ J0`, and through Lemma 3.4 (ii),
`a_{p^j} ≤ 1/((1 - u)² j p^{j/2})`, beyond (`bounds_le`). They are computed along the lists, not by
indexing them, so that the kernel does each `j` once. `smallsOk` checks that a list of certificates
is that of the primes below `1000`; then `θ(Y) ≥ ∑ ll` for `997 ≤ Y < 1009` (`theta_ge`).
-/

namespace MertensNote.ModelL

open MertensNote.Fixed MertensNote.SBound Finset

/-! ### Rounding, and `1/(1 - u)²` -/

/-- `⌈x/d⌉`. -/
def divNatHi (x d : ℕ) : ℕ := (x + (d - 1)) / d

lemma fx_div_le_divNatHi (x d : ℕ) (hd : 0 < d) : fx P x / d ≤ fx P (divNatHi x d) := by
  unfold fx divNatHi
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := Nat.lt_div_mul_add (a := x + (d - 1)) (b := d) hd
  have h2 : x ≤ (x + (d - 1)) / d * d := by
    generalize (x + (d - 1)) / d * d = X at h1
    omega
  have : (x : ℝ) ≤ (((x + (d - 1)) / d : ℕ) : ℝ) * d := by exact_mod_cast h2
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

/-- `a_n ≥ 0` for `n < N`. -/
lemma coeffA_nonneg {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) {n : ℕ} (hn : (n : ℝ) < N) :
    0 ≤ coeffA N δ n := by
  unfold coeffA
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (Convexity.weightI_nonneg hN hδ (by exact_mod_cast hpos) hn)

/-- `1/(1 - u)²`, from above. -/
def bstH (pr : Pair) : ℕ := divHi P (2 ^ P) (mulLo P (2 ^ P - pr.uh) (2 ^ P - pr.uh))

lemma bst_le {pr : Pair} (hpr : pr.okL = true) :
    0 < 1 - pr.N ^ (-pr.δ) ∧ 1 / (1 - pr.N ^ (-pr.δ)) ^ 2 ≤ fx P (bstH pr) := by
  obtain ⟨-, -, -, -, h5, h6⟩ := Pair.okL_spec hpr
  have hu := (Pair.u_mem_L hpr).2
  rw [← Pair.rpow_neg_δ] at hu
  have h1 : (1 : ℝ) - fx P pr.uh = fx P (2 ^ P - pr.uh) := by
    unfold fx; rw [Nat.cast_sub h5.le]; push_cast; field_simp
  have hd1 : fx P (2 ^ P - pr.uh) ≤ 1 - pr.N ^ (-pr.δ) := by rw [← h1]; linarith
  have hd : fx P (mulLo P (2 ^ P - pr.uh) (2 ^ P - pr.uh)) ≤ (1 - pr.N ^ (-pr.δ)) ^ 2 := by
    rw [sq]; exact mulLo_le hd1 hd1
  have hpos : 0 < fx P (2 ^ P - pr.uh) := fx_pos (by omega)
  exact ⟨hpos.trans_le hd1, le_divHi h6 zero_le_one (fx_two_pow P).ge hd⟩

/-! ### The certificate of a prime -/

/-- A prime `p < 1000` of a pair without `⌈N⌉`: its certificate, and upper bounds `cs_j` for
`I(p^j)`, `j ≤ J0 = |cs|`. -/
structure SP where
  pc : PrimeCert
  cs : List ℕ
  deriving Repr

/-- `p^{-j/2} ∈ [rl_j, rh_j]` for `j = j₀, …, j₀ + n - 1`, along the list. -/
def sqrtWalk (p : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, 0, _ => true
  | _, _ + 1, [] => false
  | j, n + 1, r :: rs => sqrtOk (p ^ j) r.1 r.2 && sqrtWalk p (j + 1) n rs

lemma sqrtWalk_spec {p : ℕ} : ∀ (j n : ℕ) (rs : List (ℕ × ℕ)), sqrtWalk p j n rs = true →
    n ≤ rs.length ∧
      ∀ i < n, sqrtOk (p ^ (j + i)) (rs.getD i (0, 0)).1 (rs.getD i (0, 0)).2 = true
  | _, 0, _, _ => ⟨Nat.zero_le _, fun i hi ↦ by omega⟩
  | _, _ + 1, [], h => by simp [sqrtWalk] at h
  | j, n + 1, r :: rs, h => by
    simp only [sqrtWalk, Bool.and_eq_true] at h
    obtain ⟨hn, hall⟩ := sqrtWalk_spec (j + 1) n rs h.2
    refine ⟨by simp; omega, fun i hi ↦ ?_⟩
    rcases i with _ | i
    · simpa using h.1
    · have := hall i (by omega)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      simpa using this

/-- `I(p^j) ≤ cs_j` through `Ihi` (with `pointOk`) for `j = j₀, …`, along the list. -/
def csOk (pr : Pair) (ll lh : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, c :: cs => pr.pointOk (j * ll) (j * lh) && pr.Ihi (j * ll) ≤ c && csOk pr ll lh (j + 1) cs

lemma csOk_spec {pr : Pair} {ll lh : ℕ} : ∀ (j : ℕ) (cs : List ℕ), csOk pr ll lh j cs = true →
    ∀ i < cs.length, pr.pointOk ((j + i) * ll) ((j + i) * lh) = true ∧
      pr.Ihi ((j + i) * ll) ≤ cs.getD i 0
  | _, [], _ => fun i hi ↦ by simp at hi
  | j, c :: cs, h => by
    simp only [csOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro i hi
    rcases i with _ | i
    · simpa using ⟨h1, h2⟩
    · have := csOk_spec (j + 1) cs h3 i (by simpa using hi)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      simpa using this

/-- The checks on a prime for a pair checked by `Pair.okL`: `p^h < N ≤ p^{h+1}` through
`ll ≤ log p ≤ lh`, `J0 ≤ h`, the `cs_j` and the `rl_j, rh_j` for `j ≤ h`. -/
def okP (pr : Pair) (sp : SP) : Bool :=
  2 ≤ sp.pc.p && 1 ≤ sp.pc.h && sp.pc.h * sp.pc.lh < pr.lam && pr.lam ≤ (sp.pc.h + 1) * sp.pc.ll &&
    logOk sp.pc.p sp.pc.ll sp.pc.lh && sp.cs.length ≤ sp.pc.h &&
    csOk pr sp.pc.ll sp.pc.lh 1 sp.cs && sqrtWalk sp.pc.p 1 sp.pc.h sp.pc.rs

lemma okP_spec {pr : Pair} {sp : SP} (h : okP pr sp = true) :
    2 ≤ sp.pc.p ∧ 1 ≤ sp.pc.h ∧ sp.pc.h * sp.pc.lh < pr.lam ∧ pr.lam ≤ (sp.pc.h + 1) * sp.pc.ll ∧
      logOk sp.pc.p sp.pc.ll sp.pc.lh = true ∧ sp.cs.length ≤ sp.pc.h ∧
      csOk pr sp.pc.ll sp.pc.lh 1 sp.cs = true ∧ sqrtWalk sp.pc.p 1 sp.pc.h sp.pc.rs = true := by
  simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

lemma log_mem_of_okP {pr : Pair} {sp : SP} (h : okP pr sp = true) :
    fx P sp.pc.ll ≤ Real.log sp.pc.p ∧ Real.log sp.pc.p ≤ fx P sp.pc.lh := by
  obtain ⟨h2, -, -, -, hl, -⟩ := okP_spec h
  exact log_mem (by omega) hl

/-- `j log p < log N` for `j ≤ h`. -/
lemma pow_lt_N {pr : Pair} {sp : SP} (h : okP pr sp = true) {j : ℕ} (hj : j ≤ sp.pc.h) :
    (sp.pc.p : ℝ) ^ j < pr.N := by
  obtain ⟨h2, -, h3, -⟩ := okP_spec h
  have hl := log_mem_of_okP h
  have hp0 : (0 : ℝ) < sp.pc.p := by exact_mod_cast (by omega : 0 < sp.pc.p)
  have hlog0 : 0 ≤ Real.log sp.pc.p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sp.pc.p))
  have hN0 : 0 < pr.N := Real.exp_pos _
  rw [← Real.exp_log (pow_pos hp0 j), ← Real.exp_log hN0, Real.exp_lt_exp, Real.log_pow,
    ← Pair.fx_lam]
  have h1 : (j : ℝ) * Real.log sp.pc.p ≤ sp.pc.h * fx P sp.pc.lh :=
    mul_le_mul (by exact_mod_cast hj) hl.2 hlog0 (by positivity)
  have h2 : (sp.pc.h : ℝ) * fx P sp.pc.lh < fx P pr.lam := by
    rw [← fx_mul_nat]; exact SRS.fx_strictMono h3
  linarith

/-- `N ≤ p^j` for `j ≥ h + 1`. -/
lemma N_le_pow {pr : Pair} {sp : SP} (h : okP pr sp = true) {j : ℕ} (hj : sp.pc.h + 1 ≤ j) :
    pr.N ≤ (sp.pc.p : ℝ) ^ j := by
  obtain ⟨h2, -, -, h4, -⟩ := okP_spec h
  have hl := log_mem_of_okP h
  have hp0 : (0 : ℝ) < sp.pc.p := by exact_mod_cast (by omega : 0 < sp.pc.p)
  have hN0 : 0 < pr.N := Real.exp_pos _
  rw [← Real.exp_log (pow_pos hp0 j), ← Real.exp_log hN0, Real.exp_le_exp, Real.log_pow,
    ← Pair.fx_lam]
  have h1 : fx P pr.lam ≤ (sp.pc.h + 1 : ℕ) * fx P sp.pc.ll := by
    rw [← fx_mul_nat]; exact fx_mono h4
  have h0 : 0 ≤ fx P sp.pc.ll := fx_nonneg _ _
  have h3 : ((sp.pc.h + 1 : ℕ) : ℝ) * fx P sp.pc.ll ≤ j * Real.log sp.pc.p :=
    mul_le_mul (by exact_mod_cast hj) hl.1 h0 (by positivity)
  linarith

/-- **`powersBelow N p = {1, …, h}`.** -/
theorem powersBelow_eq {pr : Pair} {sp : SP} (h : okP pr sp = true) :
    powersBelow pr.N sp.pc.p = Icc 1 sp.pc.h := by
  obtain ⟨h2, -⟩ := okP_spec h
  ext j
  simp only [powersBelow, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨-, hj1, hjN⟩
    refine ⟨hj1, ?_⟩
    by_contra hc
    exact absurd hjN (not_lt.mpr (N_le_pow h (by omega)))
  · rintro ⟨hj1, hjh⟩
    have hN := pow_lt_N h hjh
    refine ⟨?_, hj1, hN⟩
    have hjp : j < sp.pc.p ^ j := Nat.lt_pow_self (by omega)
    have : (j : ℝ) < pr.N := by
      have : ((sp.pc.p ^ j : ℕ) : ℝ) < pr.N := by push_cast; exact hN
      have h' : (j : ℝ) < ((sp.pc.p ^ j : ℕ) : ℝ) := by exact_mod_cast hjp
      linarith
    exact Nat.lt_ceil.mpr this

/-- `a_{p^j} = (log p) (p^j)^{-1/2} I(p^j)`. -/
lemma coeffA_prime_pow {N δ : ℝ} {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    coeffA N δ (p ^ j) = Real.log p * (1 / Real.sqrt ((p ^ j : ℕ) : ℝ)) *
      weightI N δ ((p ^ j : ℕ) : ℝ) := by
  rw [coeffA, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  ring

/-- The facts at `y = p^j < N`. -/
lemma pow_facts {pr : Pair} {sp : SP} (h : okP pr sp = true) {j : ℕ} (hj : 1 ≤ j)
    (hjh : j ≤ sp.pc.h) :
    0 < sp.pc.p ^ j ∧ (1 : ℝ) < ((sp.pc.p ^ j : ℕ) : ℝ) ∧ ((sp.pc.p ^ j : ℕ) : ℝ) < pr.N ∧
      sqrtOk (sp.pc.p ^ j) (sp.pc.rl j) (sp.pc.rh j) = true := by
  obtain ⟨hp2, -, -, -, -, -, -, hsq⟩ := okP_spec h
  have hs := (sqrtWalk_spec 1 sp.pc.h sp.pc.rs hsq).2 (j - 1) (by omega)
  rw [show 1 + (j - 1) = j by omega] at hs
  refine ⟨by positivity, ?_, by push_cast; exact pow_lt_N h hjh, hs⟩
  have : 1 < sp.pc.p ^ j := Nat.one_lt_pow (by omega) (by omega)
  exact_mod_cast this

lemma log_pow_mem {pr : Pair} {sp : SP} (h : okP pr sp = true) (j : ℕ) :
    fx P (j * sp.pc.ll) ≤ Real.log ((sp.pc.p ^ j : ℕ) : ℝ) ∧
      Real.log ((sp.pc.p ^ j : ℕ) : ℝ) ≤ fx P (j * sp.pc.lh) := by
  have hl := log_mem_of_okP h
  rw [Nat.cast_pow, Real.log_pow, fx_mul_nat, fx_mul_nat]
  exact ⟨mul_le_mul_of_nonneg_left hl.1 (by positivity),
    mul_le_mul_of_nonneg_left hl.2 (by positivity)⟩

/-- `0 ≤ I(p^j) ≤ cs_j` for `1 ≤ j ≤ J0`. -/
lemma I_le_cs {pr : Pair} (hpr : pr.okL = true) {sp : SP} (h : okP pr sp = true) {j : ℕ}
    (hj : 1 ≤ j) (hjJ : j ≤ sp.cs.length) :
    0 ≤ weightI pr.N pr.δ ((sp.pc.p ^ j : ℕ) : ℝ) ∧
      weightI pr.N pr.δ ((sp.pc.p ^ j : ℕ) : ℝ) ≤ fx P (sp.cs.getD (j - 1) 0) := by
  obtain ⟨-, -, -, -, -, hJh, hcs, -⟩ := okP_spec h
  obtain ⟨hpt, hc⟩ := csOk_spec 1 sp.cs hcs (j - 1) (by omega)
  rw [show 1 + (j - 1) = j by omega] at hpt hc
  obtain ⟨-, hy1, hyN, -⟩ := pow_facts h hj (hjJ.trans hJh)
  have hI := Pair.I_mem_L hpr hy1 hyN (log_pow_mem h j) hpt
  exact ⟨(fx_nonneg _ _).trans hI.1, hI.2.trans (fx_mono hc)⟩

/-- **The coefficients** `a_{p^j}`, `1 ≤ j ≤ J0`, are in `[aL, aH]`. -/
theorem coeffA_mem {pr : Pair} (hpr : pr.okL = true) {sp : SP} (hp : sp.pc.p.Prime)
    (h : okP pr sp = true) {j : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ sp.cs.length) :
    fx P (sp.pc.aL pr j) ≤ coeffA pr.N pr.δ (sp.pc.p ^ j) ∧
      coeffA pr.N pr.δ (sp.pc.p ^ j) ≤ fx P (sp.pc.aH pr j) := by
  obtain ⟨-, -, -, -, -, hJh, hcs, -⟩ := okP_spec h
  have hl := log_mem_of_okP h
  have hpt := (csOk_spec 1 sp.cs hcs (j - 1) (by omega)).1
  rw [show 1 + (j - 1) = j by omega] at hpt
  obtain ⟨hpj, hy1, hyN, hsq⟩ := pow_facts h hj (hjJ.trans hJh)
  have hI := Pair.I_mem_L hpr hy1 hyN (log_pow_mem h j) hpt
  have hr := invSqrt_mem hpj hsq
  rw [coeffA_prime_pow hp hj]
  have hlog0 : 0 ≤ Real.log sp.pc.p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hr0 : 0 ≤ 1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ) := by positivity
  have hI0 : 0 ≤ weightI pr.N pr.δ ((sp.pc.p ^ j : ℕ) : ℝ) := (fx_nonneg _ _).trans hI.1
  exact ⟨mulLo_le (mulLo_le hl.1 hr.1) hI.1,
    le_mulHi (mul_nonneg hlog0 hr0) hI0 (le_mulHi hlog0 hr0 hl.2 hr.2) hI.2⟩

/-- **Lemma 3.4 (ii)** at `y = p^j < N`: `a_{p^j} ≤ (1 - u)^{-2} p^{-j/2}/j`. -/
lemma coeffA_crude {pr : Pair} (hpr : pr.okL = true) {sp : SP} (hp : sp.pc.p.Prime)
    (h : okP pr sp = true) {j : ℕ} (hj : 1 ≤ j) (hjh : j ≤ sp.pc.h) :
    coeffA pr.N pr.δ (sp.pc.p ^ j) ≤
      fx P (bstH pr) * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) / j := by
  obtain ⟨hpj, hy1, hyN, -⟩ := pow_facts h hj hjh
  obtain ⟨hu0, hbst⟩ := bst_le hpr
  have hδ := Pair.δ_pos_L hpr
  have hy2 : (2 : ℝ) ≤ ((sp.pc.p ^ j : ℕ) : ℝ) := by
    have : 2 ≤ sp.pc.p ^ j :=
      calc 2 ≤ sp.pc.p := hp.two_le
        _ = sp.pc.p ^ 1 := (pow_one _).symm
        _ ≤ sp.pc.p ^ j := Nat.pow_le_pow_right hp.pos hj
    exact_mod_cast this
  have hII := (proof_lemma_3_4_ii pr.N pr.δ (Pair.one_lt_N_L hpr) hδ).1 _ hy2 hyN
  have hL : 0 < Real.log sp.pc.p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogy : Real.log ((sp.pc.p ^ j : ℕ) : ℝ) = j * Real.log sp.pc.p := by
    rw [Nat.cast_pow, Real.log_pow]
  have hyd : ((sp.pc.p ^ j : ℕ) : ℝ) ^ (-pr.δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hD : 0 < (1 - pr.N ^ (-pr.δ)) ^ 2 * (j * Real.log sp.pc.p) := by positivity
  have hI : weightI pr.N pr.δ ((sp.pc.p ^ j : ℕ) : ℝ) ≤
      1 / ((1 - pr.N ^ (-pr.δ)) ^ 2 * (j * Real.log sp.pc.p)) := by
    rw [hlogy] at hII
    exact hII.trans (by gcongr)
  have hy0 : (0 : ℝ) < ((sp.pc.p ^ j : ℕ) : ℝ) := by linarith
  have hsy : 0 < Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ) := Real.sqrt_pos.mpr hy0
  rw [coeffA_prime_pow hp hj]
  calc Real.log sp.pc.p * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) *
        weightI pr.N pr.δ ((sp.pc.p ^ j : ℕ) : ℝ)
      ≤ Real.log sp.pc.p * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) *
        (1 / ((1 - pr.N ^ (-pr.δ)) ^ 2 * (j * Real.log sp.pc.p))) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 1 / (1 - pr.N ^ (-pr.δ)) ^ 2 * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) / j := by
        field_simp
    _ ≤ fx P (bstH pr) * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) / j := by
        gcongr

/-! ### The bounds of a prime, `j = 1, …, h` -/

/-- The bound for `a_{p^j}`, with `rh ≥ p^{-j/2}`: `lh · rh · c` with `c ≥ I(p^j)`, or (`none`)
`B rh/j`, `B ≥ (1 - u)^{-2}` (Lemma 3.4 (ii)). -/
def aAt (lh B j rh : ℕ) : Option ℕ → ℕ
  | some c => mulHi P (mulHi P lh rh) c
  | none => divNatHi (mulHi P B rh) j

/-- The bound for `a_{p^j}² p^{j/2}`: `(lh · c)² rh`, or `B² rh/j²`. -/
def uAt (lh B j rh : ℕ) : Option ℕ → ℕ
  | some c => mulHi P (mulHi P (mulHi P lh c) (mulHi P lh c)) rh
  | none => divNatHi (mulHi P (mulHi P B B) rh) (j * j)

/-- `[(a_j, u_j)]` for `j = j₀, …, j₀ + n - 1`, along `rs` and `cs`. -/
def bList (lh B : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | _, 0, _, _ => []
  | _, _ + 1, [], _ => []
  | j, n + 1, r :: rs, [] => (aAt lh B j r.2 none, uAt lh B j r.2 none) :: bList lh B (j + 1) n rs []
  | j, n + 1, r :: rs, c :: cs =>
      (aAt lh B j r.2 (some c), uAt lh B j r.2 (some c)) :: bList lh B (j + 1) n rs cs

lemma bList_length (lh B : ℕ) : ∀ (j n : ℕ) (rs : List (ℕ × ℕ)) (cs : List ℕ), n ≤ rs.length →
    (bList lh B j n rs cs).length = n
  | _, 0, _, _, _ => by simp [bList]
  | _, _ + 1, [], _, h => by simp at h
  | j, n + 1, r :: rs, [], h => by
    rw [bList, List.length_cons, bList_length lh B (j + 1) n rs [] (by simpa using h)]
  | j, n + 1, r :: rs, c :: cs, h => by
    rw [bList, List.length_cons, bList_length lh B (j + 1) n rs cs (by simpa using h)]

lemma bList_getD (lh B : ℕ) : ∀ (j n : ℕ) (rs : List (ℕ × ℕ)) (cs : List ℕ), n ≤ rs.length →
    ∀ i < n, (bList lh B j n rs cs).getD i (0, 0) =
      (aAt lh B (j + i) (rs.getD i (0, 0)).2 cs[i]?, uAt lh B (j + i) (rs.getD i (0, 0)).2 cs[i]?)
  | _, 0, _, _, _ => fun i hi ↦ by omega
  | _, _ + 1, [], _, h => by simp at h
  | j, n + 1, r :: rs, [], h => fun i hi ↦ by
    rcases i with _ | i
    · simp [bList]
    · have := bList_getD lh B (j + 1) n rs [] (by simpa using h) i (by omega)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      simpa [bList] using this
  | j, n + 1, r :: rs, c :: cs, h => fun i hi ↦ by
    rcases i with _ | i
    · simp [bList]
    · have := bList_getD lh B (j + 1) n rs cs (by simpa using h) i (by omega)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      simpa [bList] using this

/-- The bounds of a prime: `[(a_j, u_j)]`, `j = 1, …, h`. -/
def bounds (pr : Pair) (sp : SP) : List (ℕ × ℕ) :=
  bList sp.pc.lh (bstH pr) 1 sp.pc.h sp.pc.rs sp.cs

lemma bounds_length {pr : Pair} {sp : SP} (h : okP pr sp = true) :
    (bounds pr sp).length = sp.pc.h := by
  obtain ⟨-, -, -, -, -, -, -, hsq⟩ := okP_spec h
  exact bList_length _ _ _ _ _ _ (sqrtWalk_spec 1 sp.pc.h sp.pc.rs hsq).1

/-- **The bounds of a prime**: `a_{p^j} ≤ a_j` and `a_{p^j}² p^{j/2} ≤ u_j` for `1 ≤ j ≤ h`. -/
theorem bounds_le {pr : Pair} (hpr : pr.okL = true) {sp : SP} (hp : sp.pc.p.Prime)
    (h : okP pr sp = true) {j : ℕ} (hj : 1 ≤ j) (hjh : j ≤ sp.pc.h) :
    coeffA pr.N pr.δ (sp.pc.p ^ j) ≤ fx P ((bounds pr sp).getD (j - 1) (0, 0)).1 ∧
      coeffA pr.N pr.δ (sp.pc.p ^ j) ^ 2 * ((sp.pc.p : ℝ) ^ j) ^ (1 / 2 : ℝ) ≤
        fx P ((bounds pr sp).getD (j - 1) (0, 0)).2 := by
  obtain ⟨-, -, -, -, -, -, -, hsq⟩ := okP_spec h
  have hrs := (sqrtWalk_spec 1 sp.pc.h sp.pc.rs hsq).1
  rw [bounds, bList_getD _ _ 1 sp.pc.h sp.pc.rs sp.cs hrs (j - 1) (by omega),
    show 1 + (j - 1) = j by omega]
  obtain ⟨hpj, -, hyN, hsq'⟩ := pow_facts h hj hjh
  have hr := invSqrt_mem hpj hsq'
  set rh := (sp.pc.rs.getD (j - 1) (0, 0)).2 with hrh
  have hr2 : 1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ) ≤ fx P rh := hr.2
  have hl := log_mem_of_okP h
  have hy0 : (0 : ℝ) < ((sp.pc.p ^ j : ℕ) : ℝ) := by exact_mod_cast hpj
  have hsy : 0 < Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ) := Real.sqrt_pos.mpr hy0
  have hs : ((sp.pc.p : ℝ) ^ j) ^ (1 / 2 : ℝ) = Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ) := by
    rw [Real.sqrt_eq_rpow]; push_cast; rfl
  have hlog0 : 0 ≤ Real.log sp.pc.p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hr0 : 0 ≤ 1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ) := by positivity
  have ha0 : 0 ≤ coeffA pr.N pr.δ (sp.pc.p ^ j) :=
    coeffA_nonneg (Pair.one_lt_N_L hpr) (Pair.δ_pos_L hpr) hyN
  rcases Nat.lt_or_ge (j - 1) sp.cs.length with hjJ | hjJ
  · -- through `I(p^j) ≤ cs_j`
    rw [List.getElem?_eq_getElem hjJ]
    simp only [aAt, uAt]
    obtain ⟨hI0, hI⟩ := I_le_cs hpr h hj (by omega)
    rw [List.getD_eq_getElem _ _ hjJ] at hI
    set c := sp.cs[j - 1]
    have h1 := le_mulHi hlog0 hI0 hl.2 hI
    constructor
    · rw [coeffA_prime_pow hp hj]
      exact le_mulHi (mul_nonneg hlog0 hr0) hI0 (le_mulHi hlog0 hr0 hl.2 hr2) hI
    · have e : coeffA pr.N pr.δ (sp.pc.p ^ j) ^ 2 * ((sp.pc.p : ℝ) ^ j) ^ (1 / 2 : ℝ) =
          (Real.log sp.pc.p * weightI pr.N pr.δ ((sp.pc.p ^ j : ℕ) : ℝ)) *
            (Real.log sp.pc.p * weightI pr.N pr.δ ((sp.pc.p ^ j : ℕ) : ℝ)) *
              (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) := by
        rw [coeffA_prime_pow hp hj, hs]
        field_simp
      rw [e]
      have h2 := le_mulHi (mul_nonneg hlog0 hI0) (mul_nonneg hlog0 hI0) h1 h1
      exact le_mulHi (mul_nonneg (mul_nonneg hlog0 hI0) (mul_nonneg hlog0 hI0)) hr0 h2 hr2
  · -- Lemma 3.4 (ii)
    rw [List.getElem?_eq_none hjJ]
    simp only [aAt, uAt]
    have hc := coeffA_crude hpr hp h hj hjh
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hB0 : 0 ≤ fx P (bstH pr) := fx_nonneg _ _
    constructor
    · calc coeffA pr.N pr.δ (sp.pc.p ^ j)
          ≤ fx P (bstH pr) * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) / j := hc
        _ ≤ fx P (mulHi P (bstH pr) rh) / j := by
            gcongr
            exact le_mulHi hB0 hr0 le_rfl hr2
        _ ≤ fx P (divNatHi (mulHi P (bstH pr) rh) j) := fx_div_le_divNatHi _ _ (by omega)
    · calc coeffA pr.N pr.δ (sp.pc.p ^ j) ^ 2 * ((sp.pc.p : ℝ) ^ j) ^ (1 / 2 : ℝ)
          ≤ (fx P (bstH pr) * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) / j) ^ 2 *
              Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ) := by
            rw [hs]; gcongr
        _ = fx P (bstH pr) * fx P (bstH pr) * (1 / Real.sqrt ((sp.pc.p ^ j : ℕ) : ℝ)) /
              ((j * j : ℕ) : ℝ) := by
            push_cast
            field_simp
        _ ≤ fx P (mulHi P (mulHi P (bstH pr) (bstH pr)) rh) / ((j * j : ℕ) : ℝ) := by
            gcongr
            exact le_mulHi (mul_nonneg hB0 hB0) hr0 (le_mulHi hB0 hB0 le_rfl le_rfl) hr2
        _ ≤ fx P (divNatHi (mulHi P (mulHi P (bstH pr) (bstH pr)) rh) (j * j)) :=
            fx_div_le_divNatHi _ _ (Nat.mul_pos (by omega) (by omega))

/-! ### The list of the primes below `1000` -/

/-- The certificates are those of the primes below `1000`, in order, and are checked. -/
def smallsOk (pr : Pair) (l : List SP) : Bool :=
  l.map (·.pc.p) == Sieve.smallPrimes 999 && l.all (okP pr)

lemma smallsOk_spec {pr : Pair} {l : List SP} (h : smallsOk pr l = true) :
    l.map (·.pc.p) = Sieve.smallPrimes 999 ∧ ∀ sp ∈ l, okP pr sp = true := by
  simp only [smallsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact h

lemma mem_smalls {l : List SP} (h : l.map (·.pc.p) = Sieve.smallPrimes 999) (n : ℕ) :
    n ∈ l.map (·.pc.p) ↔ n < 1000 ∧ n.Prime := by
  rw [h, Sieve.mem_smallPrimes (by norm_num)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma prime_of_mem {l : List SP} (h : l.map (·.pc.p) = Sieve.smallPrimes 999) {sp : SP}
    (hsp : sp ∈ l) : sp.pc.p.Prime :=
  ((mem_smalls h sp.pc.p).mp (List.mem_map_of_mem hsp)).2

lemma nodup_smalls {l : List SP} (h : l.map (·.pc.p) = Sieve.smallPrimes 999) :
    (l.map (·.pc.p)).Nodup := by
  rw [h]; exact Sieve.smallPrimes_nodup _

/-- The primes up to `⌊Y⌋` for `997 ≤ Y < 1009` are those below `1000`. -/
lemma primes_floor {Y : ℝ} (hY1 : 997 ≤ Y) (hY2 : Y < 1009) (n : ℕ) :
    n ∈ (Ioc 0 ⌊Y⌋₊).filter Nat.Prime ↔ n < 1000 ∧ n.Prime := by
  have hY0 : 0 ≤ Y := by linarith
  have hf1 : 997 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY1)
  have hf2 : ⌊Y⌋₊ < 1009 := (Nat.floor_lt hY0).mpr (by exact_mod_cast hY2)
  rw [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hn⟩, hp⟩
    refine ⟨?_, hp⟩
    by_contra hc
    have h1 : 1000 ≤ n := by omega
    have h2 : n ≤ 1008 := by omega
    interval_cases n <;> norm_num at hp
  · rintro ⟨hn, hp⟩
    refine ⟨⟨hp.pos, ?_⟩, hp⟩
    by_contra hc
    have h1 : 998 ≤ n := by omega
    interval_cases n <;> norm_num at hp

/-- **`θ(Y) ≥ ∑ ll`** for `997 ≤ Y < 1009`. -/
theorem theta_ge {pr : Pair} {l : List SP} (h : smallsOk pr l = true) {Y : ℝ}
    (hY1 : 997 ≤ Y) (hY2 : Y < 1009) : fx P (l.map (·.pc.ll)).sum ≤ Chebyshev.theta Y := by
  obtain ⟨hl, hok⟩ := smallsOk_spec h
  have hset : (Ioc 0 ⌊Y⌋₊).filter Nat.Prime = (l.map (·.pc.p)).toFinset := by
    ext n
    rw [primes_floor hY1 hY2, List.mem_toFinset, mem_smalls hl]
  rw [Chebyshev.theta, hset, List.sum_toFinset _ (nodup_smalls hl), List.map_map, fx_list_sum,
    List.map_map]
  refine List.sum_le_sum fun sp hsp ↦ ?_
  exact (log_mem_of_okP (hok sp hsp)).1

/-! ### The certificates of a pair from a table -/

/-- The data of a prime `p < 1000` that do not depend on the pair: `ll ≤ log p ≤ lh` and
`p^{-j/2} ∈ [rl_j, rh_j]` for `j = 1, 2, …` (`rs`). -/
structure PBase where
  p : ℕ
  ll : ℕ
  lh : ℕ
  rs : List (ℕ × ℕ)
  deriving Repr

/-- The certificate of a prime for a pair, with the bounds `cs` for `I(p^j)`: `h = ⌊(λ - 1)/lh⌋`
(`okP` checks `p^h < N ≤ p^{h+1}`). -/
def mkSP (pr : Pair) (b : PBase) (cs : List ℕ) : SP :=
  ⟨⟨b.p, b.ll, b.lh, (pr.lam - 1) / b.lh, b.rs, 0, 0, 0⟩, cs⟩

end MertensNote.ModelL
