/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SIv
import MertensNote.Proofs.Trapezoid
import MertensNote.Proofs.Subgaussian

/-!
# `g_p(λ) = E e^{λY_p}` for one prime, by moments

For `Y(θ) = -∑_{j=1}^{h} b_j cos(jθ)` with `b_j ∈ [c_j, c_j']/2^64` (`cs = [(c_1, c_1'), …]`), and
`λ = lamZ/2^64`: by `Trapezoid.mean_exp_le`, for `n = 2^k > Kh` and `|λY| ≤ X ≤ (K+2)/2`,
`(1/2π)∫_0^{2π} e^{λY} ≤ (1/n)∑_{i<n} P_K(λY(2πi/n)) + 2X^{K+1}/(K+1)!`. By symmetry, only the nodes
`i ≤ n/2` are needed (`Trapezoid.sum_nodes_symm`). At each of them `cos θ_i` is enclosed (by a
rotation in interval arithmetic: `nodes`), and `Y(θ_i)` is replaced by the exact rational
`Ỹ_i = -∑_j c_j T_j(x_i)/2^64`, `x_i` the lower end of the enclosure: `T_j(x_i)` comes from
Chebyshev's recursion in exact integer arithmetic (`chebV`), and
`|Y(θ_i) - Ỹ_i| ≤ ∑_j (c_j' - c_j) + d_i ∑_j c_j j²` (`Trapezoid.abs_cos_nat_mul_sub_le`), `d_i` the
width of the enclosure. Then `∑_i P_K(λỸ_i) = ∑_{m ≤ K} (λ^m/m!) ∑_i Ỹ_i^m`: the moments
`∑_i Ỹ_i^m` (exact integers, up to a power of `2`: `momS`) serve every `λ` at once, and only the last
sum over `m` depends on `λ` (`mainHi`). `gM_le` is the result; `gOkM` the checks.
-/

namespace MertensNote.MGF

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.SIv MertensNote.Trapezoid
open Real

/-- `1` in fixed point. -/
abbrev one : ℕ := 2 ^ P

/-! ### `cos(π/2^m)` -/

/-- `cos(x/2) ∈ [cl', ch']/2^64` if `cos x ∈ [cl, ch]/2^64`, checked by squaring. -/
def halfOk (a b : ℕ × ℕ) : Bool :=
  2 * b.1 * b.1 ≤ (one + a.1) * one && (one + a.2) * one ≤ 2 * b.2 * b.2

/-- The table: entry `m` encloses `cos(π/2^{m+1})`. -/
def tabOk : List (ℕ × ℕ) → Bool
  | a :: b :: rest => halfOk a b && tabOk (b :: rest)
  | _ => true

/-- The cosine table is correct. -/
theorem tab_spec : ∀ (L : List (ℕ × ℕ)), tabOk L = true →
    (∀ x : ℝ, 0 ≤ x → x ≤ π / 2 → fx P (L.headD (0, 0)).1 ≤ Real.cos x →
      Real.cos x ≤ fx P (L.headD (0, 0)).2 → ∀ i < L.length,
        fx P (L.getD i (0, 0)).1 ≤ Real.cos (x / 2 ^ i) ∧
          Real.cos (x / 2 ^ i) ≤ fx P (L.getD i (0, 0)).2)
  | [], _ => fun _ _ _ _ _ i hi ↦ by simp at hi
  | [a], _ => fun x _ _ h1 h2 i hi ↦ by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi; simpa using ⟨h1, h2⟩
  | a :: b :: rest, h => fun x hx0 hx1 h1 h2 i hi ↦ by
    simp only [tabOk, Bool.and_eq_true] at h
    obtain ⟨hab, hrest⟩ := h
    simp only [List.headD_cons] at h1 h2
    simp only [halfOk, Bool.and_eq_true, decide_eq_true_eq] at hab
    rcases i with _ | i
    · simpa using ⟨h1, h2⟩
    · -- `cos(x/2) ∈ b`
      have hc := Real.cos_half (x := x) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hcos0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx1⟩
      have hb1 : fx P b.1 ≤ Real.cos (x / 2) := by
        rw [hc]
        refine Real.le_sqrt_of_sq_le ?_
        have : fx P b.1 ^ 2 * 2 ≤ 1 + fx P a.1 := by
          unfold fx
          rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : ((2 * b.1 * b.1 : ℕ) : ℝ) ≤ (((one + a.1) * one : ℕ) : ℝ) := by
            exact_mod_cast hab.1
          push_cast at this
          have e : (1 + (a.1 : ℝ) / 2 ^ P) * (2 ^ P) ^ 2 = (2 ^ P + a.1) * 2 ^ P := by
            field_simp
          rw [e]; nlinarith
        linarith
      have hb2 : Real.cos (x / 2) ≤ fx P b.2 := by
        rw [hc, Real.sqrt_le_left (fx_nonneg _ _)]
        have : 1 + fx P a.2 ≤ fx P b.2 ^ 2 * 2 := by
          unfold fx
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : (((one + a.2) * one : ℕ) : ℝ) ≤ ((2 * b.2 * b.2 : ℕ) : ℝ) := by
            exact_mod_cast hab.2
          push_cast at this
          have e : (1 + (a.2 : ℝ) / 2 ^ P) * (2 ^ P) ^ 2 = (2 ^ P + a.2) * 2 ^ P := by
            field_simp
          rw [e]; nlinarith
        linarith
      have hx2 : 0 ≤ x / 2 := by positivity
      have hx3 : x / 2 ≤ π / 2 := by linarith [Real.pi_pos]
      have := tab_spec (b :: rest) hrest (x / 2) hx2 hx3 (by simpa using hb1) (by simpa using hb2)
        i (by simpa using hi)
      simp only [List.getD_cons_succ]
      rw [show x / 2 ^ (i + 1) = x / 2 / 2 ^ i by rw [pow_succ]; ring]
      exact this

/-! ### Chebyshev's recursion -/

lemma cos_succ (j : ℕ) (θ : ℝ) :
    Real.cos (((j + 1 : ℕ) : ℝ) * θ) =
      2 * (Real.cos θ * Real.cos (j * θ)) - Real.cos (((j : ℝ) - 1) * θ) := by
  have h1 := Real.cos_add (j * θ) θ
  have h2 := Real.cos_sub (j * θ) θ
  push_cast
  rw [show ((j : ℝ) + 1) * θ = j * θ + θ by ring, show ((j : ℝ) - 1) * θ = j * θ - θ by ring, h1, h2]
  ring

lemma fz_one : fz (one : ℤ) = 1 := by rw [fz_natCast]; exact fx_two_pow P

/-! ### Chebyshev's polynomials at a rational point, exactly -/

/-- The exact loop: it carries `2^{64(j-1)} T_{j-1}(x/2^64)`, `2^{64j} T_j(x/2^64)` and
`v - 2^{64h} ∑ c_i T_i(x/2^64)` over the entries `(c_i, _)` of the list so far. -/
def chebV (x : ℤ) (h : ℕ) : List (ℕ × ℕ) → ℕ → ℤ → ℤ → ℤ → ℤ
  | [], _, _, _, v => v
  | a :: rest, j, up, u, v =>
    chebV x h rest (j + 1) u (2 * x * u - ((2 ^ (2 * P) : ℕ) : ℤ) * up)
      (v - (a.1 : ℤ) * u * ((2 ^ (P * (h - j)) : ℕ) : ℤ))

/-- `-2^{64h} ∑_{j=1}^{h} c_j T_j(x/2^64)`, for `cs = [(c_1, _), …, (c_h, _)]`. -/
def vOf (x : ℤ) (cs : List (ℕ × ℕ)) : ℤ := chebV x cs.length cs 1 1 x 0

lemma chebV_spec {x : ℤ} {h : ℕ} {a : ℝ} (hx : (x : ℝ) = 2 ^ P * Real.cos a) :
    ∀ (L : List (ℕ × ℕ)) (j : ℕ) (up u v : ℤ), 1 ≤ j → j + L.length ≤ h + 1 →
      (up : ℝ) = 2 ^ (P * (j - 1)) * Real.cos (((j : ℝ) - 1) * a) →
      (u : ℝ) = 2 ^ (P * j) * Real.cos (j * a) →
      (chebV x h L j up u v : ℝ) = v - 2 ^ (P * h) *
        ∑ i ∈ Finset.range L.length, ((L.getD i (0, 0)).1 : ℝ) * Real.cos (((j + i : ℕ) : ℝ) * a)
  | [], j, up, u, v, _, _, _, _ => by simp [chebV]
  | c :: rest, j, up, u, v, hj, hjL, hup, hu => by
    simp only [List.length_cons] at hjL
    have hjh : j ≤ h := by omega
    simp only [chebV]
    have hAB : (2 : ℝ) ^ (P * (j + 1)) = 2 ^ P * 2 ^ (P * j) := by
      rw [← pow_add]; congr 1; ring
    have hB : (2 : ℝ) ^ (2 * P) * 2 ^ (P * (j - 1)) = 2 ^ P * 2 ^ (P * j) := by
      rw [← pow_add, ← pow_add]; congr 1
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hu' : ((2 * x * u - ((2 ^ (2 * P) : ℕ) : ℤ) * up : ℤ) : ℝ) =
        2 ^ (P * (j + 1)) * Real.cos (((j + 1 : ℕ) : ℝ) * a) := by
      rw [cos_succ]
      push_cast
      rw [hx, hu, hup, hAB]
      linear_combination (-Real.cos (((j : ℝ) - 1) * a)) * hB
    have hv' : ((v - (c.1 : ℤ) * u * ((2 ^ (P * (h - j)) : ℕ) : ℤ) : ℤ) : ℝ) =
        v - 2 ^ (P * h) * ((c.1 : ℝ) * Real.cos (j * a)) := by
      have e : (2 : ℝ) ^ (P * j) * 2 ^ (P * (h - j)) = 2 ^ (P * h) := by
        rw [← pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_sub_cancel' hjh]
      push_cast; rw [hu, ← e]; ring
    have hup' : (u : ℝ) = 2 ^ (P * (j + 1 - 1)) * Real.cos ((((j + 1 : ℕ) : ℝ) - 1) * a) := by
      rw [hu]; push_cast; simp
    rw [chebV_spec hx rest (j + 1) u _ _ (by omega) (by omega) hup' hu', hv', List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    have e : ∀ i, ((j + 1 + i : ℕ) : ℝ) = ((j + (i + 1) : ℕ) : ℝ) := fun i ↦ by push_cast; ring
    simp only [e]
    ring

lemma vOf_spec {x : ℤ} (hx1 : -(one : ℤ) ≤ x) (hx2 : x ≤ one) (cs : List (ℕ × ℕ)) :
    (vOf x cs : ℝ) = -2 ^ (P * cs.length) * ∑ i ∈ Finset.range cs.length,
      ((cs.getD i (0, 0)).1 : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * Real.arccos (fz x)) := by
  have hf1 : -1 ≤ fz x := by have := fz_mono hx1; rwa [fz_neg, fz_one] at this
  have hf2 : fz x ≤ 1 := by have := fz_mono hx2; rwa [fz_one] at this
  have hx : (x : ℝ) = 2 ^ P * Real.cos (Real.arccos (fz x)) := by
    rw [Real.cos_arccos hf1 hf2]; unfold fz; field_simp
  have := chebV_spec (h := cs.length) hx cs 1 1 x 0 le_rfl (by omega) (by simp) (by simpa using hx)
  unfold vOf; rw [this]
  simp only [Int.cast_zero, zero_sub]
  have e : ∀ i, ((1 + i : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) := fun i ↦ by push_cast; ring
  simp only [e]
  ring

/-! ### `cos` and `sin` of `2π/2^k` -/

/-- `cos(2π/2^k)` from the table. -/
def cosI (tab : List (ℕ × ℕ)) (k : ℕ) : I :=
  ⟨(tab.getD (k - 2) (0, 0)).1, (tab.getD (k - 2) (0, 0)).2⟩

/-- `sin x ∈ [sl, sh]/2^64` if `cos x ∈ [cl, ch]/2^64`, `0 ≤ x ≤ π`, checked by squaring. -/
def sinOk (c s : ℕ × ℕ) : Bool :=
  s.1 * s.1 + c.2 * c.2 ≤ one * one && one * one ≤ s.2 * s.2 + c.1 * c.1

lemma sin_mem {c s : ℕ × ℕ} (h : sinOk c s = true) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π)
    (hc : fx P c.1 ≤ Real.cos x ∧ Real.cos x ≤ fx P c.2) :
    fx P s.1 ≤ Real.sin x ∧ Real.sin x ≤ fx P s.2 := by
  simp only [sinOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e : ∀ n : ℕ, fx P n * fx P n = (n * n : ℕ) / ((one * one : ℕ) : ℝ) := by
    intro n; unfold fx; push_cast; field_simp
  have h1' : fx P s.1 * fx P s.1 + fx P c.2 * fx P c.2 ≤ 1 := by
    rw [e, e, ← add_div, div_le_one (by positivity)]; exact_mod_cast h1
  have h2' : 1 ≤ fx P s.2 * fx P s.2 + fx P c.1 * fx P c.1 := by
    rw [e, e, ← add_div, one_le_div (by positivity)]; exact_mod_cast h2
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ
  have hpy := Real.sin_sq_add_cos_sq x
  have hc0 : 0 ≤ fx P c.1 := fx_nonneg _ _
  have hs0 : 0 ≤ fx P s.1 := fx_nonneg _ _
  have hs2 : 0 ≤ fx P s.2 := fx_nonneg _ _
  have hcos0 : 0 ≤ Real.cos x := hc0.trans hc.1
  constructor
  · have : fx P s.1 ^ 2 ≤ Real.sin x ^ 2 := by nlinarith [hc.2]
    exact (pow_le_pow_iff_left₀ hs0 hsin two_ne_zero).mp this
  · have : Real.sin x ^ 2 ≤ fx P s.2 ^ 2 := by nlinarith [hc.1]
    exact (pow_le_pow_iff_left₀ hsin hs2 two_ne_zero).mp this

/-! ### The nodes -/

/-- `true`; evaluating it makes the kernel evaluate the entries of the interval (so that the terms
it carries from one step to the next stay small: without it the cost grows quadratically with the
number of steps). -/
def _root_.MertensNote.SIv.I.forced (C : I) : Bool := C.lo == C.lo && C.hi == C.hi

/-- The nodes `iα`, `i < m`: `(max lo (-1), hi)` for `[lo, hi] ∋ cos(iα)`, by rotation. -/
def nodes (c s : I) : ℕ → I → I → List (ℤ × ℤ)
  | 0, _, _ => []
  | m + 1, C, S => (max C.lo (-(one : ℤ)), C.hi) ::
      if C.forced && S.forced then
        nodes c s m ((c.mul C).sub (s.mul S)) ((s.mul C).add (c.mul S))
      else nodes c s m ((c.mul C).sub (s.mul S)) ((s.mul C).add (c.mul S))

lemma nodes_length (c s : I) : ∀ (m : ℕ) (C S : I), (nodes c s m C S).length = m
  | 0, _, _ => rfl
  | m + 1, C, S => by simp only [nodes, ite_self, List.length_cons, nodes_length c s m]

lemma nodes_spec {c s : I} {α : ℝ} (hc : c.mem (Real.cos α)) (hs : s.mem (Real.sin α)) :
    ∀ (m i : ℕ) (C S : I), C.mem (Real.cos (i * α)) → S.mem (Real.sin (i * α)) → ∀ l < m,
      -(one : ℤ) ≤ ((nodes c s m C S).getD l (0, 0)).1 ∧
        fz ((nodes c s m C S).getD l (0, 0)).1 ≤ Real.cos (((i + l : ℕ) : ℝ) * α) ∧
        Real.cos (((i + l : ℕ) : ℝ) * α) ≤ fz ((nodes c s m C S).getD l (0, 0)).2
  | 0, _, _, _, _, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | m + 1, i, C, S, hC, hS, l, hl => by
    rcases l with _ | l
    · simp only [nodes, List.getD_cons_zero, Nat.add_zero]
      refine ⟨le_max_right _ _, ?_, hC.2⟩
      rcases max_choice C.lo (-(one : ℤ)) with e | e <;> rw [e]
      · exact hC.1
      · rw [fz_neg, fz_one]; exact Real.neg_one_le_cos _
    · simp only [nodes, ite_self, List.getD_cons_succ]
      have e : ((i + 1 : ℕ) : ℝ) * α = α + i * α := by push_cast; ring
      have h1 : ((c.mul C).sub (s.mul S)).mem (Real.cos (((i + 1 : ℕ) : ℝ) * α)) := by
        rw [e, Real.cos_add]; exact I.mem_sub (I.mem_mul hc hC) (I.mem_mul hs hS)
      have h1' : ((s.mul C).add (c.mul S)).mem (Real.sin (((i + 1 : ℕ) : ℝ) * α)) := by
        rw [e, Real.sin_add]; exact I.mem_add (I.mem_mul hs hC) (I.mem_mul hc hS)
      have := nodes_spec hc hs m (i + 1) _ _ h1 h1' l (by omega)
      rwa [show i + 1 + l = i + (l + 1) by ring] at this

/-! ### The moments -/

/-- Adds `wt p v^k` to the `k`-th entry. -/
def addPows (wt v : ℤ) : List ℤ → ℤ → List ℤ
  | [], _ => []
  | s :: rest, p => (s + wt * p) :: addPows wt v rest (p * v)

lemma addPows_length (wt v : ℤ) : ∀ (S : List ℤ) (p : ℤ), (addPows wt v S p).length = S.length
  | [], _ => rfl
  | _ :: rest, p => by simp [addPows, addPows_length wt v rest]

lemma addPows_getD (wt v : ℤ) : ∀ (S : List ℤ) (p : ℤ) (k : ℕ), k < S.length →
    (addPows wt v S p).getD k 0 = S.getD k 0 + wt * (p * v ^ k)
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | s :: rest, p, 0, _ => by simp [addPows]
  | s :: rest, p, k + 1, hk => by
    simp only [addPows, List.getD_cons_succ]
    rw [addPows_getD wt v rest (p * v) k (by simpa using hk)]
    ring

/-- Adds `2v_i^k` to the `k`-th entry for the nodes `x_i` of the list. (The test, always true, makes
the kernel evaluate the entries at each step; see `I.forced`.) -/
def momLoop (cs : List (ℕ × ℕ)) : List (ℤ × ℤ) → List ℤ → List ℤ
  | [], S => S
  | e :: rest, S =>
    if (addPows 2 (vOf e.1 cs) S 1).all (fun s ↦ s == s) then
      momLoop cs rest (addPows 2 (vOf e.1 cs) S 1)
    else momLoop cs rest (addPows 2 (vOf e.1 cs) S 1)

lemma momLoop_length (cs : List (ℕ × ℕ)) :
    ∀ (xs : List (ℤ × ℤ)) (S : List ℤ), (momLoop cs xs S).length = S.length
  | [], _ => rfl
  | e :: rest, S => by rw [momLoop, ite_self, momLoop_length cs rest, addPows_length]

lemma momLoop_getD (cs : List (ℕ × ℕ)) : ∀ (xs : List (ℤ × ℤ)) (S : List ℤ) (k : ℕ), k < S.length →
    (momLoop cs xs S).getD k 0 =
      S.getD k 0 + ∑ i ∈ Finset.range xs.length, 2 * vOf (xs.getD i (0, 0)).1 cs ^ k
  | [], S, k, _ => by simp [momLoop]
  | e :: rest, S, k, hk => by
    rw [momLoop, ite_self, momLoop_getD cs rest _ k (by rwa [addPows_length]),
      addPows_getD 2 _ S 1 k hk,
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `S_k = 2∑_i v_i^k - v(1)^k - v(-1)^k`, `k ≤ K`, `v_i = v(x_i)` for the nodes `x_i`. -/
def momS (cs : List (ℕ × ℕ)) (xs : List (ℤ × ℤ)) (K : ℕ) : List ℤ :=
  addPows (-1) (vOf (-(one : ℤ)) cs)
    (addPows (-1) (vOf (one : ℤ) cs) (momLoop cs xs (List.replicate (K + 1) 0)) 1) 1

lemma momS_length (cs : List (ℕ × ℕ)) (xs : List (ℤ × ℤ)) (K : ℕ) : (momS cs xs K).length = K + 1 := by
  simp [momS, addPows_length, momLoop_length]

lemma momS_getD (cs : List (ℕ × ℕ)) (xs : List (ℤ × ℤ)) {K k : ℕ} (hk : k ≤ K) :
    (momS cs xs K).getD k 0 = ∑ i ∈ Finset.range xs.length, 2 * vOf (xs.getD i (0, 0)).1 cs ^ k -
      vOf (one : ℤ) cs ^ k - vOf (-(one : ℤ)) cs ^ k := by
  unfold momS
  rw [addPows_getD _ _ _ _ k (by rw [addPows_length, momLoop_length]; simp; omega),
    addPows_getD _ _ _ _ k (by rw [momLoop_length]; simp; omega),
    momLoop_getD _ _ _ k (by simp; omega)]
  have : (List.replicate (K + 1) (0 : ℤ)).getD k 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  rw [this]
  ring

/-! ### The sum over the moments -/

/-- `⌈a/b⌉`. -/
def cdiv (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

lemma le_cdiv (a : ℤ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  unfold cdiv
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have h : (-a) / (b : ℤ) * b ≤ -a := Int.ediv_mul_le (-a) hb'
  have h' : (((-a) / (b : ℤ) : ℤ) : ℝ) * b ≤ -a := by exact_mod_cast h
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Int.cast_neg, div_le_iff₀ hbR]
  linarith

/-- `∑_m ⌈2^64 s_m lamZ^m / (n m! 2^{Qm})⌉` over the entries `s_m` of the list, from `m`, with
`pw = lamZ^m` and `f = m!`. -/
def mainHi (lamZ : ℤ) (n Q : ℕ) : List ℤ → ℕ → ℤ → ℕ → ℤ
  | [], _, _, _ => 0
  | s :: rest, m, pw, f => cdiv (s * pw * one) (n * f * 2 ^ (Q * m)) +
      mainHi lamZ n Q rest (m + 1) (pw * lamZ) (f * (m + 1))

lemma mainHi_spec (lamZ : ℤ) {n Q : ℕ} (hn : 0 < n) : ∀ (S : List ℤ) (m : ℕ),
    ∑ i ∈ Finset.range S.length, (S.getD i 0 : ℝ) * (lamZ : ℝ) ^ (m + i) /
      (n * (m + i).factorial * 2 ^ (Q * (m + i))) ≤
      fz (mainHi lamZ n Q S m (lamZ ^ m) m.factorial)
  | [], m => by simp [mainHi, fz]
  | s :: rest, m => by
    rw [mainHi, fz_add, List.length_cons, Finset.sum_range_succ']
    have ih := mainHi_spec (Q := Q) lamZ hn rest (m + 1)
    rw [show lamZ ^ m * lamZ = lamZ ^ (m + 1) by ring,
      show m.factorial * (m + 1) = (m + 1).factorial by rw [Nat.factorial_succ]; ring]
    have hd : 0 < n * m.factorial * 2 ^ (Q * m) := by positivity
    have h0 : (s : ℝ) * (lamZ : ℝ) ^ m / (n * m.factorial * 2 ^ (Q * m)) ≤
        fz (cdiv (s * lamZ ^ m * one) (n * m.factorial * 2 ^ (Q * m))) := by
      have := le_cdiv (s * lamZ ^ m * one) hd
      unfold fz
      rw [le_div_iff₀ (by positivity)]
      push_cast at this ⊢
      calc (s : ℝ) * (lamZ : ℝ) ^ m / (n * m.factorial * 2 ^ (Q * m)) * 2 ^ P
          = s * (lamZ : ℝ) ^ m * 2 ^ P / (n * m.factorial * 2 ^ (Q * m)) := by ring
        _ ≤ _ := this
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    have e4 : ∑ i ∈ Finset.range rest.length, ((rest.getD i 0 : ℤ) : ℝ) * (lamZ : ℝ) ^ (m + (i + 1)) /
        (n * (m + (i + 1)).factorial * 2 ^ (Q * (m + (i + 1)))) =
        ∑ i ∈ Finset.range rest.length, ((rest.getD i 0 : ℤ) : ℝ) * (lamZ : ℝ) ^ (m + 1 + i) /
        (n * (m + 1 + i).factorial * 2 ^ (Q * (m + 1 + i))) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show m + (i + 1) = m + 1 + i by ring]
    rw [e4]
    linarith

/-! ### Sums over the coefficients -/

/-- `∑ c_j'`. -/
def sumHi : List (ℕ × ℕ) → ℕ
  | [] => 0
  | c :: rest => c.2 + sumHi rest

/-- `∑ (c_j' - c_j)`. -/
def sumW : List (ℕ × ℕ) → ℕ
  | [] => 0
  | c :: rest => (c.2 - c.1) + sumW rest

/-- `∑ c_i i²`, `i` from `j`. -/
def sumJ : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | c :: rest, j => c.1 * j ^ 2 + sumJ rest (j + 1)

lemma fx_sumHi : ∀ cs : List (ℕ × ℕ),
    fx P (sumHi cs) = ∑ i ∈ Finset.range cs.length, fx P (cs.getD i (0, 0)).2
  | [] => by simp [sumHi, fx]
  | c :: rest => by
    rw [sumHi, fx_add, fx_sumHi rest, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

lemma sumW_ge : ∀ cs : List (ℕ × ℕ),
    ∑ i ∈ Finset.range cs.length, (fx P (cs.getD i (0, 0)).2 - fx P (cs.getD i (0, 0)).1) ≤
      fx P (sumW cs)
  | [] => by simp [sumW, fx]
  | c :: rest => by
    rw [sumW, fx_add, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have h1 := sumW_ge rest
    have h2 : fx P c.2 - fx P c.1 ≤ fx P (c.2 - c.1) := by
      rcases le_total c.1 c.2 with h | h
      · unfold fx; rw [Nat.cast_sub h]; ring_nf; rfl
      · have := fx_mono (P := P) h
        linarith [fx_nonneg P (c.2 - c.1)]
    linarith

lemma fx_sumJ : ∀ (cs : List (ℕ × ℕ)) (j : ℕ),
    fx P (sumJ cs j) = ∑ i ∈ Finset.range cs.length, fx P (cs.getD i (0, 0)).1 * ((j + i : ℕ) : ℝ) ^ 2
  | [], _ => by simp [sumJ, fx]
  | c :: rest, j => by
    rw [sumJ, fx_add, fx_sumJ rest (j + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    have e : ∀ i, ((j + 1 + i : ℕ) : ℝ) = ((j + (i + 1) : ℕ) : ℝ) := fun i ↦ by push_cast; ring
    simp only [e]
    have e2 : fx P (c.1 * j ^ 2) = fx P c.1 * (j : ℝ) ^ 2 := by unfold fx; push_cast; ring
    rw [e2]; push_cast; ring

/-! ### One prime -/

/-- `P_K(z) = ∑_{m ≤ K} z^m/m!`. -/
noncomputable def pol (K : ℕ) (z : ℝ) : ℝ := ∑ m ∈ Finset.range (K + 1), z ^ m / m.factorial

/-- `Y(θ) = -∑_{j=1}^{h} b_j cos(jθ)`. -/
noncomputable def Yb (b : ℕ → ℝ) (h : ℕ) (θ : ℝ) : ℝ :=
  -∑ i ∈ Finset.range h, b (i + 1) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)

/-- `Ỹ(x) = v(x)/2^{64(h+1)}`. -/
noncomputable def Yt (cs : List (ℕ × ℕ)) (x : ℤ) : ℝ := (vOf x cs : ℝ) / 2 ^ (P * (cs.length + 1))

lemma Yt_eq {x : ℤ} (hx1 : -(one : ℤ) ≤ x) (hx2 : x ≤ one) (cs : List (ℕ × ℕ)) :
    Yt cs x = -∑ i ∈ Finset.range cs.length,
      fx P (cs.getD i (0, 0)).1 * Real.cos (((i + 1 : ℕ) : ℝ) * Real.arccos (fz x)) := by
  rw [Yt, vOf_spec hx1 hx2, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : (2 : ℝ) ^ (P * (cs.length + 1)) = 2 ^ (P * cs.length) * 2 ^ P := by
    rw [← pow_add]; ring_nf
  rw [e]; unfold fx; field_simp

/-- The checks on the coefficients: `b_j ∈ [c_j, c_j']/2^64`. -/
def CoeffMem (cs : List (ℕ × ℕ)) (b : ℕ → ℝ) : Prop :=
  ∀ i < cs.length, fx P (cs.getD i (0, 0)).1 ≤ b (i + 1) ∧ b (i + 1) ≤ fx P (cs.getD i (0, 0)).2

lemma abs_Yb_le {cs : List (ℕ × ℕ)} {b : ℕ → ℝ} (hb : CoeffMem cs b) (θ : ℝ) :
    |Yb b cs.length θ| ≤ fx P (sumHi cs) := by
  rw [fx_sumHi, Yb, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hbi := hb i (Finset.mem_range.mp hi)
  have h0 : 0 ≤ b (i + 1) := (fx_nonneg _ _).trans hbi.1
  rw [abs_mul, abs_of_nonneg h0]
  calc b (i + 1) * |Real.cos _| ≤ b (i + 1) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) h0
    _ ≤ _ := by rw [mul_one]; exact hbi.2

lemma abs_Yt_le {cs : List (ℕ × ℕ)} {b : ℕ → ℝ} (hb : CoeffMem cs b) {x : ℤ}
    (hx1 : -(one : ℤ) ≤ x) (hx2 : x ≤ one) : |Yt cs x| ≤ fx P (sumHi cs) := by
  rw [fx_sumHi, Yt_eq hx1 hx2, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hbi := hb i (Finset.mem_range.mp hi)
  have h0 : 0 ≤ fx P (cs.getD i (0, 0)).1 := fx_nonneg _ _
  rw [abs_mul, abs_of_nonneg h0]
  calc fx P (cs.getD i (0, 0)).1 * |Real.cos _| ≤ fx P (cs.getD i (0, 0)).1 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) h0
    _ ≤ _ := by rw [mul_one]; linarith [hbi.1, hbi.2]

/-- `|Y(θ) - Ỹ(x)| ≤ ∑ (c_j' - c_j) + d ∑ c_j j²` for `|cos θ - x/2^64| ≤ d`. -/
lemma abs_Yb_sub_Yt_le {cs : List (ℕ × ℕ)} {b : ℕ → ℝ} (hb : CoeffMem cs b) {x : ℤ}
    (hx1 : -(one : ℤ) ≤ x) (hx2 : x ≤ one) {θ d : ℝ} (hd : |Real.cos θ - fz x| ≤ d) :
    |Yb b cs.length θ - Yt cs x| ≤ fx P (sumW cs) + d * fx P (sumJ cs 1) := by
  have hf1 : -1 ≤ fz x := by have := fz_mono hx1; rwa [fz_neg, fz_one] at this
  have hf2 : fz x ≤ 1 := by have := fz_mono hx2; rwa [fz_one] at this
  set a := Real.arccos (fz x)
  have hca : Real.cos a = fz x := Real.cos_arccos hf1 hf2
  rw [Yt_eq hx1 hx2, Yb, neg_sub_neg, ← Finset.sum_sub_distrib, fx_sumJ, Finset.mul_sum]
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hterm : ∀ i ∈ Finset.range cs.length,
      |fx P (cs.getD i (0, 0)).1 * Real.cos (((i + 1 : ℕ) : ℝ) * a) -
        b (i + 1) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)| ≤
      (fx P (cs.getD i (0, 0)).2 - fx P (cs.getD i (0, 0)).1) +
        d * (fx P (cs.getD i (0, 0)).1 * ((1 + i : ℕ) : ℝ) ^ 2) := by
    intro i hi
    have hbi := hb i (Finset.mem_range.mp hi)
    set c := fx P (cs.getD i (0, 0)).1
    have hc0 : 0 ≤ c := fx_nonneg _ _
    have e : c * Real.cos (((i + 1 : ℕ) : ℝ) * a) - b (i + 1) * Real.cos (((i + 1 : ℕ) : ℝ) * θ) =
        (c - b (i + 1)) * Real.cos (((i + 1 : ℕ) : ℝ) * θ) +
          c * (Real.cos (((i + 1 : ℕ) : ℝ) * a) - Real.cos (((i + 1 : ℕ) : ℝ) * θ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(c - b (i + 1)) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)| ≤
        fx P (cs.getD i (0, 0)).2 - c := by
      rw [abs_mul]
      calc |c - b (i + 1)| * |Real.cos _| ≤ |c - b (i + 1)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = b (i + 1) - c := by rw [mul_one, abs_of_nonpos (by linarith [hbi.1])]; ring
        _ ≤ _ := by linarith [hbi.2]
    have h2 : |c * (Real.cos (((i + 1 : ℕ) : ℝ) * a) - Real.cos (((i + 1 : ℕ) : ℝ) * θ))| ≤
        d * (c * ((1 + i : ℕ) : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hc0]
      have := abs_cos_nat_mul_sub_le (i + 1) a θ
      rw [hca, abs_sub_comm (fz x)] at this
      have h3 : |Real.cos (((i + 1 : ℕ) : ℝ) * a) - Real.cos (((i + 1 : ℕ) : ℝ) * θ)| ≤
          ((1 + i : ℕ) : ℝ) ^ 2 * d := by
        calc _ ≤ ((i + 1 : ℕ) : ℝ) ^ 2 * |Real.cos θ - fz x| := this
          _ ≤ ((i + 1 : ℕ) : ℝ) ^ 2 * d := by gcongr
          _ = ((1 + i : ℕ) : ℝ) ^ 2 * d := by push_cast; ring
      calc c * |_| ≤ c * (((1 + i : ℕ) : ℝ) ^ 2 * d) := mul_le_mul_of_nonneg_left h3 hc0
        _ = _ := by ring
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib]
  linarith [sumW_ge cs]

/-- `Y(2π - θ) = Y(θ)`. -/
lemma Yb_symm (b : ℕ → ℝ) (h : ℕ) (θ : ℝ) : Yb b h (2 * π - θ) = Yb b h θ := by
  unfold Yb
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hs : Real.sin (((i + 1 : ℕ) : ℝ) * (2 * π)) = 0 := by
    rw [show ((i + 1 : ℕ) : ℝ) * (2 * π) = ((2 * (i + 1) : ℕ) : ℝ) * π by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  rw [show ((i + 1 : ℕ) : ℝ) * (2 * π - θ) = ((i + 1 : ℕ) : ℝ) * (2 * π) - ((i + 1 : ℕ) : ℝ) * θ by
    ring, Real.cos_sub, Real.cos_nat_mul_two_pi, hs]
  ring

lemma Yb_cosPoly (b : ℕ → ℝ) (h : ℕ) : IsCosPoly h (Yb b h) := by
  have : IsCosPoly h fun θ ↦ (-1) * ∑ i ∈ Finset.range h, b (i + 1) * Real.cos ((i + 1 : ℕ) * θ) :=
    IsCosPoly.smul (-1) (IsCosPoly.sum _ fun i hi ↦
      IsCosPoly.smul (b (i + 1)) (IsCosPoly.cos (by simp at hi; omega)))
  refine (show (fun θ ↦ (-1) * ∑ i ∈ Finset.range h, b (i + 1) * Real.cos ((i + 1 : ℕ) * θ)) =
    Yb b h from ?_) ▸ this
  funext θ; simp [Yb]

lemma Yb_continuous (b : ℕ → ℝ) (h : ℕ) : Continuous (Yb b h) := by
  unfold Yb; fun_prop

/-- `2X^{K+1}/(K+1)!`, rounded up. -/
def remHi (X K : ℕ) : ℕ :=
  (2 * IEval.powHi P X (K + 1) + ((K + 1).factorial - 1)) / (K + 1).factorial

/-- `max |lamZ|` over the list. -/
def lmaxOf (lams : List (ℤ × ℤ)) : ℕ := lams.foldr (fun l m ↦ max l.1.natAbs m) 0

lemma le_lmaxOf : ∀ {lams : List (ℤ × ℤ)} {l : ℤ × ℤ}, l ∈ lams → l.1.natAbs ≤ lmaxOf lams
  | [], _, h => absurd h List.not_mem_nil
  | a :: rest, l, h => by
    simp only [lmaxOf, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_lmaxOf h).trans (le_max_right _ _)

/-- The nodes for `k`: `cos(2πi/2^k)`, `i ≤ 2^{k-1}`. -/
def nodesK (tab : List (ℕ × ℕ)) (sv : ℕ × ℕ) (k : ℕ) : List (ℤ × ℤ) :=
  nodes (cosI tab k) ⟨sv.1, sv.2⟩ (2 ^ (k - 1) + 1) (I.pt one) (I.pt 0)

/-- The bound for one `lamZ`, from the moments `S`. -/
def gVal (cs : List (ℕ × ℕ)) (K k : ℕ) (S : List ℤ) (err : ℕ) (lamZ : ℤ) : ℤ :=
  mainHi lamZ (2 ^ k) (P * (cs.length + 2)) S 0 1 1 + (err : ℤ) +
    (remHi (mulHi P lamZ.natAbs (sumHi cs)) K : ℤ)

/-- The term for `x_i ≠ cos θ_i` and for the widths of the coefficients. -/
def errHi (cs : List (ℕ × ℕ)) (D : ℕ) (lams : List (ℤ × ℤ)) : ℕ :=
  mulHi P (expHi (mulHi P (lmaxOf lams) (sumHi cs)))
    (mulHi P (lmaxOf lams) (2 * (sumW cs + mulHi P D (sumJ cs 1))))

/-- **The checks**: `gVal ≤ B` for every `(lamZ, B)` of the list `lams`. -/
def gOkM (cs : List (ℕ × ℕ)) (K k D : ℕ) (tab : List (ℕ × ℕ)) (sv : ℕ × ℕ)
    (lams : List (ℤ × ℤ)) : Bool :=
  2 ≤ k && k - 2 < tab.length && sinOk (tab.getD (k - 2) (0, 0)) sv && K * cs.length < 2 ^ k &&
    2 * mulHi P (lmaxOf lams) (sumHi cs) ≤ (K + 2) * one &&
    mulHi P (lmaxOf lams) (sumHi cs) ≤ 2 ^ (P + nsq) &&
    (nodesK tab sv k).all (fun e ↦ decide (e.2 - e.1 ≤ (D : ℤ))) &&
    (let S := momS cs (nodesK tab sv k) K
     let err := errHi cs D lams
     lams.all fun l ↦ decide (gVal cs K k S err l.1 ≤ l.2))

lemma fx_ceil_div (S n : ℕ) (hn : 0 < n) : fx P S / n ≤ fx P ((S + (n - 1)) / n) := by
  unfold fx
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (S : ℝ) ≤ n * (((S + (n - 1)) / n : ℕ) : ℝ) := by
    have : S ≤ n * ((S + (n - 1)) / n) := by
      have h1 := Nat.lt_div_mul_add (a := S + (n - 1)) hn
      rw [mul_comm]
      generalize (S + (n - 1)) / n * n = X at h1
      omega
    exact_mod_cast this
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) P]

lemma mulHi_le_mulHi {a a' b : ℕ} (h : a ≤ a') : mulHi P a b ≤ mulHi P a' b := by
  unfold mulHi; gcongr

lemma le_of_fz_le {a b : ℤ} (h : fz a ≤ fz b) : a ≤ b := by
  unfold fz at h
  have : (a : ℝ) ≤ b := by
    have hP : (0 : ℝ) < 2 ^ P := by positivity
    rwa [div_le_div_iff_of_pos_right hP] at h
  exact_mod_cast this

lemma fx_remHi {X K : ℕ} : 2 * fx P X ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ fx P (remHi X K) := by
  have hp := IEval.le_powHi (P := P) (fx_nonneg P X) le_rfl (K + 1)
  have hf : (0 : ℝ) < (K + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine le_trans ?_ (fx_ceil_div _ _ (Nat.factorial_pos _))
  rw [fx_mul_nat]; push_cast
  exact div_le_div_of_nonneg_right (by linarith) hf.le

/-- **`g_p(λ)` from the moments**: `(1/2π)∫_0^{2π} e^{λY} ≤ B/2^64` for every `(lamZ, B)` of the
list, `λ = lamZ/2^64`, `Y(θ) = -∑_{j=1}^{h} b_j cos(jθ)`, `b_j ∈ [c_j, c_j']/2^64`. -/
theorem gM_le_of {cs : List (ℕ × ℕ)} {K k D : ℕ} {tab : List (ℕ × ℕ)} {sv : ℕ × ℕ}
    {lams : List (ℤ × ℤ)} (htab : tabOk tab = true) (hhead : tab.headD (0, 0) = (0, 0))
    (hk2 : 2 ≤ k) (hktab : k - 2 < tab.length) (hsv : sinOk (tab.getD (k - 2) (0, 0)) sv = true)
    (hKh : K * cs.length < 2 ^ k) (hX2 : 2 * mulHi P (lmaxOf lams) (sumHi cs) ≤ (K + 2) * one)
    (hXP : mulHi P (lmaxOf lams) (sumHi cs) ≤ 2 ^ (P + nsq))
    (hD : ∀ e ∈ nodesK tab sv k, e.2 - e.1 ≤ (D : ℤ)) {b : ℕ → ℝ} (hb : CoeffMem cs b)
    {lamZ B : ℤ} (hl : (lamZ, B) ∈ lams)
    (hB' : gVal cs K k (momS cs (nodesK tab sv k) K) (errHi cs D lams) lamZ ≤ B) :
    1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (fz lamZ * Yb b cs.length θ) ≤ fz B := by
  have hπ := Real.pi_pos
  set h := cs.length with hh
  set m := 2 ^ (k - 1) with hm
  have hnm : 2 ^ k = 2 * m := by rw [hm, ← pow_succ']; congr 1; omega
  have hm2 : 2 ≤ m := by
    rw [hm]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set lam := fz lamZ with hlam
  set Xl := mulHi P lamZ.natAbs (sumHi cs) with hXl
  set Xm := mulHi P (lmaxOf lams) (sumHi cs) with hXm
  have hXlm : Xl ≤ Xm := mulHi_le_mulHi (le_lmaxOf hl)
  have habs : |lam| = fx P lamZ.natAbs := by
    rw [hlam]; unfold fz fx; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P)]
    congr 1; rw [Nat.cast_natAbs, Int.cast_abs]
  set X := fx P Xl with hX
  have hXX : X ≤ fx P Xm := fx_mono hXlm
  have hYX : ∀ θ, |lam * Yb b h θ| ≤ X := by
    intro θ; rw [abs_mul, habs]
    exact le_mulHi (fx_nonneg _ _) (abs_nonneg _) le_rfl (abs_Yb_le hb θ)
  have hYtX : ∀ x : ℤ, -(one : ℤ) ≤ x → x ≤ one → |lam * Yt cs x| ≤ X := by
    intro x h1 h2; rw [abs_mul, habs]
    exact le_mulHi (fx_nonneg _ _) (abs_nonneg _) le_rfl (abs_Yt_le hb h1 h2)
  have hXK : X ≤ (K + 2) / 2 := by
    have : fx P (2 * Xm) ≤ fx P ((K + 2) * one) := fx_mono hX2
    rw [fx_mul_nat, fx_mul_nat, fx_two_pow] at this
    push_cast at this
    linarith
  -- the trapezoidal rule
  have h1 := mean_exp_le (Yb_cosPoly b h) (Yb_continuous b h) hYX hXK
    (show K * h < 2 ^ k from hKh)
  set F : ℝ → ℝ := fun θ ↦ pol K (lam * Yb b h θ) with hF
  have h1' : 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Yb b h θ) ≤
      1 / ((2 * m : ℕ) : ℝ) * ∑ i ∈ Finset.range (2 * m), F (2 * π * i / (2 * m : ℕ)) +
        2 * X ^ (K + 1) / (K + 1).factorial := by
    rw [← hnm]; exact h1
  have hFs : ∀ θ, F (2 * π - θ) = F θ := fun θ ↦ by simp only [hF, Yb_symm]
  rw [sum_nodes_symm hFs (show 0 < m by omega)] at h1'
  -- the nodes
  set α : ℝ := 2 * π / 2 ^ k with hα
  have hcos : (cosI tab k).mem (Real.cos α) := by
    have := tab_spec tab htab (π / 2) (by positivity) le_rfl
      (by rw [hhead]; simp [fx, Real.cos_pi_div_two]) (by rw [hhead]; simp [fx, Real.cos_pi_div_two])
      (k - 2) hktab
    have e : π / 2 / 2 ^ (k - 2) = α := by
      rw [hα]
      have : (2 : ℝ) ^ k = 2 ^ (k - 2) * 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hk2]
      rw [this]; field_simp; ring
    rw [e] at this
    exact this
  have hsin : (I.mk (sv.1 : ℤ) sv.2).mem (Real.sin α) := by
    have hα0 : 0 ≤ α := by rw [hα]; positivity
    have hαπ : α ≤ π := by
      rw [hα, div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hc' : fx P (tab.getD (k - 2) (0, 0)).1 ≤ Real.cos α ∧
        Real.cos α ≤ fx P (tab.getD (k - 2) (0, 0)).2 := by
      have := hcos; simp only [I.mem, cosI, fz_natCast] at this; exact this
    have := sin_mem hsv hα0 hαπ hc'
    simp only [I.mem, fz_natCast]; exact this
  set xs := nodesK tab sv k with hxs
  have hxsl : xs.length = m + 1 := by rw [hxs, nodesK, nodes_length]
  have hnode : ∀ l < m + 1, -(one : ℤ) ≤ (xs.getD l (0, 0)).1 ∧
      fz (xs.getD l (0, 0)).1 ≤ Real.cos (l * α) ∧ Real.cos (l * α) ≤ fz (xs.getD l (0, 0)).2 := by
    intro l hl'
    have h0 : (I.pt one).mem (Real.cos (((0 : ℕ) : ℝ) * α)) := by
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero]; rw [← fz_one]; exact I.mem_pt _
    have h0' : (I.pt 0).mem (Real.sin (((0 : ℕ) : ℝ) * α)) := by
      simp only [Nat.cast_zero, zero_mul, Real.sin_zero]
      rw [show (0 : ℝ) = fz 0 by simp [fz]]; exact I.mem_pt _
    have := nodes_spec hcos hsin (2 ^ (k - 1) + 1) 0 _ _ h0 h0' l hl'
    simpa [hxs, nodesK] using this
  -- the error at each node
  set ε := fx P (sumW cs) + fx P D * fx P (sumJ cs 1) with hε
  set E := Real.exp X * |lam| * ε with hE
  have hpolY : ∀ (θ : ℝ) (x : ℤ), -(one : ℤ) ≤ x → x ≤ one → |Real.cos θ - fz x| ≤ fx P D →
      |F θ - pol K (lam * Yt cs x)| ≤ E := by
    intro θ x hx1 hx2 hd
    have := abs_pol_sub_le K (hYX θ) (hYtX x hx1 hx2)
    refine this.trans ?_
    rw [hE, ← mul_sub, abs_mul, mul_assoc]
    gcongr
    exact abs_Yb_sub_Yt_le hb hx1 hx2 hd
  have hxle : ∀ l < m + 1, (xs.getD l (0, 0)).1 ≤ one := by
    intro l hl'
    obtain ⟨-, h2, -⟩ := hnode l hl'
    apply le_of_fz_le; rw [fz_one]; exact h2.trans (Real.cos_le_one _)
  have hup : ∀ l < m + 1, F (2 * π * l / (2 * m : ℕ)) ≤ pol K (lam * Yt cs (xs.getD l (0, 0)).1) + E := by
    intro l hl'
    obtain ⟨h1, h2, h3⟩ := hnode l hl'
    have hang : 2 * π * (l : ℝ) / ((2 * m : ℕ) : ℝ) = l * α := by
      have e : (2 : ℝ) ^ k = ((2 * m : ℕ) : ℝ) := by rw [← hnm]; push_cast; ring
      rw [hα, e]; ring
    have hw : (xs.getD l (0, 0)).2 - (xs.getD l (0, 0)).1 ≤ (D : ℤ) :=
      hD _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    have hd : |Real.cos (l * α) - fz (xs.getD l (0, 0)).1| ≤ fx P D := by
      rw [abs_of_nonneg (by linarith)]
      have := fz_mono hw
      rw [fz_sub, fz_natCast] at this
      linarith
    have := hpolY (l * α) _ h1 (hxle l hl') hd
    rw [hang]
    linarith [(abs_le.mp this).2]
  have hone : -(one : ℤ) ≤ one := by omega
  have hlo0 : pol K (lam * Yt cs one) - E ≤ F 0 := by
    have := hpolY 0 one hone le_rfl (by rw [Real.cos_zero, fz_one, sub_self, abs_zero]; exact fx_nonneg _ _)
    linarith [(abs_le.mp this).1]
  have hloπ : pol K (lam * Yt cs (-(one : ℤ))) - E ≤ F π := by
    have := hpolY π (-(one : ℤ)) le_rfl (by omega)
      (by rw [Real.cos_pi, fz_neg, fz_one, sub_self, abs_zero]; exact fx_nonneg _ _)
    linarith [(abs_le.mp this).1]
  -- the moments
  set S := momS cs xs K with hS
  set c : ℕ → ℝ := fun j ↦ lam ^ j / j.factorial / 2 ^ (P * (h + 1) * j) with hc
  have hYt : ∀ x : ℤ, pol K (lam * Yt cs x) =
      ∑ j ∈ Finset.range (K + 1), c j * (vOf x cs : ℝ) ^ j := by
    intro x; unfold pol; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc, Yt, mul_pow, div_pow, ← pow_mul]; ring
  have hSj : ∀ j ∈ Finset.range (K + 1), ((S.getD j 0 : ℤ) : ℝ) =
      2 * ∑ i ∈ Finset.range (m + 1), (vOf (xs.getD i (0, 0)).1 cs : ℝ) ^ j -
        (vOf one cs : ℝ) ^ j - (vOf (-(one : ℤ)) cs : ℝ) ^ j := by
    intro j hj
    rw [hS, momS_getD cs xs (Finset.mem_range_succ_iff.mp hj), hxsl]
    push_cast
    rw [Finset.mul_sum]
  have hmom : 2 * ∑ i ∈ Finset.range (m + 1), pol K (lam * Yt cs (xs.getD i (0, 0)).1) -
      pol K (lam * Yt cs one) - pol K (lam * Yt cs (-(one : ℤ))) =
      ∑ j ∈ Finset.range (K + 1), c j * ((S.getD j 0 : ℤ) : ℝ) := by
    calc 2 * ∑ i ∈ Finset.range (m + 1), pol K (lam * Yt cs (xs.getD i (0, 0)).1) -
          pol K (lam * Yt cs one) - pol K (lam * Yt cs (-(one : ℤ)))
        = 2 * ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (K + 1),
              c j * (vOf (xs.getD i (0, 0)).1 cs : ℝ) ^ j -
            ∑ j ∈ Finset.range (K + 1), c j * (vOf one cs : ℝ) ^ j -
            ∑ j ∈ Finset.range (K + 1), c j * (vOf (-(one : ℤ)) cs : ℝ) ^ j := by
          simp only [hYt]
      _ = ∑ j ∈ Finset.range (K + 1), c j * (2 * ∑ i ∈ Finset.range (m + 1),
              (vOf (xs.getD i (0, 0)).1 cs : ℝ) ^ j - (vOf one cs : ℝ) ^ j -
              (vOf (-(one : ℤ)) cs : ℝ) ^ j) := by
          rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          ring
      _ = ∑ j ∈ Finset.range (K + 1), c j * ((S.getD j 0 : ℤ) : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hSj j hj]
  -- the error terms
  have hE0 : 0 ≤ E := by
    rw [hE, hε]
    have := fx_nonneg P (sumW cs); have := fx_nonneg P D; have := fx_nonneg P (sumJ cs 1)
    positivity
  have hsum : 2 * ∑ i ∈ Finset.range (m + 1), F (2 * π * i / (2 * m : ℕ)) - F 0 - F π ≤
      ∑ j ∈ Finset.range (K + 1), c j * ((S.getD j 0 : ℤ) : ℝ) + (2 * (m + 1) + 2) * E := by
    have := Finset.sum_le_sum fun i hi ↦ hup i (Finset.mem_range.mp hi)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_succ] at this
    rw [← hmom]
    set A := ∑ i ∈ Finset.range (m + 1), F (2 * π * i / (2 * m : ℕ))
    set A' := ∑ i ∈ Finset.range (m + 1), pol K (lam * Yt cs (xs.getD i (0, 0)).1)
    nlinarith [this, hlo0, hloπ, hE0]
  have hmain : 1 / ((2 * m : ℕ) : ℝ) * ∑ j ∈ Finset.range (K + 1), c j * ((S.getD j 0 : ℤ) : ℝ) ≤
      fz (mainHi lamZ (2 ^ k) (P * (h + 2)) S 0 1 1) := by
    have := mainHi_spec (Q := P * (h + 2)) lamZ (show 0 < 2 ^ k by positivity) S 0
    rw [pow_zero, Nat.factorial_zero, hS, momS_length] at this
    rw [← hS] at this
    refine le_trans (le_of_eq ?_) this
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zero_add]
    have e1 : (2 : ℝ) ^ (P * (h + 2) * j) = ((2 : ℝ) ^ P) ^ j * 2 ^ (P * (h + 1) * j) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have e2 : ((2 ^ k : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by rw [hnm]
    simp only [hc, hlam]
    rw [e1, e2]
    unfold fz
    rw [div_pow]
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    field_simp
  have herr : 2 * E ≤ fx P (errHi cs D lams) := by
    unfold errHi
    have hexp : Real.exp X ≤ fx P (expHi (Xm : ℤ)) := by
      refine (Real.exp_le_exp.mpr hXX).trans ?_
      rw [← fz_natCast]; exact expHi_spec (by exact_mod_cast hXP)
    have hlam' : |lam| ≤ fx P (lmaxOf lams) := by rw [habs]; exact fx_mono (le_lmaxOf hl)
    have hε' : 2 * ε ≤ fx P (2 * (sumW cs + mulHi P D (sumJ cs 1))) := by
      rw [fx_mul_nat, fx_add]; push_cast
      have := le_mulHi (P := P) (fx_nonneg P D) (fx_nonneg P (sumJ cs 1)) le_rfl le_rfl
      rw [hε]; linarith
    have hε0 : 0 ≤ ε := by
      rw [hε]
      have := fx_nonneg P (sumW cs); have := fx_nonneg P D; have := fx_nonneg P (sumJ cs 1)
      positivity
    calc 2 * E = Real.exp X * (|lam| * (2 * ε)) := by rw [hE]; ring
      _ ≤ _ := le_mulHi (Real.exp_pos _).le (by positivity) hexp
          (le_mulHi (abs_nonneg _) (by positivity) hlam' hε')
  have hrem : 2 * X ^ (K + 1) / (K + 1).factorial ≤ fx P (remHi Xl K) := fx_remHi
  have hgv : fz (gVal cs K k S (errHi cs D lams) lamZ) =
      fz (mainHi lamZ (2 ^ k) (P * (h + 2)) S 0 1 1) + fx P (errHi cs D lams) +
        fx P (remHi Xl K) := by
    unfold gVal; rw [fz_add, fz_add, fz_natCast, fz_natCast]
  have hfB := fz_mono hB'
  rw [hgv] at hfB
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hfrac : 1 / ((2 * m : ℕ) : ℝ) * ((2 * (m + 1) + 2) * E) ≤ 2 * E := by
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  calc 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (fz lamZ * Yb b cs.length θ)
      ≤ 1 / ((2 * m : ℕ) : ℝ) * (2 * ∑ i ∈ Finset.range (m + 1), F (2 * π * i / (2 * m : ℕ)) -
          F 0 - F π) + 2 * X ^ (K + 1) / (K + 1).factorial := h1'
    _ ≤ 1 / ((2 * m : ℕ) : ℝ) * (∑ j ∈ Finset.range (K + 1), c j * ((S.getD j 0 : ℤ) : ℝ) +
          (2 * (m + 1) + 2) * E) + 2 * X ^ (K + 1) / (K + 1).factorial := by
        gcongr
    _ ≤ fz (mainHi lamZ (2 ^ k) (P * (h + 2)) S 0 1 1) + 2 * E + fx P (remHi Xl K) := by
        rw [mul_add]; linarith
    _ ≤ fz B := by linarith

theorem gM_le {cs : List (ℕ × ℕ)} {K k D : ℕ} {tab : List (ℕ × ℕ)} {sv : ℕ × ℕ}
    {lams : List (ℤ × ℤ)} (htab : tabOk tab = true) (hhead : tab.headD (0, 0) = (0, 0))
    (hok : gOkM cs K k D tab sv lams = true) {b : ℕ → ℝ} (hb : CoeffMem cs b) {lamZ B : ℤ}
    (hl : (lamZ, B) ∈ lams) :
    1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (fz lamZ * Yb b cs.length θ) ≤ fz B := by
  simp only [gOkM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hk2, hktab⟩, hsv⟩, hKh⟩, hX2⟩, hXP⟩, hD⟩, hB⟩ := hok
  exact gM_le_of htab hhead hk2 hktab hsv hKh hX2 hXP hD hb hl (hB _ hl)

/-! ### Signed numbers over `ℕ`

The kernel evaluates arithmetic on `ℤ` much more slowly than on `ℕ`, and the cost grows faster than
the number of operations (in a test, 400 runs of Chebyshev's recursion of length 21 took 35 s on
`ℤ` and 3 s on the pairs below). So the long loops run on pairs `(negative?, magnitude)`; they are
proved equal to the versions on `ℤ`, about which everything else is proved. -/

/-- A signed number `(negative?, magnitude)`. -/
abbrev SN := Bool × ℕ

namespace SN

/-- The value. -/
def val (a : SN) : ℤ := if a.1 then -(a.2 : ℤ) else a.2

def add (a b : SN) : SN :=
  if a.1 == b.1 then (a.1, a.2 + b.2) else if a.2 ≤ b.2 then (b.1, b.2 - a.2) else (a.1, a.2 - b.2)

def mul (a b : SN) : SN := (a.1 ^^ b.1, a.2 * b.2)

def neg (a : SN) : SN := (!a.1, a.2)

/-- `⌈a/b⌉`. -/
def cdivS (a : SN) (b : ℕ) : SN := if a.1 then (true, a.2 / b) else (false, (a.2 + (b - 1)) / b)

def ofInt (z : ℤ) : SN := (decide (z < 0), z.natAbs)

@[simp] lemma val_pos (n : ℕ) : val (false, n) = n := rfl

@[simp] lemma val_neg' (n : ℕ) : val (true, n) = -(n : ℤ) := rfl

lemma val_add (a b : SN) : (add a b).val = a.val + b.val := by
  obtain ⟨s, m⟩ := a; obtain ⟨t, n⟩ := b
  cases s <;> cases t
  · show val (false, m + n) = _; simp [val]
  · show val (if m ≤ n then (true, n - m) else (false, m - n)) = _
    split_ifs with h
    · simp [val]; omega
    · simp [val]; omega
  · show val (if m ≤ n then (false, n - m) else (true, m - n)) = _
    split_ifs with h
    · simp [val]; omega
    · simp [val]; omega
  · show val (true, m + n) = _; simp [val]; ring

lemma val_mul (a b : SN) : (mul a b).val = a.val * b.val := by
  obtain ⟨s, m⟩ := a; obtain ⟨t, n⟩ := b
  cases s <;> cases t <;> simp [mul, val]

lemma val_neg (a : SN) : (neg a).val = -a.val := by
  obtain ⟨s, m⟩ := a; cases s <;> simp [neg, val]

lemma val_ofInt (z : ℤ) : (ofInt z).val = z := by
  unfold ofInt val
  split_ifs with h <;> simp at h <;> omega

lemma val_cdivS (a : SN) {b : ℕ} (hb : 0 < b) : (cdivS a b).val = MGF.cdiv a.val b := by
  obtain ⟨s, m⟩ := a
  unfold cdivS MGF.cdiv
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, val_pos]
    have h1 := Nat.div_add_mod (m + (b - 1)) b
    have h2 := Nat.mod_lt (m + (b - 1)) hb
    set c := (m + (b - 1)) / b
    set r := (m + (b - 1)) % b
    set bc := b * c with hbc
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have hq := (Int.ediv_emod_unique (a := -(m : ℤ)) (b := b) (r := (bc : ℤ) - m) (q := -(c : ℤ))
      hb').mpr ⟨by rw [hbc]; push_cast; ring, by omega, by omega⟩
    rw [hq.1, neg_neg]
  · simp only [↓reduceIte, val_neg', neg_neg]
    rw [Int.natCast_ediv]

end SN

open SN

/-- `chebV` on signed numbers. -/
def chebS (x : SN) (h : ℕ) : List (ℕ × ℕ) → ℕ → SN → SN → SN → SN
  | [], _, _, _, v => v
  | a :: rest, j, up, u, v =>
    chebS x h rest (j + 1) u (add (mul (false, 2) (mul x u)) (neg (mul (false, 2 ^ (2 * P)) up)))
      (add v (mul (true, a.1 * 2 ^ (P * (h - j))) u))

lemma chebS_val (x : SN) (h : ℕ) : ∀ (L : List (ℕ × ℕ)) (j : ℕ) (up u v : SN),
    (chebS x h L j up u v).val = chebV x.val h L j up.val u.val v.val
  | [], _, _, _, _ => rfl
  | a :: rest, j, up, u, v => by
    rw [chebS, chebV, chebS_val x h rest]
    congr 1
    · rw [val_add, val_mul, val_mul, val_neg, val_mul]; simp only [val_pos]; push_cast; ring
    · rw [val_add, val_mul]; simp only [val_neg']; push_cast; ring

/-- `vOf` on signed numbers. -/
def vOfS (x : SN) (cs : List (ℕ × ℕ)) : SN := chebS x cs.length cs 1 (false, 1) x (false, 0)

lemma vOfS_val (x : SN) (cs : List (ℕ × ℕ)) : (vOfS x cs).val = vOf x.val cs := by
  rw [vOfS, chebS_val]; rfl

/-- `addPows` on signed numbers. -/
def addPowsS (wt v : SN) : List SN → SN → List SN
  | [], _ => []
  | s :: rest, p => add s (mul wt p) :: addPowsS wt v rest (mul p v)

lemma addPowsS_val (wt v : SN) : ∀ (S : List SN) (p : SN),
    (addPowsS wt v S p).map val = addPows wt.val v.val (S.map val) p.val
  | [], _ => rfl
  | s :: rest, p => by
    rw [addPowsS, List.map_cons, List.map_cons, addPows, addPowsS_val wt v rest, val_add, val_mul,
      val_mul]

/-- `momLoop` on signed numbers. (The test, always true, makes the kernel evaluate the entries at
each step.) -/
def momLoopS (cs : List (ℕ × ℕ)) : List SN → List SN → List SN
  | [], S => S
  | x :: rest, S =>
    if (addPowsS (false, 2) (vOfS x cs) S (false, 1)).all (fun s ↦ s.2 == s.2) then
      momLoopS cs rest (addPowsS (false, 2) (vOfS x cs) S (false, 1))
    else momLoopS cs rest (addPowsS (false, 2) (vOfS x cs) S (false, 1))

lemma momLoopS_val (cs : List (ℕ × ℕ)) : ∀ (xs : List SN) (ys : List (ℤ × ℤ)) (S : List SN),
    ys.map Prod.fst = xs.map val → (momLoopS cs xs S).map val = momLoop cs ys (S.map val)
  | [], ys, S, h => by
    rw [List.map_nil, List.map_eq_nil_iff] at h; subst h; rfl
  | x :: rest, ys, S, h => by
    obtain ⟨y, ys', rfl⟩ : ∃ y ys', ys = y :: ys' := by
      cases ys with
      | nil => simp at h
      | cons y ys' => exact ⟨y, ys', rfl⟩
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [momLoopS, ite_self, momLoop, ite_self, momLoopS_val cs rest ys' _ h.2, addPowsS_val,
      vOfS_val, ← h.1]
    rfl

/-- `momS` on signed numbers. -/
def momSS (cs : List (ℕ × ℕ)) (xs : List SN) (K : ℕ) : List SN :=
  addPowsS (true, 1) (vOfS (true, one) cs)
    (addPowsS (true, 1) (vOfS (false, one) cs)
      (momLoopS cs xs (List.replicate (K + 1) (false, 0))) (false, 1)) (false, 1)

lemma momSS_val (cs : List (ℕ × ℕ)) (xs : List SN) (ys : List (ℤ × ℤ)) (K : ℕ)
    (h : ys.map Prod.fst = xs.map val) : (momSS cs xs K).map val = momS cs ys K := by
  rw [momSS, addPowsS_val, addPowsS_val, momLoopS_val cs xs ys _ h, vOfS_val, vOfS_val]
  simp [momS, val, List.map_replicate]

/-- `mainHi` on signed numbers. -/
def mainHiS (lam : SN) (n Q : ℕ) : List SN → ℕ → SN → ℕ → SN
  | [], _, _, _ => (false, 0)
  | s :: rest, m, pw, f => add (cdivS (mul (mul s pw) (false, one)) (n * f * 2 ^ (Q * m)))
      (mainHiS lam n Q rest (m + 1) (mul pw lam) (f * (m + 1)))

lemma mainHiS_val (lam : SN) {n Q : ℕ} (hn : 0 < n) : ∀ (S : List SN) (m : ℕ) (pw : SN) (f : ℕ),
    0 < f → (mainHiS lam n Q S m pw f).val = mainHi lam.val n Q (S.map val) m pw.val f
  | [], _, _, _, _ => rfl
  | s :: rest, m, pw, f, hf => by
    rw [mainHiS, List.map_cons, mainHi, val_add, val_cdivS _ (by positivity), val_mul, val_mul,
      mainHiS_val lam hn rest (m + 1) _ _ (by positivity), val_mul]
    rfl

/-- `gVal` on signed numbers. -/
def gValS (cs : List (ℕ × ℕ)) (K k : ℕ) (S : List SN) (err : ℕ) (lam : SN) : SN :=
  add (add (mainHiS lam (2 ^ k) (P * (cs.length + 2)) S 0 (false, 1) 1) (false, err))
    (false, remHi (mulHi P lam.2 (sumHi cs)) K)

lemma gValS_val (cs : List (ℕ × ℕ)) (K k : ℕ) (S : List SN) (err : ℕ) (lamZ : ℤ) :
    (gValS cs K k S err (ofInt lamZ)).val = gVal cs K k (S.map val) err lamZ := by
  rw [gValS, val_add, val_add, mainHiS_val _ (by positivity) _ _ _ _ one_pos, val_ofInt]
  simp only [val_pos]
  rfl

/-- The checks on the nodes for `k`: `xs` are the lower ends `x_i` of `nodesK`, and the widths are
at most `D`. (Checked once for each `k`.) -/
def nodeOk (tab : List (ℕ × ℕ)) (sv : ℕ × ℕ) (k D : ℕ) (xs : List SN) : Bool :=
  2 ≤ k && k - 2 < tab.length && sinOk (tab.getD (k - 2) (0, 0)) sv &&
    (nodesK tab sv k).map Prod.fst == xs.map val &&
    (nodesK tab sv k).all (fun e ↦ decide (e.2 - e.1 ≤ (D : ℤ)))

/-- **The checks for one prime**, with the nodes `xs` of `nodeOk`. -/
def gOkS (cs : List (ℕ × ℕ)) (K k D : ℕ) (xs : List SN) (lams : List (ℤ × ℤ)) : Bool :=
  K * cs.length < 2 ^ k && 2 * mulHi P (lmaxOf lams) (sumHi cs) ≤ (K + 2) * one &&
    mulHi P (lmaxOf lams) (sumHi cs) ≤ 2 ^ (P + nsq) &&
    (let S := momSS cs xs K
     let err := errHi cs D lams
     lams.all fun l ↦ decide ((gValS cs K k S err (ofInt l.1)).val ≤ l.2))

/-- **`g_p(λ)` from the moments**, with the checks on signed numbers. -/
theorem gM_leS {cs : List (ℕ × ℕ)} {K k D : ℕ} {tab : List (ℕ × ℕ)} {sv : ℕ × ℕ}
    {xs : List SN} {lams : List (ℤ × ℤ)} (htab : tabOk tab = true)
    (hhead : tab.headD (0, 0) = (0, 0)) (hnode : nodeOk tab sv k D xs = true)
    (hok : gOkS cs K k D xs lams = true) {b : ℕ → ℝ} (hb : CoeffMem cs b) {lamZ B : ℤ}
    (hl : (lamZ, B) ∈ lams) :
    1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (fz lamZ * Yb b cs.length θ) ≤ fz B := by
  simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hnode
  obtain ⟨⟨⟨⟨hk2, hktab⟩, hsv⟩, hxs⟩, hD⟩ := hnode
  simp only [gOkS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hKh, hX2⟩, hXP⟩, hB⟩ := hok
  have hB' := hB _ hl
  simp only at hB'
  rw [gValS_val, momSS_val cs xs _ K hxs] at hB'
  exact gM_le_of htab hhead hk2 hktab hsv hKh hX2 hXP hD hb hl hB'

end MertensNote.MGF
