/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.QRH.Num.SmallQ
import MertensNote.Numerics.PrimeTable.Table

/-!
# The primes `1000 ≤ p ≤ Y` of the QRH model, in bins

The bins are those of the table of primes (`PrimeTable.primeTable`: 502 bins from `999` to
`2·10^7`), merged in groups of consecutive bins (`mergeBy`), so that a pair may use fewer bins.
At each end `y` of a merged bin, `log y ∈ [ll, lh]` and `y^{1/8} ∈ [tl, th]` (`Edge.ok`), and the
pair carries upper bounds for `I(y; δ)` and `I(y; δ̄)` (checked once each). The sums over the primes
of a bin `(A, B]` of
* `a*_p ≤ F(p)/(1 + B^{-3/4})`, `F(y) = (log y) y^{-7/8} Ĩ(y)` (for `max X*`),
* `(a*_p)² p^{1/2} ≤ G(p)/(1 + B^{-3/4})²`, `G = ((log y) y^{-5/8} Ĩ(y))²` (for `σ̃*`),
* `(a*_p)² ≤ F(p)²/(1 + B^{-3/4})²` (for `v*_1`)
are bounded by the chords of the convex functions `F`, `G`, `F²` (`ConvexityQ`), which need only
the number and the sum of the primes of the bin (`Convexity.sum_le_chord`).
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.IEval
  MertensNote.PrimeTable Finset

/-! ### Merged bins -/

/-- The bins `L`, merged into one. -/
def mergeAll (L : List PBin) : PBin :=
  ⟨(L.headD ⟨0, 0, 0, 0⟩).A, (L.getLastD ⟨0, 0, 0, 0⟩).B, (L.map (·.cnt)).sum, (L.map (·.sum)).sum⟩

/-- The table cut into groups of the given sizes, each group merged. -/
def mergeBy : List ℕ → List PBin → List PBin
  | [], _ => []
  | g :: gs, L => mergeAll (L.take g) :: mergeBy gs (L.drop g)

/-- The facts that a list of chained, checked bins gives for its merge. -/
theorem mergeAll_spec : ∀ (L : List PBin), L ≠ [] → chained L = true → L.all PBin.ok = true →
    (L.headD ⟨0, 0, 0, 0⟩).A < (L.getLastD ⟨0, 0, 0, 0⟩).B ∧
      ((Ioc (mergeAll L).A (mergeAll L).B).filter Nat.Prime).card = (mergeAll L).cnt ∧
      ∑ p ∈ (Ioc (mergeAll L).A (mergeAll L).B).filter Nat.Prime, p = (mergeAll L).sum
  | [], h, _, _ => absurd rfl h
  | [b], _, _, hok => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hok
    have hb := PBin.spec hok
    have hAB : b.A < b.B := by
      simp only [PBin.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := hok; exact h
    have hl : List.getLastD [b] ⟨0, 0, 0, 0⟩ = b := rfl
    simp only [mergeAll, List.headD_cons, hl, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    exact ⟨hAB, hb⟩
  | b :: c :: rest, _, hch, hok => by
    simp only [chained, Bool.and_eq_true, beq_iff_eq] at hch
    obtain ⟨hbc, hch'⟩ := hch
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hb, hok'⟩ := hok
    have ih := mergeAll_spec (c :: rest) (List.cons_ne_nil _ _) hch' (by simpa using hok')
    have hbs := PBin.spec hb
    have hAB : b.A < b.B := by
      have hb' := hb
      simp only [PBin.ok, Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := hb'; exact h
    have hlast : (List.getLastD (b :: c :: rest) ⟨0, 0, 0, 0⟩) =
        (List.getLastD (c :: rest) ⟨0, 0, 0, 0⟩) := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    have hm : mergeAll (b :: c :: rest) = ⟨b.A, (mergeAll (c :: rest)).B,
        b.cnt + (mergeAll (c :: rest)).cnt, b.sum + (mergeAll (c :: rest)).sum⟩ := by
      simp only [mergeAll, List.headD_cons, hlast, List.map_cons, List.sum_cons]
    have hmA : (mergeAll (c :: rest)).A = c.A := by simp [mergeAll]
    obtain ⟨hlt, hcnt, hsum⟩ := ih
    simp only [List.headD_cons] at hlt
    rw [hlast]
    have hBl : b.B < (mergeAll (c :: rest)).B := by
      have : (mergeAll (c :: rest)).B = (List.getLastD (c :: rest) ⟨0, 0, 0, 0⟩).B := rfl
      rw [this, hbc]; exact hlt
    have hunion : (Ioc b.A (mergeAll (c :: rest)).B).filter Nat.Prime =
        (Ioc b.A b.B).filter Nat.Prime ∪ (Ioc b.B (mergeAll (c :: rest)).B).filter Nat.Prime := by
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc hAB.le hBl.le]
    have hdisj : Disjoint ((Ioc b.A b.B).filter Nat.Prime)
        ((Ioc b.B (mergeAll (c :: rest)).B).filter Nat.Prime) :=
      disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
    rw [hm, hmA] at *
    rw [hmA] at hcnt hsum
    rw [← hbc] at hcnt hsum
    refine ⟨by simp only [List.headD_cons]; exact hAB.trans hBl, ?_, ?_⟩
    · simp only
      rw [hunion, card_union_of_disjoint hdisj, hbs.1, hcnt]
    · simp only
      rw [hunion, sum_union hdisj, hbs.2, hsum]

lemma chained_tail {b : PBin} {L : List PBin} (h : chained (b :: L) = true) : chained L = true := by
  cases L with
  | nil => rfl
  | cons c rest => simp only [chained, Bool.and_eq_true] at h; exact h.2

lemma chained_take : ∀ (L : List PBin) (g : ℕ), chained L = true → chained (L.take g) = true
  | [], _, _ => by simp [chained]
  | [b], g, _ => by cases g <;> simp [chained]
  | b :: c :: rest, 0, _ => by simp [chained]
  | b :: c :: rest, g + 1, h => by
    have ih := chained_take (c :: rest) g (chained_tail h)
    simp only [chained, Bool.and_eq_true, beq_iff_eq] at h
    cases g with
    | zero => simp [chained]
    | succ g =>
      simp only [List.take_succ_cons] at ih ⊢
      simp only [chained, Bool.and_eq_true, beq_iff_eq]
      exact ⟨h.1, ih⟩

lemma chained_drop : ∀ (L : List PBin) (g : ℕ), chained L = true → chained (L.drop g) = true
  | [], _, _ => by simp [chained]
  | _, 0, h => by simpa using h
  | _ :: rest, g + 1, h => by simpa using chained_drop rest g (chained_tail h)

/-- At a cut of a chained list, the last end before it is the first end after it. -/
lemma chained_cut : ∀ (L : List PBin) (g : ℕ), chained L = true → 1 ≤ g → g < L.length →
    ((L.take g).getLastD ⟨0, 0, 0, 0⟩).B = ((L.drop g).headD ⟨0, 0, 0, 0⟩).A
  | [], _, _, _, h => by simp at h
  | [b], g, _, h1, h2 => by simp at h2; omega
  | b :: c :: rest, g + 1, h, _, h2 => by
    simp only [chained, Bool.and_eq_true, beq_iff_eq] at h
    cases g with
    | zero => simp [h.1]
    | succ g =>
      have ih := chained_cut (c :: rest) (g + 1) h.2 (by omega) (by simp at h2 ⊢; omega)
      rw [List.take_succ_cons, List.drop_succ_cons]
      rw [List.take_succ_cons] at ih
      rw [← ih]
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]

lemma all_take {L : List PBin} (h : L.all PBin.ok = true) (g : ℕ) : (L.take g).all PBin.ok = true := by
  rw [List.all_eq_true] at h ⊢; exact fun b hb ↦ h b (List.mem_of_mem_take hb)

lemma all_drop {L : List PBin} (h : L.all PBin.ok = true) (g : ℕ) : (L.drop g).all PBin.ok = true := by
  rw [List.all_eq_true] at h ⊢; exact fun b hb ↦ h b (List.mem_of_mem_drop hb)

lemma getLastD_drop {α : Type*} : ∀ (X : List α) (g : ℕ), g < X.length → ∀ d : α,
    (X.drop g).getLastD d = X.getLastD d
  | [], _, h, _ => by simp at h
  | _, 0, _, _ => rfl
  | [x], g + 1, h, _ => by simp at h
  | x :: y :: X', g + 1, h, d => by
    rw [List.drop_succ_cons, getLastD_drop (y :: X') g (by simp at h ⊢; omega) d]
    simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]

/-- **The merged bins**: each has the number and the sum of its primes. -/
theorem mergeBy_spec : ∀ (gs : List ℕ) (L : List PBin), chained L = true → L.all PBin.ok = true →
    (∀ g ∈ gs, 1 ≤ g) → gs.sum ≤ L.length → ∀ m ∈ mergeBy gs L, m.A < m.B ∧
      ((Ioc m.A m.B).filter Nat.Prime).card = m.cnt ∧ ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, p = m.sum
  | [], _, _, _, _, _ => fun m hm ↦ by simp [mergeBy] at hm
  | g :: gs, L, hch, hok, hg, hlen => fun m hm ↦ by
    simp only [mergeBy, List.mem_cons] at hm
    have hg1 : 1 ≤ g := hg g (List.mem_cons_self ..)
    simp only [List.sum_cons] at hlen
    rcases hm with rfl | hm
    · have hne : L.take g ≠ [] := by
        intro h0; rw [List.take_eq_nil_iff] at h0; rcases h0 with h0 | h0 <;> [omega; (subst h0; simp at hlen; omega)]
      obtain ⟨hlt, h2⟩ := mergeAll_spec (L.take g) hne (chained_take L g hch) (all_take hok g)
      exact ⟨hlt, h2⟩
    · exact mergeBy_spec gs (L.drop g) (chained_drop L g hch) (all_drop hok g)
        (fun g' hg' ↦ hg g' (List.mem_cons_of_mem _ hg')) (by simp; omega) m hm

/-- The merged bins are chained, start where `L` starts and end at the end of its first `Σ gs` bins. -/
theorem mergeBy_chain : ∀ (gs : List ℕ) (L : List PBin), chained L = true →
    (∀ g ∈ gs, 1 ≤ g) → gs.sum ≤ L.length → gs ≠ [] →
    chained (mergeBy gs L) = true ∧
      ((mergeBy gs L).headD ⟨0, 0, 0, 0⟩).A = (L.headD ⟨0, 0, 0, 0⟩).A ∧
      ((mergeBy gs L).getLastD ⟨0, 0, 0, 0⟩).B = ((L.take gs.sum).getLastD ⟨0, 0, 0, 0⟩).B
  | [], _, _, _, _, h => absurd rfl h
  | [g], L, _, hg, hlen, _ => by
    simp only [mergeBy, List.sum_cons, List.sum_nil, add_zero]
    refine ⟨rfl, ?_, rfl⟩
    have hg1 : 1 ≤ g := hg g (List.mem_cons_self ..)
    cases L with
    | nil => simp at hlen; omega
    | cons b rest => cases g with
      | zero => omega
      | succ g => simp [mergeAll]
  | g :: g' :: gs, L, hch, hg, hlen, _ => by
    have hg1 : 1 ≤ g := hg g (List.mem_cons_self ..)
    have hg' : ∀ x ∈ g' :: gs, 1 ≤ x := fun x hx ↦ hg x (List.mem_cons_of_mem _ hx)
    have hlen' : (g' :: gs).sum ≤ (L.drop g).length := by simp at hlen ⊢; omega
    obtain ⟨ihc, ihh, ihl⟩ := mergeBy_chain (g' :: gs) (L.drop g) (chained_drop L g hch) hg' hlen'
      (List.cons_ne_nil _ _)
    have hgL : g < L.length := by
      have : 1 ≤ g' := hg' g' (List.mem_cons_self ..)
      simp at hlen; omega
    have hcut := chained_cut L g hch hg1 hgL
    have e : mergeBy (g :: g' :: gs) L = mergeAll (L.take g) :: mergeBy (g' :: gs) (L.drop g) := rfl
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · -- chained
      have hne : mergeBy (g' :: gs) (L.drop g) ≠ [] := by simp [mergeBy]
      obtain ⟨m, ms, hms⟩ := List.exists_cons_of_ne_nil hne
      rw [hms] at ihc ihh ⊢
      simp only [chained, Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, ihc⟩
      simp only [List.headD_cons] at ihh
      rw [ihh, ← hcut]
      rfl
    · cases L with
      | nil => simp at hgL
      | cons b rest => cases g with
        | zero => omega
        | succ g => simp [mergeAll]
    · have hne : mergeBy (g' :: gs) (L.drop g) ≠ [] := by simp [mergeBy]
      obtain ⟨m, ms, hms⟩ := List.exists_cons_of_ne_nil hne
      rw [hms] at ihl
      rw [hms]
      have e2 : List.getLastD (mergeAll (L.take g) :: m :: ms) ⟨0, 0, 0, 0⟩ =
          List.getLastD (m :: ms) ⟨0, 0, 0, 0⟩ := by
        simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
      rw [e2, ihl]
      have ht : List.take (g' :: gs).sum (List.drop g L) =
          List.drop g (List.take (g + (g' :: gs).sum) L) := by
        rw [List.drop_take]; congr 1; omega
      rw [ht, getLastD_drop]
      · simp only [List.sum_cons]
      · simp only [List.length_take, List.sum_cons] at hlen ⊢
        have : 1 ≤ g' := hg' g' (List.mem_cons_self ..)
        omega

/-! ### The ends of the bins -/

/-- An end `y`, with `log y ∈ [ll, lh]/2^64` and `y^{1/8} ∈ [tl, th]/2^64`. -/
structure Edge where
  y : ℕ
  ll : ℕ
  lh : ℕ
  tl : ℕ
  th : ℕ
  deriving Repr, Inhabited

/-- `log y ∈ [ll, lh]/2^64` for an integer `y`, checked by exponentials by squaring (which keep
their relative precision for large `y`). -/
def logOkI (y ll lh : ℕ) : Bool := logGe (y * 2 ^ P) ll && logLe (y * 2 ^ P) lh

lemma logOkI_spec {y ll lh : ℕ} (hy : 0 < y) (h : logOkI y ll lh = true) :
    fx P ll ≤ Real.log y ∧ Real.log y ≤ fx P lh := by
  simp only [logOkI, Bool.and_eq_true] at h
  have h1 := logGe_spec h.1
  have h2 := logLe_spec h.2
  have e : fx P (y * 2 ^ P) = y := by rw [fx_mul_nat, fx_two_pow, mul_one]
  rw [e, fz_natCast] at h1 h2
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  constructor
  · rw [Real.le_log_iff_exp_le hy']; exact h1
  · rw [Real.log_le_iff_le_exp hy']; exact h2

namespace Edge

variable (e : Edge)

def ok : Bool :=
  2 ≤ e.y && logOkI e.y e.ll e.lh && rootOk e.y e.tl e.th && 0 < powLo e.tl 7 && 0 < powLo e.tl 5

/-- `y^{-7/8} ≤ r78`, `y^{-5/8} ≤ r58`, `1/(1 + y^{-3/4}) ≤ fac`. -/
def r78 : ℕ := divHi P (2 ^ P) (powLo e.tl 7)
def r58 : ℕ := divHi P (2 ^ P) (powLo e.tl 5)
def fac : ℕ := divHi P (IEval.powHi P e.th 6) (IEval.powHi P e.th 6 + 2 ^ P)

/-- `F(y) ≤ FH`, `(log y) y^{-5/8} Ĩ(y) ≤ HH`, from `Ĩ(y) ≤ IsH`. -/
def FH (IsH : ℕ) : ℕ := mulHi P e.lh (mulHi P IsH e.r78)
def HH (IsH : ℕ) : ℕ := mulHi P e.lh (mulHi P IsH e.r58)

variable {e}

lemma ok_spec (h : e.ok = true) : 2 ≤ e.y ∧ logOkI e.y e.ll e.lh = true ∧
    rootOk e.y e.tl e.th = true ∧ 0 < powLo e.tl 7 ∧ 0 < powLo e.tl 5 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

lemma log_mem (h : e.ok = true) : fx P e.ll ≤ Real.log e.y ∧ Real.log e.y ≤ fx P e.lh :=
  logOkI_spec (by have := (ok_spec h).1; omega) (ok_spec h).2.1

lemma y_pos (h : e.ok = true) : (0 : ℝ) < e.y := by
  have := (ok_spec h).1; exact_mod_cast (by omega : 0 < e.y)

/-- `y^{-a/8} ≤ 1/tl^a`. -/
lemma rpow_neg_le (h : e.ok = true) {a : ℕ} (ha : 0 < powLo e.tl a) :
    (e.y : ℝ) ^ (-(a / 8 : ℝ)) ≤ fx P (divHi P (2 ^ P) (powLo e.tl a)) := by
  have hy := y_pos h
  have ht := root_mem (ok_spec h).2.2.1
  have hpow := pow_mem ht a
  have e1 : (e.y : ℝ) ^ (-(a / 8 : ℝ)) = 1 / ((e.y : ℝ) ^ (1 / 8 : ℝ)) ^ a := by
    rw [Real.rpow_neg hy.le, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, one_div]
    congr 2; ring
  rw [e1]
  exact le_divHi ha zero_le_one (fx_two_pow P).ge hpow.1

lemma r78_le (h : e.ok = true) : (e.y : ℝ) ^ (-(7 / 8) : ℝ) ≤ fx P e.r78 := by
  have := rpow_neg_le h (ok_spec h).2.2.2.1; norm_num at this ⊢; exact this

lemma r58_le (h : e.ok = true) : (e.y : ℝ) ^ (-(5 / 8) : ℝ) ≤ fx P e.r58 := by
  have := rpow_neg_le h (ok_spec h).2.2.2.2; norm_num at this ⊢; exact this

lemma fac_le (h : e.ok = true) : 1 / (1 + (e.y : ℝ) ^ (-(3 / 4) : ℝ)) ≤ fx P e.fac := by
  have hy := y_pos h
  have ht := root_mem (ok_spec h).2.2.1
  have hpow := (pow_mem ht 6).2
  set t := (e.y : ℝ) ^ (1 / 8 : ℝ)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hy _
  have e1 : (e.y : ℝ) ^ (-(3 / 4) : ℝ) = 1 / t ^ 6 := by
    rw [Real.rpow_neg hy.le, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, one_div]; norm_num
  have e2 : 1 / (1 + 1 / t ^ 6) = t ^ 6 / (t ^ 6 + 1) := by field_simp
  rw [e1, e2]
  set X := IEval.powHi P e.th 6
  have hX : t ^ 6 ≤ fx P X := hpow
  have hmono : t ^ 6 / (t ^ 6 + 1) ≤ fx P X / (fx P X + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith [pow_pos ht0 6])]
    nlinarith
  refine hmono.trans ?_
  have hd : fx P (X + 2 ^ P) = fx P X + 1 := by rw [fx_add, fx_two_pow]
  unfold fac
  have hpos : 0 < X + 2 ^ P := by positivity
  rw [← hd]
  exact le_divHi hpos (fx_nonneg _ _) le_rfl le_rfl

lemma FQ_le (h : e.ok = true) {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hyN : (e.y : ℝ) ≤ N) {IsH : ℕ}
    (hI : Isum N δ e.y ≤ fx P IsH) : FQ N δ e.y ≤ fx P (e.FH IsH) := by
  have hy := y_pos h
  have hy1 : (1 : ℝ) ≤ e.y := by have := (ok_spec h).1; exact_mod_cast (by omega : 1 ≤ e.y)
  have hl := log_mem h
  have hI0 := Isum_nonneg hN hδ hy hyN
  have hr := r78_le h
  unfold FQ logPowA FH
  rw [mul_assoc, mul_comm ((e.y : ℝ) ^ (-(7 / 8) : ℝ))]
  exact le_mulHi (Real.log_nonneg hy1) (mul_nonneg hI0 (Real.rpow_nonneg hy.le _)) hl.2
    (le_mulHi hI0 (Real.rpow_nonneg hy.le _) hI hr)

lemma HQ_le (h : e.ok = true) {N δ : ℝ} (hN : 1 < N) (hδ : 0 < δ) (hyN : (e.y : ℝ) ≤ N) {IsH : ℕ}
    (hI : Isum N δ e.y ≤ fx P IsH) : HQ N δ e.y ≤ fx P (e.HH IsH) := by
  have hy := y_pos h
  have hy1 : (1 : ℝ) ≤ e.y := by have := (ok_spec h).1; exact_mod_cast (by omega : 1 ≤ e.y)
  have hl := log_mem h
  have hI0 := Isum_nonneg hN hδ hy hyN
  have hr := r58_le h
  unfold HQ logPowA HH
  rw [mul_assoc, mul_comm ((e.y : ℝ) ^ (-(5 / 8) : ℝ))]
  exact le_mulHi (Real.log_nonneg hy1) (mul_nonneg hI0 (Real.rpow_nonneg hy.le _)) hl.2
    (le_mulHi hI0 (Real.rpow_nonneg hy.le _) hI hr)

end Edge

/-! ### One bin -/

/-- The chord bound `((cB - Σ) f_A + (Σ - cA) f_B)/(B - A)`, rounded up. -/
def chordHi (cnt sm A B fA fB : ℕ) : ℕ :=
  ((cnt * B - sm) * fA + (sm - cnt * A) * fB + (B - A - 1)) / (B - A)

lemma chord_le_chordHi {cnt sm A B fA fB : ℕ} {s : Finset ℕ} (hAB : A < B)
    (hs : ∀ p ∈ s, A < p ∧ p ≤ B) (hc : s.card = cnt) (hsum : ∑ p ∈ s, p = sm)
    {xA xB : ℝ} (hA : xA ≤ fx P fA) (hB : xB ≤ fx P fB) :
    ((s.card * (B : ℝ) - ∑ p ∈ s, (p : ℝ)) * xA + (∑ p ∈ s, (p : ℝ) - s.card * A) * xB) /
      ((B : ℝ) - A) ≤ fx P (chordHi cnt sm A B fA fB) := by
  have h1 : sm ≤ cnt * B := by
    rw [← hsum, ← hc, card_eq_sum_ones, sum_mul, one_mul]
    exact sum_le_sum fun p hp ↦ (hs p hp).2
  have h2 : cnt * A ≤ sm := by
    rw [← hsum, ← hc, card_eq_sum_ones, sum_mul, one_mul]
    exact sum_le_sum fun p hp ↦ (hs p hp).1.le
  have e1 : (s.card : ℝ) * B - ∑ p ∈ s, (p : ℝ) = ((cnt * B - sm : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1, ← hc, ← hsum]; push_cast; ring
  have e2 : ∑ p ∈ s, (p : ℝ) - s.card * A = ((sm - cnt * A : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2, ← hc, ← hsum]; push_cast; ring
  have hBA : ((B : ℝ) - A) = ((B - A : ℕ) : ℝ) := by rw [Nat.cast_sub hAB.le]
  rw [e1, e2, hBA]
  have hBA0 : (0 : ℝ) < ((B - A : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - A)
  calc (((cnt * B - sm : ℕ) : ℝ) * xA + ((sm - cnt * A : ℕ) : ℝ) * xB) / ((B - A : ℕ) : ℝ)
      ≤ (((cnt * B - sm : ℕ) : ℝ) * fx P fA + ((sm - cnt * A : ℕ) : ℝ) * fx P fB) /
          ((B - A : ℕ) : ℝ) := by gcongr
    _ = fx P ((cnt * B - sm) * fA + (sm - cnt * A) * fB) / ((B - A : ℕ) : ℝ) := by
        unfold fx; push_cast; ring
    _ ≤ fx P (chordHi cnt sm A B fA fB) := by
        unfold chordHi fx
        rw [div_div, mul_comm (2 ^ P : ℝ), ← div_div]
        gcongr
        exact div_le_ceilDiv _ _ (by omega)

/-- `a*_p = F(p)/(1 + p^{-3/4})` and `a*_p p^{1/4} = H(p)/(1 + p^{-3/4})`, `H(y) = (log y) y^{-5/8} Ĩ(y)`. -/
lemma coeffAQ_prime_eq {N δ : ℝ} {p : ℕ} (hp : p.Prime) :
    coeffAQ N δ p = FQ N δ p * (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) ∧
      coeffAQ N δ p * (p : ℝ) ^ (1 / 4 : ℝ) = HQ N δ p * (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e := coeffAQ_prime_pow (N := N) (δ := δ) hp (j := 1) le_rfl
  rw [pow_one] at e
  have hw : wq (p : ℝ) = (p : ℝ) ^ (-(7 / 8) : ℝ) * (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) := by
    unfold wq
    have h78 : (p : ℝ) ^ (7 / 8 : ℝ) = (p : ℝ) ^ (1 / 8 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp0]; norm_num
    have hm78 : (p : ℝ) ^ (-(7 / 8) : ℝ) = 1 / (p : ℝ) ^ (7 / 8 : ℝ) := by
      rw [Real.rpow_neg hp0.le, one_div]
    have hm34 : (p : ℝ) ^ (-(3 / 4) : ℝ) = 1 / (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.rpow_neg hp0.le, one_div]
    have h18 : (p : ℝ) ^ (1 / 8 : ℝ) = (p : ℝ) ^ (7 / 8 : ℝ) / (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [h78]; field_simp
    have hpos1 := Real.rpow_pos_of_pos hp0 (7 / 8 : ℝ)
    have hpos2 := Real.rpow_pos_of_pos hp0 (3 / 4 : ℝ)
    rw [hm78, hm34, h18]
    field_simp
  have h58 : (p : ℝ) ^ (-(7 / 8) : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (-(5 / 8) : ℝ) := by
    rw [← Real.rpow_add hp0]; norm_num
  rw [e, hw]
  unfold FQ HQ logPowA Isum
  constructor
  · ring
  · calc Real.log p * (weightI N δ p + weightI N (δ + 3 / 4) p) *
          ((p : ℝ) ^ (-(7 / 8) : ℝ) * (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ)))) * (p : ℝ) ^ (1 / 4 : ℝ)
        = Real.log p * ((p : ℝ) ^ (-(7 / 8) : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) *
            (weightI N δ p + weightI N (δ + 3 / 4) p) * (1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ))) := by
          ring
      _ = _ := by rw [h58]

/-- The facts on one merged bin `(A, B]` that the bounds use. -/
structure BinFacts (N δ : ℝ) (m : PBin) (eA eB : Edge) (IA IB : ℕ) : Prop where
  hAB : m.A < m.B
  hcnt : ((Ioc m.A m.B).filter Nat.Prime).card = m.cnt
  hsum : ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, p = m.sum
  heA : eA.ok = true
  heB : eB.ok = true
  hA : eA.y = m.A
  hB : eB.y = m.B
  hBN : (m.B : ℝ) < N
  hlA : 3 ≤ Real.log m.A
  hIA : Isum N δ m.A ≤ fx P IA
  hIB : Isum N δ m.B ≤ fx P IB

section OneBin

variable {N δ : ℝ} {m : PBin} {eA eB : Edge} {IA IB : ℕ}

lemma mem_bin (m : PBin) :
    ∀ p ∈ (Ioc m.A m.B).filter Nat.Prime, (p : ℝ) ∈ Set.Icc (m.A : ℝ) m.B ∧ m.A < p ∧ p ≤ m.B :=
  fun p hp ↦ by
    rw [mem_filter, mem_Ioc] at hp
    exact ⟨⟨by exact_mod_cast hp.1.1.le, by exact_mod_cast hp.1.2⟩, hp.1.1, hp.1.2⟩

lemma BinFacts.A_gt_one (hf : BinFacts N δ m eA eB IA IB) : (1 : ℝ) < m.A := by
  have h := hf.hlA
  by_contra hc
  have : Real.log m.A ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (not_lt.mp hc)
  linarith

/-- The factor `1/(1 + p^{-3/4}) ≤ 1/(1 + B^{-3/4}) ≤ fac` for `p` in the bin. -/
lemma BinFacts.fac_le (hf : BinFacts N δ m eA eB IA IB) {p : ℕ} (hp0 : (0 : ℝ) < p)
    (hpB : (p : ℝ) ≤ m.B) :
    0 ≤ 1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ)) ∧ 1 / (1 + (p : ℝ) ^ (-(3 / 4) : ℝ)) ≤ fx P eB.fac := by
  refine ⟨by positivity, ?_⟩
  refine le_trans ?_ (hf.hB ▸ Edge.fac_le hf.heB)
  apply one_div_le_one_div_of_le (by positivity)
  have := Real.rpow_le_rpow_of_nonpos hp0 hpB (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
  linarith

/-- **One bin, `max X*`**: `∑_{p ∈ (A, B]} a*_p ≤ fac_B · chord(F)`. -/
theorem bin_S_le (hN : 1 < N) (hδ : 0 < δ) (hf : BinFacts N δ m eA eB IA IB) :
    ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, coeffAQ N δ p ≤
      fx P (mulHi P eB.fac (chordHi m.cnt m.sum m.A m.B (eA.FH IA) (eB.FH IB))) := by
  have hA1 := hf.A_gt_one
  have hBN := hf.hBN
  have hconv := convexOn_FQ hN hδ hA1 hf.hlA hBN
  have hAB : (m.A : ℝ) < m.B := by exact_mod_cast hf.hAB
  have hmem := mem_bin m
  have hFA : FQ N δ m.A ≤ fx P (eA.FH IA) := by
    have := Edge.FQ_le hf.heA hN hδ (by rw [hf.hA]; linarith) (by rw [hf.hA]; exact hf.hIA)
    rwa [hf.hA] at this
  have hFB : FQ N δ m.B ≤ fx P (eB.FH IB) := by
    have := Edge.FQ_le hf.heB hN hδ (by rw [hf.hB]; linarith) (by rw [hf.hB]; exact hf.hIB)
    rwa [hf.hB] at this
  have hch := Convexity.sum_le_chord hconv hAB _ fun p hp ↦ (hmem p hp).1
  have hch' := hch.trans (chord_le_chordHi hf.hAB (fun p hp ↦ ⟨(hmem p hp).2.1, (hmem p hp).2.2⟩)
    hf.hcnt hf.hsum hFA hFB)
  have hsum0 : 0 ≤ ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, FQ N δ p :=
    sum_nonneg fun p hp ↦ FQ_nonneg hN hδ (by linarith [(hmem p hp).1.1])
      (by linarith [(hmem p hp).1.2])
  calc ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, coeffAQ N δ p
      ≤ ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, FQ N δ p * fx P eB.fac := by
        refine sum_le_sum fun p hp ↦ ?_
        have hpp := (mem_filter.mp hp).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        rw [(coeffAQ_prime_eq hpp).1]
        exact mul_le_mul_of_nonneg_left (hf.fac_le hp0 (hmem p hp).1.2).2
          (FQ_nonneg hN hδ (by linarith [(hmem p hp).1.1]) (by linarith [(hmem p hp).1.2]))
    _ = fx P eB.fac * ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, FQ N δ p := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ fx P eB.fac * fx P (chordHi m.cnt m.sum m.A m.B (eA.FH IA) (eB.FH IB)) :=
        mul_le_mul_of_nonneg_left hch' (fx_nonneg _ _)
    _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl

/-- `x² ≤ fx (mulHi a a)` from `0 ≤ x ≤ fx a`. -/
lemma sq_le_mulHi {x : ℝ} {a : ℕ} (h0 : 0 ≤ x) (h : x ≤ fx P a) : x ^ 2 ≤ fx P (mulHi P a a) := by
  rw [sq]; exact le_mulHi h0 h0 h h

/-- The two squared bounds of a bin, for `σ̃*` (`H²`, `sq = true`) and `v*_1` (`F²`). -/
theorem bin_sq_le (hN : 1 < N) (hδ : 0 < δ) (hf : BinFacts N δ m eA eB IA IB) :
    ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤
      fx P (mulHi P (mulHi P eB.fac eB.fac) (chordHi m.cnt m.sum m.A m.B
        (mulHi P (eA.HH IA) (eA.HH IA)) (mulHi P (eB.HH IB) (eB.HH IB)))) ∧
    ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, coeffAQ N δ p ^ 2 ≤
      fx P (mulHi P (mulHi P eB.fac eB.fac) (chordHi m.cnt m.sum m.A m.B
        (mulHi P (eA.FH IA) (eA.FH IA)) (mulHi P (eB.FH IB) (eB.FH IB)))) := by
  have hA1 := hf.A_gt_one
  have hBN := hf.hBN
  have hAB : (m.A : ℝ) < m.B := by exact_mod_cast hf.hAB
  have hmem := mem_bin m
  have hfac0 : 0 ≤ fx P eB.fac := fx_nonneg _ _
  have hfac2 : fx P eB.fac ^ 2 ≤ fx P (mulHi P eB.fac eB.fac) := sq_le_mulHi hfac0 le_rfl
  have hA0 : (0 : ℝ) < m.A := by linarith
  have hyA : ((eA.y : ℕ) : ℝ) ≤ N := by rw [hf.hA]; linarith
  have hyB : ((eB.y : ℕ) : ℝ) ≤ N := by rw [hf.hB]; linarith
  -- pointwise: `(a*_p)^2 p^{1/2} ≤ H(p)^2 fac^2`, `(a*_p)^2 ≤ F(p)^2 fac^2`
  have hpt : ∀ p ∈ (Ioc m.A m.B).filter Nat.Prime,
      coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ HQ N δ p ^ 2 * fx P eB.fac ^ 2 ∧
      coeffAQ N δ p ^ 2 ≤ FQ N δ p ^ 2 * fx P eB.fac ^ 2 := by
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    obtain ⟨hc0, hc⟩ := hf.fac_le hp0 (hmem p hp).1.2
    obtain ⟨e1, e2⟩ := coeffAQ_prime_eq (N := N) (δ := δ) hpp
    have hp1 : (1 : ℝ) ≤ p := by linarith [(hmem p hp).1.1]
    have hpN : (p : ℝ) ≤ N := by linarith [(hmem p hp).1.2]
    have hH0 : 0 ≤ HQ N δ p := mul_nonneg (logPowA_nonneg _ hp1) (Isum_nonneg hN hδ hp0 hpN)
    have hF0 : 0 ≤ FQ N δ p := FQ_nonneg hN hδ hp1 hpN
    constructor
    · have e3 : coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) = (coeffAQ N δ p * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hp0.le]; norm_num
      rw [e3, e2, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc 2) (sq_nonneg _)
    · rw [e1, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc 2) (sq_nonneg _)
  have hHA : HQ N δ m.A ^ 2 ≤ fx P (mulHi P (eA.HH IA) (eA.HH IA)) := by
    have := Edge.HQ_le hf.heA hN hδ hyA (by rw [hf.hA]; exact hf.hIA)
    rw [hf.hA] at this
    exact sq_le_mulHi (mul_nonneg (logPowA_nonneg _ (by linarith))
      (Isum_nonneg hN hδ hA0 (by linarith))) this
  have hHB : HQ N δ m.B ^ 2 ≤ fx P (mulHi P (eB.HH IB) (eB.HH IB)) := by
    have := Edge.HQ_le hf.heB hN hδ hyB (by rw [hf.hB]; exact hf.hIB)
    rw [hf.hB] at this
    exact sq_le_mulHi (mul_nonneg (logPowA_nonneg _ (by linarith))
      (Isum_nonneg hN hδ (by linarith) hBN.le)) this
  have hFA : FQ N δ m.A ^ 2 ≤ fx P (mulHi P (eA.FH IA) (eA.FH IA)) := by
    have := Edge.FQ_le hf.heA hN hδ hyA (by rw [hf.hA]; exact hf.hIA)
    rw [hf.hA] at this
    exact sq_le_mulHi (FQ_nonneg hN hδ (by linarith) (by linarith)) this
  have hFB : FQ N δ m.B ^ 2 ≤ fx P (mulHi P (eB.FH IB) (eB.FH IB)) := by
    have := Edge.FQ_le hf.heB hN hδ hyB (by rw [hf.hB]; exact hf.hIB)
    rw [hf.hB] at this
    exact sq_le_mulHi (FQ_nonneg hN hδ (by linarith) hBN.le) this
  have hmem2 : ∀ p ∈ (Ioc m.A m.B).filter Nat.Prime, m.A < p ∧ p ≤ m.B :=
    fun p hp ↦ ⟨(hmem p hp).2.1, (hmem p hp).2.2⟩
  have chH := (Convexity.sum_le_chord (convexOn_HQ_sq hN hδ hA1 hf.hlA hBN) hAB _
    fun p hp ↦ (hmem p hp).1).trans (chord_le_chordHi hf.hAB hmem2 hf.hcnt hf.hsum hHA hHB)
  have chF := (Convexity.sum_le_chord (convexOn_FQ_sq hN hδ hA1 hf.hlA hBN) hAB _
    fun p hp ↦ (hmem p hp).1).trans (chord_le_chordHi hf.hAB hmem2 hf.hcnt hf.hsum hFA hFB)
  constructor
  · calc ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, coeffAQ N δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ)
        ≤ ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, HQ N δ p ^ 2 * fx P eB.fac ^ 2 :=
          sum_le_sum fun p hp ↦ (hpt p hp).1
      _ = fx P eB.fac ^ 2 * ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, HQ N δ p ^ 2 := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ fx P (mulHi P eB.fac eB.fac) * fx P (chordHi m.cnt m.sum m.A m.B
            (mulHi P (eA.HH IA) (eA.HH IA)) (mulHi P (eB.HH IB) (eB.HH IB))) :=
          mul_le_mul hfac2 chH (sum_nonneg fun _ _ ↦ sq_nonneg _) (fx_nonneg _ _)
      _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl
  · calc ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, coeffAQ N δ p ^ 2
        ≤ ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, FQ N δ p ^ 2 * fx P eB.fac ^ 2 :=
          sum_le_sum fun p hp ↦ (hpt p hp).2
      _ = fx P eB.fac ^ 2 * ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, FQ N δ p ^ 2 := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ fx P (mulHi P eB.fac eB.fac) * fx P (chordHi m.cnt m.sum m.A m.B
            (mulHi P (eA.FH IA) (eA.FH IA)) (mulHi P (eB.FH IB) (eB.FH IB))) :=
          mul_le_mul hfac2 chF (sum_nonneg fun _ _ ↦ sq_nonneg _) (fx_nonneg _ _)
      _ ≤ _ := le_mulHi (fx_nonneg _ _) (fx_nonneg _ _) le_rfl le_rfl

end OneBin

/-! ### The bins of a pair -/

/-- The checks at an end `y < N`: `log y ≥ 3`, and the claimed `Ĩ(y) ≤ IsH`. -/
def edgeOk (qp : QPair) (x : Edge × ℕ) : Bool :=
  x.1.ok && x.1.lh < qp.pr.lam && 3 * 2 ^ P ≤ x.1.ll && qp.pr.pointOk x.1.ll x.1.lh &&
    IhiF qp.pr x.1.ll + QP.Ibhi qp.pr qp.Jb x.1.ll ≤ x.2

lemma edgeOk_spec {qp : QPair} (hq : qp.ok = true) {x : Edge × ℕ} (h : edgeOk qp x = true) :
    x.1.ok = true ∧ (x.1.y : ℝ) < qp.pr.N ∧ 3 ≤ Real.log x.1.y ∧
      Isum qp.pr.N qp.pr.δ x.1.y ≤ fx P x.2 := by
  simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hok, hlam⟩, h3⟩, hpt⟩, hI⟩ := h
  rw [IhiF_eq] at hI
  have hl := Edge.log_mem hok
  have hy := Edge.y_pos hok
  have hyN : (x.1.y : ℝ) < qp.pr.N := by
    have h1 : Real.log x.1.y < Real.log qp.pr.N := by
      rw [← Pair.fx_lam]; exact hl.2.trans_lt (fx_lt_fx hlam)
    exact (Real.log_lt_log_iff hy (Real.exp_pos _)).mp h1
  have h3' : 3 ≤ Real.log x.1.y := by
    refine le_trans ?_ hl.1
    have := fx_mono (P := P) h3
    rwa [fx_mul_nat, fx_two_pow, mul_one] at this
  have hy1 : (1 : ℝ) < x.1.y := by
    by_contra hc
    have : Real.log x.1.y ≤ 0 := Real.log_nonpos hy.le (not_lt.mp hc)
    linarith
  obtain ⟨hI1, hI2⟩ := QPair.I_mem hq hy1 hyN hl hpt
  refine ⟨hok, hyN, h3', ?_⟩
  unfold Isum
  have := fx_mono (P := P) hI
  rw [fx_add] at this
  linarith [hI1.2, hI2.2]

/-- The ends match the merged bins. -/
def endsOk : List PBin → List (Edge × ℕ) → Bool
  | [], [_] => true
  | m :: ms, a :: b :: rest => a.1.y == m.A && b.1.y == m.B && endsOk ms (b :: rest)
  | _, _ => false

/-- The sums of the bin bounds along the bins: `max X*` (`walkS`), `σ̃*` (`walkG`), `v*_1` (`walkV`),
and the lower bound `∑ cnt · ll_A` for `θ` (`walkT`). -/
def walkS : List PBin → List (Edge × ℕ) → ℕ
  | m :: ms, a :: b :: rest =>
    mulHi P b.1.fac (chordHi m.cnt m.sum m.A m.B (a.1.FH a.2) (b.1.FH b.2)) + walkS ms (b :: rest)
  | _, _ => 0

def walkG : List PBin → List (Edge × ℕ) → ℕ
  | m :: ms, a :: b :: rest =>
    mulHi P (mulHi P b.1.fac b.1.fac) (chordHi m.cnt m.sum m.A m.B
      (mulHi P (a.1.HH a.2) (a.1.HH a.2)) (mulHi P (b.1.HH b.2) (b.1.HH b.2))) + walkG ms (b :: rest)
  | _, _ => 0

def walkV : List PBin → List (Edge × ℕ) → ℕ
  | m :: ms, a :: b :: rest =>
    mulHi P (mulHi P b.1.fac b.1.fac) (chordHi m.cnt m.sum m.A m.B
      (mulHi P (a.1.FH a.2) (a.1.FH a.2)) (mulHi P (b.1.FH b.2) (b.1.FH b.2))) + walkV ms (b :: rest)
  | _, _ => 0

def walkT : List PBin → List (Edge × ℕ) → ℕ
  | m :: ms, a :: rest => m.cnt * a.1.ll + walkT ms rest
  | _, _ => 0

/-- **Along the bins.** For chained bins with their facts and matching ends (from `y₀` to `Y`), the
sums over the primes of `(y₀, Y]` are at most the walks. -/
theorem walk_spec {qp : QPair} (hq : qp.ok = true) :
    ∀ (ms : List PBin) (es : List (Edge × ℕ)), endsOk ms es = true → chained ms = true →
      es.all (edgeOk qp) = true →
      (∀ m ∈ ms, m.A < m.B ∧ ((Ioc m.A m.B).filter Nat.Prime).card = m.cnt ∧
        ∑ p ∈ (Ioc m.A m.B).filter Nat.Prime, p = m.sum) →
      (es.headD default).1.y ≤ (es.getLastD default).1.y ∧
      ∑ p ∈ (Ioc (es.headD default).1.y (es.getLastD default).1.y).filter Nat.Prime,
          coeffAQ qp.pr.N qp.pr.δ p ≤ fx P (walkS ms es) ∧
      ∑ p ∈ (Ioc (es.headD default).1.y (es.getLastD default).1.y).filter Nat.Prime,
          coeffAQ qp.pr.N qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ fx P (walkG ms es) ∧
      ∑ p ∈ (Ioc (es.headD default).1.y (es.getLastD default).1.y).filter Nat.Prime,
          coeffAQ qp.pr.N qp.pr.δ p ^ 2 ≤ fx P (walkV ms es) ∧
      fx P (walkT ms es) ≤ ∑ p ∈ (Ioc (es.headD default).1.y (es.getLastD default).1.y).filter
          Nat.Prime, Real.log p
  | [], [a], _, _, _, _ => by simp [walkS, walkG, walkV, walkT, fx]
  | [], [], h, _, _, _ => by simp [endsOk] at h
  | [], _ :: _ :: _, h, _, _, _ => by simp [endsOk] at h
  | _ :: _, [], h, _, _, _ => by simp [endsOk] at h
  | _ :: _, [_], h, _, _, _ => by simp [endsOk] at h
  | m :: ms, a :: b :: rest, hends, hch, hall, hspec => by
    have hN := Pair.one_lt_N_L (QPair.ok_spec hq).1
    have hδ := Pair.δ_pos_L (QPair.ok_spec hq).1
    simp only [endsOk, Bool.and_eq_true, beq_iff_eq] at hends
    obtain ⟨⟨hA, hB⟩, hends'⟩ := hends
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨ha, hb, hrest⟩ := hall
    have hch' : chained ms = true := chained_tail hch
    have hspec' : ∀ m' ∈ ms, _ := fun m' hm' ↦ hspec m' (List.mem_cons_of_mem _ hm')
    obtain ⟨hmAB, hmc, hms⟩ := hspec m (List.mem_cons_self ..)
    have ih := walk_spec hq ms (b :: rest) hends' hch' (by simp [hb, hrest]) hspec'
    simp only [List.headD_cons] at ih
    have hlastE : (List.getLastD (a :: b :: rest) default) = (List.getLastD (b :: rest) default) := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    rw [hlastE]
    simp only [List.headD_cons]
    set Y := (List.getLastD (b :: rest) default).1.y with hY
    obtain ⟨hle, hS, hG, hV, hT⟩ := ih
    obtain ⟨haok, hayN, hla, hIa⟩ := edgeOk_spec hq ha
    obtain ⟨hbok, hbyN, -, hIb⟩ := edgeOk_spec hq hb
    have hf : BinFacts qp.pr.N qp.pr.δ m a.1 b.1 a.2 b.2 :=
      ⟨hmAB, hmc, hms, haok, hbok, hA, hB, by rw [← hB]; exact hbyN, by rw [← hA]; exact hla,
        by rw [← hA]; exact hIa, by rw [← hB]; exact hIb⟩
    have hunion : (Ioc a.1.y Y).filter Nat.Prime =
        (Ioc m.A m.B).filter Nat.Prime ∪ (Ioc b.1.y Y).filter Nat.Prime := by
      rw [hA, hB, ← filter_union, Ioc_union_Ioc_eq_Ioc hmAB.le (hB ▸ hle)]
    have hdisj : Disjoint ((Ioc m.A m.B).filter Nat.Prime) ((Ioc b.1.y Y).filter Nat.Prime) := by
      rw [hB]; exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
    have hS1 := bin_S_le hN hδ hf
    obtain ⟨hG1, hV1⟩ := bin_sq_le hN hδ hf
    refine ⟨by rw [hA]; omega, ?_, ?_, ?_, ?_⟩
    · rw [hunion, sum_union hdisj, walkS, fx_add]; exact add_le_add hS1 hS
    · rw [hunion, sum_union hdisj, walkG, fx_add]; exact add_le_add hG1 hG
    · rw [hunion, sum_union hdisj, walkV, fx_add]; exact add_le_add hV1 hV
    · rw [hunion, sum_union hdisj, walkT, fx_add]
      refine add_le_add ?_ hT
      rw [fx_mul_nat, ← hmc, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun p hp ↦ ?_
      rw [mem_filter, mem_Ioc] at hp
      refine (Edge.log_mem haok).1.trans (Real.log_le_log (Edge.y_pos haok) ?_)
      rw [hA]; exact_mod_cast hp.1.1.le

/-- The bins of a pair: the sizes `gs` of the groups of table bins, and the ends with the claimed
`Ĩ(y) ≤ IsH` (from `999`). -/
structure BinsQ where
  gs : List ℕ
  es : List (Edge × ℕ)
  deriving Repr

namespace BinsQ

variable (qp : QPair) (b : BinsQ)

def bins : List PBin := mergeBy b.gs primeTable

/-- The last end `Y`. -/
def Y : ℕ := (b.es.getLastD default).1.y

def ok : Bool :=
  b.gs.all (fun g ↦ 1 ≤ g) && b.gs.sum ≤ 502 && endsOk b.bins b.es && b.es.all (edgeOk qp) &&
    (b.es.headD default).1.y == 999

variable {qp b}

/-- **The bins of a pair**: the sums over the primes of `(999, Y]`. -/
theorem sound (hq : qp.ok = true) (hb : b.ok qp = true) :
    999 ≤ b.Y ∧
      ∑ p ∈ (Ioc 999 b.Y).filter Nat.Prime, coeffAQ qp.pr.N qp.pr.δ p ≤ fx P (walkS b.bins b.es) ∧
      ∑ p ∈ (Ioc 999 b.Y).filter Nat.Prime, coeffAQ qp.pr.N qp.pr.δ p ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤
        fx P (walkG b.bins b.es) ∧
      ∑ p ∈ (Ioc 999 b.Y).filter Nat.Prime, coeffAQ qp.pr.N qp.pr.δ p ^ 2 ≤ fx P (walkV b.bins b.es) ∧
      fx P (walkT b.bins b.es) ≤ ∑ p ∈ (Ioc 999 b.Y).filter Nat.Prime, Real.log p := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨hg, hlen⟩, hends⟩, hall⟩, h999⟩ := hb
  have hlen' : b.gs.sum ≤ primeTable.length := by rw [primeTable_length]; exact hlen
  have hspec := mergeBy_spec b.gs primeTable primeTable_chained primeTable_ok hg hlen'
  have hch : chained b.bins = true := by
    by_cases h0 : b.gs = []
    · simp [bins, h0, mergeBy, chained]
    · exact (mergeBy_chain b.gs primeTable primeTable_chained hg hlen' h0).1
  have hw := walk_spec hq b.bins b.es hends hch (List.all_eq_true.mpr hall) hspec
  rw [h999] at hw
  exact hw

end BinsQ

end MertensNote.QRHNum
