/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.SBound

/-!
# The series for `I(y)`, written for the kernel

`Pair.Ihi` and `Pair.Ilo` (`IEval.highI`, `IEval.lowI`) sum two series each through
`IEval.sumLoop`, with `mulHi`, `divHi`, … . The kernel evaluates the same sums about twice as fast
when the two series (or the four, for both bounds) run in one loop and the operations of `ℕ` are
written out, with `2^64` as a literal: `loopH` and `loopHL` do this. They are equal to the sums of
`highI` and `lowI` (`loopH_eq`, `loopHL_eq`), so that `IhiF = Ihi` and `IbothF = (Ihi, Ilo)`.
-/

namespace MertensNote.QRHNum

open MertensNote.Fixed MertensNote.SBound MertensNote.IEval

/-- The two sums of `highI` at `ll`: `∑ divHi((j + 1) U_j, ll + jΛ)` with `U_{j+1} = mulHi(U_j, uh)`,
and `∑ divLo((j + 1) V_j, (j + 2)Λ - ll)` with `V_{j+1} = mulLo(V_j, ul)`. -/
def loopH (lam ll uh ul : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, a, b => (a, b)
  | k + 1, j, U, V, a, b =>
    loopH lam ll uh ul k (Nat.succ j)
      (Nat.div (Nat.add (Nat.mul U uh) 18446744073709551615) 18446744073709551616)
      (Nat.div (Nat.mul V ul) 18446744073709551616)
      (Nat.add a (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.succ j) U) 18446744073709551616)
        (Nat.sub (Nat.add ll (Nat.mul j lam)) 1)) (Nat.add ll (Nat.mul j lam))))
      (Nat.add b (Nat.div (Nat.mul (Nat.mul (Nat.succ j) V) 18446744073709551616)
        (Nat.sub (Nat.mul (Nat.add j 2) lam) ll)))

/-- The four sums of `highI` at `ll` and of `lowI` at `lh`, in one loop. -/
def loopHL (lam ll lh uh ul : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _, _, _, _, _, a, b, c, d => (a, b, c, d)
  | k + 1, j, U, V, U', V', a, b, c, d =>
    loopHL lam ll lh uh ul k (Nat.succ j)
      (Nat.div (Nat.add (Nat.mul U uh) 18446744073709551615) 18446744073709551616)
      (Nat.div (Nat.mul V ul) 18446744073709551616)
      (Nat.div (Nat.mul U' ul) 18446744073709551616)
      (Nat.div (Nat.add (Nat.mul V' uh) 18446744073709551615) 18446744073709551616)
      (Nat.add a (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.succ j) U) 18446744073709551616)
        (Nat.sub (Nat.add ll (Nat.mul j lam)) 1)) (Nat.add ll (Nat.mul j lam))))
      (Nat.add b (Nat.div (Nat.mul (Nat.mul (Nat.succ j) V) 18446744073709551616)
        (Nat.sub (Nat.mul (Nat.add j 2) lam) ll)))
      (Nat.add c (Nat.div (Nat.mul (Nat.mul (Nat.succ j) U') 18446744073709551616)
        (Nat.add lh (Nat.mul j lam))))
      (Nat.add d (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.succ j) V') 18446744073709551616)
        (Nat.sub (Nat.sub (Nat.mul (Nat.add j 2) lam) lh) 1)) (Nat.sub (Nat.mul (Nat.add j 2) lam) lh)))

lemma mulHi_raw (a b : ℕ) :
    Nat.div (Nat.add (Nat.mul a b) 18446744073709551615) 18446744073709551616 = mulHi P a b := rfl

lemma mulLo_raw (a b : ℕ) : Nat.div (Nat.mul a b) 18446744073709551616 = mulLo P a b := rfl

lemma divHi_raw (a b : ℕ) :
    Nat.div (Nat.add (Nat.mul a 18446744073709551616) (Nat.sub b 1)) b = divHi P a b := rfl

lemma divLo_raw (a b : ℕ) : Nat.div (Nat.mul a 18446744073709551616) b = divLo P a b := rfl

lemma loopH_succ (lam ll uh ul k j U V a b : ℕ) : loopH lam ll uh ul (k + 1) j U V a b =
    loopH lam ll uh ul k (j + 1) (mulHi P U uh) (mulLo P V ul)
      (a + divHi P ((j + 1) * U) (ll + j * lam)) (b + divLo P ((j + 1) * V) ((j + 2) * lam - ll)) := by
  conv_lhs => rw [loopH.eq_def]
  rfl

lemma sumLoop_succ' (step : ℕ → ℕ → ℕ) (next : ℕ → ℕ) (k j U s : ℕ) :
    sumLoop step next (k + 1) j U s = sumLoop step next k (j + 1) (next U) (s + step j U) := rfl

lemma loopH_eq (lam ll uh ul : ℕ) (k : ℕ) : ∀ (j U V a b : ℕ), loopH lam ll uh ul k j U V a b =
    (sumLoop (fun j U ↦ divHi P ((j + 1) * U) (ll + j * lam)) (fun U ↦ mulHi P U uh) k j U a,
      sumLoop (fun j V ↦ divLo P ((j + 1) * V) ((j + 2) * lam - ll)) (fun V ↦ mulLo P V ul) k j V b) := by
  induction k with
  | zero =>
    intro j U V a b
    conv_lhs => rw [loopH.eq_def]
    rfl
  | succ k ih =>
    intro j U V a b
    rw [loopH_succ, ih, sumLoop_succ', sumLoop_succ']

lemma loopHL_succ (lam ll lh uh ul k j U V U' V' a b c d : ℕ) :
    loopHL lam ll lh uh ul (k + 1) j U V U' V' a b c d =
      loopHL lam ll lh uh ul k (j + 1) (mulHi P U uh) (mulLo P V ul) (mulLo P U' ul) (mulHi P V' uh)
        (a + divHi P ((j + 1) * U) (ll + j * lam)) (b + divLo P ((j + 1) * V) ((j + 2) * lam - ll))
        (c + divLo P ((j + 1) * U') (lh + j * lam)) (d + divHi P ((j + 1) * V') ((j + 2) * lam - lh)) := by
  conv_lhs => rw [loopHL.eq_def]
  rfl

lemma loopHL_eq (lam ll lh uh ul : ℕ) (k : ℕ) : ∀ (j U V U' V' a b c d : ℕ),
    loopHL lam ll lh uh ul k j U V U' V' a b c d =
      (sumLoop (fun j U ↦ divHi P ((j + 1) * U) (ll + j * lam)) (fun U ↦ mulHi P U uh) k j U a,
        sumLoop (fun j V ↦ divLo P ((j + 1) * V) ((j + 2) * lam - ll)) (fun V ↦ mulLo P V ul) k j V b,
        sumLoop (fun j U ↦ divLo P ((j + 1) * U) (lh + j * lam)) (fun U ↦ mulLo P U ul) k j U' c,
        sumLoop (fun j V ↦ divHi P ((j + 1) * V) ((j + 2) * lam - lh)) (fun V ↦ mulHi P V uh)
          k j V' d) := by
  induction k with
  | zero =>
    intro j U V U' V' a b c d
    conv_lhs => rw [loopHL.eq_def]
    rfl
  | succ k ih =>
    intro j U V U' V' a b c d
    rw [loopHL_succ, ih, sumLoop_succ', sumLoop_succ', sumLoop_succ', sumLoop_succ']

/-- `Pair.Ihi` through `loopH`. -/
def IhiF (pr : Pair) (ll : ℕ) : ℕ :=
  let r := loopH pr.lam ll pr.uh pr.ul pr.J 0 (pr.Eh ll) (pr.Fl ll) 0 0
  ((r.1 : ℤ) + (divHi P (mulHi P (pr.Eh ll) pr.RH) (ll + pr.J * pr.lam) : ℤ) - (r.2 : ℤ)).toNat

/-- `(Pair.Ihi ll, Pair.Ilo lh)` through `loopHL`. -/
def IbothF (pr : Pair) (ll lh : ℕ) : ℕ × ℕ :=
  let r := loopHL pr.lam ll lh pr.uh pr.ul pr.J 0 (pr.Eh ll) (pr.Fl ll) (pr.El lh) (pr.Fh lh) 0 0 0 0
  (((r.1 : ℤ) + (divHi P (mulHi P (pr.Eh ll) pr.RH) (ll + pr.J * pr.lam) : ℤ) - (r.2.1 : ℤ)).toNat,
    ((r.2.2.1 : ℤ) - (r.2.2.2 : ℤ) -
      (divHi P (mulHi P (pr.Fh lh) pr.RH) ((pr.J + 2) * pr.lam - lh) : ℤ)).toNat)

lemma IhiF_eq (pr : Pair) (ll : ℕ) : IhiF pr ll = pr.Ihi ll := by
  simp only [IhiF, Pair.Ihi, highI, loopH_eq]

lemma IbothF_eq (pr : Pair) (ll lh : ℕ) : IbothF pr ll lh = (pr.Ihi ll, pr.Ilo lh) := by
  simp only [IbothF, Pair.Ihi, Pair.Ilo, highI, lowI, loopHL_eq]

end MertensNote.QRHNum
