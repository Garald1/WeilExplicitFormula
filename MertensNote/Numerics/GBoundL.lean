/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.PairL
import MertensNote.Numerics.GBound

/-!
# The bound `G` of Lemma 4.4 for large `x`, checked in scaled fixed point

`GBound.lean` computes an upper bound for the argument `U` of the logarithm in `G` (Lemma 4.4) in
fixed point. For `log x` beyond about `10^3` the quantities overflow any fixed format: `e^{δ L₂}`,
`e^{C_j} 𝔐_j`, `e^{κ b_j}`, `N^{1/2}`, `ϱ_j` (with `V^{2k+2}/(2k+2)!` for `k` up to `3·10^35`),
`G(λ_j)` (for `λ_j` up to `10^10`). Here `U` is written as a sum of terms `e^{x_i} Y_i`, where the
exponent `x_i : ℤ` (fixed point) may be huge and the factor `Y_i` is of moderate size, and the check
is `∑_i e^{x_i - Λ} Y_i ≤ 1`, with `Λ ≤ c L₁/log L₁`: each `e^{x_i - Λ}` is `expHi (x_i - Λ)`, for
`x_i - Λ ≤ 2^{12}` (checked). Terms far below `e^Λ` cost one unit of the last place.

The same is done inside a piece with `k_j ≥ 1`: `𝔐_j ≤ e^{Sm}` and `𝔈_j ≤ e^{lE}` are checked as
`∑ e^{x_i - Sm} ≤ 1` and `∑ e^{x_i - lE} ≤ 1`, with the exponents
* `log G(±1)`, `log G(±λ_j)` (bounds carried by the piece), `∓ 2c`, `± λ_j c`;
* `log ϱ ≤ min(log cosh V, log tail) - log(y^{2i}/(2i)!)`, `V = S + c`, `y = λ_j V`, `0 ≤ i ≤ k_j`,
  where `tail = (V^{2k+2}/(2k+2)!)/(1 - V²/((2k+3)(2k+4)))`, with Stirling's bounds
  `n log n - n + (1/2) log(2πn) ≤ log n! ≤ n log n - n + (1/2) log n + 1`;
* `log((s/μ²)^k cosh(μc) e^{μ²σ̃²/2}) ≤ k max(log s - log a, 0) + μc + μ²σ̃²/2`, `μ² = min(a, s)`,
  `a = 2k/σ̃²`, `s = N^{1/2}` or `λ²N^{1/2}`.
The logarithms that this needs (`log V`, `log y`, `log(2k+2)`, `log(2i)`, `log a`, `log λ`, and
`log L₁` for the interval) are data, checked by one exponential each (`logUp`, `logDn`).
-/

namespace MertensNote.GBoundL

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.GBound

/-- `fx y ≤ e^{fz l}`. -/
def logUp (y : ℕ) (l : ℤ) : Bool := y ≤ expLo l

/-- `e^{fz l} ≤ fx y`. -/
def logDn (y : ℕ) (l : ℤ) : Bool := decide (l ≤ 2 ^ (P + nsq)) && expHi l ≤ y

/-- `log 12π ≤ l12pi`, `log 16.34 ≤ lz0` (checked by `constsL`). -/
def l12pi : ℤ := 66954976253505662348
def lz0 : ℤ := 51533121041963534849

def constsL : Bool := logUp (12 * piHi) l12pi && logUp z0 lz0

/-- The exponents of a sum `∑ e^{x_i} Y_i` scaled by `e^{-Λ}`: all at most `2^{12}` (fixed point). -/
def rangeOk (xs : List ℤ) : Bool := xs.all (fun x ↦ decide (x ≤ 2 ^ (P + nsq)))

/-- `∑ e^{x_i} Y_i`, each term rounded up. -/
def scSum : List (ℤ × ℕ) → ℕ
  | [] => 0
  | (x, y) :: rest => mulHi P (expHi x) y + scSum rest

/-! ### The pieces -/

/-- A piece, as `GBound.Piece`, with the bounds for `G` as logarithms and the logarithms that the
bound for `ϱ` and `𝔈` needs:
`log V ≤ lV`, `ly ≤ log(λV)`, `ln2 ≤ log(2k + 2)`, `log(2i) ≤ li`, `la ≤ log(2k/σ̃²)`,
`log λ ≤ llh`; `i ≤ k` is the index of the term of `P_k(λV)` that is used. -/
structure PieceL where
  pr : Pair
  S : ℕ
  wl : ℕ
  wh : ℕ
  b : ℕ
  b' : ℕ
  rJ : ℕ
  rb : ℕ
  r2 : ℕ
  k : ℕ := 0
  cn : ℕ := 0
  lamn : ℕ := 0
  lg1 : ℤ := 0
  lgm1 : ℤ := 0
  lgl : ℤ := 0
  lgml : ℤ := 0
  sg : ℕ := 0
  Sm : ℕ := S
  lE : ℤ := 0
  i : ℕ := 0
  lV : ℤ := 0
  ly : ℤ := 0
  ln2 : ℤ := 0
  li : ℤ := 0
  la : ℤ := 0
  llh : ℤ := 0

instance : Inhabited PieceL :=
  ⟨{ pr := ⟨0, 0, 0, 0⟩, S := 0, wl := 0, wh := 0, b := 0, b' := 0, rJ := 0, rb := 0, r2 := 0 }⟩

namespace PieceL

variable (pc : PieceL)

/-- `κ ∈ [kl, kh]`; `J₀ ≤ J0h`, `J₁ ≤ J1h`, `cosh²(log N/4) ≤ ch2` (as in `GBound.Piece`). -/
def kl : ℕ := divLo P pc.wl pc.pr.lam
def kh : ℕ := divHi P pc.wh pc.pr.lam
def J0h : ℕ := divHi P (4 * pc.pr.uh) (mulLo P pc.pr.lam (one - pc.pr.uh))
def J1h : ℕ := divHi P (4 * (divHi P (mulHi P pc.pr.uh pc.pr.xu) (one - pc.pr.uh) + pc.wh))
  (mulLo P pc.pr.lam pc.pr.lam)
def ch2 : ℕ := mulHi P pc.pr.chhL pc.pr.chhL

/-- `R(e^b) ≤ Rhi b r` when `1/√(2e^{b} + 1) ≤ r/2^64`. -/
def Rhi (b r : ℕ) : ℕ :=
  mulHi P pc.rJ r + 2 * mulHi P (mulHi P pc.ch2 pc.J1h) (expHi (-((2 * b : ℕ) : ℤ)))

def vneg : ℕ := l2pilo.toNat - (expHi (-(pc.b : ℤ)) + 1) / 2

/-- `C_j ≤ cArg`, `C_j + log 𝔐_j ≤ chi`, `C_j + (κ - 1)b_j ≤ omArg`, `log M_σ ≤ max(lz0, msArg)`. -/
def cArg : ℤ := (pc.Rhi pc.b pc.rb : ℤ) - mulLo P pc.kl pc.vneg
def chi : ℤ := pc.cArg + pc.Sm
def omArg : ℤ := pc.cArg + mulHi P pc.kh pc.b - pc.b
def msArg : ℤ := (mulHi P pc.kh y2 : ℤ) + pc.Rhi (2 * one) pc.r2 + pc.S

/-- `(1 - e^{-κΔ})/κ ≤ xh`, `(1 - e^{-(κ+2)Δ})/(κ + 2) ≥ yl`, `2/(κ(κ + 2)) ≤ d2`, `1/κ ≥ ik`,
`1/(κ + 2) ≤ ik2`. -/
def xh : ℕ := divHi P (one - expLo (-(mulHi P pc.kh (pc.b' - pc.b) : ℤ))) pc.kl
def yl : ℕ := divLo P (one - expHi (-(mulLo P (pc.kl + 2 * one) (pc.b' - pc.b) : ℤ))) (pc.kh + 2 * one)
def d2 : ℕ := divHi P (2 * one) (mulLo P pc.kl (pc.kl + 2 * one))
def ik : ℕ := divLo P one pc.kh
def ik2 : ℕ := divHi P one (pc.kl + 2 * one)

/-! #### `𝔐_j` and `𝔈_j` for `k_j ≥ 1` -/

/-- `V = S + c`. -/
def VH : ℕ := pc.S + pc.cn

/-- `V²/((2k+3)(2k+4)) ≤ rH`. -/
def rH : ℕ := (mulHi P pc.VH pc.VH + ((2 * pc.k + 3) * (2 * pc.k + 4) - 1)) /
  ((2 * pc.k + 3) * (2 * pc.k + 4))

/-- Stirling: `log n! ≥ lfLo n l` for `l ≤ log n`, `log n! ≤ lfHi n l` for `log n ≤ l` (`n ≥ 1`). -/
def lfLo (n : ℕ) (l : ℤ) : ℤ := (n : ℤ) * l - (n : ℤ) * (one : ℤ) + (l + l2pilo) / 2
def lfHi (n : ℕ) (l : ℤ) : ℤ := (n : ℤ) * l - (n : ℤ) * (one : ℤ) + (l + 1) / 2 + (one : ℤ)

/-- `log cosh V ≤ lcosh`, `log(cosh V - P_k(V)) ≤ lnum`. -/
def lcosh : ℤ := (pc.VH : ℤ) - l2lo + expHi (-((2 * pc.VH : ℕ) : ℤ))
def ltail : ℤ := ((2 * pc.k + 2 : ℕ) : ℤ) * pc.lV - lfLo (2 * pc.k + 2) pc.ln2 +
  divHi P pc.rH (one - pc.rH)
def lnum : ℤ := if pc.rH < one then min pc.lcosh pc.ltail else pc.lcosh

/-- `log P_k(λV) ≥ lden`; `log ϱ ≤ lr`. -/
def lden : ℤ := if pc.i = 0 then 0 else max 0 (((2 * pc.i : ℕ) : ℤ) * pc.ly - lfHi (2 * pc.i) pc.li)
def lr : ℤ := pc.lnum - pc.lden

/-- The exponents of `𝔐 e^{-Sm}`. -/
def mTerms : List ℤ :=
  [pc.lg1 - pc.Sm, pc.lgm1 - 2 * (pc.cn : ℤ) - pc.Sm,
    -(pc.cn : ℤ) + pc.lr + mulHi P pc.lamn pc.cn + pc.lgl - pc.Sm,
    -(pc.cn : ℤ) + pc.lr - mulLo P pc.lamn pc.cn + pc.lgml - pc.Sm]

/-- `2k/σ̃² ∈ [aL, aH]`; `N^{1/2} ≤ bH`, `λ²N^{1/2} ≤ b2H`. -/
def aL : ℕ := divLo P (2 * pc.k * one) (mulHi P pc.sg pc.sg)
def aH : ℕ := divHi P (2 * pc.k * one) (mulLo P pc.sg pc.sg)
def bH : ℕ := expHi (pc.pr.lam / 2 : ℕ)
def b2H : ℕ := mulHi P (mulHi P pc.lamn pc.lamn) pc.bH

/-- `μ²σ̃²/2 ≤ eArg sH` for `μ² = min(a, s)`, `s ≤ sH`. -/
def eArg (sH : ℕ) : ℕ := (mulHi P (min pc.aH sH) (mulHi P pc.sg pc.sg) + 1) / 2

/-- `log((s/μ²)^k cosh(μc) e^{μ²σ̃²/2}) ≤ lE1` (`s = N^{1/2}`), `≤ lE2` (`s = λ²N^{1/2}`). -/
def lE1 : ℤ := (pc.k : ℤ) * max (((pc.pr.lam / 2 : ℕ) : ℤ) - pc.la) 0 +
  mulHi P (Piece.sqrtH (min pc.aH pc.bH)) pc.cn + pc.eArg pc.bH
def lE2 : ℤ := (pc.k : ℤ) * max (2 * pc.llh + ((pc.pr.lam / 2 : ℕ) : ℤ) - pc.la) 0 +
  mulHi P (Piece.sqrtH (min pc.aH pc.b2H)) pc.cn + pc.eArg pc.b2H

/-- The exponents of `𝔈 e^{-lE}`. -/
def eTerms : List ℤ :=
  [l12pi - pc.cn + pc.lE1 - pc.lE, l12pi - pc.cn + pc.lr + pc.lE2 - pc.lE]

/-- The checks of `𝔐 ≤ e^{Sm}` and `𝔈 ≤ e^{lE}`; for `k = 0`, `S ≤ Sm`. -/
def mOk : Bool :=
  if pc.k = 0 then decide (pc.S ≤ pc.Sm) else
    0 < pc.lamn && pc.kh < one && 0 < mulLo P pc.sg pc.sg && pc.i ≤ pc.k &&
      -- the logarithms
      logUp pc.VH pc.lV && logDn ((2 * pc.k + 2) * one) pc.ln2 &&
      (pc.i == 0 || (logDn (mulLo P pc.lamn pc.VH) pc.ly && logUp (2 * pc.i * one) pc.li)) &&
      logDn pc.aL pc.la && logUp pc.lamn pc.llh &&
      -- the arguments of `expHi`
      pc.pr.lam / 2 ≤ 2 ^ (P + nsq) && rangeOk pc.mTerms && rangeOk pc.eTerms &&
      scSum (pc.mTerms.map (·, one)) ≤ one && scSum (pc.eTerms.map (·, one)) ≤ one

/-- The checks on a piece. -/
def ok : Bool :=
  pc.pr.okL && pc.pr.wOk pc.wl pc.wh && pc.pr.k * 2 ^ (P - 4) ≤ 2 ^ (P + nsq) &&
    pc.J0h * pc.J1h ≤ pc.rJ * pc.rJ && 0 < pc.kl && rsqOk pc.b pc.rb && rsqOk (2 * one) pc.r2 &&
    0 < mulLo P pc.pr.lam (one - pc.pr.uh) && 0 < mulLo P pc.pr.lam pc.pr.lam &&
    0 < mulLo P pc.kl (pc.kl + 2 * one) &&
    (expHi (-(pc.b : ℤ)) + 1) / 2 ≤ l2pilo.toNat && 0 < pc.b && pc.mOk

end PieceL

/-! ### The sets of pieces -/

def chainOk : List PieceL → Bool
  | p :: q :: rest => p.b' == q.b && p.b < p.b' && chainOk (q :: rest)
  | _ => true

/-- A set: `δ = dn/2^64`, the pieces, and the data for `arsinh(e²/σ) ≤ la/2^64` (as `GBound.PSet`). -/
structure PSetL where
  dn : ℕ
  ps : List PieceL
  rr : ℕ
  la : ℤ

namespace PSetL

variable (s : PSetL)

def σn : ℕ := 2 ^ (P - 1) + s.dn
def xa : ℕ := divHi P e2hi s.σn
def ash : ℕ := mulHi P z0 s.la.toNat + mulHi P (mulHi P z0 (mulHi P e2hi (e2hi + one)))
  (expHi (-((20 * one : ℕ) : ℤ)))

def ok : Bool :=
  0 < s.dn && s.dn ≤ 2 ^ (P - 2) && 0 < s.ps.length && (s.ps.headD default).b == 2 * one &&
    chainOk s.ps && s.ps.all (fun pc ↦ pc.pr.dn == s.dn && pc.ok) &&
    s.xa * s.xa + 2 ^ (2 * P) ≤ s.rr * s.rr && logLe (s.xa + s.rr) s.la

end PSetL

/-! ### The intervals -/

/-- An interval `[L₁, L₂]` with its `l`, the piece `j₀` used in `Δ`, the top piece `m`,
`log L₁ ≤ lL/2^64` and the constant `c ≥ cn/2^64` (as `GBound.Iv`). -/
structure IvL where
  n1 : ℕ
  n2 : ℕ
  nl : ℕ
  j0 : ℕ
  m : ℕ
  lL : ℕ
  cn : ℕ

namespace IvL

variable (s : PSetL) (iv : IvL)

def h1 : ℕ := iv.n1 / 2
def h2 : ℕ := iv.n2 / 2
def a1 : ℕ := iv.h1 - iv.nl
def a2 : ℕ := iv.h2 - iv.nl
def iT1 : ℕ := (expHi (-(iv.a1 : ℤ)) + 7) / 8
def iT2 : ℕ := (expHi (-(iv.a2 : ℤ)) + 7) / 8

/-- `Λ ≤ c L₁/log L₁`. -/
def Lam : ℕ := mulLo P iv.cn (divLo P iv.n1 iv.lL)

/-- `log(L₁ + 1) ≤ lL1`. -/
def lL1 : ℤ := (iv.lL : ℤ) + divHi P one iv.n1

/-- `η₁ ≤ e^{etaArg}`: `log((L₁ + 1)(log 16 + L₁/2 - l)) ≤ 2 log L₁ + 1/L₁`. -/
def etaArg : ℤ := iv.lL1 + iv.lL - iv.a1 - l8lo - lpilo
def uAY : ℕ := divHi P (one + expHi iv.etaArg) (6 * one)

/-- `K' ≤ kp`, `e^{2l - L₁/2} = e^{ex2Arg}`. -/
def c1h : ℕ := one + divHi P one iv.n1
def kp : ℕ := divHi P (mulHi P (2 * iv.c1h) (iv.c1h - s.σn)) (mulLo P piLo s999)
def ex2Arg : ℤ := 2 * (iv.nl : ℤ) - iv.h1

def p0 : PieceL := s.ps.getD iv.j0 default
def pm : PieceL := s.ps.getD iv.m default

/-- `log((T₂ + 2π)/2π) ≤ lR`, `((T₂ + 2π)/2π)^κ ≤ e^{R2Arg}`; `log M_σ x^σ ... ≤ mxArg`. -/
def lR : ℤ := l8hi + iv.a2 - l2pilo + mulHi P (2 * piHi) iv.iT2
def R2Arg : ℕ := mulHi P (iv.p0 s).kh iv.lR.toNat
def mxArg : ℤ := (mulHi P s.dn iv.n1 : ℤ) + 2 * (iv.nl : ℤ) - iv.n1

/-- `log max(M_σ e^{mxArg}, e(L₁ + 1) e^{ex2Arg}) ≤ lmx`. -/
def lmx : ℤ := max (max lz0 (iv.p0 s).msArg + iv.mxArg s) ((one : ℤ) + iv.lL1 + iv.ex2Arg)

/-- `Ā ≤ Ah`, `Ā² ≤ A2`; `log top ∈ [ltL, ltH]`, `log T̄ ≤ lTH`. -/
def Ah : ℕ := one + mulHi P s.σn iv.iT1
def A2 : ℕ := mulHi P (iv.Ah s) (iv.Ah s)
def lTH : ℤ := l8hi + iv.a2
def ltH : ℤ := iv.lTH + mulHi P s.σn iv.iT1
def ltL : ℤ := l8lo + iv.a2

/-- The factor of a piece `j < m` (below the top). -/
def tNonY (pc : PieceL) : ℕ :=
  mulHi P (iv.A2 s) pc.xh - mulLo P (expLo (-2 * (iv.lTH - pc.b'))) pc.yl

/-- The top piece: `top^κ ≤ e^{tkArg}`, and its factor. -/
def tkArg : ℕ := mulHi P (iv.pm s).kh (iv.ltH s).toNat
def rk : ℕ := expLo (-(mulHi P (iv.pm s).kh (iv.ltH s - (iv.pm s).b).toNat : ℤ))
def rk2 : ℕ := expHi (-(mulLo P ((iv.pm s).kl + 2 * one) (iv.ltL - (iv.pm s).b).toNat : ℤ))
def br : ℕ := (iv.pm s).d2 + mulHi P (iv.rk2 s) (iv.pm s).ik2 - mulLo P (iv.rk s) (iv.pm s).ik
def tTopY : ℕ := mulHi P (iv.A2 s) (iv.br s)

/-- The factor of `ω_j 𝔈_j`: `Ā² - e^{2b_j}/T̄² ≤ tEY`. -/
def tEY (pc : PieceL) : ℕ := iv.A2 s - expLo (2 * ((pc.b : ℤ) - iv.lTH))

/-- The terms of `Σ`, as pairs (exponent, factor), unscaled. -/
def sigTerms : List (ℤ × ℕ) :=
  ((List.range iv.m).map fun j ↦ let pc := s.ps.getD j default
      ((pc.chi + mulHi P pc.kh pc.b' : ℤ), iv.tNonY s pc)) ++
    [((iv.pm s).chi + iv.tkArg s, iv.tTopY s)] ++
    ((List.range (iv.m + 1)).filterMap fun j ↦ let pc := s.ps.getD j default
      if pc.k = 0 then none else some (pc.omArg + pc.lE, iv.tEY s pc))

/-- All the terms of `U`, scaled: (exponent `- Λ`, factor). -/
def terms : List (ℤ × ℕ) :=
  let L := (iv.Lam : ℤ)
  let dL := (mulHi P s.dn iv.n2 : ℤ)
  [((iv.nl : ℤ) - L, iv.uAY),
    (-(iv.h1 : ℤ) - L, c32),
    ((one : ℤ) + iv.lL1 + iv.ex2Arg - L, (mulHi P s.σn s.σn + iv.kp s + 63) / 64),
    ((iv.R2Arg s : ℤ) + iv.lmx s - L, (iv.kp s + 63) / 64),
    (dL - L, mulHi P ipiH s.ash)] ++
  (iv.sigTerms s).map fun t ↦ (dL + t.1 - L, mulHi P ipiH t.2)

/-- The checks for the interval. -/
def check : Bool :=
  iv.n1 % 2 == 0 && iv.n2 % 2 == 0 && iv.n1 < iv.n2 && 3 * one ≤ iv.n1 &&
    iv.nl + 10 * one ≤ iv.h1 + l8lo.toNat && 0 ≤ l8lo && iv.nl ≤ iv.h1 &&
    iv.j0 < s.ps.length && iv.m < s.ps.length &&
    logUp iv.n1 iv.lL && 0 < iv.lL &&
    rangeOk [iv.etaArg] && 0 ≤ iv.lR &&
    -- the top piece
    ((iv.pm s).b : ℤ) < iv.ltL &&
    (iv.m + 1 == s.ps.length || iv.ltH s ≤ ((iv.pm s).b' : ℤ)) &&
    rangeOk ((iv.terms s).map (·.1)) && scSum (iv.terms s) ≤ one

end IvL

end MertensNote.GBoundL
