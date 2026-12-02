/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Numerics.ExpSq
import MertensNote.Numerics.ModelBounds
import MertensNote.Proofs.PieceIntegral
import MertensNote.Model

/-!
# The bound `G` of Lemma 4.4, checked

For an interval `[L₁, L₂]`, a parameter `l` and the pieces of §4.2 (all with `k_j = 0`, as in the
certificate without averaging), `Iv.check` computes in fixed point an upper bound `U` for the
argument of the logarithm in `G` (Lemma 4.4) and checks `U ≤ e^Λ` with `Λ ≤ c L₁/log L₁`.
`Iv.sound` turns a successful check into `G ≤ c L₁/log L₁`.

The quantities, with `σ = 1/2 + δ`, `T_i = 8e^{L_i/2 - l}`, `Ā = 1 + σ/T₁`, `T̄ = T₂`, `ĀT̄ = top`:
* `u_A = (e^l/6)(1 + η₁)`, `η₁ ≤ (L₁ + 1)(log 16 + L₁/2 - l)/(πT₁)`;
* `u_B = e^{-L₁/2} Δ`, with `K' ≤ 2c₁(c₁ - σ)/(0.999π)`;
* `u_C = (e^{δL₂}/π)(Z₀ arsinh(t₀/σ) + Z₀t₀√(σ² + t₀²)/T₁² + Σ)`, where the piece `j` of `Σ`
  below the top is `e^{C_j + S_j} e^{κb_{j+1}} (Ā² (1 - e^{-κΔ_j})/κ - e^{2b_{j+1}}/T̄² ·
  (1 - e^{-(κ+2)Δ_j})/(κ + 2))`, `Δ_j = b_{j+1} - b_j`, and the top piece `m` is
  `e^{C_m + S_m} Ā² top^κ (2/(κ(κ + 2)) - ρ^κ/κ + ρ^{κ+2}/(κ + 2))`, `ρ = e^{b_m}/top`.
-/

namespace MertensNote.GBound

open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq

/-- `1` in fixed point. -/
abbrev one : ℕ := 2 ^ P

/-! ### Constants -/

/-- `π ∈ [piLo, piHi]/2^64` (`Real.pi_gt_d20`, `Real.pi_lt_d20`). -/
def piLo : ℕ := 57952155664616982739
def piHi : ℕ := 57952155664616982740

/-- `16.34 ≤ z0/2^64`. -/
def z0 : ℕ := 301419798164414073406

/-- `0.999 ≥ s999/2^64`. -/
def s999 : ℕ := 18428297329635842064

/-- `log 2 ∈ [l2lo, l2hi]/2^64`, `log π ≥ lpilo/2^64` (checked by `constsOk`). -/
def l2lo : ℤ := 12786308645202655659 - 2 ^ 18
def l2hi : ℤ := 12786308645202655660 + 2 ^ 18
def lpilo : ℤ := 21116539237790634173 - 2 ^ 18

/-- `e ≤ eHi`, `e² ∈ [e2lo, e2hi]`, `1/(2e²) ≤ y2`, `1/π ≤ ipiH`, `32/(3π) ≤ c32`. -/
def eHi : ℕ := expHi one
def e2lo : ℕ := expLo (2 * one)
def e2hi : ℕ := expHi (2 * one)
def y2 : ℕ := divHi P one (2 * e2lo)
def ipiH : ℕ := divHi P one piLo
def c32 : ℕ := divHi P (32 * one) (3 * piLo)

/-- `log 8`, `log 16`, `log 2π` bounds. -/
def l8lo : ℤ := 3 * l2lo
def l8hi : ℤ := 3 * l2hi
def l16hi : ℤ := 4 * l2hi
def l2pilo : ℤ := l2lo + lpilo

def constsOk : Bool :=
  logGe (2 * one) l2lo && logLe (2 * one) l2hi && logGe piLo lpilo && 0 < e2lo && 0 ≤ l2lo &&
    0 ≤ lpilo

/-! ### The pieces -/

/-- A piece `[e^{b_j}, e^{b_{j+1}})` of §4.2, with its pair `(N, δ)`, the bound `S ≥ max X`, the
bounds `[wl, wh]` for `w = -log(1 - N^{-δ})` (`Pair.wOk`), `b = b_j`, `b' = b_{j+1}` (unused for the
last piece), `rJ ≥ √(J₀ J₁)` (with the bounds of `Pair.weightJ_le`), and `rb ≥ 1/√(2e^{b} + 1)`,
`r2 ≥ 1/√(2e² + 1)` (`rsqOk`). -/
structure Piece where
  pr : Pair
  S : ℕ
  wl : ℕ
  wh : ℕ
  b : ℕ
  b' : ℕ
  rJ : ℕ
  rb : ℕ
  r2 : ℕ

instance : Inhabited Piece := ⟨⟨⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- `1/√(2e^{b} + 1) ≤ r/2^64`, checked by squaring. -/
def rsqOk (b r : ℕ) : Bool := 2 ^ (3 * P) ≤ r * r * (2 * expLo b + one)

namespace Piece

variable (pc : Piece)

/-- `κ ∈ [kl, kh]`. -/
def kl : ℕ := divLo P pc.wl pc.pr.lam
def kh : ℕ := divHi P pc.wh pc.pr.lam

/-- `J₀ ≤ J0h`, `J₁ ≤ J1h`, `cosh²(log N/4) ≤ ch2`. -/
def J0h : ℕ := divHi P (4 * pc.pr.uh) (mulLo P pc.pr.lam (one - pc.pr.uh))
def J1h : ℕ := divHi P (4 * (divHi P (mulHi P pc.pr.uh pc.pr.xu) (one - pc.pr.uh) + pc.wh))
  (mulLo P pc.pr.lam pc.pr.lam)
def chh : ℕ := (divHi P one (expBigLo (pc.pr.k * 2 ^ (P - 4))) + expBigHi (pc.pr.k * 2 ^ (P - 4)) + 1) / 2
def ch2 : ℕ := mulHi P pc.chh pc.chh

/-- `R(e^b) ≤ Rhi b r` when `1/√(2e^{b} + 1) ≤ r/2^64`. -/
def Rhi (b r : ℕ) : ℕ :=
  mulHi P pc.rJ r + 2 * mulHi P (mulHi P pc.ch2 pc.J1h) (expHi (-((2 * b : ℕ) : ℤ)))

/-- `log 2π - e^{-b}/2 ≥ vneg`. -/
def vneg : ℕ := l2pilo.toNat - (expHi (-(pc.b : ℤ)) + 1) / 2

/-- `C_j + S_j ≤ chi`. -/
def chi : ℤ := (pc.Rhi pc.b pc.rb : ℤ) + pc.S - mulLo P pc.kl pc.vneg

/-- `e^{C_j + S_j} ≤ ec`. -/
def ec : ℕ := expHi pc.chi

/-- `M_σ ≤ ms`. -/
def msArg : ℤ := (mulHi P pc.kh y2 : ℤ) + pc.Rhi (2 * one) pc.r2 + pc.S
def ms : ℕ := max z0 (expHi pc.msArg)

/-- `e^{κ b'} ≤ ek`, `(1 - e^{-κΔ})/κ ≤ xh`, `(1 - e^{-(κ+2)Δ})/(κ + 2) ≥ yl`. -/
def ek : ℕ := expHi (mulHi P pc.kh pc.b')
def xh : ℕ := divHi P (one - expLo (-(mulHi P pc.kh (pc.b' - pc.b) : ℤ))) pc.kl
def yl : ℕ := divLo P (one - expHi (-(mulLo P (pc.kl + 2 * one) (pc.b' - pc.b) : ℤ))) (pc.kh + 2 * one)
def Mh : ℕ := mulHi P pc.ec pc.ek
def px : ℕ := mulHi P pc.Mh pc.xh
def py : ℕ := mulLo P pc.Mh pc.yl

/-- `2/(κ(κ + 2)) ≤ d2`, `1/κ ≥ ik`, `1/(κ + 2) ≤ ik2`. -/
def d2 : ℕ := divHi P (2 * one) (mulLo P pc.kl (pc.kl + 2 * one))
def ik : ℕ := divLo P one pc.kh
def ik2 : ℕ := divHi P one (pc.kl + 2 * one)

/-- The checks on a piece. -/
def ok : Bool :=
  pc.pr.ok && pc.pr.wOk pc.wl pc.wh && 0 < expBigLo (pc.pr.k * 2 ^ (P - 4)) &&
    pc.J0h * pc.J1h ≤ pc.rJ * pc.rJ && 0 < pc.kl && rsqOk pc.b pc.rb && rsqOk (2 * one) pc.r2 &&
    0 < mulLo P pc.pr.lam (one - pc.pr.uh) && 0 < mulLo P pc.pr.lam pc.pr.lam &&
    0 < mulLo P pc.kl (pc.kl + 2 * one) &&
    (expHi (-(pc.b : ℤ)) + 1) / 2 ≤ l2pilo.toNat && 0 < pc.b &&
    pc.chi ≤ 2 ^ (P + nsq) && pc.msArg ≤ 2 ^ (P + nsq) && mulHi P pc.kh pc.b' ≤ 2 ^ (P + nsq)

end Piece

/-! ### The sets of pieces -/

/-- Consecutive pieces: `b'_j = b_{j+1}` and `b_j < b'_j`. -/
def chainOk : List Piece → Bool
  | p :: q :: rest => p.b' == q.b && p.b < p.b' && chainOk (q :: rest)
  | _ => true

/-- A set of the certificate: `δ = dn/2^64`, the pieces, and the data for
`arsinh(e²/σ) ≤ la/2^64`: `rr ≥ √(x² + 1)` with `x = e²/σ`. -/
structure PSet where
  dn : ℕ
  ps : List Piece
  rr : ℕ
  la : ℤ

namespace PSet

variable (s : PSet)

/-- `σ = 1/2 + δ`. -/
def σn : ℕ := 2 ^ (P - 1) + s.dn

/-- `e²/σ ≤ xa`. -/
def xa : ℕ := divHi P e2hi s.σn

/-- `16.34 arsinh(t₀/σ) + 16.34 t₀ √(σ² + t₀²)/T₁² ≤ ash` (for `T₁ ≥ e^{10}`). -/
def ash : ℕ := mulHi P z0 s.la.toNat + mulHi P (mulHi P z0 (mulHi P e2hi (e2hi + one)))
  (expHi (-((20 * one : ℕ) : ℤ)))

def ok : Bool :=
  0 < s.dn && s.dn ≤ 2 ^ (P - 2) && 0 < s.ps.length && (s.ps.headD default).b == 2 * one &&
    chainOk s.ps && s.ps.all (fun pc ↦ pc.pr.dn == s.dn && pc.ok) &&
    s.xa * s.xa + 2 ^ (2 * P) ≤ s.rr * s.rr && logLe (s.xa + s.rr) s.la

end PSet

/-! ### The intervals -/

/-- An interval `[L₁, L₂]` with its `l`, the piece `j₀` used in `Δ`, the top piece `m` (the one with
`e^{b_m} < ĀT̄ ≤ e^{b_{m+1}}`), `log L₁ ≤ lL/2^64`, and the constant `c ≥ cn/2^64` to be checked. -/
structure Iv where
  n1 : ℕ
  n2 : ℕ
  nl : ℕ
  j0 : ℕ
  m : ℕ
  lL : ℕ
  cn : ℕ

namespace Iv

variable (s : PSet) (iv : Iv)

/-- `L₁/2`, `L₂/2`, `L₁/2 - l = log(T₁/8)`, `L₂/2 - l = log(T₂/8)`. -/
def h1 : ℕ := iv.n1 / 2
def h2 : ℕ := iv.n2 / 2
def a1 : ℕ := iv.h1 - iv.nl
def a2 : ℕ := iv.h2 - iv.nl

/-- `1/T₁ ≤ iT1`, `1/T₂ ≤ iT2`. -/
def iT1 : ℕ := (expHi (-(iv.a1 : ℤ)) + 7) / 8
def iT2 : ℕ := (expHi (-(iv.a2 : ℤ)) + 7) / 8

/-- `u_A = (e^l/6)(1 + η₁) ≤ uA`. -/
def etaH : ℕ := mulHi P (mulHi P (iv.n1 + one) (l16hi.toNat + iv.a1)) (mulHi P iv.iT1 ipiH)
def uA : ℕ := mulHi P (divHi P (expHi iv.nl) (6 * one)) (one + iv.etaH)

/-- `K' ≤ kp`. -/
def c1h : ℕ := one + divHi P one iv.n1
def kp : ℕ := divHi P (mulHi P (2 * iv.c1h) (iv.c1h - s.σn)) (mulLo P piLo s999)

/-- `e^{2l - L₁/2} ≤ ex2`. -/
def ex2Arg : ℤ := 2 * (iv.nl : ℤ) - iv.h1
def ex2 : ℕ := expHi iv.ex2Arg

/-- The piece `j₀`, and the piece `m`. -/
def p0 : Piece := s.ps.getD iv.j0 default
def pm : Piece := s.ps.getD iv.m default

/-- `log((T₂ + 2π)/2π) ≤ lR`, `((T₂ + 2π)/2π)^κ ≤ R2`. -/
def lR : ℤ := l8hi + iv.a2 - l2pilo + mulHi P (2 * piHi) iv.iT2
def R2Arg : ℕ := mulHi P (iv.p0 s).kh iv.lR.toNat
def R2 : ℕ := expHi (iv.R2Arg s)

/-- `max(M_σ e^{δL₁ + 2l - L₁}, e(L₁ + 1)e^{2l - L₁/2}) ≤ mx`. -/
def mxArg : ℤ := (mulHi P s.dn iv.n1 : ℤ) + 2 * (iv.nl : ℤ) - iv.n1
def mx : ℕ := max (mulHi P (iv.p0 s).ms (expHi (iv.mxArg s))) (mulHi P (mulHi P eHi (iv.n1 + one)) iv.ex2)

/-- `u_B = e^{-L₁/2} Δ ≤ uB`. -/
def uB : ℕ :=
  mulHi P c32 (expHi (-(iv.h1 : ℤ))) +
    (mulHi P (mulHi P eHi (mulHi P s.σn s.σn + iv.kp s)) (mulHi P (iv.n1 + one) iv.ex2) + 63) / 64 +
    (mulHi P (mulHi P (iv.kp s) (iv.R2 s)) (iv.mx s) + 63) / 64

/-- `Ā ≤ Ah`, `Ā² ≤ A2`; `log top ∈ [ltL, ltH]`, `log T̄ ≤ lTH`. -/
def Ah : ℕ := one + mulHi P s.σn iv.iT1
def A2 : ℕ := mulHi P (iv.Ah s) (iv.Ah s)
def lTH : ℤ := l8hi + iv.a2
def ltH : ℤ := iv.lTH + mulHi P s.σn iv.iT1
def ltL : ℤ := l8lo + iv.a2

/-- The piece `j < m` (below the top). -/
def tNon (pc : Piece) : ℕ :=
  mulHi P (iv.A2 s) pc.px - mulLo P (expLo (-2 * (iv.lTH - pc.b'))) pc.py

/-- The top piece. -/
def tkArg : ℕ := mulHi P (iv.pm s).kh (iv.ltH s).toNat
def tk : ℕ := expHi (iv.tkArg s)
def rk : ℕ := expLo (-(mulHi P (iv.pm s).kh (iv.ltH s - (iv.pm s).b).toNat : ℤ))
def rk2 : ℕ := expHi (-(mulLo P ((iv.pm s).kl + 2 * one) (iv.ltL - (iv.pm s).b).toNat : ℤ))
def br : ℕ := (iv.pm s).d2 + mulHi P (iv.rk2 s) (iv.pm s).ik2 - mulLo P (iv.rk s) (iv.pm s).ik
def tTop : ℕ := mulHi P (mulHi P (iv.pm s).ec (iv.A2 s)) (mulHi P (iv.tk s) (iv.br s))

/-- `∑_{j < n} f j`. -/
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-- `Σ ≤ sig`. -/
def sig : ℕ := sumBelow (fun j ↦ iv.tNon s (s.ps.getD j default)) iv.m + iv.tTop s

/-- `u_C ≤ uC`. -/
def uC : ℕ := mulHi P (mulHi P (expHi (mulHi P s.dn iv.n2)) ipiH) (s.ash + iv.sig s)

/-- The total, and `Λ ≤ c L₁/log L₁`. -/
def U : ℕ := iv.uA + iv.uB s + iv.uC s
def Lam : ℕ := mulLo P iv.cn (divLo P iv.n1 iv.lL)

/-- The checks for the interval. -/
def check : Bool :=
  iv.n1 % 2 == 0 && iv.n2 % 2 == 0 && iv.n1 < iv.n2 && 3 * one ≤ iv.n1 &&
    iv.nl + 10 * one ≤ iv.h1 + l8lo.toNat && 0 ≤ l8lo && iv.nl ≤ iv.h1 &&
    iv.j0 < s.ps.length && iv.m < s.ps.length &&
    logLe iv.n1 iv.lL &&
    -- the arguments of `expHi` are at most `2^{P+12}`
    iv.nl ≤ 2 ^ (P + nsq) && iv.ex2Arg ≤ 2 ^ (P + nsq) && iv.R2Arg s ≤ 2 ^ (P + nsq) &&
    iv.mxArg s ≤ 2 ^ (P + nsq) && mulHi P s.dn iv.n2 ≤ 2 ^ (P + nsq) &&
    iv.tkArg s ≤ 2 ^ (P + nsq) && 0 ≤ iv.lR &&
    -- the top piece
    ((iv.pm s).b : ℤ) < iv.ltL &&
    (iv.m + 1 == s.ps.length || iv.ltH s ≤ ((iv.pm s).b' : ℤ)) &&
    iv.U s ≤ expLo iv.Lam

end Iv

end MertensNote.GBound
