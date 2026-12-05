#!/usr/bin/env python3
"""A line-by-line Python transcription of the computable functions of
`MertensNote/QRH/Num/GBoundQ.lean` (the check of `G` of Lemma 4.4 under QRH(7/8), in the scaled
fixed point of `GBoundL`), with helpers that choose the data. It is not trusted: the kernel
recomputes everything.

Differences with `gboundl_ref.py` (RH):
* `κ* = (κ(δ) + κ(δ̄))/2`, `δ̄ = δ + 3/4`: `w = -log(1 - u) ∈ [wl, wh]`, `w̄ = -log(1 - ū) ∈ [wbl, wbh]`;
* `R*(t) = (J_{1/2}(δ)/2 + J_{1/2}(δ̄)/2 + 0.675 κ*)/√(2t + 1) + 4 cosh²(log N/16)(J₁(δ) + J₁(δ̄))/t²`;
* `T_i = 8 e^{L_i/8 - l}`, `Δ₁ = e^{-7L₁/8} Δ`, `σ = 7/8 + δ`, `δ ≤ 1/16`.
"""
import os as _os, sys as _sys
HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, HERE)
import math
import sys

import mpmath as mp

from sbound_ref import P, TWO_P, mulLo, mulHi, divLo, divHi, natsub, toNat, expNegLo, expNegHi  # noqa
from sbound_ref import Pair as SPair  # noqa: E402
import sbound_ref as R  # noqa: E402
import gbound_ref as GB  # noqa: E402
import gboundl_ref as GL  # noqa: E402
from gboundl_ref import (expHi, logUp, logDn, rangeOk, scSum, lean_div, log_up, log_dn, isq,  # noqa
                         sqrtH, L12PI, LZ0, NSQ, LIM)

mp.mp.dps = 80
ONE = TWO_P
expLo = GB.expLo
L2LO, L2HI, LPILO, L2PILO = GB.L2LO, GB.L2HI, GB.LPILO, GB.L2PILO
L8LO, L8HI = GB.L8LO, GB.L8HI
PILO, PIHI, Z0, S999, Y2, IPIH, C32, E2HI = (GB.PILO, GB.PIHI, GB.Z0, GB.S999, GB.Y2, GB.IPIH,
                                              GB.C32, GB.E2HI)
C675 = (27 * ONE + 39) // 40          # 0.675 ≤ C675/2^64


KEXACT = 60          # P_k(V), P_k(λV) summed in full for k ≤ KEXACT (and V ≤ 2^12)


def pkLo(x, k):
    """`GBound.Piece.pkLo`: P_k(x) ≥ 1 + Σ_{1 ≤ i ≤ k} powLo(x, 2i)/(2i)!"""
    acc = ONE
    for i in range(1, k + 1):
        acc += R.powLo(x, 2 * i) // math.factorial(2 * i)
    return acc


def coshH(x):
    """`GBound.Piece.coshH`"""
    return (expHi(x) + expHi(-x) + 1) // 2


def chhQ(k):
    """cosh(log N/16) ≤ chhQ/2^64, log N = k/4"""
    e = k * 2 ** (P - 6)
    return (expHi(e) + expHi(-e) + 1) // 2


class QP:
    """the δ̄ data of `QRH/Num/CoefQ.lean` (`QP`)"""

    def __init__(self, k, dn):
        self.k, self.dn = k, dn
        self.dnb = dn + 3 * 2 ** (P - 2)
        self.xub = self.dnb * k // 4
        self.ubl = expLo(-self.xub)
        self.ubh = expHi(-self.xub)


def okL(pr):
    return (0 < pr.k and 0 < pr.dn and pr.dn * pr.k % 4 == 0 and pr.xu <= ONE and pr.uh < ONE and
            0 < mulLo(natsub(ONE, pr.uh), natsub(ONE, pr.uh)))


def okB(qb):
    return qb.ubh < ONE and 0 < mulLo(natsub(ONE, qb.ubh), natsub(ONE, qb.ubh))


def wOk(pr, wl, wh):
    return R.expBigHi(wh) <= natsub(ONE, pr.uh) and natsub(ONE, pr.ul) <= R.expBigLo(wl)


def wOkB(qb, wbl, wbh):
    return R.expBigHi(wbh) <= natsub(ONE, qb.ubh) and natsub(ONE, qb.ubl) <= R.expBigLo(wbl)


def w_bounds(uL, uH):
    """`w = -log(1 - u)`: (wl, wh) with expBigHi(wh) ≤ 1 - uH and 1 - uL ≤ expBigLo(wl)"""
    u = mp.mpf(uH) / ONE
    wh = int(mp.ceil(-mp.log(1 - u) * ONE)) + 2 ** 22
    while not R.expBigHi(wh) <= natsub(ONE, uH):
        wh += 2 ** 22
    u = mp.mpf(uL) / ONE
    wl = max(0, int(mp.floor(-mp.log(1 - u) * ONE)) - 2 ** 22)
    while not natsub(ONE, uL) <= R.expBigLo(wl):
        wl = max(0, wl - 2 ** 22)
    return wl, wh


class PieceQ:
    """`GBoundQ.PieceQ`. `lg = (lg1, lgm1, lgl, lgml)`: upper bounds for log G* at 1, -1, λ, -λ."""

    def __init__(self, k, dn, J, Jb, b, b2, S, kj=0, cn=0, lamn=0, lg=(0, 0, 0, 0), sg=0):
        self.pr = SPair(k, dn, 0, J)
        self.qb = QP(k, dn)
        self.J, self.Jb = J, Jb
        pr, qb = self.pr, self.qb
        self.S, self.b, self.b2 = S, b, b2
        self.wl, self.wh = w_bounds(pr.ul, pr.uh)
        self.wbl, self.wbh = w_bounds(qb.ubl, qb.ubh)
        self.k, self.cn, self.lamn, self.sg = kj, cn, lamn, sg
        self.lg1, self.lgm1, self.lgl, self.lgml = lg
        lam = pr.lam
        self.kl = divLo(self.wl + self.wbl, 2 * lam)
        self.kh = divHi(self.wh + self.wbh, 2 * lam)
        self.J0h = divHi(4 * pr.uh, mulLo(lam, natsub(ONE, pr.uh)))
        self.J1h = divHi(4 * (divHi(mulHi(pr.uh, pr.xu), natsub(ONE, pr.uh)) + self.wh), mulLo(lam, lam))
        self.Jb0h = divHi(4 * qb.ubh, mulLo(lam, natsub(ONE, qb.ubh)))
        self.Jb1h = divHi(4 * (divHi(mulHi(qb.ubh, qb.xub), natsub(ONE, qb.ubh)) + self.wbh), mulLo(lam, lam))
        self.rJa = math.isqrt(self.J0h * self.J1h) + 1
        self.rJb = math.isqrt(self.Jb0h * self.Jb1h) + 1
        self.rb = isq(b)
        self.r2 = isq(2 * ONE)
        self.ch2 = mulHi(chhQ(k), chhQ(k))
        self.vneg = natsub(toNat(L2PILO), (expHi(-b) + 1) // 2)
        self.Sm = S
        self.lE = 0
        self.i = 0
        self.lV = self.ly = self.ln2 = self.li = self.la = self.llh = 0
        self.lN = self.lD = 0
        if kj:
            self.choose()

    # `J_{1/2}(δ)/2 + J_{1/2}(δ̄)/2 + 0.675 κ* ≤ rJ`
    @property
    def rJ(self):
        return (self.rJa + self.rJb + 1) // 2 + mulHi(C675, self.kh)

    def Rhi(self, b, r):
        return mulHi(self.rJ, r) + 4 * mulHi(mulHi(self.ch2, self.J1h + self.Jb1h), expHi(-(2 * b)))

    @property
    def cArg(self):
        return self.Rhi(self.b, self.rb) - mulLo(self.kl, self.vneg)

    @property
    def chi(self):
        return self.cArg + self.Sm

    @property
    def omArg(self):
        return self.cArg + mulHi(self.kh, self.b) - self.b

    @property
    def msArg(self):
        return mulHi(self.kh, Y2) + self.Rhi(2 * ONE, self.r2) + self.S

    @property
    def xh(self):
        return divHi(natsub(ONE, expLo(-mulHi(self.kh, natsub(self.b2, self.b)))), self.kl)

    @property
    def yl(self):
        return divLo(natsub(ONE, expHi(-mulLo(self.kl + 2 * ONE, natsub(self.b2, self.b)))), self.kh + 2 * ONE)

    @property
    def d2(self):
        return divHi(2 * ONE, mulLo(self.kl, self.kl + 2 * ONE))

    @property
    def ik(self):
        return divLo(ONE, self.kh)

    @property
    def ik2(self):
        return divHi(ONE, self.kl + 2 * ONE)

    # ---- 𝔐, 𝔈 (as in GBoundL)
    @property
    def VH(self):
        return self.S + self.cn

    @property
    def rH(self):
        q = (2 * self.k + 3) * (2 * self.k + 4)
        return (mulHi(self.VH, self.VH) + (q - 1)) // q

    @staticmethod
    def lfLo(n, l):
        return n * l - n * ONE + lean_div(l + L2PILO, 2)

    @staticmethod
    def lfHi(n, l):
        return n * l - n * ONE + lean_div(l + 1, 2) + ONE

    @property
    def lcosh(self):
        return self.VH - L2LO + expHi(-(2 * self.VH))

    @property
    def ltail(self):
        return ((2 * self.k + 2) * self.lV - self.lfLo(2 * self.k + 2, self.ln2) +
                divHi(self.rH, natsub(ONE, self.rH)))

    @property
    def lnum(self):
        if self.lN != 0:
            return self.lN
        return min(self.lcosh, self.ltail) if self.rH < ONE else self.lcosh

    @property
    def lden(self):
        if self.lD != 0:
            return self.lD
        if self.i == 0:
            return 0
        return max(0, (2 * self.i) * self.ly - self.lfHi(2 * self.i, self.li))

    @property
    def yL(self):
        """λV ≥ yL"""
        return mulLo(self.lamn, self.VH)

    def numOk(self):
        """cosh V - P_k(V) ≤ e^{lN}"""
        return self.VH <= LIM and natsub(coshH(self.VH), pkLo(self.VH, self.k)) <= expLo(self.lN)

    def denOk(self):
        """e^{lD} ≤ P_k(λV)"""
        return logDn(pkLo(self.yL, self.k), self.lD)

    @property
    def lr(self):
        return self.lnum - self.lden

    def mExps(self):
        c = self.cn
        return [self.lg1, self.lgm1 - 2 * c, -c + self.lr + mulHi(self.lamn, c) + self.lgl,
                -c + self.lr - mulLo(self.lamn, c) + self.lgml]

    def mTerms(self):
        return [x - self.Sm for x in self.mExps()]

    @property
    def aL(self):
        return divLo(2 * self.k * ONE, mulHi(self.sg, self.sg))

    @property
    def aH(self):
        return divHi(2 * self.k * ONE, mulLo(self.sg, self.sg))

    @property
    def bH(self):
        return expHi(self.pr.lam // 2)

    @property
    def b2H(self):
        return mulHi(mulHi(self.lamn, self.lamn), self.bH)

    def eArg(self, sH):
        return (mulHi(min(self.aH, sH), mulHi(self.sg, self.sg)) + 1) // 2

    def lch(self, sH):
        """log cosh(μc) ≤ x - log 2 + e^{-2x}, x = μc ≤ xH"""
        x = mulHi(sqrtH(min(self.aH, sH)), self.cn)
        return x - L2LO + expHi(-(2 * x))

    @property
    def lE1(self):
        return (self.k * max(self.pr.lam // 2 - self.la, 0) + self.lch(self.bH) + self.eArg(self.bH))

    @property
    def lE2(self):
        return (self.k * max(2 * self.llh + self.pr.lam // 2 - self.la, 0) + self.lch(self.b2H) +
                self.eArg(self.b2H))

    def eExps(self):
        return [L12PI - self.cn + self.lE1, L12PI - self.cn + self.lr + self.lE2]

    def eTerms(self):
        return [x - self.lE for x in self.eExps()]

    def mOk(self):
        if self.k == 0:
            return self.S <= self.Sm
        c = [0 < self.lamn, self.kh < ONE, 0 < mulLo(self.sg, self.sg), self.i <= self.k,
             logUp(self.VH, self.lV), logDn((2 * self.k + 2) * ONE, self.ln2),
             self.i == 0 or (logDn(mulLo(self.lamn, self.VH), self.ly) and logUp(2 * self.i * ONE, self.li)),
             logDn(self.aL, self.la), logUp(self.lamn, self.llh),
             self.pr.lam // 2 <= LIM, rangeOk(self.mTerms()), rangeOk(self.eTerms()),
             self.lN == 0 or self.numOk(), self.lD == 0 or self.denOk()]
        if not all(c):
            return False
        return scSum([(x, ONE) for x in self.mTerms()]) <= ONE and scSum([(x, ONE) for x in self.eTerms()]) <= ONE

    def choose(self):
        """the logarithms, i, Sm and lE"""
        V = self.VH
        self.lV = log_up(V)
        self.ln2 = log_dn((2 * self.k + 2) * ONE)
        y = mulLo(self.lamn, V)
        yv = mp.mpf(y) / ONE
        i = min(self.k, max(0, int(mp.nint(yv / 2))))
        self.i = i
        if i:
            self.ly = log_dn(y)
            self.li = log_up(2 * i * ONE)
        self.la = log_dn(self.aL)
        self.llh = log_up(self.lamn)
        if self.k <= KEXACT and self.VH <= LIM:
            self.lN = log_up(natsub(coshH(self.VH), pkLo(self.VH, self.k)))
            if self.lN == 0:
                self.lN = 1
            assert self.numOk()
            self.lD = log_dn(pkLo(self.yL, self.k))
            if self.lD == 0:
                self.lD = -1
            assert self.denOk()
        self.Sm = max(0, GL.PieceL.least_lse(self.mExps()))
        self.lE = GL.PieceL.least_lse(self.eExps())

    def ok(self):
        pr, qb = self.pr, self.qb
        lam = pr.lam
        return (okL(pr) and okB(qb) and wOk(pr, self.wl, self.wh) and wOkB(qb, self.wbl, self.wbh) and
                pr.k * 2 ** (P - 6) <= LIM and
                self.J0h * self.J1h <= self.rJa * self.rJa and self.Jb0h * self.Jb1h <= self.rJb * self.rJb and
                0 < self.kl and GB.rsqOk(self.b, self.rb) and GB.rsqOk(2 * ONE, self.r2) and
                0 < mulLo(lam, natsub(ONE, pr.uh)) and 0 < mulLo(lam, natsub(ONE, qb.ubh)) and
                0 < mulLo(lam, lam) and 0 < mulLo(self.kl, self.kl + 2 * ONE) and
                (expHi(-self.b) + 1) // 2 <= toNat(L2PILO) and 0 < self.b and self.mOk())


def chain_ok(ps):
    return all(p.b2 == q.b and p.b < p.b2 for p, q in zip(ps[:-1], ps[1:]))


class PSetQ:
    def __init__(self, dn, ps, rr=None, la=None):
        self.dn, self.ps = dn, ps
        self.sn = 7 * 2 ** (P - 3) + dn
        self.xa = divHi(E2HI, self.sn)
        self.rr = rr if rr is not None else math.isqrt(self.xa * self.xa + 2 ** (2 * P)) + 1
        if la is None:
            la = int(mp.ceil(mp.log(mp.mpf(self.xa + self.rr) / ONE) * ONE)) + 2 ** 18
        self.la = la
        self.ash = (mulHi(Z0, toNat(la)) + mulHi(mulHi(Z0, mulHi(E2HI, E2HI + ONE)), expHi(-(20 * ONE))))

    def ok(self):
        return (0 < self.dn and self.dn <= 2 ** (P - 4) and len(self.ps) > 0 and self.ps[0].b == 2 * ONE and
                chain_ok(self.ps) and all(p.pr.dn == self.dn and p.ok() for p in self.ps) and
                self.xa * self.xa + 2 ** (2 * P) <= self.rr * self.rr and GB.logLe(self.xa + self.rr, self.la))


class IvQ:
    def __init__(self, s, n1, n2, nl, cn, j0=None, m=None, lL=None):
        self.s, self.n1, self.n2, self.nl, self.cn = s, n1, n2, nl, cn
        self.h1, self.h2 = n1 // 8, n2 // 8
        self.a1, self.a2 = natsub(self.h1, nl), natsub(self.h2, nl)
        self.iT1 = (expHi(-self.a1) + 7) // 8
        self.iT2 = (expHi(-self.a2) + 7) // 8
        self.lL = lL if lL is not None else log_up(n1, 2 ** 18)
        self.Lam = mulLo(cn, divLo(n1, self.lL))
        self.lL1 = self.lL + divHi(ONE, n1)
        self.etaArg = self.lL1 + self.lL - self.a1 - L8LO - LPILO
        self.uAY = divHi(ONE + expHi(self.etaArg), 6 * ONE)
        self.c1h = ONE + divHi(ONE, n1)
        self.kp = divHi(mulHi(2 * self.c1h, natsub(self.c1h, s.sn)), mulLo(PILO, S999))
        self.ex2Arg = 2 * nl - self.h1
        self.lR = L8HI + self.a2 - L2PILO + mulHi(2 * PIHI, self.iT2)
        self.mxArg = mulHi(s.dn, n1) + 2 * nl - 2 * self.h1
        self.Ah = ONE + mulHi(s.sn, self.iT1)
        self.A2 = mulHi(self.Ah, self.Ah)
        self.lTH = L8HI + self.a2
        self.ltH = self.lTH + mulHi(s.sn, self.iT1)
        self.ltL = L8LO + self.a2
        ps = s.ps
        self.m = m if m is not None else max(j for j, pc in enumerate(ps) if pc.b < self.ltL)
        if j0 is None:
            j0 = min(range(len(ps)), key=lambda j: self.uBsum(j))
        self.j0 = j0

    def R2Arg(self, j0):
        return mulHi(self.s.ps[j0].kh, toNat(self.lR))

    def lmx(self, j0):
        return max(max(LZ0, self.s.ps[j0].msArg) + self.mxArg, ONE + self.lL1 + self.ex2Arg)

    def uBterms(self, j0):
        L = self.Lam
        s = self.s
        return [(-7 * self.h1 - L, C32),
                (ONE + self.lL1 + self.ex2Arg - L, (mulHi(s.sn, s.sn) + self.kp + 63) // 64),
                (self.R2Arg(j0) + self.lmx(j0) - L, (self.kp + 63) // 64)]

    def uBsum(self, j0):
        ts = self.uBterms(j0)
        if not rangeOk([x for x, _ in ts]):
            return float('inf')
        return scSum(ts)

    def tNonY(self, pc):
        return natsub(mulHi(self.A2, pc.xh), mulLo(expLo(-2 * (self.lTH - pc.b2)), pc.yl))

    def top(self):
        pm = self.s.ps[self.m]
        tkArg = mulHi(pm.kh, toNat(self.ltH))
        rk = expLo(-mulHi(pm.kh, toNat(self.ltH - pm.b)))
        rk2 = expHi(-mulLo(pm.kl + 2 * ONE, toNat(self.ltL - pm.b)))
        br = natsub(pm.d2 + mulHi(rk2, pm.ik2), mulLo(rk, pm.ik))
        return tkArg, mulHi(self.A2, br)

    def tEY(self, pc):
        return natsub(self.A2, expLo(2 * (pc.b - self.lTH)))

    def sigTerms(self):
        ps = self.s.ps
        out = [(ps[j].chi + mulHi(ps[j].kh, ps[j].b2), self.tNonY(ps[j])) for j in range(self.m)]
        tkArg, tY = self.top()
        out.append((ps[self.m].chi + tkArg, tY))
        out += [(ps[j].omArg + ps[j].lE, self.tEY(ps[j])) for j in range(self.m + 1) if ps[j].k != 0]
        return out

    def terms(self):
        s = self.s
        L = self.Lam
        dL = mulHi(s.dn, self.n2)
        return ([(self.nl - L, self.uAY)] + self.uBterms(self.j0) + [(dL - L, mulHi(IPIH, s.ash))] +
                [(dL + x - L, mulHi(IPIH, y)) for x, y in self.sigTerms()])

    def check(self):
        s = self.s
        ps = s.ps
        if not (self.j0 < len(ps) and self.m < len(ps)):
            return False, None
        pm = ps[self.m]
        conds = [self.n1 % 8 == 0, self.n2 % 8 == 0, self.n1 < self.n2, 16 * ONE <= self.n1,
                 self.nl + 10 * ONE <= self.h1 + toNat(L8LO), 0 <= L8LO, self.nl <= self.h1,
                 logUp(self.n1, self.lL), 0 < self.lL, rangeOk([self.etaArg]), 0 <= self.lR,
                 pm.b < self.ltL, self.m + 1 == len(ps) or self.ltH <= pm.b2]
        if not all(conds):
            return False, conds
        ts = self.terms()
        if not rangeOk([x for x, _ in ts]):
            return False, 'range'
        tot = scSum(ts)
        return tot <= ONE, tot

    def cval(self):
        """the c for which the check would just pass: log U / (L1/log L1)"""
        ts = self.terms()
        Rm = max(x for x, _ in ts)
        tot = mp.fsum(mp.e ** (mp.mpf(x - Rm) / ONE) * mp.mpf(y) / ONE for x, y in ts)
        lU = (mp.mpf(Rm + self.Lam) / ONE) + mp.log(tot)
        L1 = mp.mpf(self.n1) / ONE
        return lU * mp.log(L1) / L1
