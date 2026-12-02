#!/usr/bin/env python3
"""A line-by-line Python transcription of the computable functions of
`MertensNote/Numerics/GBoundL.lean` (the check of `G` in scaled fixed point, for large `x`), with
helpers that choose the data (the logarithms of a piece, `Sm`, `lE`, and `lL`, `j0`, `m` of an
interval). It is not trusted: the kernel recomputes everything.
"""
import math
import os
import sys

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sbound_ref import P, TWO_P, mulLo, mulHi, divLo, divHi, natsub, toNat, expNegLo, expNegHi  # noqa
from sbound_ref import Pair as SPair  # noqa: E402
import gbound_ref as GB  # noqa: E402

mp.mp.dps = 80
ONE = TWO_P
NSQ = 12
LIM = 2 ** (P + NSQ)
expLo = GB.expLo
L2LO, L2HI, LPILO, L2PILO = GB.L2LO, GB.L2HI, GB.LPILO, GB.L2PILO
L8LO, L8HI, L16HI = GB.L8LO, GB.L8HI, GB.L16HI
PILO, PIHI, Z0, S999, Y2, IPIH, C32, E2HI = (GB.PILO, GB.PIHI, GB.Z0, GB.S999, GB.Y2, GB.IPIH,
                                              GB.C32, GB.E2HI)
L12PI = 66954976253505662348
LZ0 = 51533121041963534849


def expHi(z):
    """`ExpSq.expHi`, as Lean computes it (valid as a bound only for z <= 2^76)."""
    if z >= 0:
        n1 = (z + (2 ** NSQ - 1)) // 2 ** NSQ
        return GB.sqHi(NSQ, divHi(ONE, max(expNegLo(n1), 1)))
    m = -z
    return GB.sqHi(NSQ, expNegHi(min(m // 2 ** NSQ, ONE)))


def logUp(y, l):
    return y <= expLo(l)


def logDn(y, l):
    return l <= LIM and expHi(l) <= y


def consts_ok():
    return logUp(12 * PIHI, L12PI) and logUp(Z0, LZ0)


def rangeOk(xs):
    return all(x <= LIM for x in xs)


def scSum(ts):
    return sum(mulHi(expHi(x), y) for x, y in ts)


def lean_div(a, b):
    """`/` on ℤ (Int.ediv), for b > 0: floor"""
    assert b > 0
    return a // b


# ------------------------------------------------------------------ logarithms for the data
def log_up(y, slack=2 ** 24):
    """an l with fx y <= e^{fz l} (checked by logUp)"""
    l = int(mp.ceil(mp.log(mp.mpf(y) / ONE) * ONE)) + slack
    while not logUp(y, l):
        l += slack
    return l


def log_dn(y, slack=2 ** 24):
    l = int(mp.floor(mp.log(mp.mpf(y) / ONE) * ONE)) - slack
    while not logDn(y, l):
        l -= slack
    return l


def chhL(k):
    e = k * 2 ** (P - 4)
    return (expHi(e) + expHi(-e) + 1) // 2


def okL(pr):
    return (0 < pr.k and 0 < pr.dn and pr.dn * pr.k % 4 == 0 and pr.xu <= ONE and pr.uh < ONE and
            0 < mulLo(natsub(ONE, pr.uh), natsub(ONE, pr.uh)))


def wOk(pr, wl, wh):
    from sbound_ref import expBigLo, expBigHi
    return expBigHi(wh) <= natsub(ONE, pr.uh) and natsub(ONE, pr.ul) <= expBigLo(wl)


def isq(b):
    y = 2 * expLo(b) + ONE
    r = int(mp.ceil(mp.mpf(2) ** 96 / mp.sqrt(mp.mpf(y)))) + 2
    assert GB.rsqOk(b, r)
    return r


def sqrtH(x):
    return math.isqrt(x * ONE) + 1


class PieceL:
    """`GBoundL.PieceL`. `lg = (lg1, lgm1, lgl, lgml)`: upper bounds for log G at 1, -1, λ, -λ."""

    def __init__(self, k, dn, wl, wh, b, b2, S, kj=0, cn=0, lamn=0, lg=(0, 0, 0, 0), sg=0,
                 J=1, rJ=None, rb=None, r2=None):
        self.pr = SPair(k, dn, 2, J)
        pr = self.pr
        self.S, self.wl, self.wh, self.b, self.b2 = S, wl, wh, b, b2
        self.k, self.cn, self.lamn, self.sg = kj, cn, lamn, sg
        self.lg1, self.lgm1, self.lgl, self.lgml = lg
        self.kl = divLo(wl, pr.lam)
        self.kh = divHi(wh, pr.lam)
        self.J0h = divHi(4 * pr.uh, mulLo(pr.lam, natsub(ONE, pr.uh)))
        self.J1h = divHi(4 * (divHi(mulHi(pr.uh, pr.xu), natsub(ONE, pr.uh)) + wh), mulLo(pr.lam, pr.lam))
        self.rJ = rJ if rJ is not None else math.isqrt(self.J0h * self.J1h) + 1
        self.rb = rb if rb is not None else isq(b)
        self.r2 = r2 if r2 is not None else isq(2 * ONE)
        self.ch2 = mulHi(chhL(k), chhL(k))
        self.vneg = natsub(toNat(L2PILO), (expHi(-b) + 1) // 2)
        self.cArg = self.Rhi(b, self.rb) - mulLo(self.kl, self.vneg)
        self.omArg0 = self.cArg + mulHi(self.kh, b) - b
        self.msArg = mulHi(self.kh, Y2) + self.Rhi(2 * ONE, self.r2) + S
        self.xh = divHi(natsub(ONE, expLo(-mulHi(self.kh, natsub(b2, b)))), self.kl)
        self.yl = divLo(natsub(ONE, expHi(-mulLo(self.kl + 2 * ONE, natsub(b2, b)))), self.kh + 2 * ONE)
        self.d2 = divHi(2 * ONE, mulLo(self.kl, self.kl + 2 * ONE))
        self.ik = divLo(ONE, self.kh)
        self.ik2 = divHi(ONE, self.kl + 2 * ONE)
        self.Sm = S
        self.lE = 0
        self.i = 0
        self.lV = self.ly = self.ln2 = self.li = self.la = self.llh = 0
        if kj:
            self.choose()

    def Rhi(self, b, r):
        return mulHi(self.rJ, r) + 2 * mulHi(mulHi(self.ch2, self.J1h), expHi(-(2 * b)))

    @property
    def chi(self):
        return self.cArg + self.Sm

    @property
    def omArg(self):
        return self.omArg0

    # ---- 𝔐, 𝔈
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
        return (2 * self.k + 2) * self.lV - self.lfLo(2 * self.k + 2, self.ln2) + divHi(self.rH, natsub(ONE, self.rH))

    @property
    def lnum(self):
        return min(self.lcosh, self.ltail) if self.rH < ONE else self.lcosh

    @property
    def lden(self):
        if self.i == 0:
            return 0
        return max(0, (2 * self.i) * self.ly - self.lfHi(2 * self.i, self.li))

    @property
    def lr(self):
        return self.lnum - self.lden

    def mExps(self):
        """the exponents of 𝔐, before subtracting Sm"""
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

    @property
    def lE1(self):
        return (self.k * max(self.pr.lam // 2 - self.la, 0) + mulHi(sqrtH(min(self.aH, self.bH)), self.cn) +
                self.eArg(self.bH))

    @property
    def lE2(self):
        return (self.k * max(2 * self.llh + self.pr.lam // 2 - self.la, 0) +
                mulHi(sqrtH(min(self.aH, self.b2H)), self.cn) + self.eArg(self.b2H))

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
             self.pr.lam // 2 <= LIM, rangeOk(self.mTerms()), rangeOk(self.eTerms())]
        if not all(c):
            return False
        return scSum([(x, ONE) for x in self.mTerms()]) <= ONE and scSum([(x, ONE) for x in self.eTerms()]) <= ONE

    @staticmethod
    def least_lse(xs, slack=2 ** 30):
        """a value l (close to log sum e^{x_i}) with sum expHi(x_i - l) <= ONE"""
        R = max(xs)
        tot = mp.fsum(mp.e ** (mp.mpf(x - R) / ONE) for x in xs)
        l = R + int(mp.ceil(mp.log(tot) * ONE)) + slack
        while scSum([(x - l, ONE) for x in xs]) > ONE:
            l += slack
        return l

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
        self.Sm = max(0, self.least_lse(self.mExps()))
        self.lE = self.least_lse(self.eExps())

    def ok(self):
        pr = self.pr
        return (okL(pr) and wOk(pr, self.wl, self.wh) and pr.k * 2 ** (P - 4) <= LIM and
                self.J0h * self.J1h <= self.rJ * self.rJ and 0 < self.kl and GB.rsqOk(self.b, self.rb) and
                GB.rsqOk(2 * ONE, self.r2) and 0 < mulLo(pr.lam, natsub(ONE, pr.uh)) and
                0 < mulLo(pr.lam, pr.lam) and 0 < mulLo(self.kl, self.kl + 2 * ONE) and
                (expHi(-self.b) + 1) // 2 <= toNat(L2PILO) and 0 < self.b and self.mOk())


def chain_ok(ps):
    return all(p.b2 == q.b and p.b < p.b2 for p, q in zip(ps[:-1], ps[1:]))


class PSetL:
    def __init__(self, dn, ps, rr=None, la=None):
        self.dn, self.ps = dn, ps
        self.sn = 2 ** (P - 1) + dn
        self.xa = divHi(E2HI, self.sn)
        self.rr = rr if rr is not None else math.isqrt(self.xa * self.xa + 2 ** (2 * P)) + 1
        if la is None:
            la = int(mp.ceil(mp.log(mp.mpf(self.xa + self.rr) / ONE) * ONE)) + 2 ** 18
        self.la = la
        self.ash = (mulHi(Z0, toNat(la)) + mulHi(mulHi(Z0, mulHi(E2HI, E2HI + ONE)), expHi(-(20 * ONE))))

    def ok(self):
        return (0 < self.dn and self.dn <= 2 ** (P - 2) and len(self.ps) > 0 and self.ps[0].b == 2 * ONE and
                chain_ok(self.ps) and all(p.pr.dn == self.dn and p.ok() for p in self.ps) and
                self.xa * self.xa + 2 ** (2 * P) <= self.rr * self.rr and GB.logLe(self.xa + self.rr, self.la))


class IvL:
    def __init__(self, s, n1, n2, nl, cn, j0=None, m=None, lL=None):
        self.s, self.n1, self.n2, self.nl, self.cn = s, n1, n2, nl, cn
        self.h1, self.h2 = n1 // 2, n2 // 2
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
        self.mxArg = mulHi(s.dn, n1) + 2 * nl - n1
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
        return [(-self.h1 - L, C32),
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
        conds = [self.n1 % 2 == 0, self.n2 % 2 == 0, self.n1 < self.n2, 3 * ONE <= self.n1,
                 self.nl + 10 * ONE <= self.h1 + toNat(L8LO), 0 <= L8LO, self.nl <= self.h1,
                 logUp(self.n1, self.lL), 0 < self.lL, rangeOk([self.etaArg]), 0 <= self.lR,
                 pm.b < self.ltL, self.m + 1 == len(ps) or self.ltH <= pm.b2]
        if not all(conds):
            return False, None
        ts = self.terms()
        if not rangeOk([x for x, _ in ts]):
            return False, None
        tot = scSum(ts)
        return tot <= ONE, tot

    def cval(self):
        """the c for which the check would just pass: log U / (L1/log L1)"""
        ts = self.terms()
        R = max(x for x, _ in ts)
        tot = mp.fsum(mp.e ** (mp.mpf(x - R) / ONE) * mp.mpf(y) / ONE for x, y in ts)
        lU = (mp.mpf(R + self.Lam) / ONE) + mp.log(tot)
        L1 = mp.mpf(self.n1) / ONE
        return lU * mp.log(L1) / L1
