#!/usr/bin/env python3
"""A line-by-line Python transcription of the computable functions of
`MertensNote/Numerics/ExpSq.lean` and `MertensNote/Numerics/GBound.lean`.

`scripts/gen_gbound.py` uses it to choose the data of the certificate for `G` (Lemma 4.4) and to
know that every check passes before the kernel is asked. It is not trusted: the kernel recomputes
everything.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sbound_ref import (P, TWO_P, mulLo, mulHi, divLo, divHi, natsub, toNat, expNegLo,  # noqa: E402
                        expNegHi, expBigLo, expBigHi, powHi, powLo)

ONE = TWO_P
NSQ = 12
LIM = 2 ** (P + NSQ)


def sqHi(k, x):
    for _ in range(k):
        x = mulHi(x, x)
    return x


def sqLo(k, x):
    for _ in range(k):
        x = mulLo(x, x)
    return x


def expHi(z):
    """upper bound for e^{z/2^64}; z <= 2^(P+12)"""
    assert z <= LIM
    if z >= 0:
        n = z
        n1 = (n + (2 ** NSQ - 1)) // 2 ** NSQ
        return sqHi(NSQ, divHi(ONE, max(expNegLo(n1), 1)))
    m = -z
    return sqHi(NSQ, expNegHi(min(m // 2 ** NSQ, ONE)))


def expLo(z):
    if z >= 0:
        return sqLo(NSQ, divLo(ONE, expNegHi(min(z // 2 ** NSQ, ONE))))
    m = -z
    if m <= LIM:
        return sqLo(NSQ, expNegLo((m + (2 ** NSQ - 1)) // 2 ** NSQ))
    return 0


def logLe(y, l):
    return 0 <= l and mulHi(y, expHi(-l)) <= ONE


def logGe(y, l):
    return ONE <= mulLo(y, expLo(-l))


def lean_tdiv(a, b):
    """Lean's `/` on ℤ (Int.div rounds toward zero? Mathlib's `/` on Int is `Int.ediv`)."""
    q = a // b
    return q


# ---------------------------------------------------------------- GBound.lean
from sbound_ref import Pair as SPair  # noqa: E402

PILO = 57952155664616982739
PIHI = 57952155664616982740
Z0 = 301419798164414073406
S999 = 18428297329635842064
L2LO = 12786308645202655659 - 2 ** 18
L2HI = 12786308645202655660 + 2 ** 18
LPILO = 21116539237790634173 - 2 ** 18
S2 = 13043817825332782213 + 2 ** 12

EHI = expHi(ONE)
E2LO = expLo(2 * ONE)
E2HI = expHi(2 * ONE)
Y2 = divHi(ONE, 2 * E2LO)
IPIH = divHi(ONE, PILO)
C32 = divHi(32 * ONE, 3 * PILO)
L8LO = 3 * L2LO
L8HI = 3 * L2HI
L16HI = 4 * L2HI
L2PILO = L2LO + LPILO


def consts_ok():
    return (logGe(2 * ONE, L2LO) and logLe(2 * ONE, L2HI) and logGe(PILO, LPILO) and
            2 ** (2 * P) <= 2 * S2 * S2 and 0 < E2LO and 0 <= L2LO and 0 <= LPILO)


class Piece:
    def __init__(self, k, dn, M, J, S, wl, wh, b, b2, rJ=None, rb=None, r2=None,
                 kj=0, cn=0, lamn=0, g1=0, gm1=0, gl=0, gml=0, sg=0, Sm=None, lE=0):
        self.kj, self.cn, self.lamn = kj, cn, lamn
        self.g1, self.gm1, self.gl, self.gml, self.sg = g1, gm1, gl, gml, sg
        self.Sm = S if Sm is None else Sm
        self.lE = lE
        self.pr = SPair(k, dn, M, J)
        self.rb = rb if rb is not None else self.isq(b)
        self.r2 = r2 if r2 is not None else self.isq(2 * ONE)
        self.S, self.wl, self.wh, self.b, self.b2 = S, wl, wh, b, b2
        pr = self.pr
        self.kl = divLo(wl, pr.lam)
        self.kh = divHi(wh, pr.lam)
        self.J0h = divHi(4 * pr.uh, mulLo(pr.lam, natsub(ONE, pr.uh)))
        self.J1h = divHi(4 * (divHi(mulHi(pr.uh, pr.xu), natsub(ONE, pr.uh)) + wh),
                         mulLo(pr.lam, pr.lam))
        if rJ is None:
            import math
            rJ = math.isqrt(self.J0h * self.J1h) + 1
        self.rJ = rJ
        e4 = pr.k * 2 ** (P - 4)
        self.chh = (divHi(ONE, expBigLo(e4)) + expBigHi(e4) + 1) // 2
        self.ch2 = mulHi(self.chh, self.chh)
        self.vneg = natsub(toNat(L2PILO), (expHi(-b) + 1) // 2)
        self.cArg = self.Rhi(b, self.rb) - mulLo(self.kl, self.vneg)
        self.chi = self.cArg + self.Sm
        self.omArg = self.cArg + mulHi(self.kh, b) - b
        self.ec = expHi(self.chi)
        self.msArg = mulHi(self.kh, Y2) + self.Rhi(2 * ONE, self.r2) + S
        self.ms = max(Z0, expHi(self.msArg))
        self.ek = expHi(mulHi(self.kh, b2))
        self.xh = divHi(natsub(ONE, expLo(-mulHi(self.kh, natsub(b2, b)))), self.kl)
        self.yl = divLo(natsub(ONE, expHi(-mulLo(self.kl + 2 * ONE, natsub(b2, b)))), self.kh + 2 * ONE)
        self.Mh = mulHi(self.ec, self.ek)
        self.px = mulHi(self.Mh, self.xh)
        self.py = mulLo(self.Mh, self.yl)
        self.d2 = divHi(2 * ONE, mulLo(self.kl, self.kl + 2 * ONE))
        self.ik = divLo(ONE, self.kh)
        self.ik2 = divHi(ONE, self.kl + 2 * ONE)

    # ---- k_j >= 1 (Proposition 3.3): `mOk`
    def VH(self):
        return self.S + self.cn

    def tailH(self):
        k = self.kj
        f = math.factorial(2 * k + 2)
        return (powHi(self.VH(), 2 * k + 2) + (f - 1)) // f

    def rH(self):
        k = self.kj
        q = (2 * k + 3) * (2 * k + 4)
        return (mulHi(self.VH(), self.VH()) + (q - 1)) // q

    @staticmethod
    def coshH(x):
        return (expHi(x) + expHi(-x) + 1) // 2

    def numH(self):
        rH = self.rH()
        if rH < ONE:
            return min(divHi(self.tailH(), ONE - rH), self.coshH(self.VH()))
        return self.coshH(self.VH())

    @staticmethod
    def pkLo(x, k):
        acc = ONE
        for i in range(1, k + 1):
            acc += powLo(x, 2 * i) // math.factorial(2 * i)
        return acc

    def denL(self):
        return self.pkLo(mulLo(self.lamn, self.VH()), self.kj)

    def rhoH(self):
        return divHi(self.numH(), self.denL())

    def Mb(self):
        e2c = expHi(-(2 * self.cn))
        ec1 = expHi(-self.cn)
        elc = expHi(mulHi(self.lamn, self.cn))
        emlc = expHi(-mulLo(self.lamn, self.cn))
        return (self.g1 + mulHi(e2c, self.gm1) +
                mulHi(mulHi(ec1, self.rhoH()), mulHi(elc, self.gl) + mulHi(emlc, self.gml)))

    @staticmethod
    def sqrtH(x):
        return math.isqrt(x * ONE) + 1

    def aL(self):
        return divLo(2 * self.kj * ONE, mulHi(self.sg, self.sg))

    def aH(self):
        return divHi(2 * self.kj * ONE, mulLo(self.sg, self.sg))

    def bL(self):
        return expLo(self.pr.lam // 2)

    def bH(self):
        return expHi(self.pr.lam // 2)

    def b2L(self):
        return mulLo(mulLo(self.lamn, self.lamn), self.bL())

    def b2H(self):
        return mulHi(mulHi(self.lamn, self.lamn), self.bH())

    def eArg(self, sH):
        return (mulHi(min(self.aH(), sH), mulHi(self.sg, self.sg)) + 1) // 2

    def eTerm(self, sL, sH):
        return mulHi(mulHi(powHi(divHi(sH, min(self.aL(), sL)), self.kj),
                           self.coshH(mulHi(self.sqrtH(min(self.aH(), sH)), self.cn))),
                     expHi(self.eArg(sH)))

    def Eb(self):
        ec1 = expHi(-self.cn)
        return mulHi(mulHi(12 * PIHI, ec1), self.eTerm(self.bL(), self.bH()) +
                     mulHi(self.rhoH(), self.eTerm(self.b2L(), self.b2H())))

    def mOk(self):
        if self.kj == 0:
            return self.S <= self.Sm
        return (0 < self.lamn and self.kh < ONE and 0 < mulLo(self.sg, self.sg) and 0 < self.denL() and
                0 < min(self.aL(), self.bL()) and 0 < min(self.aL(), self.b2L()) and
                self.VH() <= LIM and mulHi(self.lamn, self.cn) <= LIM and self.pr.lam // 2 <= LIM and
                mulHi(self.sqrtH(min(self.aH(), self.bH())), self.cn) <= LIM and
                mulHi(self.sqrtH(min(self.aH(), self.b2H())), self.cn) <= LIM and
                self.eArg(self.bH()) <= LIM and self.eArg(self.b2H()) <= LIM and
                self.Mb() <= expLo(self.Sm) and self.Eb() <= expLo(self.lE) and
                self.omArg + self.lE <= LIM)

    @staticmethod
    def least_log(x, lo):
        """the least l >= lo with x <= expLo(l)"""
        hi = 2 ** (P + 12)
        assert x <= expLo(hi)
        while lo < hi:
            mid = (lo + hi) // 2
            if x <= expLo(mid):
                hi = mid
            else:
                lo = mid + 1
        return lo

    def choose_Sm_Eh(self):
        """the smallest Sm >= 0 with Mb <= expLo(Sm), and the smallest lE with Eb <= expLo(lE)"""
        self.Sm = self.least_log(self.Mb(), 0)
        self.lE = self.least_log(self.Eb(), -2 ** (P + 12))
        self.chi = self.cArg + self.Sm
        self.ec = expHi(self.chi)
        self.Mh = mulHi(self.ec, self.ek)
        self.px = mulHi(self.Mh, self.xh)
        self.py = mulLo(self.Mh, self.yl)

    @staticmethod
    def isq(b):
        import mpmath as mp
        mp.mp.dps = 50
        y = 2 * expLo(b) + ONE
        r = int(mp.ceil(mp.mpf(2) ** 96 / mp.sqrt(mp.mpf(y)))) + 2
        assert rsqOk(b, r)
        return r

    def Rhi(self, b, r):
        return mulHi(self.rJ, r) + 2 * mulHi(mulHi(self.ch2, self.J1h), expHi(-(2 * b)))

    def ok(self):
        from sbound_ref import expBigLo as ebl
        pr = self.pr
        wok = expBigHi(self.wh) <= TWO_P - pr.uh and TWO_P - pr.ul <= ebl(self.wl)
        return (pr.ok() and wok and 0 < ebl(pr.k * 2 ** (P - 4)) and
                self.J0h * self.J1h <= self.rJ * self.rJ and 0 < self.kl and
                rsqOk(self.b, self.rb) and rsqOk(2 * ONE, self.r2) and
                0 < mulLo(pr.lam, natsub(ONE, pr.uh)) and 0 < mulLo(pr.lam, pr.lam) and
                0 < mulLo(self.kl, self.kl + 2 * ONE) and
                (expHi(-self.b) + 1) // 2 <= toNat(L2PILO) and 0 < self.b and
                self.chi <= LIM and self.msArg <= LIM and mulHi(self.kh, self.b2) <= LIM and
                self.mOk())


def rsqOk(b, r):
    """1/√(2e^b + 1) ≤ r/2^64"""
    return 2 ** (3 * P) <= r * r * (2 * expLo(b) + ONE)


def chain_ok(ps):
    return all(p.b2 == q.b and p.b < p.b2 for p, q in zip(ps[:-1], ps[1:]))


class PSet:
    def __init__(self, dn, ps, rr=None, la=None):
        import math
        self.dn, self.ps = dn, ps
        self.sn = 2 ** (P - 1) + dn
        self.xa = divHi(E2HI, self.sn)
        if rr is None:
            rr = math.isqrt(self.xa * self.xa + 2 ** (2 * P)) + 1
        self.rr = rr
        if la is None:
            import mpmath as mp
            mp.mp.dps = 50
            la = int(mp.ceil(mp.log(mp.mpf(self.xa + rr) / 2 ** 64) * 2 ** 64)) + 2 ** 18
        self.la = la
        self.ash = (mulHi(Z0, toNat(la)) +
                    mulHi(mulHi(Z0, mulHi(E2HI, E2HI + ONE)), expHi(-(20 * ONE))))

    def ok(self):
        return (0 < self.dn and self.dn <= 2 ** (P - 2) and len(self.ps) > 0 and
                self.ps[0].b == 2 * ONE and chain_ok(self.ps) and
                all(p.pr.dn == self.dn and p.ok() for p in self.ps) and
                self.xa * self.xa + 2 ** (2 * P) <= self.rr * self.rr and
                logLe(self.xa + self.rr, self.la))


class Iv:
    def __init__(self, s, n1, n2, nl, j0, m, lL, cn):
        self.s, self.n1, self.n2, self.nl, self.j0, self.m, self.lL, self.cn = s, n1, n2, nl, j0, m, lL, cn
        self.h1, self.h2 = n1 // 2, n2 // 2
        self.a1, self.a2 = natsub(self.h1, nl), natsub(self.h2, nl)
        self.iT1 = (expHi(-self.a1) + 7) // 8
        self.iT2 = (expHi(-self.a2) + 7) // 8
        self.etaH = mulHi(mulHi(n1 + ONE, toNat(L16HI) + self.a1), mulHi(self.iT1, IPIH))
        self.uA = mulHi(divHi(expHi(nl), 6 * ONE), ONE + self.etaH)
        self.c1h = ONE + divHi(ONE, n1)
        self.kp = divHi(mulHi(2 * self.c1h, natsub(self.c1h, s.sn)), mulLo(PILO, S999))
        self.ex2Arg = 2 * nl - self.h1
        self.ex2 = expHi(self.ex2Arg)
        self.Ah = ONE + mulHi(s.sn, self.iT1)
        self.A2 = mulHi(self.Ah, self.Ah)
        self.lTH = L8HI + self.a2
        self.ltH = self.lTH + mulHi(s.sn, self.iT1)
        self.ltL = L8LO + self.a2
        self.p0 = s.ps[j0] if j0 < len(s.ps) else None

    def uB(self, j0=None):
        s = self.s
        p0 = s.ps[self.j0 if j0 is None else j0]
        lR = L8HI + self.a2 - L2PILO + mulHi(2 * PIHI, self.iT2)
        R2Arg = mulHi(p0.kh, toNat(lR))
        R2 = expHi(R2Arg)
        mxArg = mulHi(s.dn, self.n1) + 2 * self.nl - self.n1
        mx = max(mulHi(p0.ms, expHi(mxArg)), mulHi(mulHi(EHI, self.n1 + ONE), self.ex2))
        uB = (mulHi(C32, expHi(-self.h1)) +
              (mulHi(mulHi(EHI, mulHi(s.sn, s.sn) + self.kp), mulHi(self.n1 + ONE, self.ex2)) + 63) // 64 +
              (mulHi(mulHi(self.kp, R2), mx) + 63) // 64)
        return uB, lR, R2Arg, mxArg

    def tNon(self, pc):
        return natsub(mulHi(self.A2, pc.px), mulLo(expLo(-2 * (self.lTH - pc.b2)), pc.py))

    def top(self, m=None):
        s = self.s
        pm = s.ps[self.m if m is None else m]
        tkArg = mulHi(pm.kh, toNat(self.ltH))
        tk = expHi(tkArg)
        rk = expLo(-mulHi(pm.kh, toNat(self.ltH - pm.b)))
        rk2 = expHi(-mulLo(pm.kl + 2 * ONE, toNat(self.ltL - pm.b)))
        br = natsub(pm.d2 + mulHi(rk2, pm.ik2), mulLo(rk, pm.ik))
        return mulHi(mulHi(pm.ec, self.A2), mulHi(tk, br)), tkArg

    def tE(self, pc):
        if pc.kj == 0:
            return 0
        return mulHi(natsub(self.A2, expLo(2 * (pc.b - self.lTH))), expHi(pc.omArg + pc.lE))

    def sig(self):
        t, tkArg = self.top()
        return (sum(self.tNon(self.s.ps[j]) + self.tE(self.s.ps[j]) for j in range(self.m)) + t +
                self.tE(self.s.ps[self.m]), tkArg)

    def compute(self):
        s = self.s
        uB, lR, R2Arg, mxArg = self.uB()
        sig, tkArg = self.sig()
        uC = mulHi(mulHi(expHi(mulHi(s.dn, self.n2)), IPIH), s.ash + sig)
        U = self.uA + uB + uC
        Lam = mulLo(self.cn, divLo(self.n1, self.lL))
        return dict(uB=uB, lR=lR, R2Arg=R2Arg, mxArg=mxArg, sig=sig, tkArg=tkArg, uC=uC, U=U, Lam=Lam)

    def check(self):
        s = self.s
        if not (self.j0 < len(s.ps) and self.m < len(s.ps)):
            return False, None
        d = self.compute()
        pm = s.ps[self.m]
        conds = [
            self.n1 % 2 == 0, self.n2 % 2 == 0, self.n1 < self.n2, 3 * ONE <= self.n1,
            self.nl + 10 * ONE <= self.h1 + toNat(L8LO), 0 <= L8LO, self.nl <= self.h1,
            logLe(self.n1, self.lL),
            self.nl <= LIM, self.ex2Arg <= LIM, d["R2Arg"] <= LIM, d["mxArg"] <= LIM,
            mulHi(s.dn, self.n2) <= LIM, d["tkArg"] <= LIM, 0 <= d["lR"],
            pm.b < self.ltL,
            self.m + 1 == len(s.ps) or self.ltH <= pm.b2,
            d["U"] <= expLo(d["Lam"]),
        ]
        return all(conds), (conds, d)
