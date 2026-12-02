#!/usr/bin/env python3
"""A line-by-line Python transcription of the computable functions of
`MertensNote/Numerics/SBound.lean` (with `Fixed.lean` and `IEval.lean`).

It computes the node bounds `Mn` and the totals `S` that `scripts/gen_sbound.py` writes into the
certificates, and runs the same checks as `Cert.check`, so that a certificate is known to pass
before the kernel is asked. It is not trusted: the kernel recomputes everything.
"""
P = 64
K = 24
Q = 40
q = 256
P0 = 1000
TWO_P = 2 ** P


def natsub(a, b):
    return a - b if a >= b else 0


def mulLo(a, b):
    return a * b // TWO_P


def mulHi(a, b):
    return (a * b + (TWO_P - 1)) // TWO_P


def divLo(a, b):
    return a * TWO_P // b if b else 0


def divHi(a, b):
    return (a * TWO_P + natsub(b, 1)) // b if b else 0


def toNat(z):
    return z if z > 0 else 0


def expNeg(n, k=K):
    TL, TH, Slo, Shi = TWO_P, TWO_P, 0, 0
    for m in range(k):
        d = (m + 1) * TWO_P
        if m % 2 == 0:
            Slo2, Shi2 = Slo + TL, Shi + TH
        else:
            Slo2, Shi2 = Slo - TH, Shi - TL
        TL, TH, Slo, Shi = TL * n // d, (TH * n + (d - 1)) // d, Slo2, Shi2
    R = (TH * (k + 1) + (k - 1)) // k
    return Slo - R, Shi + R


def expNegLo(n):
    return toNat(expNeg(n)[0])


def expNegHi(n):
    return toNat(expNeg(n)[1])


def powHi(x, k):
    r = TWO_P
    for _ in range(k):
        r = mulHi(r, x)
    return r


def powLo(x, k):
    r = TWO_P
    for _ in range(k):
        r = mulLo(r, x)
    return r


def sumLoop(step, nxt, k, j, U, s):
    for _ in range(k):
        s, U, j = s + step(j, U), nxt(U), j + 1
    return s


def rBound(ul, uh, J):
    return divHi(mulHi(powHi(uh, J), natsub((J + 1) * TWO_P, J * ul)),
                 mulLo(natsub(TWO_P, uh), natsub(TWO_P, uh)))


def highI(lam, ll, eah, fbl, ul, uh, RH, J):
    A = sumLoop(lambda j, U: divHi((j + 1) * U, ll + j * lam), lambda U: mulHi(U, uh), J, 0, eah, 0)
    tA = divHi(mulHi(eah, RH), ll + J * lam)
    B = sumLoop(lambda j, V: divLo((j + 1) * V, natsub((j + 2) * lam, ll)), lambda V: mulLo(V, ul),
                J, 0, fbl, 0)
    return toNat(A + tA - B)


def lowI(lam, lh, eal, fbh, ul, uh, RH, J):
    A = sumLoop(lambda j, U: divLo((j + 1) * U, lh + j * lam), lambda U: mulLo(U, ul), J, 0, eal, 0)
    B = sumLoop(lambda j, V: divHi((j + 1) * V, natsub((j + 2) * lam, lh)), lambda V: mulHi(V, uh),
                J, 0, fbh, 0)
    tB = divHi(mulHi(fbh, RH), natsub((J + 2) * lam, lh))
    return toNat(A - B - tB)


Q4L = expNegLo(2 ** (P - 2))
Q4H = expNegHi(2 ** (P - 2))


def expBigLo(n):
    return mulLo(powLo(Q4L, n // 2 ** (P - 2)), expNegLo(n % 2 ** (P - 2)))


def expBigHi(n):
    return mulHi(powHi(Q4H, n // 2 ** (P - 2)), expNegHi(n % 2 ** (P - 2)))


def logOk(y, ll, lh):
    return TWO_P <= y * expBigLo(ll) and y * expBigHi(lh) <= TWO_P


def sqrtOk(y, rl, rh):
    return rl * rl * y <= 2 ** (2 * P) <= rh * rh * y


class Pair:
    def __init__(self, k, dn, M, J):
        self.k, self.dn, self.M, self.J = k, dn, M, J
        self.lam = k * 2 ** (P - 2)
        self.xu = dn * k // 4
        self.ul, self.uh = expNegLo(self.xu), expNegHi(self.xu)
        self.RH = rBound(self.ul, self.uh, J)
        self._lo, self._hi = {}, {}

    def ok(self):
        return (0 < self.k and 0 < self.dn and self.dn * self.k % 4 == 0 and self.xu <= TWO_P and
                self.uh < TWO_P and 0 < mulLo(natsub(TWO_P, self.uh), natsub(TWO_P, self.uh)) and
                TWO_P <= self.M * powLo(Q4L, self.k) and
                natsub(self.M, 1) * powHi(Q4H, self.k) < TWO_P and 2 <= self.M)

    def El(self, lh):
        return expNegLo(mulHi(self.dn, lh))

    def Eh(self, ll):
        return expNegHi(mulLo(self.dn, ll))

    def Fl(self, ll):
        return mulLo(mulLo(divLo(TWO_P, self.Eh(ll)), self.ul), self.ul)

    def Fh(self, lh):
        return mulHi(mulHi(divHi(TWO_P, self.El(lh)), self.uh), self.uh)

    def Ilo(self, lh):
        if lh not in self._lo:
            self._lo[lh] = lowI(self.lam, lh, self.El(lh), self.Fh(lh), self.ul, self.uh, self.RH,
                                self.J)
        return self._lo[lh]

    def Ihi(self, ll):
        if ll not in self._hi:
            self._hi[ll] = highI(self.lam, ll, self.Eh(ll), self.Fl(ll), self.ul, self.uh, self.RH,
                                 self.J)
        return self._hi[ll]

    def pointOk(self, ll, lh):
        return (0 < ll and lh < 2 * self.lam and mulHi(self.dn, lh) <= TWO_P and
                0 < self.El(lh))


class PrimeCert:
    def __init__(self, pr, p, ll, lh, h, rs, meth, Mn):
        self.pr, self.p, self.ll, self.lh, self.h, self.rs, self.meth, self.Mn = \
            pr, p, ll, lh, h, rs, meth, Mn
        self._aL, self._aH = {}, {}

    def rl(self, j):
        return self.rs[j - 1][0] if 0 <= j - 1 < len(self.rs) else 0

    def rh(self, j):
        return self.rs[j - 1][1] if 0 <= j - 1 < len(self.rs) else 0

    def aL(self, j):
        if j not in self._aL:
            self._aL[j] = mulLo(mulLo(self.ll, self.rl(j)), self.pr.Ilo(j * self.lh))
        return self._aL[j]

    def aH(self, j):
        if j not in self._aH:
            self._aH[j] = mulHi(mulHi(self.lh, self.rh(j)), self.pr.Ihi(j * self.ll))
        return self._aH[j]

    def coeffOk(self, n):
        return all(self.pr.pointOk(j * self.ll, j * self.lh) and
                   sqrtOk(self.p ** j, self.rl(j), self.rh(j)) for j in range(1, n + 1))

    def tailH(self, n):
        return sum(self.aH(j) for j in range(3, n + 1))

    @staticmethod
    def term(al, ah, t):
        return -(al * t) if t >= 0 else ah * (-t)

    def nodeVal(self, i, sgn):
        a = q * q - i * i
        D = q * q + i * i
        UU = (a, 2 * a * a - D * D)
        Dj, acc, j = D, 0, 1
        for _ in range(self.h):
            t = UU[0] * 2 ** Q // Dj
            targ = -t - 1 if (sgn and j % 2 == 1) else t
            acc += self.term(self.aL(j), self.aH(j), targ)
            UU = (UU[1], 2 * a * UU[1] - D * D * UU[0])
            Dj *= D
            j += 1
        return acc

    def nodeMax(self):
        return max(max(self.nodeVal(i, False), self.nodeVal(i, True)) for i in range(q + 1))

    def nodesOk(self):
        return all(self.nodeVal(i, False) <= self.Mn * 2 ** Q and
                   self.nodeVal(i, True) <= self.Mn * 2 ** Q for i in range(q + 1))

    def nodeErr(self, n):
        return sum((self.aH(j) * (2 * q * j * j + j ** 3) + (4 * q ** 3 - 1)) // (4 * q ** 3)
                   for j in range(1, n + 1))

    def bound(self):
        if self.meth == 0:
            return self.aH(1)
        if self.meth == 1:
            return natsub(self.aH(1) + self.tailH(self.h), self.aL(2))
        if self.meth == 2:
            return self.aH(2) + divHi(mulHi(self.aH(1), self.aH(1)), 8 * self.aL(2)) + \
                self.tailH(self.h)
        return self.Mn + self.nodeErr(self.h)

    def ok(self):
        pr = self.pr
        base = (2 <= self.p and 1 <= self.h and self.p ** self.h <= natsub(pr.M, 1) and
                pr.M <= self.p ** (self.h + 1) and logOk(self.p, self.ll, self.lh) and
                self.coeffOk(self.h))
        if not base:
            return False
        if self.meth == 0:
            return self.h == 1
        if self.meth == 1:
            return 2 <= self.h and 4 * self.aH(2) <= self.aL(1)
        if self.meth == 2:
            return 2 <= self.h and 0 < self.aL(2)
        return self.h <= q and self.nodesOk()


def fH(pr, pt):
    y, ll, lh, rl, rh = pt
    return mulHi(mulHi(lh, rh), pr.Ihi(ll))


def ptOk(pr, pt):
    y, ll, lh, rl, rh = pt
    return 21 <= y and y + 1 <= pr.M and logOk(y, ll, lh) and sqrtOk(y, rl, rh) and pr.pointOk(ll, lh)


def chordHi(cnt, s, A, B, fA, fB):
    return (natsub(cnt * B, s) * fA + natsub(s, cnt * A) * fB + natsub(B - A, 1)) // (B - A)


def binsTotal(pr, isprime, A, fA, pts):
    T = 0
    for pt in pts:
        if not (ptOk(pr, pt) and A < pt[0]):
            return None
        ps = [n for n in range(A + 1, pt[0] + 1) if isprime[n]]
        fB = fH(pr, pt)
        T += chordHi(len(ps), sum(ps), A, pt[0], fA, fB)
        A, fA = pt[0], fB
    return T
