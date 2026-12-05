#!/usr/bin/env python3
"""Python transcription of the computable functions of MertensNote/QRH/Num/*.lean (QRH model bounds).
Used to generate the certificates and to know that the kernel checks pass. Not trusted."""
import os as _os, sys as _sys
HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, HERE)
import math, os, sys
from functools import lru_cache
import sbound_ref as SR
import gbound_ref as GB
from sbound_ref import P, TWO_P, mulLo, mulHi, divLo, divHi, natsub, toNat, expNegLo, expNegHi
from sbound_ref import powLo, powHi, highI, lowI, rBound, expBigLo, expBigHi, logOk
import mpmath as mp
mp.mp.dps = 60
ONE = TWO_P
NSQ = 12
expLo = GB.expLo
expHi = GB.expHi
q = 256
Q = 40

def SPRIMES(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]
SMALLP = SPRIMES(999)

# ---------------------------------------------------------------- roots, logs
def iroot(n, k):
    """floor(n^(1/k))"""
    if n == 0: return 0
    x = int(mp.floor(mp.power(mp.mpf(n), mp.mpf(1) / k)))
    while x ** k > n: x -= 1
    while (x + 1) ** k <= n: x += 1
    return x

def rootOk(y, tl, th):
    return tl ** 8 <= y * 2 ** (8 * P) and y * 2 ** (8 * P) <= th ** 8

@lru_cache(maxsize=None)
def root8(y):
    tl = iroot(y * 2 ** (8 * P), 8)
    th = tl if tl ** 8 == y * 2 ** (8 * P) else tl + 1
    assert rootOk(y, tl, th)
    return tl, th

@lru_cache(maxsize=None)
def logenc(y):
    """(ll, lh) with logOk(y, ll, lh)"""
    v = mp.log(y) * TWO_P
    for slack in (2 ** 4, 2 ** 8, 2 ** 12, 2 ** 16, 2 ** 20, 2 ** 24):
        ll = int(mp.floor(v)) - slack
        lh = int(mp.ceil(v)) + slack
        if logOk(y, ll, lh):
            return ll, lh
    raise ValueError("logenc %d" % y)

def wHi(tl): return divHi(ONE, powLo(tl, 7) + tl)
def wLo(th): return divLo(ONE, powHi(th, 7) + th)
def aHi(lh, IH, IbH, wH): return mulHi(lh, mulHi(IH + IbH, wH))
def aLo(ll, IL, IbL, wL): return mulLo(ll, mulLo(IL + IbL, wL))

# ---------------------------------------------------------------- the pair with delta-bar
class QPair:
    def __init__(self, k, dn, J, Jb):
        self.pr = SR.Pair(k, dn, 0, J)
        self.k, self.dn, self.J, self.Jb = k, dn, J, Jb
        self.lam = self.pr.lam
        self.dnb = dn + 3 * 2 ** (P - 2)
        self.xub = self.dnb * k // 4
        self.ubl = expLo(-self.xub)
        self.ubh = expHi(-self.xub)
        self.RbH = rBound(self.ubl, self.ubh, Jb)
        self._bh, self._bl = {}, {}

    def okL(self):
        pr = self.pr
        return (0 < pr.k and 0 < pr.dn and pr.dn * pr.k % 4 == 0 and pr.xu <= TWO_P and pr.uh < TWO_P
                and 0 < mulLo(natsub(TWO_P, pr.uh), natsub(TWO_P, pr.uh)))

    def okB(self):
        return self.ubh < TWO_P and 0 < mulLo(natsub(TWO_P, self.ubh), natsub(TWO_P, self.ubh))

    def ok(self):
        return self.okL() and self.okB()

    def Ebl(self, lh): return expLo(-mulHi(self.dnb, lh))
    def Ebh(self, ll): return expHi(-mulLo(self.dnb, ll))
    def Fbl(self, ll): return expLo(-mulHi(self.dnb, natsub(2 * self.lam, ll)))
    def Fbh(self, lh): return expHi(-mulLo(self.dnb, natsub(2 * self.lam, lh)))

    def Ibhi(self, ll):
        if ll not in self._bh:
            self._bh[ll] = highI(self.lam, ll, self.Ebh(ll), self.Fbl(ll), self.ubl, self.ubh, self.RbH, self.Jb)
        return self._bh[ll]

    def Iblo(self, lh):
        if lh not in self._bl:
            self._bl[lh] = lowI(self.lam, lh, self.Ebl(lh), self.Fbh(lh), self.ubl, self.ubh, self.RbH, self.Jb)
        return self._bl[lh]

    def Ihi(self, ll): return self.pr.Ihi(ll)
    def Ilo(self, lh): return self.pr.Ilo(lh)
    def pointOk(self, ll, lh): return self.pr.pointOk(ll, lh)

# ---------------------------------------------------------------- TrigQ
def tailH(aH, n): return sum(aH(j) for j in range(3, n + 1))

def term(al, ah, t): return -(al * t) if t >= 0 else ah * (-t)

def nodeVal(aL, aH, h, i, sgn):
    a = q * q - i * i
    D = q * q + i * i
    UU = (a, 2 * a * a - D * D)
    Dj, acc, j = D, 0, 1
    for _ in range(h):
        t = UU[0] * 2 ** Q // Dj
        targ = -t - 1 if (sgn and j % 2 == 1) else t
        acc += term(aL(j), aH(j), targ)
        UU = (UU[1], 2 * a * UU[1] - D * D * UU[0])
        Dj *= D
        j += 1
    return acc

def nodeMax(aL, aH, h):
    m = max(max(nodeVal(aL, aH, h, i, False), nodeVal(aL, aH, h, i, True)) for i in range(q + 1))
    return max(0, -((-m) // 2 ** Q))   # ceil(m / 2^Q), as a natural

def nodeErr(aH, n):
    return sum((aH(j) * (2 * q * j * j + j ** 3) + (4 * q ** 3 - 1)) // (4 * q ** 3) for j in range(1, n + 1))

def bound(aL, aH, h, meth, Mn):
    if meth == 0: return aH(1)
    if meth == 1: return natsub(aH(1) + tailH(aH, h), aL(2))
    if meth == 2: return aH(2) + divHi(mulHi(aH(1), aH(1)), 8 * aL(2)) + tailH(aH, h)
    return Mn + nodeErr(aH, h)

def methOk(aL, aH, h, meth, Mn):
    if meth == 0: return h == 1
    if meth == 1: return 2 <= h and 4 * aH(2) <= aL(1)
    if meth == 2: return 2 <= h and 0 < aL(2)
    return h <= q and all(nodeVal(aL, aH, h, i, False) <= Mn * 2 ** Q and nodeVal(aL, aH, h, i, True) <= Mn * 2 ** Q
                          for i in range(q + 1))

# ---------------------------------------------------------------- SQ
class SQ:
    def __init__(self, p, ll, lh, tl, th, h, as_, IsH, meth, Mn, B):
        self.p, self.ll, self.lh, self.tl, self.th, self.h = p, ll, lh, tl, th, h
        self.as_, self.IsH, self.meth, self.Mn, self.B = as_, IsH, meth, Mn, B
    @property
    def hx(self): return len(self.as_)
    def aL(self, j): return self.as_[j - 1][0] if 0 <= j - 1 < len(self.as_) else 0
    def aH(self, j): return self.as_[j - 1][1] if 0 <= j - 1 < len(self.as_) else 0
    def rH(self): return divHi(ONE, powLo(self.tl, 7))
    def geo(self): return divHi(powHi(self.rH(), self.hx + 1), natsub(ONE, self.rH()))
    def eps(self): return mulHi(self.lh, mulHi(self.IsH, self.geo())) if self.hx < self.h else 0
    def bnd(self): return bound(self.aL, self.aH, self.hx, self.meth, self.Mn)
    def lean(self):
        as_ = ", ".join("(%d, %d)" % a for a in self.as_)
        return ("⟨%d, %d, %d, %d, %d, %d, [%s], %d, %d, %d, %d⟩" %
                (self.p, self.ll, self.lh, self.tl, self.th, self.h, as_, self.IsH, self.meth, self.Mn, self.B))

def asOk(qp, ll, lh, tl, th, j, as_):
    for a in as_:
        if not (qp.pointOk(j * ll, j * lh) and 0 < powLo(tl, j)): return False
        if not aHi(lh, qp.Ihi(j * ll), qp.Ibhi(j * ll), wHi(powLo(tl, j))) <= a[1]: return False
        if not (a[0] == 0 or a[0] <= aLo(ll, qp.Ilo(j * lh), qp.Iblo(j * lh), wLo(powHi(th, j)))): return False
        j += 1
    return True

def sq_ok(qp, sp):
    return (2 <= sp.p and 1 <= sp.h and sp.h * sp.lh < qp.lam and qp.lam <= (sp.h + 1) * sp.ll and
            logOk(sp.p, sp.ll, sp.lh) and rootOk(sp.p, sp.tl, sp.th) and 0 < sp.tl and
            1 <= sp.hx <= sp.h and asOk(qp, sp.ll, sp.lh, sp.tl, sp.th, 1, sp.as_) and
            qp.Ihi(sp.hx * sp.ll) + qp.Ibhi(sp.hx * sp.ll) <= sp.IsH and
            0 < powLo(sp.tl, 7) and sp.rH() < ONE and
            methOk(sp.aL, sp.aH, sp.hx, sp.meth, sp.Mn) and sp.bnd() + sp.eps() <= sp.B)

def make_sq(qp, p, ycap=10 ** 12, need_lower=True):
    """the certificate of p < 1000 (p < N); exact harmonics while p^j <= ycap."""
    ll, lh = logenc(p)
    tl, th = root8(p)
    h = 0
    while (h + 1) * lh < qp.lam: h += 1
    # need lam <= (h+1) ll as well
    assert h >= 1 and qp.lam <= (h + 1) * ll, (p, h)
    hx = 1
    while hx < h and p ** (hx + 1) <= ycap: hx += 1
    as_ = []
    for j in range(1, hx + 1):
        assert qp.pointOk(j * ll, j * lh)
        aH = aHi(lh, qp.Ihi(j * ll), qp.Ibhi(j * ll), wHi(powLo(tl, j)))
        aL = aLo(ll, qp.Ilo(j * lh), qp.Iblo(j * lh), wLo(powHi(th, j))) if need_lower else 0
        as_.append((aL, aH))
    IsH = qp.Ihi(hx * ll) + qp.Ibhi(hx * ll)
    sp = SQ(p, ll, lh, tl, th, h, as_, IsH, 0, 0, 0)
    # choose the method with the smallest bound
    best = None
    cands = []
    if hx == 1: cands.append((0, 0))
    if hx >= 2 and 4 * sp.aH(2) <= sp.aL(1): cands.append((1, 0))
    if hx >= 2 and sp.aL(2) > 0: cands.append((2, 0))
    if hx <= q and hx >= 2:
        cands.append((3, nodeMax(sp.aL, sp.aH, hx)))
    for meth, Mn in cands:
        if not methOk(sp.aL, sp.aH, hx, meth, Mn): continue
        b = bound(sp.aL, sp.aH, hx, meth, Mn)
        if best is None or b < best[0]: best = (b, meth, Mn)
    b, meth, Mn = best
    sp.meth, sp.Mn = meth, Mn
    sp.B = b + sp.eps()
    return sp

def smalls(qp, **kw):
    """the certificates of the primes p < min(1000, N), and (m0, llm)."""
    L = qp.lam / TWO_P
    l = [make_sq(qp, p, **kw) for p in SMALLP if math.log(p) < L - 1e-9]
    if len(l) == len(SMALLP):
        return l, 1000, 0
    m0 = SMALLP[len(l)]
    llm = logenc(m0)[0]
    assert TWO_P <= m0 * expBigLo(llm) and qp.lam <= llm
    return l, m0, llm

# ---------------------------------------------------------------- bins (BinsQ.lean)
import json
TABLE = [tuple(r[:4]) for r in json.load(open(os.path.join(_os.path.dirname(HERE), 'MertensNote', 'Numerics', 'PrimeTable', 'table.json')))]
if isinstance(TABLE, dict): TABLE = TABLE['rows']

def mergeAll(L):
    return (L[0][0], L[-1][1], sum(b[2] for b in L), sum(b[3] for b in L))

def mergeBy(gs, L):
    out = []
    for g in gs:
        out.append(mergeAll(L[:g])); L = L[g:]
    return out

def logLe(y, l): return 0 <= l and mulHi(y, expHi(-l)) <= TWO_P
def logGe(y, l): return TWO_P <= mulLo(y, expLo(-l))
def logOkI(y, ll, lh): return logGe(y * TWO_P, ll) and logLe(y * TWO_P, lh)

@lru_cache(maxsize=None)
def logencI(y):
    v = mp.log(y) * TWO_P
    for slack in (2 ** 8, 2 ** 16, 2 ** 20, 2 ** 24, 2 ** 26, 2 ** 28, 2 ** 30):
        ll = int(mp.floor(v)) - slack
        lh = int(mp.ceil(v)) + slack
        if logOkI(y, ll, lh):
            return ll, lh
    raise ValueError("logencI %d" % y)

class Edge:
    def __init__(self, y):
        self.y = y
        self.ll, self.lh = logencI(y)
        self.tl, self.th = root8(y)
    def ok(self):
        return (2 <= self.y and logOkI(self.y, self.ll, self.lh) and rootOk(self.y, self.tl, self.th)
                and 0 < powLo(self.tl, 7) and 0 < powLo(self.tl, 5))
    def r78(self): return divHi(ONE, powLo(self.tl, 7))
    def r58(self): return divHi(ONE, powLo(self.tl, 5))
    def fac(self):
        X = powHi(self.th, 6); return divHi(X, X + ONE)
    def FH(self, IsH): return mulHi(self.lh, mulHi(IsH, self.r78()))
    def HH(self, IsH): return mulHi(self.lh, mulHi(IsH, self.r58()))
    def lean(self): return "⟨%d, %d, %d, %d, %d⟩" % (self.y, self.ll, self.lh, self.tl, self.th)

def chordHi(cnt, sm, A, B, fA, fB):
    return (natsub(cnt * B, sm) * fA + natsub(sm, cnt * A) * fB + natsub(B - A, 1)) // (B - A)

def edgeOk(qp, e, IsH):
    return (e.ok() and e.lh < qp.lam and 3 * ONE <= e.ll and qp.pointOk(e.ll, e.lh) and
            qp.Ihi(e.ll) + qp.Ibhi(e.ll) <= IsH)

def walks(ms, es):
    S = G = V = T = 0
    for k, m in enumerate(ms):
        (a, Ia), (b, Ib) = es[k], es[k + 1]
        A, B, cnt, sm = m
        S += mulHi(b.fac(), chordHi(cnt, sm, A, B, a.FH(Ia), b.FH(Ib)))
        f2 = mulHi(b.fac(), b.fac())
        G += mulHi(f2, chordHi(cnt, sm, A, B, mulHi(a.HH(Ia), a.HH(Ia)), mulHi(b.HH(Ib), b.HH(Ib))))
        V += mulHi(f2, chordHi(cnt, sm, A, B, mulHi(a.FH(Ia), a.FH(Ia)), mulHi(b.FH(Ib), b.FH(Ib))))
        T += cnt * a.ll
    return S, G, V, T

_EDGES = {}
def edge(y):
    if y not in _EDGES: _EDGES[y] = Edge(y)
    return _EDGES[y]

def make_bins(qp, step=1, ymax=None):
    """bins from 999 up to the last table end below N (and <= ymax), groups of `step` table bins."""
    N_log = qp.lam / TWO_P
    ends = [b[1] for b in TABLE]
    # number of table bins fully below N
    nb = 0
    while nb < len(TABLE) and math.log(TABLE[nb][1]) < N_log - 1e-9 and (ymax is None or TABLE[nb][1] <= ymax):
        nb += 1
    gs = []
    i = 0
    while i < nb:
        g = min(step, nb - i); gs.append(g); i += g
    ms = mergeBy(gs, TABLE)
    ys = [999] + [m[1] for m in ms]
    es = []
    for y in ys:
        e = edge(y)
        es.append((e, qp.Ihi(e.ll) + qp.Ibhi(e.ll)))
    return gs, ms, es

# ---------------------------------------------------------------- tail (TailQ.lean)
def zS(s): return s // 8
def zG(s): return -(s // 4)
def zV(s): return -(3 * s // 4)

def KaS(a, b): return 64 * divHi(natsub(expHi(zS(b)), expLo(zS(a))), b - a) - 8 * expLo(zS(a))
def KbS(a, b): return 8 * expHi(zS(b)) - 64 * divLo(natsub(expLo(zS(b)), expHi(zS(a))), b - a)
def KaQ1(a, b): return 4 * expHi(zG(a)) - 16 * divLo(natsub(expLo(zG(a)), expHi(zG(b))), b - a)
def KbQ1(a, b): return 16 * divHi(natsub(expHi(zG(a)), expLo(zG(b))), b - a) - 4 * expLo(zG(b))
def KaG(a, b): return mulHi(b, toNat(KaQ1(a, b)))
def KbG(a, b): return mulHi(b, toNat(KbQ1(a, b)))
def KaQ3(a, b): return (4 * expHi(zV(a)) + 2) // 3 - (16 * divLo(natsub(expLo(zV(a)), expHi(zV(b))), b - a)) // 9
def KbQ3(a, b): return (16 * divHi(natsub(expHi(zV(a)), expLo(zV(b))), b - a) + 8) // 9 - (4 * expLo(zV(b))) // 3
def KaV(a, b): return mulHi(b, toNat(KaQ3(a, b)))
def KbV(a, b): return mulHi(b, toNat(KbQ3(a, b)))

def nodeWalk(val, Ka, Kb, ns):
    t = 0
    for u, v in zip(ns, ns[1:]):
        t += mulHi(val(u), toNat(Ka(u[0], v[0]))) + mulHi(val(v), toNat(Kb(u[0], v[0])))
    return t

def tailS(ns): return nodeWalk(lambda u: u[1], KaS, KbS, ns)
def tailG(ns): return nodeWalk(lambda u: mulHi(u[1], u[1]), KaG, KbG, ns)
def tailV(ns): return nodeWalk(lambda u: mulHi(u[1], u[1]), KaV, KbV, ns)

def make_nodes(qp, ll, ss):
    """nodes at the real points ss (increasing, ss[0] <= ll/2^64), multiples of 8, last = lam"""
    ns = []
    for x in ss:
        s = (int(x * TWO_P) // 8) * 8
        ns.append(s)
    ns[0] = min(ns[0], (ll // 8) * 8)
    ns = sorted(set(n for n in ns if n < qp.lam))
    out = [(s, qp.Ihi(s) + qp.Ibhi(s)) for s in ns]
    out.append((qp.lam, 0))
    for s, _ in out[:-1]:
        assert qp.pointOk(s, s), s
    return out
