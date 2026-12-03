#!/usr/bin/env python3
"""Certificates for `σ̃` and `G(λ)` for pairs without `⌈N⌉` (`MertensNote/Numerics/ModelL.lean`).

For a pair `(N, δ) = (e^{k/4}, dn/2^64)`:

* the primes `p < 1000` (`SmallL`): `ll ≤ log p ≤ lh`, `h` with `p^h < N ≤ p^{h+1}`,
  `p^{-j/2} ∈ [rl_j, rh_j]` for `j ≤ h`, and bounds `cs_j ≥ I(p^j)` for `j ≤ J0`. The bounds for
  `a_{p^j}` and `a_{p^j}² p^{j/2}` go through `cs_j` for `j ≤ J0` and through Lemma 3.4 (ii) beyond.
  The data that do not depend on the pair (`p`, `ll`, `lh`, the `rl_j, rh_j`) form one table
  (`Base.lean`); `h = ⌊(λ - 1)/lh⌋` is computed by the kernel; the `cs` are the data of the pair.
* the primes `p ≥ 1000` (`BigL.BigCert`): Lemma 3.4 (iii) (θ version) from `Y = e^{s_Y} ∈ [997, 1009)`,
  with chords of `I(e^s)²` for `j = 1` and the closed forms for `j ≥ 2`.
* `σ̃ ≤ ∑ t_j` (`SigL`) and `G(λ) ≤ e^{lg}` (`GItem`).

The functions below transcribe the computable part of `SmallL.lean`, `BigL.lean` and `ModelL.lean`;
they are not trusted, the kernel recomputes everything.
"""
import json
import math
import os
import sys
from decimal import Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sbound_ref as R  # noqa: E402
import gbound_ref as GB  # noqa: E402
import gen_sbound as GS  # noqa: E402
import gen_srs as SRS  # noqa: E402

P = 64
ONE = 2 ** P
C0H = SRS.C0H
PRIMES = GS.primes_below(1000)
J6 = 10 ** 6


# --- the computable part of SmallL.lean ----------------------------------------------------------

def isq(y):
    """`p^{-j/2} ∈ [rl, rh]/2^64`: `rl² y ≤ 2^128 ≤ rh² y`."""
    T = 2 ** (2 * P)
    rl = math.isqrt(T // y)
    rh = rl
    while rh * rh * y < T:
        rh += 1
    assert rl * rl * y <= T <= rh * rh * y
    return rl, rh


def divNatHi(x, d):
    return (x + (d - 1)) // d


def halfHi(x):
    return (x + 1) // 2


class Base:
    """`SmallL.PBase`: the data of a prime that do not depend on the pair (and `j6`, the largest
    `j` with `p^j ≤ 10^6`, for the choice of `J0`)."""

    def __init__(self, p, hmax):
        self.p = p
        self.ll, self.lh = GS.log_bounds(p)
        assert R.logOk(p, self.ll, self.lh)
        j6 = 0
        while p ** (j6 + 1) <= J6:
            j6 += 1
        self.j6 = j6
        self.rs = [isq(p ** j) for j in range(1, hmax + 1)]


def choose_J0(b, h, allexact):
    """`J0`: every `j ≤ h` (for the pairs whose `G` goes through the moments), else `p^j ≤ 10^6`."""
    return h if allexact else min(h, b.j6)


class SP:
    """`SmallL.SP` as `mkSP pr b cs` builds it, with `cs_j = Ihi(j ll)`, `j ≤ J0`."""

    def __init__(self, pr, b, allexact=False):
        self.pr, self.b = pr, b
        self.p, self.ll, self.lh = b.p, b.ll, b.lh
        self.h = (pr.lam - 1) // b.lh
        J0 = choose_J0(b, self.h, allexact)
        self.cs = [pr.Ihi(j * self.ll) for j in range(1, J0 + 1)]
        self._b = None

    def rh(self, j):
        return self.b.rs[j - 1][1] if 0 <= j - 1 < len(self.b.rs) else 0

    def okP(self):
        pr, h = self.pr, self.h
        if not (2 <= self.p and 1 <= h and h * self.lh < pr.lam and pr.lam <= (h + 1) * self.ll and
                R.logOk(self.p, self.ll, self.lh) and len(self.cs) <= h):
            return False
        if not all(pr.pointOk(j * self.ll, j * self.lh) and pr.Ihi(j * self.ll) <= c
                   for j, c in enumerate(self.cs, 1)):
            return False
        return len(self.b.rs) >= h and all(R.sqrtOk(self.p ** j, *self.b.rs[j - 1])
                                           for j in range(1, h + 1))

    def bounds(self):
        """`SmallL.bounds`: `[(a_j, u_j)]`, `j = 1, …, h`."""
        if self._b is None:
            B = bstH(self.pr)
            out = []
            for j in range(1, self.h + 1):
                rh = self.rh(j)
                if j <= len(self.cs):
                    c = self.cs[j - 1]
                    x = R.mulHi(self.lh, c)
                    out.append((R.mulHi(R.mulHi(self.lh, rh), c), R.mulHi(R.mulHi(x, x), rh)))
                else:
                    out.append((divNatHi(R.mulHi(B, rh), j),
                                divNatHi(R.mulHi(R.mulHi(B, B), rh), j * j)))
            self._b = out
        return self._b


def bstH(pr):
    return R.divHi(ONE, R.mulLo(R.natsub(ONE, pr.uh), R.natsub(ONE, pr.uh)))


def smallsOk(pr, l):
    return [sp.p for sp in l] == PRIMES and all(sp.okP() for sp in l)


def colSum(L):
    out = []
    for row in L:
        for i, x in enumerate(row):
            if i < len(out):
                out[i] += x
            else:
                out.append(x)
    return out


# --- the computable part of BigL.lean ------------------------------------------------------------

def pieceV(u, v):
    return R.mulHi(v[0] - u[0], divNatHi(R.mulHi(R.mulHi(u[3], u[3]), v[0] + 2 * u[0]) +
                                         R.mulHi(R.mulHi(v[3], v[3]), 2 * v[0] + u[0]), 6))


def pieceW(u, v):
    return R.mulHi(v[0], SRS.piece((u[0], u[1], u[2], R.mulHi(u[3], u[3])),
                                   (v[0], v[1], v[2], R.mulHi(v[3], v[3]))))


def sumV(u, l):
    t = 0
    for v in l:
        t += pieceV(u, v)
        u = v
    return t


def sumW(u, l):
    t = 0
    for v in l:
        t += pieceW(u, v)
        u = v
    return t


class BigCert:
    def __init__(self, pr, n0, segs, sumsV, sumsW, thl, vb, wb):
        self.pr, self.n0, self.segs = pr, n0, segs
        self.sumsV, self.sumsW, self.thl, self.vb, self.wb = sumsV, sumsW, thl, vb, wb

    def cY(self):
        return R.natsub(R.mulHi(C0H, 1009 * ONE), self.thl)

    def start(self, i):
        return SRS.lastNode(self.n0, [v for sg in self.segs[:i] for v in sg])

    def segOk(self, i):
        u = self.start(i)
        sg = self.segs[i] if i < len(self.segs) else []
        g = lambda l, k: l[k] if k < len(l) else 0  # noqa: E731
        return (SRS.walkOk(self.pr, u, sg) and sumV(u, sg) <= g(self.sumsV, i) and
                sumW(u, sg) <= g(self.sumsW, i))

    def vb1(self):
        s, c = self.n0[0], self.n0[3]
        return halfHi(R.mulHi(C0H, sum(self.sumsV)) +
                      R.mulHi(self.cY(), R.mulHi(s, R.mulHi(R.mulHi(c, c), GB.expHi(-s)))))

    def wb1(self):
        s, c = self.n0[0], self.n0[3]
        return halfHi(R.mulHi(C0H, sum(self.sumsW)) +
                      R.mulHi(self.cY(), R.mulHi(s, R.mulHi(R.mulHi(c, c), GB.expHi(-(s // 2))))))

    def Cj(self, j):
        x = self.pr.Ihi(j * self.n0[0])
        return R.mulHi(x, x)

    def Mj(self, j):
        s = self.n0[0]
        return divNatHi(R.mulHi(GB.expHi(-((j - 1) * s)), (j - 1) * s + ONE), (j - 1) ** 2)

    def Kj(self, j):
        s = self.n0[0]
        if j == 2:
            return halfHi(R.mulHi(self.pr.lam // 2, self.pr.lam // 2))
        return divNatHi(4 * R.mulHi(GB.expHi(-((j - 2) * (s // 2))), (j - 2) * (s // 2) + ONE),
                        (j - 2) ** 2)

    def vbj(self, j):
        s = self.n0[0]
        return halfHi(R.mulHi(self.Cj(j), R.mulHi(C0H, self.Mj(j)) +
                              R.mulHi(self.cY(), R.mulHi(s, GB.expHi(-(j * s))))))

    def wbj(self, j):
        s = self.n0[0]
        return halfHi(R.mulHi(self.Cj(j), R.mulHi(C0H, self.Kj(j)) +
                              R.mulHi(self.cY(), R.mulHi(s, GB.expHi(-(j * (s // 2)))))))

    def jOk(self, j):
        g = lambda l, k: l[k] if k < len(l) else 0  # noqa: E731
        s = self.n0[0]
        return (self.pr.pointOk(j * s, j * s) and self.vbj(j) <= g(self.vb, j - 1) and
                self.wbj(j) <= g(self.wb, j - 1))

    def checkTop(self):
        pr, n0 = self.pr, self.n0
        flat = [v for sg in self.segs for v in sg]
        nv = len(self.vb)
        return (SRS.okL(pr) and SRS.lamOk(pr) and SRS.nodeOk(pr, n0) and n0[0] < pr.lam and
                997 * 2 ** (2 * P) <= n0[1] * n0[1] and n0[2] * n0[2] < 1009 * 2 ** (2 * P) and
                SRS.lastNode(n0, flat)[0] == pr.lam and len(self.sumsV) == len(self.segs) and
                len(self.sumsW) == len(self.segs) and 1 <= nv and len(self.wb) == nv and
                nv * n0[0] < pr.lam and pr.lam <= (nv + 1) * n0[0] and
                self.vb1() <= self.vb[0] and self.wb1() <= self.wb[0] and
                all(self.jOk(i + 2) for i in range(nv - 1)))


def first_big_node(pr):
    """An even `s_Y` with `997 ≤ e^{s_Y} < 1009` (`Y ≈ 1000`) and its node."""
    s = int(math.log(1000.0) * ONE)
    s -= s % 2
    nd = SRS.node(pr, s)
    assert 997 * 2 ** (2 * P) <= nd[1] * nd[1] and nd[2] * nd[2] < 1009 * 2 ** (2 * P)
    return nd


def grid_big(pr, s0, rho=0.01, hmin=0.01, hmax=1.0, kap=0.05, htop=0.002):
    """Nodes from `s₀` to `log N`: step `min(hmax, max(hmin, ρ s), max(htop, κ (L - s)))`; the chords
    of `I(e^s)²`, which vanishes to second order at `L`, need the steps to shrink near `L`."""
    out = []
    s = s0 / ONE
    L = pr.lam / ONE
    last = s0
    while True:
        h = min(hmax, max(hmin, rho * s), max(htop, kap * (L - s)))
        s += h
        if s >= L - htop / 2:
            break
        v = int(s * ONE)
        v -= v % 2
        if v <= last:
            v = last + 2
        out.append(v)
        last = v
    out.append(pr.lam)
    return out


def make_big(pr, thl, seg=SRS.SEG, **kw):
    n0 = first_big_node(pr)
    rest = [SRS.node(pr, s) for s in grid_big(pr, n0[0], **kw)]
    nseg = -(-len(rest) // seg)
    size = -(-len(rest) // nseg)
    segs = [rest[i:i + size] for i in range(0, len(rest), size)]
    sumsV, sumsW = [], []
    u = n0
    for sg in segs:
        sumsV.append(sumV(u, sg))
        sumsW.append(sumW(u, sg))
        u = sg[-1]
    c = BigCert(pr, n0, segs, sumsV, sumsW, thl, [], [])
    nv = (pr.lam - 1) // n0[0]
    vb = [c.vb1()] + [c.vbj(j) for j in range(2, nv + 1)]
    wb = [c.wb1()] + [c.wbj(j) for j in range(2, nv + 1)]
    c.vb, c.wb = vb, wb
    assert c.checkTop(), (pr.k, pr.dn)
    assert all(c.segOk(i) for i in range(len(segs))), (pr.k, pr.dn)
    return c


# --- the computable part of ModelL.lean ----------------------------------------------------------

def smallW(l):
    return colSum([[b[1] for b in sp.bounds()] for sp in l])


def g0(q, k):
    return q[k] if k < len(q) else 0


def sigOk(c, l, ts):
    n = len(ts)
    W = smallW(l)
    return (len(c.vb) <= n and len(c.wb) <= n and all(sp.h <= n for sp in l) and
            all((halfHi(g0(W, i)) + g0(c.wb, i)) * ONE <= ts[i] * ts[i] for i in range(n)))


def isqrt_up(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def make_sig(c, l):
    n = max(len(c.vb), max(sp.h for sp in l))
    W = smallW(l)
    ts = [isqrt_up((halfHi(g0(W, i)) + g0(c.wb, i)) * ONE) for i in range(n)]
    assert sigOk(c, l, ts)
    return ts


def supH(sp):
    return sum(b[0] for b in sp.bounds())


def smallV(l, P1):
    return colSum([[R.mulHi(b[0], b[0]) for b in sp.bounds()] for sp in l if P1 <= sp.p])


def gLg(l, lamZ, P1, ts):
    L = abs(lamZ)
    tau = sum(ts)
    return (R.mulHi(L, sum(supH(sp) for sp in l if sp.p < P1)) +
            halfHi(R.mulHi(R.mulHi(L, L), R.mulHi(tau, tau))))


def gOk(c, l, lamZ, P1, ts, lg):
    V = smallV(l, P1)
    return (P1 <= 1000 and len(c.vb) <= len(ts) and all(sp.h <= len(ts) for sp in l) and
            all((halfHi(g0(V, i)) + g0(c.vb, i)) * ONE <= ts[i] * ts[i] for i in range(len(ts))) and
            gLg(l, lamZ, P1, ts) <= lg)


class GTab:
    """`smallV` for every `P1` (suffix sums over the primes), and `supH`."""

    def __init__(self, c, l):
        self.c, self.l = c, l
        self.n = max(len(c.vb), max(sp.h for sp in l))
        n = self.n
        suf = [[0] * n for _ in range(len(l) + 1)]
        for i in range(len(l) - 1, -1, -1):
            row = [R.mulHi(b[0], b[0]) for b in l[i].bounds()] + [0] * (n - l[i].h)
            suf[i] = [a + b for a, b in zip(suf[i + 1], row)]
        self.suf = suf
        self.sup = [supH(sp) for sp in l]

    def ts(self, i):
        """`t_j` for `P1` = the `i`-th prime (all primes `≥ P1` in Lemma 3.4 (i))."""
        return [isqrt_up((halfHi(self.suf[i][j]) + g0(self.c.vb, j)) * ONE) for j in range(self.n)]


def make_g(tab, lamZ, idxs=None):
    """The best `P1` (the primes below `P1` by `e^{|λ| ∑ a}`, the others by Lemma 3.4 (i))."""
    l, c = tab.l, tab.c
    best = None
    L = abs(lamZ)
    cands = idxs if idxs is not None else range(len(l) + 1)
    for i in cands:
        ts = tab.ts(i)
        tau = sum(ts)
        lg = R.mulHi(L, sum(tab.sup[:i])) + halfHi(R.mulHi(R.mulHi(L, L), R.mulHi(tau, tau)))
        if best is None or lg < best[2]:
            best = (i, ts, lg)
    i, ts, lg = best
    P1 = l[i].p if i < len(l) else 1000
    assert gOk(c, l, lamZ, P1, ts, lg)
    return P1, ts, lg


# --- the pairs -----------------------------------------------------------------------------------

LMAX = 188
CHUNK_I = 150     # evaluations of `Ihi` per kernel call in `smallsOk`
_BASE = {}


def bases():
    if not _BASE:
        hm = hmax_for(LMAX)
        _BASE['t'] = [Base(p, hm[p]) for p in PRIMES]
    return _BASE['t']


def make_pair(k, dn, lamn=None, allexact=False):
    pr = R.Pair(k, dn, 2, GS.choose_J(k, dn))
    l = [SP(pr, b, allexact) for b in bases()]
    assert smallsOk(pr, l), (k, dn)
    thl = sum(sp.ll for sp in l)
    c = make_big(pr, thl)
    ts = make_sig(c, l)
    out = dict(pr=pr, l=l, c=c, ts=ts, lamn=lamn)
    tab = GTab(c, l)
    out['g1'] = make_g(tab, ONE)
    if lamn is not None:
        out['gl'] = make_g(tab, lamn)
    return out


# --- Lean ----------------------------------------------------------------------------------------

HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
"""


def hmax_for(Lmax):
    """`h` for every prime at `log N = Lmax`, plus one."""
    pr = R.Pair(int(Lmax * 4), 1, 2, 1)
    return {p: (pr.lam - 1) // GS.log_bounds(p)[1] + 1 for p in PRIMES}


def write_base(path, Lmax):
    out = [HEADER + 'import MertensNote.Numerics.ModelL\n',
           '/-!\n# The primes below `1000`: the data that do not depend on the pair\n\n'
           '`ll ≤ log p ≤ lh` and `p^{-j/2} ∈ [rl_j, rh_j]` for `j ≤ ⌊%s/log p⌋ + 1` (enough for\n'
           '`log N ≤ %s`). Generated by `scripts/gen_modell.py`.\n-/\n' % (Lmax, Lmax),
           'namespace MertensNote.ModelL.Data\n',
           'open MertensNote.Fixed MertensNote.SBound\n']
    names = []
    for b in bases():
        nm = 'pb%d' % b.p
        names.append(nm)
        rs = ', '.join('(%d, %d)' % t for t in b.rs)
        out.append('def %s : PBase := ⟨%d, %d, %d, [%s]⟩\n' % (nm, b.p, b.ll, b.lh, rs))
    out.append('/-- The table, in the order of the primes. -/')
    out.append('def baseTab : List PBase := [%s]\n' % ', '.join(names))
    out.append('/-- The certificates of the primes below `1000` for a pair, with the bounds `cs` for '
               '`I(p^j)`. -/')
    out.append('def smallsFor (pr : Pair) (css : List (List ℕ)) : List SP :=\n'
               '  List.zipWith (mkSP pr) baseTab css\n')
    out.append('end MertensNote.ModelL.Data\n')
    open(path, 'w').write('\n'.join(out))


def lean_node(t):
    return '⟨%d, %d, %d, %d⟩' % t


def lean_list(xs, per=4, ind='    '):
    xs = [str(x) for x in xs]
    if not xs:
        return '[]'
    rows = [', '.join(xs[i:i + per]) for i in range(0, len(xs), per)]
    return '[\n' + ',\n'.join(ind + r for r in rows) + ']'


def lean_pair(name, d, logN, delta, setname, gitems=True):
    """The certificates of a pair: `BigCert`, `SigL`, `GItem`s for `1` and `λ`."""
    pr, c = d['pr'], d['c']
    b = 'big' + name
    out = ['/-! ### `N = e^{%s}`, `δ = %s` (%s) -/\n' % (logN, delta, setname),
           'def %s : BigCert where' % b,
           '  pr := ⟨%d, %d, %d, %d⟩' % (pr.k, pr.dn, pr.M, pr.J),
           '  n0 := %s' % lean_node(c.n0),
           '  segs := [']
    for i, sg in enumerate(c.segs):
        body = ',\n'.join('      ' + lean_node(v) for v in sg)
        out.append('    [\n' + body + ']' + (',' if i + 1 < len(c.segs) else ']'))
    out.append('  sumsV := %s' % lean_list(c.sumsV))
    out.append('  sumsW := %s' % lean_list(c.sumsW))
    out.append('  thl := %d' % c.thl)
    out.append('  vb := %s' % lean_list(c.vb))
    out.append('  wb := %s\n' % lean_list(c.wb))
    out.append('theorem %s_top : %s.checkTop = true := by decide +kernel\n' % (b, b))
    for i in range(len(c.segs)):
        out.append('theorem %s_seg%d : %s.segOk %d = true := by decide +kernel\n' % (b, i, b, i))
    out.append('theorem %s_segs : ∀ i < %s.segs.length, %s.segOk i = true := by' % (b, b, b))
    out.append('  intro i hi')
    out.append('  have h : %s.segs.length = %d := rfl' % (b, len(c.segs)))
    out.append('  rw [h] at hi')
    out.append('  interval_cases i')
    out.append('  exacts [%s]\n' % ', '.join('%s_seg%d' % (b, i) for i in range(len(c.segs))))
    sm = 'sm' + name
    out.append('/-- The bounds for `I(p^j)`, `j ≤ J0`, for the primes below `1000`. -/')
    out.append('def css%s : List (List ℕ) := [' % name)
    out.append(',\n'.join('  [%s]' % ', '.join(str(x) for x in sp.cs) for sp in d['l']) + ']\n')
    out.append('def %s : List SP := smallsFor %s.pr css%s\n' % (sm, b, name))
    # `smallsOk`, in chunks of primes with at most CHUNK_I evaluations of `Ihi` each
    chunks, cur, tot = [], 0, 0
    for i, sp in enumerate(d['l']):
        if cur > 0 and tot + len(sp.cs) > CHUNK_I:
            chunks.append((i - cur, cur))
            cur, tot = 0, 0
        cur += 1
        tot += len(sp.cs)
    chunks.append((len(d['l']) - cur, cur))
    out.append('theorem %s_p : (%s.map (·.pc.p) == Sieve.smallPrimes 999) = true := by decide +kernel\n'
               % (sm, sm))
    for i, (a, n) in enumerate(chunks):
        out.append('theorem %s_c%d : ((%s.drop %d).take %d).all (okP %s.pr) = true := by decide +kernel\n'
                   % (sm, i, sm, a, n, b))
    end = chunks[-1][0] + chunks[-1][1]
    out.append('theorem %s_cEnd : (%s.drop %d).all (okP %s.pr) = true := by decide +kernel\n'
               % (sm, sm, end, b))
    nest = '%s_cEnd' % sm
    for i in reversed(range(len(chunks))):
        a, n = chunks[i]
        nest = '(SBound.all_drop_step _ _ %d %d %s_c%d %s)' % (a, n, sm, i, nest)
    out.append('theorem %s_ok : smallsOk %s.pr %s = true := by' % (sm, b, sm))
    out.append('  have hs := %s' % nest)
    out.append('  rw [List.drop_zero] at hs')
    out.append('  rw [smallsOk, %s_p, hs]' % sm)
    out.append('  rfl\n')
    out.append('theorem %s_thl : %s.thl = (%s.map (·.pc.ll)).sum := by decide +kernel\n'
               % (b, b, sm))
    sg = 'sig' + name
    out.append('def %s : SigL where' % sg)
    out.append('  smalls := %s' % sm)
    out.append('  ts := %s\n' % lean_list(d['ts']))
    out.append('theorem %s_check : %s.check %s = true := by decide +kernel\n' % (sg, sg, b))
    if not gitems:
        return '\n'.join(out)
    for tag, key in (('one', 'g1'), ('lam', 'gl')):
        P1, ts, lg = d[key]
        lamZ = '2 ^ P' if key == 'g1' else '((%d : ℕ) : ℤ)' % d['lamn']
        gn = 'g%s_%s' % (name, tag)
        out.append('def %s : GItem := ⟨%s, %d, %s, %d⟩\n' % (gn, lamZ, P1, lean_list(ts), lg))
        out.append('theorem %s_ok : %s.ok %s %s = true := by decide +kernel\n' % (gn, gn, b, sm))
    g1, gl = 'g%s_one' % name, 'g%s_lam' % name
    out.append('/-- The model bounds for `N = e^{%s}`, `δ = %s`: `G(±1)`, `G(±λ)`, `σ̃`. -/' %
               (logN, delta))
    out.append('theorem model%s (hσ : lemma_3_4_i) (hRS : Inputs.PsiBoundRS62) :' % name)
    out.append('    modelG %s.pr.N %s.pr.δ 1 ≤ Real.exp (fz %s.lg) ∧' % (b, b, g1))
    out.append('      modelG %s.pr.N %s.pr.δ (-1) ≤ Real.exp (fz %s.lg) ∧' % (b, b, g1))
    out.append('      modelG %s.pr.N %s.pr.δ (fx P %d) ≤ Real.exp (fz %s.lg) ∧' % (b, b, d['lamn'], gl))
    out.append('      modelG %s.pr.N %s.pr.δ (-fx P %d) ≤ Real.exp (fz %s.lg) ∧' % (b, b, d['lamn'], gl))
    out.append('      modelSigma %s.pr.N %s.pr.δ ≤ fx P %s.ts.sum :=' % (b, b, sg))
    out.append('  pair_sound hσ hRS %s %s_top %s_segs %s_ok %s_thl %s rfl %s_check %s_ok %s_ok' %
               (b, b, b, sm, b, sg, sg, g1, gl))
    return '\n'.join(out)


DOC = """/-!
# `σ̃` and `G(λ)` for the pairs of set %(si)d with `log N ≥ 21`

%(n)d pairs. For each, the certificate for the primes `p ≥ 1000` (`BigL.BigCert`, checked one segment
of nodes at a time), the bounds `cs` for `I(p^j)` of the primes below `1000` (`SmallL`), a
certificate for `σ̃` (`ModelL.SigL`) and two for `G` (`ModelL.GItem`, at `1` and at the `λ` of the
pair); `model…` collects `G(±1)`, `G(±λ)` and `σ̃`. Generated by `scripts/gen_modell.py`. The files
import one another only so that they are checked one after the other.
-/
"""


def write_lean(outdir, sets, prev=None):
    cert = json.load(open(SRS.CERT))
    os.makedirs(outdir, exist_ok=True)
    sumpath = os.path.join(outdir, 'summary.json')
    summary = json.load(open(sumpath)) if os.path.exists(sumpath) else {}
    done = {(v['k'], v['dn']): v['name'] for v in summary.values()}
    for si in sets:
        st = cert['sets'][si]
        dn = SRS.fixed(st['delta'])
        blocks = []
        for r in st['rows']:
            if Decimal(r['logN']) < 21 or not r['k']:
                continue
            k = int(Decimal(r['logN']) * 4)
            key = '%s|%s' % (r['logN'], st['delta'])
            if (k, dn) in done:
                summary[key] = dict(summary[[q for q, v in summary.items() if v['name'] == done[(k, dn)]][0]])
                continue
            name = '%d_%d' % (si, len(blocks))
            lamn = SRS.fixed(r['lam'])
            d = make_pair(k, dn, lamn)
            blocks.append(lean_pair(name, d, r['logN'], st['delta'], 'set %d' % si))
            done[(k, dn)] = name
            summary[key] = dict(name=name, k=k, dn=dn, J=d['pr'].J, lamn=lamn, lg1=d['g1'][2],
                                lgl=d['gl'][2], sg=sum(d['ts']), P1=d['gl'][0],
                                nodes=1 + sum(map(len, d['c'].segs)), segs=len(d['c'].segs),
                                sumJ0=sum(len(sp.cs) for sp in d['l']), sumh=sum(sp.h for sp in d['l']))
            print('set %d logN %7s nodes %4d sumJ0 %4d sumh %5d' % (
                si, r['logN'], summary[key]['nodes'], summary[key]['sumJ0'], summary[key]['sumh']),
                flush=True)
        imp = ('import MertensNote.Numerics.ModelLData.Base' if prev is None else
               'import MertensNote.Numerics.ModelLData.%s' % prev)
        mod = 'M%02d' % si
        text = (HEADER + imp + '\n\n' + DOC % dict(si=si, n=len(blocks)) +
                '\n-- one kernel check at a time: each needs much of the memory\n'
                'set_option Elab.async false\n'
                '\nnamespace MertensNote.ModelL.Data\n\nopen MertensNote.Fixed MertensNote.SBound '
                'MertensNote.ExpSq\n\n' + '\n\n'.join(blocks) + '\n\nend MertensNote.ModelL.Data\n')
        open(os.path.join(outdir, mod + '.lean'), 'w').write(text)
        prev = mod
        json.dump(summary, open(sumpath, 'w'), indent=0)


def main():
    cmd = sys.argv[1]
    cert = json.load(open(SRS.CERT))
    if cmd == 'base':
        write_base(sys.argv[2], LMAX)
        return
    if cmd == 'test':
        si, ri, path = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
        st = cert['sets'][si]
        dn = SRS.fixed(st['delta'])
        r = st['rows'][ri]
        k = int(Decimal(r['logN']) * 4)
        d = make_pair(k, dn, SRS.fixed(r['lam']))
        text = (HEADER + 'import MertensNote.Numerics.ModelLData.Base\n\n' +
                'set_option Elab.async false\n\nnamespace MertensNote.ModelL.Data\n\nopen MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq\n\n' +
                lean_pair('T', d, r['logN'], st['delta'], 'set %d' % si) +
                '\nend MertensNote.ModelL.Data\n')
        open(path, 'w').write(text)
        return
    if cmd == 'lean':
        write_lean(sys.argv[2], [int(a) for a in sys.argv[3].split(',')], sys.argv[4] if len(sys.argv) > 4 else None)
        return
    si = int(cmd)
    st = cert['sets'][si]
    dn = SRS.fixed(st['delta'])
    res = {}
    for r in st['rows']:
        if not r['k']:
            continue
        k = int(Decimal(r['logN']) * 4)
        key = '%s|%s' % (r['logN'], st['delta'])
        m = cert['model'][key]
        lamn = SRS.fixed(r['lam'])
        d = make_pair(k, dn, lamn)
        sig = sum(d['ts']) / ONE
        lg1 = d['g1'][2] / ONE
        lgl = d['gl'][2] / ONE
        res[key] = dict(sig=sig, lg1=lg1, lgl=lgl, P1=d['gl'][0], P1one=d['g1'][0])
        print(si, r['logN'], 'sig %.6g note %.6g (%+.4f)' % (sig, float(m['sig_t']), sig / float(m['sig_t']) - 1),
              'lg1 %+.4f (P1 %d) lgl %+.4f (P1 %d)' % (lg1 / float(m['logG']['1']) - 1, d['g1'][0],
                                                      lgl / float(m['logG'][r['lam']]) - 1, d['gl'][0]),
              flush=True)
    json.dump(res, open(sys.argv[2], 'w'))


if __name__ == '__main__':
    main()
