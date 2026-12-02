#!/usr/bin/env python3
"""Python transcription of `MertensNote/Numerics/SIv.lean` and `MertensNote/Numerics/MGF.lean`
(the bound for g_p(λ) = E e^{λ Y_p} by the trapezoidal rule), used only to choose the data (the
Taylor degree K and the number 2^k of nodes) and to know that the checks pass. Not trusted.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sbound_ref import P, TWO_P, mulHi, powHi, natsub  # noqa: E402
from gbound_ref import expHi, LIM  # noqa: E402

ONE = TWO_P


def dFl(z):
    return z // TWO_P


def dCe(z):
    return -((-z) // TWO_P)


def imul(a, b):
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (dFl(min(ps)), dCe(max(ps)))


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def itwo(a):
    return (2 * a[0], 2 * a[1])


def yI(a, h, C):
    """a(j) -> (lo, hi); -sum_{j=1}^h a_j T_j(C)"""
    Tp, Tc, acc = (ONE, ONE), C, (0, 0)
    for j in range(1, h + 1):
        Tp, Tc, acc = Tc, isub(itwo(imul(C, Tc)), Tp), isub(acc, imul(a(j), Tc))
    return acc


def body(a, h, lamZ, Xz, C):
    return expHi(min(imul((lamZ, lamZ), yI(a, h, C))[1], Xz))


def nodeSum(bodyf, c, s, n):
    C, S, acc = (ONE, ONE), (0, 0), 0
    for _ in range(n):
        C, S, acc = isub(imul(c, C), imul(s, S)), iadd(imul(s, C), imul(c, S)), acc + bodyf(C)
    return acc


def cos_tab(kmax):
    """entry m encloses cos(pi/2^{m+1}); entry 0 = cos(pi/2) = 0"""
    tab = [(0, 0)]
    for _ in range(kmax):
        cl, ch = tab[-1]
        v = (ONE + cl) * ONE
        cl2 = math.isqrt(v // 2)
        w = (ONE + ch) * ONE
        ch2 = math.isqrt((w + 1) // 2) + 1
        assert 2 * cl2 * cl2 <= v and w <= 2 * ch2 * ch2
        tab.append((cl2, ch2))
    return tab


def sin_of(c):
    """an enclosure of sin x from one of cos x, 0 <= x <= pi"""
    cl, ch = c
    v = ONE * ONE - ch * ch
    sl = math.isqrt(v)
    w = ONE * ONE - cl * cl
    sh = math.isqrt(w)
    if sh * sh < w:
        sh += 1
    assert sin_ok(c, (sl, sh))
    return (sl, sh)


def sin_ok(c, s):
    return s[0] * s[0] + c[1] * c[1] <= ONE * ONE and ONE * ONE <= s[1] * s[1] + c[0] * c[0]


def tab_ok(tab):
    return tab[0] == (0, 0) and all(
        2 * b[0] * b[0] <= (ONE + a[0]) * ONE and (ONE + a[1]) * ONE <= 2 * b[1] * b[1]
        for a, b in zip(tab[:-1], tab[1:]))


def sumAH(pc):
    return sum(pc.aH(j) for j in range(1, pc.h + 1))


def Xn(pc, lamZ):
    return mulHi(abs(lamZ), sumAH(pc))


def epsHi(X, K):
    f = math.factorial(K + 1)
    return (4 * powHi(X, K + 1) + (f - 1)) // f


def cosI(tab, k):
    return tab[k - 2]


def gBound(pc, lamZ, K, k, tab, sv):
    X = Xn(pc, lamZ)
    a = lambda j: (pc.aL(j), pc.aH(j))
    S = nodeSum(lambda C: body(a, pc.h, lamZ, X, C), cosI(tab, k), sv, 2 ** k)
    return (S + (2 ** k - 1)) // 2 ** k + epsHi(X, K)


def gOk(pc, lamZ, K, k, tab, sv):
    X = Xn(pc, lamZ)
    return (2 <= k and k - 2 < len(tab) and sin_ok(tab[k - 2], sv) and K * pc.h < 2 ** k and
            2 * X <= (K + 2) * ONE and X <= LIM)


def choose(pc, lamZ, tol, kmax):
    """the least K (and then k) with eps below tol (fixed point); None if impossible"""
    X = Xn(pc, lamZ)
    K = 1
    while True:
        if 2 * X <= (K + 2) * ONE and epsHi(X, K) <= tol:
            break
        K += 1
        if K > 400:
            return None
    k = 2
    while K * pc.h >= 2 ** k:
        k += 1
    if k > kmax:
        return None
    return K, k


# ---------------------------------------------------------------------------------------------
# The moment version (`MGF.gOkM`, `MGF.gM_le`): exact Chebyshev sums at a rational point
# `x_i ≤ cos θ_i` for the nodes `i ≤ n/2` (symmetry), moments `S_m = 2Σ v_i^m - v(1)^m - v(-1)^m`
# shared by all the λ's of a pair, and a Lipschitz term for `x_i ≠ cos θ_i`.
# `cs` = [(c_j, c_j')]: the coefficient enclosures, j = 1..h.

def node_list(c, s, m):
    """`MGF.nodes`: [(x_i, hi_i)] for i < m: x_i = max(lo_i, -1), (lo_i, hi_i) ∋ cos(iα)"""
    C, S, out = (ONE, ONE), (0, 0), []
    for _ in range(m):
        out.append((max(C[0], -ONE), C[1]))
        C, S = isub(imul(c, C), imul(s, S)), iadd(imul(s, C), imul(c, S))
    return out


def nodesK(tab, sv, k):
    return node_list(cosI(tab, k), sv, 2 ** (k - 1) + 1)


def vOf(x, cs):
    """`MGF.vOf`: -2^{Ph} Σ_j c_j T_j(x/2^P) (exact integer)"""
    h = len(cs)
    up, u, v = 1, x, 0
    for j in range(1, h + 1):
        v -= cs[j - 1][0] * u * 2 ** (P * (h - j))
        up, u = u, 2 * x * u - 2 ** (2 * P) * up
    return v


def add_pows(S, wt, v):
    p, out = 1, []
    for s in S:
        out.append(s + wt * p)
        p *= v
    return out


def mom_S(cs, xs, K):
    S = [0] * (K + 1)
    for x, _ in xs:
        S = add_pows(S, 2, vOf(x, cs))
    S = add_pows(S, -1, vOf(ONE, cs))
    return add_pows(S, -1, vOf(-ONE, cs))


def cdiv(a, b):
    return -((-a) // b)


def main_hi(S, lamZ, n, h):
    Q = P * (h + 2)
    tot, pw, f = 0, 1, 1
    for m, s in enumerate(S):
        if m > 0:
            pw *= lamZ
            f *= m
        tot += cdiv(s * pw * ONE, n * f * 2 ** (Q * m))
    return tot


def sumHi(cs):
    return sum(c[1] for c in cs)


def sumW(cs):
    return sum(max(c[1] - c[0], 0) for c in cs)


def sumJ(cs, j=1):
    return sum(c[0] * (j + i) ** 2 for i, c in enumerate(cs))


def rem_hi(X, K):
    f = math.factorial(K + 1)
    return (2 * powHi(X, K + 1) + (f - 1)) // f


def lmaxOf(lams):
    return max([0] + [abs(l) for l, _ in lams])


def errHi(cs, D, lams):
    lm = lmaxOf(lams)
    return mulHi(expHi(mulHi(lm, sumHi(cs))), mulHi(lm, 2 * (sumW(cs) + mulHi(D, sumJ(cs)))))


def gVal(cs, K, k, S, err, lamZ):
    return main_hi(S, lamZ, 2 ** k, len(cs)) + err + rem_hi(mulHi(abs(lamZ), sumHi(cs)), K)


def g_mom(cs, K, k, tab, sv, lamZs, D=None):
    """(the bounds gVal for each lamZ, D): the data for `MGF.gOkM`"""
    xs = nodesK(tab, sv, k)
    dmax = max(hi - x for x, hi in xs)
    D = dmax if D is None else D
    S = mom_S(cs, xs, K)
    err = errHi(cs, D, [(l, 0) for l in lamZs])
    return [gVal(cs, K, k, S, err, l) for l in lamZs], D


def gOkM(cs, K, k, D, tab, sv, lams):
    Xm = mulHi(lmaxOf(lams), sumHi(cs))
    if not (2 <= k and k - 2 < len(tab) and sin_ok(tab[k - 2], sv) and K * len(cs) < 2 ** k and
            2 * Xm <= (K + 2) * ONE and Xm <= LIM):
        return False
    xs = nodesK(tab, sv, k)
    if not all(hi - x <= D for x, hi in xs):
        return False
    S = mom_S(cs, xs, K)
    err = errHi(cs, D, lams)
    return all(gVal(cs, K, k, S, err, l) <= B for l, B in lams)


def choose_mom(sA, h, lmax, tol, kmax=14):
    """least K with 2X ≤ K+2 and 2X^{K+1}/(K+1)! ≤ tol (fixed point), then least k with Kh < 2^k"""
    X = mulHi(abs(lmax), sA)
    K = 1
    while not (2 * X <= (K + 2) * ONE and rem_hi(X, K) <= tol):
        K += 1
        if K > 400:
            return None
    k = 2
    while K * h >= 2 ** k:
        k += 1
    return (K, k) if k <= kmax else None
