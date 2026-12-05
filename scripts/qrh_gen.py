#!/usr/bin/env python3
"""Generators of the Lean certificates of MertensNote/QRH/Num (QRH model bounds). Not trusted:
every certificate is checked by the Lean kernel."""
import os as _os, sys as _sys
HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, HERE)
import sys, math, time
import qrh_ref as Q
from qrh_ref import (TWO_P, ONE, P, mulHi, mulLo, divHi, divLo, natsub, toNat, QPair, smalls, make_bins,
                  edge, walks, TABLE, tailS, make_nodes, rBound)
from fractions import Fraction

C0H = 19163031146091693506
E3H = 18446965434638436131

def dn_of(d):
    f = Fraction(d) * TWO_P
    assert f.denominator == 1
    return int(f)

def chooseJ(k, dn, eps=1e-6):
    """smallest J (on a ladder) whose remainder bound is below eps * 0.05 (relative to I ~ 0.05+)"""
    lam = k * 2 ** (P - 2)
    xu = dn * k // 4
    ul, uh = Q.expNegLo(xu), Q.expNegHi(xu)
    J = 16
    while True:
        R = rBound(ul, uh, J)
        # remainder ~ R / (J * Lambda)
        if R / TWO_P / (J * k / 4 + 1) < eps * 0.05:
            return J
        J = int(J * 1.08) + 1

def chooseJb(k, dn, eps=1e-6):
    qp = QPair(k, dn, 16, 4)
    J = 4
    while True:
        R = rBound(qp.ubl, qp.ubh, J)
        if R / TWO_P / (J * k / 4 + 1) < eps * 1e-4:
            return J
        J += 2

class SCert:
    pass

def make_scert(d, L, J=None, Jb=None, eps=1e-6, step=1, hnode=0.25):
    k = int(round(4 * L)); assert abs(k - 4 * L) < 1e-9
    dn = dn_of(d)
    J = J or chooseJ(k, dn, eps)
    Jb = Jb or chooseJb(k, dn, eps)
    qp = QPair(k, dn, J, Jb)
    assert qp.ok()
    c = SCert(); c.qp = qp; c.k, c.dn, c.J, c.Jb = k, dn, J, Jb
    l, m0, llm = smalls(qp)
    c.sm, c.m0, c.llm = l, m0, llm
    smallTotal = sum(sp.B for sp in l)
    c.smallTotal = smallTotal
    if m0 < 1000:
        c.gs, c.es, c.up = [], [], ('none',)
        c.walkS = 0; c.upS = 0
        c.S = smallTotal
        return c
    gs, ms, es = make_bins(qp, step=step)
    c.gs, c.ms, c.es = gs, ms, es
    S, G, V, T = walks(ms, es)
    c.walkS, c.walkG, c.walkV, c.walkT = S, G, V, T
    Ye, IY = es[-1]
    nb = sum(gs)
    thetaLo = sum(sp.ll for sp in l) + T
    c.thetaLo = thetaLo
    # beyond Y
    if nb < len(TABLE) and math.log(TABLE[nb][1]) > L:
        e = edge(TABLE[nb][1])
        assert TABLE[nb][0] == Ye.y
        assert e.ok() and qp.lam <= e.ll, "part"
        c.up = ('part', 1, e)
        c.upS = TABLE[nb][2] * mulHi(e.fac(), Ye.FH(IY))
    else:
        s0 = math.log(Ye.y)
        ss = [s0 - 1e-6]
        x = s0
        while x + hnode < L - 1e-9:
            x += hnode; ss.append(x)
        ns = make_nodes(qp, Ye.ll, ss)
        assert ns[0][0] <= Ye.ll and TWO_P <= ns[0][0]
        c.up = ('tail', ns)
        c.upS = mulHi(C0H, tailS(ns)) + mulHi(natsub(mulHi(C0H, Ye.y * TWO_P), thetaLo), mulHi(IY, Ye.r78()))
    c.S = smallTotal + mulHi(E3H, c.walkS + c.upS)
    return c

def lean_scert(c, name='c'):
    qp = c.qp
    out = []
    out.append("def %s : SCertQ where" % name)
    out.append("  qp := ⟨⟨%d, %d, 0, %d⟩, %d⟩" % (c.k, c.dn, c.J, c.Jb))
    out.append("  sm := [" + ",\n    ".join(sp.lean() for sp in c.sm) + "]")
    out.append("  m0 := %d" % c.m0)
    out.append("  llm := %d" % c.llm)
    es = ",\n    ".join("(%s, %d)" % (e.lean(), I) for e, I in c.es)
    out.append("  bq := ⟨[%s],\n    [%s]⟩" % (", ".join(map(str, c.gs)), es))
    if c.up[0] == 'none':
        out.append("  up := .none")
    elif c.up[0] == 'part':
        out.append("  up := .part %d %s" % (c.up[1], c.up[2].lean()))
    else:
        out.append("  up := .tail [%s]" % ", ".join("(%d, %d)" % u for u in c.up[1]))
    out.append("  S := %d" % c.S)
    return "\n".join(out)

if __name__ == '__main__':
    d = float(sys.argv[1]); L = float(sys.argv[2])
    t = time.time()
    c = make_scert(d, L)
    print("-- J=%d Jb=%d S=%.6f small=%.6f walkS=%.6f upS=%.6f  (%.1fs)" % (c.J, c.Jb, c.S / TWO_P,
          c.smallTotal / TWO_P, c.walkS / TWO_P, c.upS / TWO_P, time.time() - t), file=sys.stderr)
    print("import MertensNote.QRH.Num.SBoundQ\nopen MertensNote.QRHNum MertensNote.SBound\n")
    print(lean_scert(c))
    print("\ntheorem c_ok : c.check = true := by decide +kernel")
