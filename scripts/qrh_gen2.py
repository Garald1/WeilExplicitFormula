#!/usr/bin/env python3
"""Chunked Lean certificates for SCertQ (QRH max X*), with cost accounting. Not trusted."""
import os as _os, sys as _sys
HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, HERE)
import sys, math, time
import qrh_ref as Q
from qrh_ref import (TWO_P, ONE, P, mulHi, mulLo, divHi, divLo, natsub, toNat, QPair, logenc, root8,
                  aHi, aLo, wHi, wLo, powLo, powHi, SQ, bound, methOk, nodeMax, q as QN, SMALLP)
from qrh_gen import chooseJ, chooseJb, dn_of, C0H, E3H
import qrh_gen as G

def make_sq2(qp, p, ycap=10 ** 4, Nf=None):
    ll, lh = logenc(p)
    tl, th = root8(p)
    h = 0
    while (h + 1) * lh < qp.lam: h += 1
    assert h >= 1 and qp.lam <= (h + 1) * ll, (p, h)
    hxmax = 1
    while hxmax < h and (p ** (hxmax + 1) <= ycap or (p >= 32 and hxmax < 2)): hxmax += 1
    def mk(hx, lowers):
        as_ = []
        for j in range(1, hx + 1):
            assert qp.pointOk(j * ll, j * lh)
            aH = aHi(lh, qp.Ihi(j * ll), qp.Ibhi(j * ll), wHi(powLo(tl, j)))
            aL = aLo(ll, qp.Ilo(j * lh), qp.Iblo(j * lh), wLo(powHi(th, j))) if j in lowers else 0
            as_.append((aL, aH))
        IsH = qp.Ihi(hx * ll) + qp.Ibhi(hx * ll)
        return SQ(p, ll, lh, tl, th, h, as_, IsH, 0, 0, 0)
    cands = []
    if p < 32 and hxmax >= 2:
        sp = mk(hxmax, set(range(1, hxmax + 1)))
        for meth in (1, 2, 3):
            Mn = nodeMax(sp.aL, sp.aH, sp.hx) if meth == 3 else 0
            if methOk(sp.aL, sp.aH, sp.hx, meth, Mn):
                cands.append((bound(sp.aL, sp.aH, sp.hx, meth, Mn) + sp.eps(), meth, Mn, sp))
    elif hxmax >= 2:
        sp = mk(2, {1, 2})
        for meth in (1, 2):
            if methOk(sp.aL, sp.aH, sp.hx, meth, 0):
                cands.append((bound(sp.aL, sp.aH, sp.hx, meth, 0) + sp.eps(), meth, 0, sp))
    if not cands:
        sp = mk(1, set())
        cands.append((bound(sp.aL, sp.aH, 1, 0, 0) + sp.eps(), 0, 0, sp))
    b, meth, Mn, sp = min(cands, key=lambda c: c[0])
    sp.meth, sp.Mn, sp.B = meth, Mn, b
    # cost (series steps): Ihi 2J per harmonic, Ilo 2J where aL > 0, + IsH (another Ihi)
    sp.cost = sum(2 * qp.J * (1 + (1 if a[0] else 0)) for a in sp.as_) + 2 * qp.J
    return sp

def smalls2(qp, ycap):
    L = qp.lam / TWO_P
    l = [make_sq2(qp, p, ycap) for p in SMALLP if math.log(p) < L - 1e-9]
    if len(l) == len(SMALLP):
        return l, 1000, 0
    m0 = SMALLP[len(l)]
    llm = logenc(m0)[0]
    assert TWO_P <= m0 * Q.expBigLo(llm) and qp.lam <= llm
    return l, m0, llm

def make_scert2(d, L, eps=1e-6, step=1, ycap=10 ** 4, hnode=0.25):
    k = int(round(4 * L)); assert abs(k - 4 * L) < 1e-9
    dn = dn_of(d)
    J = chooseJ(k, dn, eps); Jb = chooseJb(k, dn, eps)
    qp = QPair(k, dn, J, Jb)
    assert qp.ok()
    c = G.SCert(); c.qp = qp; c.k, c.dn, c.J, c.Jb = k, dn, J, Jb
    c.sm, c.m0, c.llm = smalls2(qp, ycap)
    c.smallTotal = sum(sp.B for sp in c.sm)
    if c.m0 < 1000:
        c.gs, c.es, c.up, c.walkS, c.upS = [], [], ('none',), 0, 0
        c.S = c.smallTotal
        c.esCost = 0; c.nsCost = 0
        return c
    gs, ms, es = Q.make_bins(qp, step=step)
    c.gs, c.ms, c.es = gs, ms, es
    S, Gw, V, T = Q.walks(ms, es)
    c.walkS, c.walkG, c.walkV, c.walkT = S, Gw, V, T
    Ye, IY = es[-1]
    nb = sum(gs)
    c.thetaLo = sum(sp.ll for sp in c.sm) + T
    c.esCost = 2 * J * len(es); c.nsCost = 0
    if nb < len(Q.TABLE) and math.log(Q.TABLE[nb][1]) > L:
        e = Q.edge(Q.TABLE[nb][1])
        assert Q.TABLE[nb][0] == Ye.y and e.ok() and qp.lam <= e.ll
        c.up = ('part', 1, e)
        c.upS = Q.TABLE[nb][2] * mulHi(e.fac(), Ye.FH(IY))
    else:
        s0 = math.log(Ye.y)
        ss = [s0 - 1e-6]; x = s0
        while x + hnode < L - 1e-9:
            x += hnode; ss.append(x)
        ns = Q.make_nodes(qp, Ye.ll, ss)
        c.up = ('tail', ns)
        c.nsCost = 2 * J * (len(ns) - 1)
        c.upS = mulHi(C0H, Q.tailS(ns)) + mulHi(natsub(mulHi(C0H, Ye.y * TWO_P), c.thetaLo), mulHi(IY, Ye.r78()))
    c.S = c.smallTotal + mulHi(E3H, c.walkS + c.upS)
    return c

def chunks(costs, budget):
    out, cur, cc = [], [], 0
    for i, x in enumerate(costs):
        if cur and cc + x > budget:
            out.append(cur); cur, cc = [], 0
        cur.append(i); cc += x
    if cur: out.append(cur)
    return [(ch[0], len(ch)) for ch in out]

def lean_file(c, name, budget=60000):
    o = []
    o.append("def %s : SCertQ where" % name)
    o.append("  qp := ⟨⟨%d, %d, 0, %d⟩, %d⟩" % (c.k, c.dn, c.J, c.Jb))
    o.append("  sm := [\n    " + ",\n    ".join(sp.lean() for sp in c.sm) + "]")
    o.append("  m0 := %d" % c.m0)
    o.append("  llm := %d" % c.llm)
    es = ",\n    ".join("(%s, %d)" % (e.lean(), I) for e, I in c.es)
    o.append("  bq := ⟨[%s],\n    [%s]⟩" % (", ".join(map(str, c.gs)), es))
    if c.up[0] == 'none': o.append("  up := .none")
    elif c.up[0] == 'part': o.append("  up := .part %d %s" % (c.up[1], c.up[2].lean()))
    else: o.append("  up := .tail [%s]" % ", ".join("(%d, %d)" % u for u in c.up[1]))
    o.append("  S := %d\n" % c.S)
    def chain(kind, total, chs, fn, lst):
        thms = []
        for (a, n) in chs:
            t = "%s_%s%d" % (name, kind, a)
            o.append("theorem %s : ((%s.drop %d).take %d).all %s = true := by decide +kernel\n" % (t, lst, a, n, fn))
            thms.append((t, a, n))
        tEnd = "%s_%sEnd" % (name, kind)
        o.append("theorem %s : (%s.drop %d).all %s = true := by decide +kernel\n" % (tEnd, lst, total, fn))
        expr = tEnd
        for (t, a, n) in reversed(thms):
            expr = "(SBound.all_drop_step _ _ %d %d %s %s)" % (a, n, t, expr)
        o.append("theorem %s_%s : %s.all %s = true := by\n  have h := %s\n  rwa [List.drop_zero] at h\n" % (name, kind, lst, fn, expr))
    chain("sm", len(c.sm), chunks([sp.cost for sp in c.sm], budget), "(·.ok %s.qp)" % name, "%s.sm" % name)
    chain("es", len(c.es), chunks([2 * c.J] * len(c.es), budget), "(edgeOk %s.qp)" % name, "%s.bq.es" % name)
    nn = len(c.up[1]) if c.up[0] == 'tail' else 0
    chain("ns", nn, chunks([2 * c.J] * nn, budget), "(nodeOk %s.qp)" % name, "%s.nodes" % name)
    o.append("theorem %s_rest : %s.checkRest = true := by decide +kernel\n" % (name, name))
    o.append("theorem %s_ok : %s.check = true :=\n  SCertQ.check_of %s_rest %s_sm %s_es %s_ns\n" % ((name,) * 6))
    return "\n".join(o)

if __name__ == '__main__':
    d = float(sys.argv[1]); L = float(sys.argv[2]); step = int(sys.argv[3]); ycap = float(sys.argv[4])
    t = time.time()
    c = make_scert2(d, L, step=step, ycap=ycap)
    cost = sum(sp.cost for sp in c.sm) + c.esCost + c.nsCost
    print("-- J=%d S=%.6f small=%.6f walkS=%.6f upS=%.6f steps=%d (sm %d, es %d, ns %d) (%.1fs)" % (c.J, c.S / TWO_P,
          c.smallTotal / TWO_P, c.walkS / TWO_P, c.upS / TWO_P, cost, sum(sp.cost for sp in c.sm), c.esCost, c.nsCost, time.time() - t), file=sys.stderr)
    print("import MertensNote.QRH.Num.SBoundQ\n\nset_option Elab.async false\nset_option maxRecDepth 100000\n\nnamespace MertensNote.QRHNum.Data\n\nopen MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq\n")
    print(lean_file(c, "c"))
    print("end MertensNote.QRHNum.Data")
