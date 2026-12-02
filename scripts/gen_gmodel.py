#!/usr/bin/env python3
"""Generate `MertensNote/Numerics/GMData/*.lean`: the certificates `MGF.GCert` for `G(λ) = E e^{λX}`
(product over the primes p < min(N, 1000)) for the pairs (N, δ) of the averaged certificate.

    python3 scripts/gen_gmodel.py --cert /path/to/cert_small.json [--sets 0-5] [--only KEY] [--check-only]

Everything here only chooses the data (the Taylor degree K, the number 2^k of nodes, the bounds);
the kernel checks all of it (`GCert.check`). The arithmetic is that of `mgf_ref.py` and
`sbound_ref.py`, which transcribe the Lean definitions.
"""
import argparse
import json
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sbound_ref as R  # noqa: E402
import mgf_ref as G  # noqa: E402
from gen_sbound import log_bounds, isq_bounds, primes_below, ceilN, choose_J, pt_of  # noqa: E402

SC = 2 ** 64
P0 = 1000
KMAX = 11                    # nodes 2^k, k ≤ KMAX
TOL = SC // 10 ** 7          # Taylor remainder per prime (fixed point)
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUTDIR = os.path.join(ROOT, "MertensNote", "Numerics", "GMData")
TOUTDIR = os.path.join(ROOT, "MertensNote", "Numerics", "GTData")
TRATIO = Fr(102, 100)        # bins for the tail: ratio about 1.02
TCHUNK = 150000              # total width of the bins checked by one kernel call
TBMAX = 100                  # and their number

HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
"""


def stage_pairs(cert, sets):
    """{key: dict(k, dn, logN, delta, lams)} for the pairs of the given sets; lams as in the model."""
    out = {}
    for si in sets:
        st = cert["sets"][si]
        for r in st["rows"]:
            key = "%s|%s" % (r["logN"], st["delta"])
            if key in out:
                continue
            m = cert["model"][key]
            k = Fr(r["logN"]) * 4
            dn = Fr(st["delta"]) * SC
            assert k.denominator == 1 and dn.denominator == 1
            lams = []
            for l in m["logG"]:
                z = Fr(l) * SC
                assert z.denominator == 1
                lams.append(int(z))
            lams.sort(key=lambda z: (abs(z), z))
            out[key] = dict(set=si, k=int(k), dn=int(dn), logN=r["logN"], delta=st["delta"], lams=lams,
                            logG={int(Fr(l) * SC): float(v) for l, v in m["logG"].items()})
    return out


def prime_data(rp, p, M, lmax):
    """the `GPrime` for `p`: (pc fields, cs, K, k, D)"""
    ll, lh = log_bounds(p)
    h = 1
    while p ** (h + 1) <= M - 1:
        h += 1
    rs = [isq_bounds(p ** j) for j in range(1, h + 1)]
    pc = R.PrimeCert(rp, p, ll, lh, h, rs, 0, 0)
    cs = [(pc.aL(j), pc.aH(j)) for j in range(1, h + 1)]
    Kk = G.choose_mom(G.sumHi(cs), h, lmax, TOL, KMAX)
    assert Kk is not None, (p, h)
    return dict(p=p, ll=ll, lh=lh, h=h, rs=rs, cs=cs, K=Kk[0], k=Kk[1])


def compute(pr, tab, svs, nodes):
    M = ceilN(pr["k"])
    J = choose_J(pr["k"], pr["dn"])
    rp = R.Pair(pr["k"], pr["dn"], M, J)
    assert rp.ok()
    lams = pr["lams"]
    lmax = max(abs(z) for z in lams)
    gs = []
    for p in primes_below(min(P0, M)):
        d = prime_data(rp, p, M, lmax)
        assert d["k"] in nodes, (p, d["k"])
        bs, D = G.g_mom(d["cs"], d["K"], d["k"], tab, svs[d["k"]], lams, nodes[d["k"]][1])
        d["Bs"] = bs
        assert G.gOkM(d["cs"], d["K"], d["k"], D, tab, svs[d["k"]], list(zip(lams, bs)))
        gs.append(d)
    Gs = []
    for t in range(len(lams)):
        acc = SC
        for d in reversed(gs):
            acc = R.mulHi(max(d["Bs"][t], 0), acc)
        Gs.append(acc)
    return dict(M=M, J=J, gs=gs, Gs=Gs)


def lean_list(xs, f):
    return "[" + ", ".join(f(x) for x in xs) + "]"


def lean_gprime(d):
    pc = "{ p := %d, ll := %d, lh := %d, h := %d, rs := %s, meth := 0, Mn := 0, B := 0 }" % (
        d["p"], d["ll"], d["lh"], d["h"], lean_list(d["rs"], lambda r: "(%d, %d)" % r))
    return "  { pc := %s,\n    cs := %s,\n    K := %d, k := %d, Bs := %s }" % (
        pc, lean_list(d["cs"], lambda c: "(%d, %d)" % c), d["K"], d["k"], lean_list(d["Bs"], str))


def node_tables(tab, svs, kmax):
    """{k: (xs as signed numbers, D)} for 2 ≤ k ≤ kmax"""
    out = {}
    for k in range(2, kmax + 1):
        xs = G.nodesK(tab, svs[k], k)
        out[k] = ([(x < 0, abs(x)) for x, _ in xs], max(hi - x for x, hi in xs))
    return out


def write_tab(tab, svs, nodes):
    ks = sorted(nodes)
    assert ks == list(range(2, 2 + len(ks)))
    sn = lambda e: "(%s, %d)" % ("true" if e[0] else "false", e[1])
    defs = "".join("""
set_option maxRecDepth 100000 in
/-- The nodes for `k = %d`: `x_i`, `i ≤ 2^{k-1}`. -/
def nodeX%d : List SN := %s
""" % (k, k, lean_list(nodes[k][0], sn)) for k in ks)
    thms = "".join("""
theorem node%d : nodeOk tabT (svT.getD %d (0, 0)) %d (nodeDs.getD %d 0) (nodeXs.getD %d []) = true := by
  decide +kernel
""" % (k, k - 2, k, k - 2, k - 2) for k in ks)
    cases = "\n".join("  | %d, _ => exact node%d" % (k - 2, k) for k in ks) + (
        "\n  | _ + %d, h => omega" % len(ks))
    txt = HEADER + """import MertensNote.Numerics.GModel

/-!
# The tables for `G(λ)`: `cos(π/2^{m+1})`, `sin(2π/2^k)` and the nodes

Generated by `scripts/gen_gmodel.py`; checked by the kernel (`tabOk`, `nodeOk`).
-/

namespace MertensNote.MGF.Data

/-- Entry `m`: `cos(π/2^{m+1}) ∈ [lo, hi]/2^64`. -/
def tabT : List (ℕ × ℕ) := [
%s]

/-- Entry `k - 2`: `sin(2π/2^k) ∈ [lo, hi]/2^64`. -/
def svT : List (ℕ × ℕ) := [
%s]
%s
/-- Entry `k - 2`: the nodes for `k`. -/
def nodeXs : List (List SN) := [%s]

/-- Entry `k - 2`: the widths of the enclosures of the nodes for `k` are at most this. -/
def nodeDs : List ℕ := %s

theorem tabT_ok : tabOk tabT = true := by decide +kernel

theorem tabT_head : tabT.headD (0, 0) = (0, 0) := rfl

theorem nodeXs_length : nodeXs.length = %d := rfl
%s
theorem nodes_ok : NodesOk tabT svT nodeXs nodeDs := by
  intro j hj
  rw [nodeXs_length] at hj
  match j, hj with
%s

end MertensNote.MGF.Data
""" % (",\n".join("  (%d, %d)" % e for e in tab), ",\n".join("  (%d, %d)" % svs[k] for k in ks),
       defs, ", ".join("nodeX%d" % k for k in ks), lean_list([nodes[k][1] for k in ks], str),
       len(ks), thms, cases)
    open(os.path.join(OUTDIR, "Tab.lean"), "w").write(txt)


def chunk_sizes(gs):
    """one chunk per prime below 100 with many harmonics, the others by 24"""
    out, cur = [], 0
    for d in gs:
        if d["p"] < 30:
            if cur:
                out.append(cur)
                cur = 0
            out.append(1)
        else:
            cur += 1
            if cur == 24:
                out.append(cur)
                cur = 0
    if cur:
        out.append(cur)
    return out


def write_pair(nm, pr, res, prev):
    gtxt = ",\n".join(lean_gprime(d) for d in res["gs"])
    txt = HEADER + """import MertensNote.Numerics.GMData.%s

/-!
# `G(λ)` for `N = e^{%s}`, `δ = %s` (set %d)

Generated by `scripts/gen_gmodel.py`; checked by the kernel in chunks.
-/

namespace MertensNote.MGF.Data

set_option maxRecDepth 100000 in
/-- The certificate. -/
def g%s : GCert :=
  { pr := { k := %d, dn := %d, M := %d, J := %d },
    lams := %s,
    gs := [
%s],
    Gs := %s }

theorem g%s_pr : g%s.pr.ok = true := by decide +kernel

theorem g%s_list : g%s.checkList = true := by decide +kernel

theorem g%s_prod : g%s.checkProd = true := by decide +kernel
""" % (prev, pr["logN"], pr["delta"], pr["set"], nm, pr["k"], pr["dn"], res["M"], res["J"],
       lean_list(pr["lams"], lambda z: "(%d : ℤ)" % z), gtxt, lean_list(res["Gs"], str),
       nm, nm, nm, nm, nm, nm)
    sizes = chunk_sizes(res["gs"])
    okexpr = "(·.ok g%s.pr g%s.lams nodeXs nodeDs)" % (nm, nm)
    d = 0
    for ci, c in enumerate(sizes):
        txt += """
theorem g%s_c%d : ((g%s.gs.drop %d).take %d).all %s = true := by
  decide +kernel
""" % (nm, ci, nm, d, c, okexpr)
        d += c
    txt += """
theorem g%s_cEnd : (g%s.gs.drop %d).all %s = true := by decide +kernel
""" % (nm, nm, d, okexpr)
    chain, d2 = "g%s_cEnd" % nm, d
    for ci in reversed(range(len(sizes))):
        d2 -= sizes[ci]
        chain = "(SBound.all_drop_step _ _ %d %d g%s_c%d %s)" % (d2, sizes[ci], nm, ci, chain)
    txt += """
theorem g%s_check : g%s.check nodeXs nodeDs = true := by
  have hs := %s
  rw [List.drop_zero] at hs
  rw [GCert.check, g%s_pr, g%s_list, hs, g%s_prod]
  rfl

end MertensNote.MGF.Data
""" % (nm, nm, chain, nm, nm, nm)
    open(os.path.join(OUTDIR, nm + ".lean"), "w").write(txt)


def pt_wide(y):
    """a point with room 2^30 (instead of 2^22) in `log y`: `expBig` loses more than 2^22 units
    (relative) for `y` above about 10^6."""
    import mpmath as mp
    l = mp.log(y) * SC
    ll, lh = int(mp.floor(l)) - 2 ** 30, int(mp.ceil(l)) + 2 ** 30
    rl, rh = isq_bounds(y)
    return (y, ll, lh, rl, rh)


def tail_ends(M):
    ends, e = [], P0 - 1
    while True:
        nxt = max(e + 1, int(Fr(e) * TRATIO))
        if nxt >= M - 1:
            break
        ends.append(nxt)
        e = nxt
    ends.append(M - 1)
    return ends


def compute_tail(pr, res):
    """the `TailCert`: (a0, fA0, bins, sq, V1, V2, t1, t2)"""
    M = res["M"]
    rp = R.Pair(pr["k"], pr["dn"], M, res["J"])
    if M <= P0:
        return dict(a0=(0, 0, 0, 0, 0), fA0=0, bins=[], sq=[], V1=0, V2=0, t1=0, t2=0)
    sv = bytearray([1]) * M
    sv[0] = sv[1] = 0
    for i in range(2, math.isqrt(M) + 1):
        if sv[i]:
            sv[i * i::i] = bytearray(len(range(i * i, M, i)))
    a0 = pt_wide(P0 - 1)
    assert R.ptOk(rp, a0)
    f0 = R.fH(rp, a0)
    fA0 = R.mulHi(f0, f0)
    A, fA, bins, tot = P0 - 1, fA0, [], 0
    for B in tail_ends(M):
        pt = pt_wide(B)
        assert R.ptOk(rp, pt) and A < B
        fb = R.fH(rp, pt)
        fB = R.mulHi(fb, fb)
        ps = [n for n in range(A + 1, B + 1) if sv[n]]
        cnt, sm = len(ps), sum(ps)
        ch = R.chordHi(cnt, sm, A, B, fA, fB)
        bins.append((A, fA, pt, fB, cnt, sm, ch))
        tot += ch
        A, fA = B, fB
    V1 = (tot + 1) // 2
    sq, s2 = [], 0
    for p in range(P0, math.isqrt(M) + 1):
        if sv[p] and p * p < M:
            pt = pt_wide(p * p)
            assert R.ptOk(rp, pt)
            fb = R.fH(rp, pt)
            sq.append(pt)
            s2 += R.mulHi(fb, fb)
    V2 = (s2 + 7) // 8
    t1 = math.isqrt(V1 * SC) + 1 if V1 else 0
    t2 = math.isqrt(V2 * SC) + 1 if V2 else 0
    assert V1 * SC <= t1 * t1 and V2 * SC <= t2 * t2
    return dict(a0=a0, fA0=fA0, bins=bins, sq=sq, V1=V1, V2=V2, t1=t1, t2=t2)


def lean_pt(pt):
    return "⟨%d, %d, %d, %d, %d⟩" % pt


def write_tail(nm, gnm, pr, tl, prev):
    bn = ",\n".join("  ⟨%d, %d, %s, %d, %d, %d, %d⟩" % (A, fA, lean_pt(pt), fB, cnt, sm, ch)
                    for (A, fA, pt, fB, cnt, sm, ch) in tl["bins"])
    sq = ", ".join(lean_pt(pt) for pt in tl["sq"])
    txt = HEADER + """import MertensNote.Numerics.GTail
import MertensNote.Numerics.GMData.%s%s

/-!
# The primes `p ≥ 1000` in `G(λ)` for `N = e^{%s}`, `δ = %s`

Generated by `scripts/gen_gmodel.py`; checked by the kernel in chunks.
-/

namespace MertensNote.MGF.Data

set_option maxRecDepth 100000 in
/-- The certificate. -/
def t%s : TailCert :=
  { a0 := %s, fA0 := %d,
    bins := [%s],
    sq := [%s],
    V1 := %d, V2 := %d, t1 := %d, t2 := %d }

theorem t%s_rest : t%s.checkRest g%s.pr = true := by decide +kernel
""" % (gnm, ("\nimport MertensNote.Numerics.GTData." + prev) if prev else "", pr["logN"], pr["delta"],
       nm, lean_pt(tl["a0"]), tl["fA0"], ("\n" + bn) if bn else "", sq, tl["V1"], tl["V2"], tl["t1"],
       tl["t2"], nm, nm, gnm)
    if not tl["bins"]:
        txt += """
theorem t%s_check : t%s.check g%s.pr = true := by
  rw [TailCert.check, t%s_rest]
  decide +kernel

end MertensNote.MGF.Data
""" % (nm, nm, gnm, nm)
    else:
        sizes, cur, w = [], 0, 0
        for b in tl["bins"]:
            bw = b[2][0] - b[0]
            if cur and (w + bw > TCHUNK or cur >= TBMAX):
                sizes.append(cur)
                cur, w = 0, 0
            cur += 1
            w += bw
        if cur:
            sizes.append(cur)
        okexpr = "(·.ok g%s.pr (TailCert.ds g%s.pr))" % (gnm, gnm)
        d = 0
        for ci, c in enumerate(sizes):
            txt += """
theorem t%s_b%d : ((t%s.bins.drop %d).take %d).all %s = true := by
  decide +kernel
""" % (nm, ci, nm, d, c, okexpr)
            d += c
        txt += """
theorem t%s_bEnd : (t%s.bins.drop %d).all %s = true := by decide +kernel
""" % (nm, nm, d, okexpr)
        chain, d2 = "t%s_bEnd" % nm, d
        for ci in reversed(range(len(sizes))):
            d2 -= sizes[ci]
            chain = "(SBound.all_drop_step _ _ %d %d t%s_b%d %s)" % (d2, sizes[ci], nm, ci, chain)
        txt += """
theorem t%s_check : t%s.check g%s.pr = true := by
  have hb := %s
  rw [List.drop_zero] at hb
  rw [TailCert.check, t%s_rest, TailCert.binsOk, hb, Bool.or_true]
  rfl

end MertensNote.MGF.Data
""" % (nm, nm, gnm, chain, nm)
    open(os.path.join(TOUTDIR, nm + ".lean"), "w").write(txt)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", required=True)
    ap.add_argument("--sets", default="0-5")
    ap.add_argument("--only", default=None)
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument("--tails", action="store_true", help="write the tails (GTData) instead")
    a = ap.parse_args()
    lo, hi = map(int, a.sets.split("-"))
    cert = json.load(open(a.cert))
    pairs = stage_pairs(cert, range(lo, hi + 1))
    keys = sorted(pairs, key=lambda key: (Fr(pairs[key]["logN"]), -Fr(pairs[key]["delta"])))
    if a.only:
        keys = [key for key in keys if key.startswith(a.only)]
    tab = G.cos_tab(KMAX - 2)
    assert G.tab_ok(tab)
    svs = {k: G.sin_of(tab[k - 2]) for k in range(2, KMAX + 1)}
    assert len(tab) == KMAX - 1
    nodes = node_tables(tab, svs, KMAX)
    if not a.check_only and not a.tails:
        os.makedirs(OUTDIR, exist_ok=True)
        write_tab(tab, svs, nodes)
    prev, tprev = "Tab", None
    for i, key in enumerate(keys):
        pr = pairs[key]
        res = compute(pr, tab, svs, nodes)
        worst = None
        for t, z in enumerate(pr["lams"]):
            lg = math.log(res["Gs"][t] / SC)
            claim = pr["logG"][z]
            # the claim includes the primes p >= 1000 (their factor is not in Gs)
            if worst is None or lg - claim > worst:
                worst = lg - claim
        nnodes = sum(2 ** (d["k"] - 1) + 1 for d in res["gs"])
        print("%-62s M=%8d J=%3d primes=%3d nodes=%6d  max(log Gs - claim)=%.3g" % (
            key[:60], res["M"], res["J"], len(res["gs"]), nnodes, worst), flush=True)
        if a.tails:
            tl = compute_tail(pr, res)
            tails_lg = [math.log(res["Gs"][t] / SC) + (z / SC) ** 2 / 2 * (
                (tl["t1"] + tl["t2"]) / SC) ** 2 - pr["logG"][z] for t, z in enumerate(pr["lams"])]
            print("    tail: bins=%d sq=%d tau=%.6f  max(log G - claim)=%.3g" % (
                len(tl["bins"]), len(tl["sq"]), (tl["t1"] + tl["t2"]) / SC, max(tails_lg)), flush=True)
            if not a.check_only:
                os.makedirs(TOUTDIR, exist_ok=True)
                write_tail("T%02d" % i, "G%02d" % i, pr, tl, tprev)
                tprev = "T%02d" % i
        elif not a.check_only:
            nm = "G%02d" % i
            write_pair(nm, pr, res, prev)
            prev = nm


if __name__ == "__main__":
    main()
