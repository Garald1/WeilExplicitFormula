#!/usr/bin/env python3
"""Generate `MertensNote/Numerics/AvData/*.lean`: the data for the check of `G` (Lemma 4.4) on the 52
intervals of sets 0-5 of the note's small certificate (`cert_small.json`), from `10^12` to `10^219`.

The pairs `(N, delta)` and the bounds `S` are those of `MertensNote/Numerics/SMData` (`summary.json`),
the bounds for sigma~ those of `SigData`, and the bounds for `G(lambda)` those of `GMData`/`GTData`
(`GCert.GFin`, recomputed here by `scripts/stage1_model.py`). From `cert_small.json` only the
partition `b_j`, the `k_j`, `c_j`, `lambda_j`, the grid `(L1, L2, l)` and `delta` of each set are
read. The intervals are those of the certificate, except that the last one is extended from
`L2 = 504.26613...` (the double below `219 log 10`) to just above `219 log 10`.

For each piece with `k_j >= 1`, `Sm` (with `M_j <= e^Sm`) and `Eh` (`E_j <= Eh`) are chosen here and
checked by the kernel (`Piece.mOk`); the bounds `g1`, `gm1`, `gl`, `gml`, `sg` are checked against
the certificates of `GMData`, `GTData`, `SigData` (`Piece.modelChk`).

Usage: python3 scripts/gen_avg.py --cert path/to/cert_small.json [--check-only]
"""
import json
import os
import sys
from decimal import Decimal, getcontext

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gbound_ref as G  # noqa: E402
import sbound_ref as R  # noqa: E402
import stage1_model as SM1  # noqa: E402

getcontext().prec = 80
mp.mp.dps = 60
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SMDATA = os.path.join(ROOT, "MertensNote", "Numerics", "SMData")
OUTDIR = os.path.join(ROOT, "MertensNote", "Numerics", "AvData")
CERT = sys.argv[sys.argv.index("--cert") + 1] if "--cert" in sys.argv else "cert_small.json"
ONE = G.ONE
SC = 2 ** 64
NSETS = 6
# the constants c of the six clauses of (1.4), from 10^12, 10^16, 10^19, 10^28, 10^42, 10^73
CTARGET = ["0.93", "0.85", "0.8", "0.7", "0.6", "0.5"]
K10 = [12, 16, 19, 28, 42, 73]
TOP10 = 219


def fixed(x):
    """an exact decimal (a double) as n/2^64"""
    v = Decimal(x) * SC
    n = int(v)
    assert Decimal(n) == v, x
    return n


def w_bounds(k, dn, M, J):
    """`w = -log(1 - u) ∈ [wl, wh]/2^64`, checked as `wOk` does (as in `gen_sbound.py`)."""
    rp = R.Pair(k, dn, M, J)
    u = mp.e ** (-mp.mpf(dn) / SC * mp.mpf(k) / 4)
    w = -mp.log(1 - u) * SC
    wl, wh = int(mp.floor(w)) - 2 ** 22, int(mp.ceil(w)) + 2 ** 22
    assert R.expBigHi(wh) <= SC - rp.uh and SC - rp.ul <= R.expBigLo(wl)
    return wl, wh


def build(cert):
    assert G.consts_ok()
    vals = SM1.model_values(cert, range(NSETS))
    summ = json.load(open(os.path.join(SMDATA, "summary.json")))
    sets, ivs = [], []
    for si in range(NSETS):
        st = cert["sets"][si]
        ps = []
        for j, r in enumerate(st["rows"]):
            key = "%s|%s" % (r["logN"], st["delta"])
            v = vals[key]
            nm = "SM%02d" % v["i"]
            d = summ[nm]
            assert d["logN"] == r["logN"] and d["delta"] == st["delta"]
            k, dn, M, J, S = d["k"], int(d["dn"]), d["M"], d["J"], int(d["S"])
            assert S == v["S"]
            wl, wh = w_bounds(k, dn, M, J)
            b = fixed(r["b1"])
            b2 = fixed(r["b2"]) if r["b2"] is not None else 0
            kj = r["k"]
            if kj == 0:
                pc = G.Piece(k, dn, M, J, S, wl, wh, b, b2)
            else:
                cn, lamn = fixed(r["c"]), fixed(r["lam"])
                g = v["G"]
                pc = G.Piece(k, dn, M, J, S, wl, wh, b, b2, kj=kj, cn=cn, lamn=lamn,
                             g1=g[SC], gm1=g[-SC], gl=g[lamn], gml=g[-lamn], sg=v["sig"])
                pc.choose_Sm_Eh()
            pc.name, pc.idx, pc.row = nm, v["i"], j
            ps.append(pc)
        dn = ps[0].pr.dn
        assert fixed(st["delta"]) == dn
        ps_set = G.PSet(dn, ps)
        bad = [j for j, pc in enumerate(ps) if not pc.ok()]
        assert ps_set.ok(), (si, bad)
        sets.append(ps_set)
        cn = int(Decimal(CTARGET[si]) * SC)
        grid = st["grid"]
        for gi, gr in enumerate(grid):
            n1, n2, nl = fixed(gr["L1"]), fixed(gr["L2"]), fixed(gr["lh"])
            if si == NSETS - 1 and gi == len(grid) - 1:
                top = mp.mpf(TOP10) * mp.log(10) * SC
                n2 = int(mp.ceil(top)) + 2 ** 20
                n2 += n2 % 2
            L1 = mp.mpf(n1) / SC
            lL = int(mp.ceil(mp.log(L1) * SC)) + 2 ** 18
            assert G.logLe(n1, lL)
            iv = G.Iv(ps_set, n1, n2, nl, 0, 0, lL, cn)
            iv.m = max(j for j, pc in enumerate(ps) if pc.b < iv.ltL)
            iv.j0 = min(range(len(ps)), key=lambda j: iv.uB(j)[0])
            ok, (conds, dd) = iv.check()
            U = mp.mpf(dd["U"]) / SC
            iv.cval = mp.log(U) / (L1 / mp.log(L1))
            iv.ok, iv.si, iv.gi = ok, si, gi
            if not ok:
                print("FAIL", si, gi, [i for i, c in enumerate(conds) if not c], float(iv.cval))
            ivs.append(iv)
    return sets, ivs


def main():
    cert = json.load(open(CERT))
    sets, ivs = build(cert)
    for si in range(NSETS):
        mine = [iv for iv in ivs if iv.si == si]
        w = max(mine, key=lambda iv: iv.cval)
        print("set %d: %d intervals, worst c = %s at interval %d (target %s)" % (
            si, len(mine), mp.nstr(w.cval, 10), w.gi, CTARGET[si]))
    print("all ok:", all(iv.ok for iv in ivs), len(ivs))
    if "--check-only" not in sys.argv:
        write_lean(sets, ivs)


HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
"""


def piece_name(si, j):
    return "pieceA%dR%d" % (si, j)


def lean_piece(si, pc):
    nm = pc.name
    txt = ("def %s : Piece :=\n  { pr := cert%s.pr, S := cert%s.S, wl := %d, wh := %d,\n"
           "    b := %d, b' := %d,\n    rJ := %d, rb := %d, r2 := %d" % (
               piece_name(si, pc.row), nm, nm, pc.wl, pc.wh, pc.b, pc.b2, pc.rJ, pc.rb, pc.r2))
    if pc.kj:
        txt += (",\n    k := %d, cn := %d, lamn := %d,\n    g1 := %d, gm1 := %d,\n    gl := %d, gml := %d,"
                "\n    sg := %d, Sm := %d, lE := (%d : ℤ)" % (
                    pc.kj, pc.cn, pc.lamn, pc.g1, pc.gm1, pc.gl, pc.gml, pc.sg, pc.Sm, pc.lE))
    txt += " }\n"
    if pc.kj:
        i = pc.idx
        txt += ("theorem %s_K : %s.ModelOK :=\n  Piece.modelOK_of tabT_ok tabT_head nodes_ok gG%02d_check "
                "tT%02d_check rfl\n    sigBoundSM%02d (by decide +kernel)\n" % (
                    piece_name(si, pc.row), piece_name(si, pc.row), i, i, i))
    return txt


def write_lean(sets, ivs):
    from sbound_ref import logOk
    os.makedirs(OUTDIR, exist_ok=True)
    for f in os.listdir(OUTDIR):
        if f.endswith(".lean"):
            os.remove(os.path.join(OUTDIR, f))
    v = mp.log(10) * SC
    l10lo, l10hi = int(mp.floor(v)) - 256, int(mp.ceil(v)) + 256
    assert logOk(10, l10lo, l10hi)
    nk = sum(1 for s in sets for pc in s.ps if pc.kj)
    # pieces and sets
    out = [HEADER, "import MertensNote.Numerics.GInterval\nimport MertensNote.Numerics.GModelK\n"
           "import MertensNote.Numerics.GTData.T70\nimport MertensNote.Numerics.SigData.SG70\n",
           "/-!\n# The pieces and the sets for the check of `G` from `10^12` to `10^219`\n\n"
           "The %d pieces and the 6 sets of sets 0–5 of the note's small certificate (`cert_small.json`).\n"
           "The pairs `(N, δ)` and the bounds `S` are those of `SMData/`. For the %d pieces with `k_j ≥ 1`,\n"
           "`Piece.ModelOK` (bounds for `G(±1)`, `G(±λ_j)` and `σ̃`) comes from the certificates of\n"
           "`GMData/`, `GTData/` and `SigData/` (`Piece.modelOK_of`). Generated by `scripts/gen_avg.py`.\n-/\n"
           % (sum(len(s.ps) for s in sets), nk),
           "namespace MertensNote.GBound.AvData\n",
           "open MertensNote.SBound MertensNote.SBound.MData MertensNote.MGF MertensNote.MGF.Data "
           "MertensNote.Fixed\n"]
    for si, s in enumerate(sets):
        for pc in s.ps:
            out.append(lean_piece(si, pc))
    for si, s in enumerate(sets):
        names = [piece_name(si, pc.row) for pc in s.ps]
        out.append("def setA%d : PSet :=\n  { dn := %d,\n    ps := [%s],\n    rr := %d, la := %d }\n" % (
            si, s.dn, ", ".join(names), s.rr, s.la))
        out.append("theorem setA%d_ok : setA%d.ok = true := by decide +kernel\n" % (si, si))
        n = len(s.ps)
        intro = ("  intro pc hpc\n  simp only [setA%d, List.mem_cons, List.not_mem_nil, or_false] at hpc\n"
                 "  rcases hpc with %s\n" % (si, " | ".join(["rfl"] * n)))
        out.append("theorem setA%d_S : ∀ pc ∈ setA%d.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S := by\n"
                   % (si, si) + intro +
                   "".join("  · exact fun θ ↦ sBound%s θ\n" % pc.name for pc in s.ps))
        out.append("theorem setA%d_K : ∀ pc ∈ setA%d.ps, pc.ModelOK := by\n" % (si, si) + intro +
                   "".join(("  · exact %s_K\n" % piece_name(si, pc.row)) if pc.kj else
                           "  · exact fun h ↦ absurd rfl h\n" for pc in s.ps))
    out.append("/-- `log 10 ∈ [l10lo, l10hi]/2^64` (`SBound.logOk`). -/\n"
               "def l10lo : ℕ := %d\ndef l10hi : ℕ := %d\n"
               "theorem l10_ok : logOk 10 l10lo l10hi = true := by decide +kernel\n" % (l10lo, l10hi))
    out.append("end MertensNote.GBound.AvData\n")
    open(os.path.join(OUTDIR, "Sets.lean"), "w").write("\n".join(out))
    # intervals, one file per set
    for si in range(len(sets)):
        mine = [iv for iv in ivs if iv.si == si]
        out = [HEADER, "import MertensNote.Numerics.AvData.Sets\n",
               "/-!\n# The intervals of set %d of the small certificate for the check of `G`\n\n"
               "Generated by `scripts/gen_avg.py`.\n-/\n" % si,
               "namespace MertensNote.GBound.AvData\n"]
        out.append("def ivsA%d : List Iv := [\n%s]\n" % (si, ",\n".join(
            "  ⟨%d, %d, %d, %d, %d, %d, %d⟩" % (iv.n1, iv.n2, iv.nl, iv.j0, iv.m, iv.lL, iv.cn) for iv in mine)))
        out.append("theorem ivsA%d_ok : ivsA%d.all (Iv.check setA%d) = true := by decide +kernel\n" % (
            si, si, si))
        out.append("end MertensNote.GBound.AvData\n")
        open(os.path.join(OUTDIR, "Ivs%d.lean" % si), "w").write("\n".join(out))
    # the chains
    cs = [int(Decimal(c) * SC) for c in CTARGET]
    out = [HEADER, "".join("import MertensNote.Numerics.AvData.Ivs%d\n" % si for si in range(len(sets))),
           "/-!\n# The chains of intervals for the check of `G` from `10^12` to `10^219`\n\n"
           "For each `s ≤ 5`, the intervals of sets `s`–5 of the small certificate, with the checks that\n"
           "they are chained, start below `k_s log 10` (`k_s = 12, 16, 19, 28, 42, 73`), end above\n"
           "`219 log 10`, and that their constants are at most `c_s` (`0.93, 0.85, 0.8, 0.7, 0.6, 0.5`).\n"
           "Generated by `scripts/gen_avg.py`.\n-/\n",
           "namespace MertensNote.GBound.AvData\n",
           "open MertensNote.SBound MertensNote.Fixed\n",
           "".join("def cA%d : ℕ := %d\n" % (si, c) for si, c in enumerate(cs))]
    for s0 in range(len(sets)):
        name = "fromA%d" % s0
        rng = range(s0, len(sets))
        out.append("def %s : List (PSet × Iv) :=\n  %s\n" % (
            name, " ++\n    ".join("ivsA%d.map (setA%d, ·)" % (si, si) for si in rng)))
        out.append("theorem %s_chain : chainOkL %s = true := by decide +kernel\n" % (name, name))
        out.append("theorem %s_ne : %s ≠ [] := List.ne_nil_of_length_pos (by decide +kernel)\n" % (name, name))
        out.append("theorem %s_head : %s.head?.all (fun p ↦ p.2.n1 ≤ %d * l10lo) = true := by decide +kernel\n" % (
            name, name, K10[s0]))
        out.append("theorem %s_last : %s.getLast?.all (fun p ↦ %d * l10hi ≤ p.2.n2) = true := by decide +kernel\n"
                   % (name, name, TOP10))
        out.append("theorem %s_c : %s.all (fun p ↦ p.2.cn ≤ cA%d) = true := by decide +kernel\n" % (
            name, name, s0))
        pat = " |\n      ".join(["⟨iv, hiv, rfl⟩"] * len(rng))
        simp_line = "  simp only [%s, List.mem_append, List.mem_map%s] at hp\n" % (
            name, ", or_assoc" if len(rng) > 2 else "")
        if len(rng) == 1:
            pat = "⟨iv, hiv, rfl⟩"
        out.append(("theorem %s_spec : ∀ p ∈ %s, p.1.ok = true ∧\n"
                    "    (∀ pc ∈ p.1.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true := by\n"
                    "  intro p hp\n" % (name, name)) + simp_line + "  rcases hp with %s\n" % pat +
                   "".join("  · exact ⟨setA%d_ok, setA%d_S, List.all_eq_true.mp ivsA%d_ok iv hiv⟩\n" % (
                       si, si, si) for si in rng))
        out.append(("theorem %s_K : ∀ p ∈ %s, ∀ pc ∈ p.1.ps, pc.ModelOK := by\n"
                    "  intro p hp\n" % (name, name)) + simp_line + "  rcases hp with %s\n" % pat +
                   "".join("  · exact setA%d_K\n" % si for si in rng))
    out.append("end MertensNote.GBound.AvData\n")
    open(os.path.join(OUTDIR, "Chains.lean"), "w").write("\n".join(out))


if __name__ == "__main__":
    main()
