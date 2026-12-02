#!/usr/bin/env python3
"""Generate `MertensNote/Numerics/GData/*.lean`: the data for the check of `G` (Lemma 4.4) on the
229 intervals of sets 0-3 of the note's certificate without averaging (`cert_pw.json`), up to
`10^1260`.

The pairs `(N, δ)`, the bounds `S` and the bounds for `w = -log(1 - N^{-δ})` are those of
`MertensNote/Numerics/SData` (`summary.json`, `Model.lean`). From `cert_pw.json` only the partition
`b_j`, the grid `(L₁, L₂, l)` and `δ` of each set are read; the intervals are those of the
certificate, except that the last one is extended from `L₂ = 2901.2572171724973...` (the double
below `1260 log 10`) to just above `1260 log 10`.

Usage: python3 scripts/gen_gbound.py --cert path/to/cert_pw.json [--check-only]
"""
import json
import math
import os
import re
import sys
from decimal import Decimal, getcontext

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gbound_ref as G  # noqa: E402

getcontext().prec = 80
mp.mp.dps = 60
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SDATA = os.path.join(ROOT, "MertensNote", "Numerics", "SData")
OUTDIR = os.path.join(ROOT, "MertensNote", "Numerics", "GData")
CERT = sys.argv[sys.argv.index("--cert") + 1] if "--cert" in sys.argv else "cert_pw.json"
ONE = G.ONE
CTARGET = {0: "0.95", 1: "0.85", 2: "0.8", 3: "0.8"}


def fixed(x):
    """an exact decimal (a double) as n/2^64"""
    v = Decimal(x) * (2 ** 64)
    n = int(v)
    assert Decimal(n) == v, x
    return n


def load_pairs():
    summ = json.load(open(os.path.join(SDATA, "summary.json")))
    model = open(os.path.join(SDATA, "Model.lean")).read()
    wb = {}
    for name, wl, wh in re.findall(r"\(pair(P\d\d), (\d+), (\d+)\)", model):
        wb[name] = (int(wl), int(wh))
    pairs = {}
    for name, d in summ.items():
        pairs[(d["set"], d["row"])] = dict(name=name, k=d["k"], dn=int(d["dn"]), M=d["M"], J=d["J"],
                                           S=int(d["S"]), wl=wb[name][0], wh=wb[name][1])
    return pairs


def build():
    assert G.consts_ok()
    cert = json.load(open(CERT))
    pairs = load_pairs()
    sets = []
    ivs = []
    for si in range(4):
        s = cert["sets"][si]
        rows = s["rows"]
        ps = []
        for j, r in enumerate(rows):
            d = pairs[(si, j)]
            assert Decimal(r["logN"]) * 4 == d["k"]
            b = fixed(r["b1"])
            b2 = fixed(r["b2"]) if r["b2"] is not None else 0
            pc = G.Piece(d["k"], d["dn"], d["M"], d["J"], d["S"], d["wl"], d["wh"], b, b2)
            pc.name = d["name"]
            ps.append(pc)
        dn = ps[0].pr.dn
        assert fixed(s["delta"]) == dn
        ps_set = G.PSet(dn, ps)
        assert ps_set.ok(), si
        sets.append(ps_set)
        cn = int(Decimal(CTARGET[si]) * 2 ** 64)
        grid = s["grid"]
        for gi, g in enumerate(grid):
            n1, n2, nl = fixed(g["L1"]), fixed(g["L2"]), fixed(g["lh"])
            if si == 3 and gi == len(grid) - 1:
                top = mp.mpf(1260) * mp.log(10) * 2 ** 64
                n2 = int(mp.ceil(top)) + 2 ** 20
                n2 += n2 % 2
            L1 = mp.mpf(n1) / 2 ** 64
            lL = int(mp.ceil(mp.log(L1) * 2 ** 64)) + 2 ** 18
            assert G.logLe(n1, lL)
            iv = G.Iv(ps_set, n1, n2, nl, 0, 0, lL, cn)
            # the top piece
            m = max(j for j, pc in enumerate(ps) if pc.b < iv.ltL)
            iv.m = m
            # the piece j0 for Δ: the smallest uB
            iv.j0 = min(range(len(ps)), key=lambda j: iv.uB(j)[0])
            ok, (conds, dd) = iv.check()
            U = mp.mpf(dd["U"]) / 2 ** 64
            Lmb = L1 / mp.log(L1)
            iv.cval = mp.log(U) / Lmb
            iv.ok = ok
            iv.si, iv.gi = si, gi
            if not ok:
                print("FAIL", si, gi, [i for i, c in enumerate(conds) if not c], float(iv.cval))
            ivs.append(iv)
    return sets, ivs


def main():
    sets, ivs = build()
    worst = {}
    for iv in ivs:
        w = worst.get(iv.si)
        if w is None or iv.cval > w[0]:
            worst[iv.si] = (iv.cval, iv.gi)
    for si in sorted(worst):
        print("set", si, "worst c = %s at interval %d" % (mp.nstr(worst[si][0], 10), worst[si][1]))
    print("all ok:", all(iv.ok for iv in ivs), len(ivs))
    if "--check-only" not in sys.argv:
        write_lean(sets, ivs)



HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
"""


def write_lean(sets, ivs, chunk=20):
    import mpmath as mp2
    from sbound_ref import logOk
    os.makedirs(OUTDIR, exist_ok=True)
    for f in os.listdir(OUTDIR):
        if f.endswith(".lean"):
            os.remove(os.path.join(OUTDIR, f))
    v = mp2.log(10) * 2 ** 64
    l10lo, l10hi = int(mp2.floor(v)) - 256, int(mp2.ceil(v)) + 256
    assert logOk(10, l10lo, l10hi)
    # pieces and sets
    out = [HEADER, "import MertensNote.Numerics.GInterval\nimport MertensNote.Numerics.SPairs\n",
           "/-!\n# The pieces and the sets for the check of `G` below `10^1260`\n\n"
           "The 27 pieces (one for each pair `(N, δ)` of `SPairs.lean`) and the 4 sets of sets 0–3 of the\n"
           "note's certificate without averaging. Generated by `scripts/gen_gbound.py`.\n-/\n",
           "namespace MertensNote.GBound.Data\n",
           "open MertensNote.SBound MertensNote.SBound.Data MertensNote.Fixed\n"]
    for s in sets:
        for pc in s.ps:
            out.append("def piece%s : Piece :=\n  { pr := cert%s.pr, S := cert%s.S, wl := %d, wh := %d,\n"
                       "    b := %d, b' := %d,\n    rJ := %d, rb := %d, r2 := %d }\n" % (
                           pc.name, pc.name, pc.name, pc.wl, pc.wh, pc.b, pc.b2, pc.rJ, pc.rb, pc.r2))
    for si, s in enumerate(sets):
        out.append("def set%d : PSet :=\n  { dn := %d,\n    ps := [%s],\n    rr := %d, la := %d }\n" % (
            si, s.dn, ", ".join("piece%s" % pc.name for pc in s.ps), s.rr, s.la))
        out.append("theorem set%d_ok : set%d.ok = true := by decide +kernel\n" % (si, si))
        n = len(s.ps)
        out.append("theorem set%d_S : ∀ pc ∈ set%d.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S := by\n"
                   "  intro pc hpc\n"
                   "  simp only [set%d, List.mem_cons, List.not_mem_nil, or_false] at hpc\n"
                   "  rcases hpc with %s\n%s" % (
                       si, si, si, " | ".join(["rfl"] * n),
                       "".join("  · exact fun θ ↦ sBound%s θ\n" % pc.name for pc in s.ps)))
    out.append("/-- `log 10 ∈ [l10lo, l10hi]/2^64` (`SBound.logOk`). -/\n"
               "def l10lo : ℕ := %d\ndef l10hi : ℕ := %d\n"
               "theorem l10_ok : logOk 10 l10lo l10hi = true := by decide +kernel\n" % (l10lo, l10hi))
    out.append("end MertensNote.GBound.Data\n")
    open(os.path.join(OUTDIR, "Sets.lean"), "w").write("\n".join(out))
    # intervals, one file per set
    for si in range(len(sets)):
        mine = [iv for iv in ivs if iv.si == si]
        chunks = [mine[i:i + chunk] for i in range(0, len(mine), chunk)]
        out = [HEADER, "import MertensNote.Numerics.GData.Sets\n",
               "/-!\n# The intervals of set %d for the check of `G`\n\nGenerated by `scripts/gen_gbound.py`.\n-/\n" % si,
               "namespace MertensNote.GBound.Data\n"]
        for ci, ch in enumerate(chunks):
            out.append("def ivs%d_%d : List Iv := [\n%s]\n" % (si, ci, ",\n".join(
                "  ⟨%d, %d, %d, %d, %d, %d, %d⟩" % (iv.n1, iv.n2, iv.nl, iv.j0, iv.m, iv.lL, iv.cn) for iv in ch)))
            out.append("theorem ivs%d_%d_ok : ivs%d_%d.all (Iv.check set%d) = true := by decide +kernel\n" % (
                si, ci, si, ci, si))
        out.append("def ivs%d : List Iv := %s\n" % (si, " ++ ".join("ivs%d_%d" % (si, ci) for ci in range(len(chunks)))))
        if len(chunks) > 1:
            out.append("theorem ivs%d_ok : ivs%d.all (Iv.check set%d) = true := by\n"
                       "  simp only [ivs%d, List.all_append, %s, Bool.and_self]\n" % (
                           si, si, si, si, ", ".join("ivs%d_%d_ok" % (si, ci) for ci in range(len(chunks)))))
        else:
            out.append("theorem ivs%d_ok : ivs%d.all (Iv.check set%d) = true := ivs%d_0_ok\n" % (si, si, si, si))
        out.append("end MertensNote.GBound.Data\n")
        open(os.path.join(OUTDIR, "Ivs%d.lean" % si), "w").write("\n".join(out))
    # the chains
    c95 = int(Decimal("0.95") * 2 ** 64)
    c85 = int(Decimal("0.85") * 2 ** 64)
    c80 = int(Decimal("0.8") * 2 ** 64)
    out = [HEADER, "".join("import MertensNote.Numerics.GData.Ivs%d\n" % si for si in range(len(sets))),
           "/-!\n# The chains of intervals for the check of `G` below `10^1260`\n\n"
           "All 229 intervals (from `10^16`), those of sets 1–3 (from `10^93`) and those of sets 2–3\n"
           "(from `10^188`), with the checks that they are chained, start below `16 log 10`, `93 log 10`,\n"
           "`188 log 10` and end above `1260 log 10`, and that their constants are at most `0.95`, `0.85`,\n"
           "`0.8`. Generated by `scripts/gen_gbound.py`.\n-/\n",
           "namespace MertensNote.GBound.Data\n",
           "open MertensNote.SBound MertensNote.Fixed\n",
           "def c95 : ℕ := %d\ndef c85 : ℕ := %d\ndef c80 : ℕ := %d\n" % (c95, c85, c80)]
    lists = {"allIvs": (0, 16, c95, "c95"), "from1": (1, 93, c85, "c85"), "from2": (2, 188, c80, "c80")}
    for name, (s0, k10, cval, cname) in lists.items():
        out.append("def %s : List (PSet × Iv) :=\n  %s\n" % (
            name, " ++ ".join("ivs%d.map (set%d, ·)" % (si, si) for si in range(s0, len(sets)))))
        out.append("theorem %s_chain : chainOkL %s = true := by decide +kernel\n" % (name, name))
        out.append("theorem %s_ne : %s ≠ [] := List.ne_nil_of_length_pos (by decide +kernel)\n" % (name, name))
        out.append("theorem %s_head : %s.head?.all (fun p ↦ p.2.n1 ≤ %d * l10lo) = true := by decide +kernel\n" % (
            name, name, k10))
        out.append("theorem %s_last : %s.getLast?.all (fun p ↦ 1260 * l10hi ≤ p.2.n2) = true := by decide +kernel\n" % (
            name, name))
        out.append("theorem %s_c : %s.all (fun p ↦ p.2.cn ≤ %s) = true := by decide +kernel\n" % (name, name, cname))
        cases = []
        for si in range(s0, len(sets)):
            cases.append("⟨iv, hiv, rfl⟩")
        pat = cases[0]
        for c in cases[1:]:
            pat = "(%s) | %s" % (pat, c) if False else pat + " | " + c
        out.append(("theorem %s_spec : ∀ p ∈ %s, p.1.ok = true ∧\n"
                    "    (∀ pc ∈ p.1.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true := by\n"
                    "  intro p hp\n"
                    "  simp only [%s, List.mem_append, List.mem_map%s] at hp\n"
                    "  rcases hp with %s\n" % (name, name, name, ", or_assoc" if len(sets) - s0 > 2 else "", pat)) +
                   "".join("  · exact ⟨set%d_ok, set%d_S, List.all_eq_true.mp ivs%d_ok iv hiv⟩\n" % (si, si, si)
                           for si in range(s0, len(sets))))
    out.append("end MertensNote.GBound.Data\n")
    open(os.path.join(OUTDIR, "Chains.lean"), "w").write("\n".join(out))


if __name__ == "__main__":
    main()
