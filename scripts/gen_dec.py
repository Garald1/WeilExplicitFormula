#!/usr/bin/env python3
"""Generate `MertensNote/Numerics/DecData/*.lean`: the check of `G` (Lemma 4.4) on the intervals of the decade
certificate (`cert_dec.json`): one parameter set for each decade 10^k <= x <= 10^(k+1), k = 12..49, with the
constant c_k of its "steps" entry.

The certificate was made with the note's tables (one table set per decade, `coarse2.rows_table`, delta index chosen
to minimize the largest c on the decade) and a greedy grid, and passes the note's checker `check_cert.py`. The model
values (S, sigma~, G) are those of `DecData/pairs.json` (`scripts/gen_dec_model.py`), i.e. of the files of
`SMData/`, `SigData/`, `GMData/`, `GTData/`. The intervals are those of the certificate, except that the last one is
extended from the double below 50 log 10 to just above 50 log 10, and that where log(ĀT̄) is too close to an end of
a piece for the check to tell which piece reaches it, l is moved by at most 10^-3.

Usage: python3 scripts/gen_dec.py --cert path/to/cert_dec.json [--check-only]
"""
import json
import os
import sys
from decimal import Decimal

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gbound_ref as G  # noqa: E402
import gen_avg as A  # noqa: E402

mp.mp.dps = 60
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUTDIR = os.path.join(ROOT, "MertensNote", "Numerics", "DecData")
CERT = sys.argv[sys.argv.index("--cert") + 1] if "--cert" in sys.argv else "cert_dec.json"
SC = 2 ** 64
K0 = 12          # the first decade
GROUPS = 4       # the decades are written in this many groups of files
fixed = A.fixed


def build(cert):
    assert G.consts_ok()
    pairs = json.load(open(os.path.join(OUTDIR, "pairs.json")))
    nsets = len(cert["sets"])
    sets, ivs, cks = [], [], []
    for si in range(nsets):
        st = cert["sets"][si]
        k10, cstr = cert["steps"][si]
        assert int(k10) == K0 + si
        cks.append(cstr)
        ps = []
        for j, r in enumerate(st["rows"]):
            key = "%s|%s" % (r["logN"], st["delta"])
            v = pairs[key]
            k, dn, M, J, S = v["k"], int(v["dn"]), v["M"], v["J"], int(v["S"])
            wl, wh = A.w_bounds(k, dn, M, J)
            b = fixed(r["b1"])
            b2 = fixed(r["b2"]) if r["b2"] is not None else 0
            kj = r["k"]
            if kj == 0:
                pc = G.Piece(k, dn, M, J, S, wl, wh, b, b2)
            else:
                cn, lamn = fixed(r["c"]), fixed(r["lam"])
                g = {int(z): int(x) for z, x in v["G"].items()}
                pc = G.Piece(k, dn, M, J, S, wl, wh, b, b2, kj=kj, cn=cn, lamn=lamn,
                             g1=g[SC], gm1=g[-SC], gl=g[lamn], gml=g[-lamn], sg=int(v["sig"]))
                pc.choose_Sm_Eh()
            pc.sidx, pc.gidx, pc.row = v["S_idx"], v["G_idx"], j
            ps.append(pc)
        dn = ps[0].pr.dn
        assert fixed(st["delta"]) == dn
        ps_set = G.PSet(dn, ps)
        bad = [j for j, pc in enumerate(ps) if not pc.ok()]
        assert ps_set.ok(), (si, bad)
        sets.append(ps_set)
        cn = int(Decimal(cstr) * SC)
        grid = st["grid"]
        for gi, gr in enumerate(grid):
            n1, n2, nl = fixed(gr["L1"]), fixed(gr["L2"]), fixed(gr["lh"])
            if si == nsets - 1 and gi == len(grid) - 1:
                top = mp.mpf(K0 + nsets) * mp.log(10) * SC
                n2 = int(mp.ceil(top)) + 2 ** 20
                n2 += n2 % 2
            L1 = mp.mpf(n1) / SC
            lL = int(mp.ceil(mp.log(L1) * SC)) + 2 ** 18
            assert G.logLe(n1, lL)
            # if log(ĀT̄) is too close to an end b_j of a piece to tell which piece reaches it, move l slightly
            for dl in (0, -10 ** -5, 10 ** -5, -10 ** -4, 10 ** -4, -10 ** -3, 10 ** -3):
                iv = G.Iv(ps_set, n1, n2, nl + int(dl * SC), 0, 0, lL, cn)
                iv.m = max(j for j, pc in enumerate(ps) if pc.b < iv.ltL)
                iv.j0 = min(range(len(ps)), key=lambda j: iv.uB(j)[0])
                ok, (conds, dd) = iv.check()
                if ok:
                    break
            if dl:
                print("decade %d, interval %d: l moved by %g" % (K0 + si, gi, dl))
            U = mp.mpf(dd["U"]) / SC
            iv.cval = mp.log(U) / (L1 / mp.log(L1))
            iv.ok, iv.si, iv.gi = ok, si, gi
            if not ok:
                print("FAIL", K0 + si, gi, [i for i, c in enumerate(conds) if not c], float(iv.cval), cstr)
            ivs.append(iv)
    return sets, ivs, cks


def piece_name(si, j):
    return "pieceD%dR%d" % (K0 + si, j)


def lean_piece(si, pc):
    nm = "SM%02d" % pc.sidx
    txt = ("def %s : Piece :=\n  { pr := cert%s.pr, S := cert%s.S, wl := %d, wh := %d,\n"
           "    b := %d, b' := %d,\n    rJ := %d, rb := %d, r2 := %d" % (
               piece_name(si, pc.row), nm, nm, pc.wl, pc.wh, pc.b, pc.b2, pc.rJ, pc.rb, pc.r2))
    if pc.kj:
        txt += (",\n    k := %d, cn := %d, lamn := %d,\n    g1 := %d, gm1 := %d,\n    gl := %d, gml := %d,"
                "\n    sg := %d, Sm := %d, lE := (%d : ℤ)" % (
                    pc.kj, pc.cn, pc.lamn, pc.g1, pc.gm1, pc.gl, pc.gml, pc.sg, pc.Sm, pc.lE))
    txt += " }\n"
    if pc.kj:
        txt += ("theorem %s_K : %s.ModelOK :=\n  Piece.modelOK_of tabT_ok tabT_head nodes_ok gG%02d_check "
                "tT%02d_check rfl\n    sigBound%s (by decide +kernel)\n" % (
                    piece_name(si, pc.row), piece_name(si, pc.row), pc.gidx, pc.gidx, nm))
    return txt


def groups(n):
    size = (n + GROUPS - 1) // GROUPS
    return [list(range(g * size, min(n, (g + 1) * size))) for g in range(GROUPS) if g * size < n]


def write_lean(sets, ivs, cks):
    from sbound_ref import logOk
    os.makedirs(OUTDIR, exist_ok=True)
    for f in os.listdir(OUTDIR):
        if f.endswith(".lean"):
            os.remove(os.path.join(OUTDIR, f))
    v = mp.log(10) * SC
    l10lo, l10hi = int(mp.floor(v)) - 256, int(mp.ceil(v)) + 256
    assert logOk(10, l10lo, l10hi)
    lastS = max(pc.sidx for s in sets for pc in s.ps)
    lastS = max(lastS, 70)
    lastG = max(max(pc.gidx for s in sets for pc in s.ps), 70)
    grs = groups(len(sets))
    for g, sis in enumerate(grs):
        nk = sum(1 for si in sis for pc in sets[si].ps if pc.kj)
        npc = sum(len(sets[si].ps) for si in sis)
        out = [A.HEADER, "import MertensNote.Numerics.GInterval\nimport MertensNote.Numerics.GModelK\n"
               "import MertensNote.Numerics.GTData.T%02d\nimport MertensNote.Numerics.SigData.SG%02d\n" % (
                   lastG, lastS),
               "/-!\n# The pieces and the sets for the decades `10^%d`–`10^%d`\n\n"
               "The %d pieces (%d with `k_j ≥ 1`) and the sets of the decades `10^k ≤ x ≤ 10^(k+1)`,\n"
               "`k = %d, …, %d`, of the decade certificate. The pairs `(N, δ)` and the bounds `S` are those of\n"
               "`SMData/`; `Piece.ModelOK` comes from the certificates of `GMData/`, `GTData/` and `SigData/`\n"
               "(`Piece.modelOK_of`). Generated by `scripts/gen_dec.py`.\n-/\n" % (
                   K0 + sis[0], K0 + sis[-1] + 1, npc, nk, K0 + sis[0], K0 + sis[-1]),
               "namespace MertensNote.GBound.DecData\n",
               "open MertensNote.SBound MertensNote.SBound.MData MertensNote.MGF MertensNote.MGF.Data "
               "MertensNote.Fixed\n"]
        for si in sis:
            for pc in sets[si].ps:
                out.append(lean_piece(si, pc))
        for si in sis:
            s = sets[si]
            k = K0 + si
            names = [piece_name(si, pc.row) for pc in s.ps]
            out.append("def setD%d : PSet :=\n  { dn := %d,\n    ps := [%s],\n    rr := %d, la := %d }\n" % (
                k, s.dn, ", ".join(names), s.rr, s.la))
            out.append("theorem setD%d_ok : setD%d.ok = true := by decide +kernel\n" % (k, k))
            n = len(s.ps)
            intro = ("  intro pc hpc\n  simp only [setD%d, List.mem_cons, List.not_mem_nil, or_false] at hpc\n"
                     "  rcases hpc with %s\n" % (k, " | ".join(["rfl"] * n)))
            out.append("theorem setD%d_S : ∀ pc ∈ setD%d.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S := by\n"
                       % (k, k) + intro +
                       "".join("  · exact fun θ ↦ sBoundSM%02d θ\n" % pc.sidx for pc in s.ps))
            out.append("theorem setD%d_K : ∀ pc ∈ setD%d.ps, pc.ModelOK := by\n" % (k, k) + intro +
                       "".join(("  · exact %s_K\n" % piece_name(si, pc.row)) if pc.kj else
                               "  · exact fun h ↦ absurd rfl h\n" for pc in s.ps))
        out.append("end MertensNote.GBound.DecData\n")
        open(os.path.join(OUTDIR, "Sets%d.lean" % g), "w").write("\n".join(out))
        # the intervals of the group
        out = [A.HEADER, "import MertensNote.Numerics.DecData.Sets%d\n" % g,
               "/-!\n# The intervals of the decades `10^%d`–`10^%d` for the check of `G`\n\n"
               "Generated by `scripts/gen_dec.py`.\n-/\n" % (K0 + sis[0], K0 + sis[-1] + 1),
               "namespace MertensNote.GBound.DecData\n"]
        for si in sis:
            k = K0 + si
            mine = [iv for iv in ivs if iv.si == si]
            out.append("def ivsD%d : List Iv := [\n%s]\n" % (k, ",\n".join(
                "  ⟨%d, %d, %d, %d, %d, %d, %d⟩" % (iv.n1, iv.n2, iv.nl, iv.j0, iv.m, iv.lL, iv.cn)
                for iv in mine)))
            out.append("theorem ivsD%d_ok : ivsD%d.all (Iv.check setD%d) = true := by decide +kernel\n" % (k, k, k))
        out.append("end MertensNote.GBound.DecData\n")
        open(os.path.join(OUTDIR, "Ivs%d.lean" % g), "w").write("\n".join(out))
    # the chains: decade k, followed by decade k + 1 (whose constant is smaller)
    nsets = len(sets)
    out = [A.HEADER, "".join("import MertensNote.Numerics.DecData.Ivs%d\n" % g for g in range(len(grs))),
           "/-!\n# The chains of intervals for the decades `10^%d`–`10^%d`\n\n"
           "For each decade `10^k ≤ x ≤ 10^(k+1)`, the intervals of its set followed by those of the next\n"
           "decade (whose constant is smaller; for the last decade, its last interval ends above\n"
           "`%d log 10`), with the checks that they are chained, start below `k log 10`, end above\n"
           "`(k + 1) log 10`, and that their constants are at most `c_k`. Generated by `scripts/gen_dec.py`.\n-/\n"
           % (K0, K0 + nsets, K0 + nsets),
           "namespace MertensNote.GBound.DecData\n",
           "open MertensNote.SBound MertensNote.Fixed\n",
           "/-- `log 10 ∈ [l10lo, l10hi]/2^64` (`SBound.logOk`). -/\n"
           "def l10lo : ℕ := %d\ndef l10hi : ℕ := %d\n"
           "theorem l10_ok : logOk 10 l10lo l10hi = true := by decide +kernel\n" % (l10lo, l10hi),
           "".join("def cD%d : ℕ := %d\n" % (K0 + si, int(Decimal(c) * SC)) for si, c in enumerate(cks))]
    for si in range(nsets):
        k = K0 + si
        name = "chainD%d" % k
        rng = [si] if si == nsets - 1 else [si, si + 1]
        out.append("def %s : List (PSet × Iv) :=\n  %s\n" % (
            name, " ++\n    ".join("ivsD%d.map (setD%d, ·)" % (K0 + t, K0 + t) for t in rng)))
        out.append("theorem %s_chain : chainOkL %s = true := by decide +kernel\n" % (name, name))
        out.append("theorem %s_ne : %s ≠ [] := List.ne_nil_of_length_pos (by decide +kernel)\n" % (name, name))
        out.append("theorem %s_head : %s.head?.all (fun p ↦ p.2.n1 ≤ %d * l10lo) = true := by decide +kernel\n" % (
            name, name, k))
        out.append("theorem %s_last : %s.getLast?.all (fun p ↦ %d * l10hi ≤ p.2.n2) = true := by decide +kernel\n"
                   % (name, name, k + 1))
        out.append("theorem %s_c : %s.all (fun p ↦ p.2.cn ≤ cD%d) = true := by decide +kernel\n" % (name, name, k))
        if len(rng) == 1:
            simp_line = "  simp only [%s, List.mem_map] at hp\n" % name
            pat = "⟨iv, hiv, rfl⟩"
        else:
            simp_line = "  simp only [%s, List.mem_append, List.mem_map] at hp\n" % name
            pat = "⟨iv, hiv, rfl⟩ | ⟨iv, hiv, rfl⟩"
        out.append(("theorem %s_spec : ∀ p ∈ %s, p.1.ok = true ∧\n"
                    "    (∀ pc ∈ p.1.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true := by\n"
                    "  intro p hp\n" % (name, name)) + simp_line + "  rcases hp with %s\n" % pat +
                   "".join("  · exact ⟨setD%d_ok, setD%d_S, List.all_eq_true.mp ivsD%d_ok iv hiv⟩\n" % (
                       K0 + t, K0 + t, K0 + t) for t in rng))
        out.append(("theorem %s_K : ∀ p ∈ %s, ∀ pc ∈ p.1.ps, pc.ModelOK := by\n"
                    "  intro p hp\n" % (name, name)) + simp_line + "  rcases hp with %s\n" % pat +
                   "".join("  · exact setD%d_K\n" % (K0 + t) for t in rng))
    out.append("end MertensNote.GBound.DecData\n")
    open(os.path.join(OUTDIR, "Chains.lean"), "w").write("\n".join(out))


STMT = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Statement

/-!
# (1.4) decade by decade, from `10^%d` to `10^%d`

Under RH, (1.4) holds on each decade `10^k ≤ x ≤ 10^(k+1)`, `%d ≤ k ≤ %d`, with its own constant `c_k`. The
constants come from one parameter set per decade (`Numerics/DecData/cert_dec.json`), each made with the tables of
the note's code for the smallest constant on that decade. They are smaller than the step function of
`theorem_1_1` on every decade (for example `c_24 = %s`, where `theorem_1_1` has `0.8`).
-/

namespace MertensNote

/-- `(k, c_k)` for `k = %d, …, %d`: the constant of (1.4) on the decade `10^k ≤ x ≤ 10^(k+1)`. -/
def decadeConstants : List (ℕ × ℚ) :=
  [%s]

/-- **(1.4) decade by decade.** Under RH, `|M(x)| ≤ √x exp(c_k log x/log log x)` for
`10^k ≤ x ≤ 10^(k+1)`, for each `(k, c_k)` of `decadeConstants`. -/
def theorem_1_1_decades : Prop :=
  RiemannHypothesis → ∀ p ∈ decadeConstants, ∀ x : ℝ, 10 ^ p.1 ≤ x → x ≤ 10 ^ (p.1 + 1) →
    |mertens x| ≤ bound p.2 x

end MertensNote
"""

PROOF = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
import MertensNote.Discharge
import MertensNote.DecadesStatement
import MertensNote.Numerics.DecData.Chains

/-!
# (1.4) decade by decade, from `10^%d` to `10^%d` (`theorem_1_1_decades`)

For each decade, the chain of `DecData/Chains.lean` (the intervals of its set, then those of the next decade) and
`chain_bound`: every interval passes `Iv.check`, the sets pass `PSet.ok`, the bounds `S`, `σ̃` and `G(λ)` of the
pieces come from `SMData/`, `SigData/`, `GMData/`, `GTData/`. Generated by `scripts/gen_dec.py`.

What remains as hypotheses are the IEANTN nodes `ZetaHadamard.v1` (E2) and `WeilExplicitFormula.v1` (E3), as in
`Discharge.lean`.
-/

namespace MertensNote

open MertensNote.GBound MertensNote.GBound.DecData MertensNote.Fixed MertensNote.SBound

/-- One decade, from a chain of checked intervals that covers it. -/
lemma decade_of (hRH : RiemannHypothesis) (hG : lemma_4_4) (hσ : lemma_3_4_i) {k : ℕ} {c : ℚ}
    {L : List (PSet × Iv)} {cn : ℕ}
    (hspec : ∀ p ∈ L, p.1.ok = true ∧ (∀ pc ∈ p.1.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧
      p.2.check p.1 = true)
    (hK : ∀ p ∈ L, ∀ pc ∈ p.1.ps, pc.ModelOK) (hch : chainOkL L = true) (hne : L ≠ [])
    (hc : L.all (fun p ↦ p.2.cn ≤ cn) = true) (hcn : fx P cn ≤ c)
    (hhead : L.head?.all (fun p ↦ p.2.n1 ≤ k * l10lo) = true)
    (hlast : L.getLast?.all (fun p ↦ (k + 1) * l10hi ≤ p.2.n2) = true) :
    ∀ x : ℝ, 10 ^ k ≤ x → x ≤ 10 ^ (k + 1) → |mertens x| ≤ bound c x := by
  intro x hx1 hx2
  obtain ⟨hl1, hl2⟩ := log_mem (by norm_num) l10_ok
  rw [Nat.cast_ofNat] at hl1 hl2
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  refine chain_bound hG hσ hRH L hspec hK hch hne ((fx_nonneg _ _).trans hcn)
    (fun p hp ↦ (fx_mono (by simpa using List.all_eq_true.mp hc p hp)).trans hcn)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have h := opt_all hhead p hp
    simp only [decide_eq_true_eq] at h
    calc fx P p.2.n1 ≤ fx P (k * l10lo) := fx_mono h
      _ = k * fx P l10lo := fx_mul_nat _ _ _
      _ ≤ k * Real.log 10 := mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg _)
      _ = Real.log ((10 : ℝ) ^ k) := by rw [Real.log_pow]
      _ ≤ Real.log x := Real.log_le_log (by positivity) hx1
  · have h := opt_all hlast p hp
    simp only [decide_eq_true_eq] at h
    calc Real.log x ≤ Real.log ((10 : ℝ) ^ (k + 1)) := Real.log_le_log hx0 hx2
      _ = ((k + 1 : ℕ) : ℝ) * Real.log 10 := by rw [Real.log_pow]
      _ ≤ ((k + 1 : ℕ) : ℝ) * fx P l10hi := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = fx P ((k + 1) * l10hi) := (fx_mul_nat _ _ _).symm
      _ ≤ fx P p.2.n2 := fx_mono h

/-- **(1.4) decade by decade**, from `ZetaHadamard.v1` and `WeilExplicitFormula.v1`. -/
theorem theorem_1_1_decades_of (hE2 : Inputs.ZetaPartialFractions)
    (hE3 : Inputs.WeilExplicitFormula) : theorem_1_1_decades := by
  intro hRH p hp
  have hG := lemma_4_4_of hE2 hE3
  have hσ := lemma_3_4_i_holds
  simp only [decadeConstants, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with %s
%s
end MertensNote
"""


def write_theorem(cks):
    n = len(cks)
    ks = [K0 + i for i in range(n)]
    consts = ",\n   ".join(", ".join("(%d, %s)" % (k, cks[k - K0]) for k in ks[i:i + 6])
                              for i in range(0, n, 6))
    i24 = 24 - K0
    open(os.path.join(ROOT, "MertensNote", "DecadesStatement.lean"), "w").write(
        STMT % (K0, K0 + n, K0, K0 + n - 1, cks[i24], K0, K0 + n - 1, consts))
    cases = "".join(
        "  · exact decade_of hRH hG hσ chainD%d_spec chainD%d_K chainD%d_chain chainD%d_ne chainD%d_c\n"
        "      (by unfold fx cD%d; norm_num) chainD%d_head chainD%d_last\n" % ((k,) * 8) for k in ks)
    pat = " |\n      ".join(" | ".join(["rfl"] * min(10, n - i)) for i in range(0, n, 10))
    open(os.path.join(ROOT, "MertensNote", "Decades.lean"), "w").write(PROOF % (K0, K0 + n, pat, cases))


def main():
    cert = json.load(open(CERT))
    sets, ivs, cks = build(cert)
    for si in range(len(sets)):
        mine = [iv for iv in ivs if iv.si == si]
        w = max(mine, key=lambda iv: iv.cval)
        print("decade %d: %2d intervals, worst c = %s (c_k = %s)" % (K0 + si, len(mine), mp.nstr(w.cval, 7), cks[si]))
    print("all ok:", all(iv.ok for iv in ivs), len(ivs))
    if "--check-only" not in sys.argv:
        write_lean(sets, ivs, cks)
        write_theorem(cks)


if __name__ == "__main__":
    main()
