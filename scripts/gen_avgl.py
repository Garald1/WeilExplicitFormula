#!/usr/bin/env python3
"""Generate `MertensNote/Numerics/AvLData/*.lean`: the check of `G` (Lemma 4.4, in the scaled fixed
point of `GBoundL`) on the intervals of sets 9–14 of the note's small certificate (`cert_small.json`),
from `log x = 15127984.06…` to just above `log x = 10^40`.

The pairs `(N, δ)` and the bounds `S` are those of `SRSData` (`summary.json`), the bounds for
`G(±1)`, `G(±λ_j)` and `σ̃` those of `ModelLData` (`summary.json`). From `cert_small.json` only
the partition `b_j`, the `k_j`, `c_j`, `λ_j`, the grid `(L₁, L₂, l)` and `δ` of each set are read;
the intervals are those of the certificate. `Sm` (`𝔐_j ≤ e^{Sm}`), `lE` (`𝔈_j ≤ e^{lE}`) and the
logarithms that the check needs are chosen here by `gboundl_ref.py` and checked by the kernel
(`PieceL.ok`, `IvL.check`).

Usage: python3 scripts/gen_avgl.py [--check-only]
"""
import json
import os
import sys
from decimal import Decimal

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gboundl_ref as GL  # noqa: E402
import gen_avg as A  # noqa: E402

mp.mp.dps = 60
ROOT = os.path.dirname(HERE)
CERT = os.environ.get('MRH_CERT', '/home/claude/mrhwork/merged/cert_small.json')
SRSD = os.path.join(ROOT, 'MertensNote', 'Numerics', 'SRSData')
MODD = os.path.join(ROOT, 'MertensNote', 'Numerics', 'ModelLData')
OUTDIR = os.path.join(ROOT, 'MertensNote', 'Numerics', 'AvLData')
SC = 2 ** 64
ONE = SC
SETS = list(range(9, 15))
CN = ONE // 2            # c = 0.5 for every interval
IVCHUNK = 20             # intervals per kernel call

HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
"""


def build(cert, sets):
    srs = json.load(open(os.path.join(SRSD, 'summary.json')))
    mdl = json.load(open(os.path.join(MODD, 'summary.json')))
    out_sets, ivs = [], []
    for si in sets:
        st = cert['sets'][si]
        dn = A.fixed(st['delta'])
        ps = []
        for j, r in enumerate(st['rows']):
            key = '%s|%s' % (r['logN'], st['delta'])
            s, m = srs[key], mdl[key]
            k, J, S = s['k'], s['J'], int(s['S'])
            assert m['k'] == k and m['J'] == J and s['dn'] == dn and r['k'] > 0
            wl, wh = A.w_bounds(k, dn, 2, J)
            b = A.fixed(r['b1'])
            b2 = A.fixed(r['b2']) if r['b2'] is not None else 0
            pc = GL.PieceL(k, dn, wl, wh, b, b2, S, kj=r['k'], cn=A.fixed(r['c']), lamn=m['lamn'],
                           lg=(m['lg1'], m['lg1'], m['lgl'], m['lgl']), sg=m['sg'], J=J)
            # (`lamn` is that of `ModelLData`: `λ_j 2^64` rounded to 28 digits, a valid choice of `λ`)
            assert pc.ok(), (si, j)
            pc.rs, pc.mname, pc.row = s['name'], m['name'], j
            ps.append(pc)
        pset = GL.PSetL(dn, ps)
        assert pset.ok(), si
        pset.si = si
        out_sets.append(pset)
        for gi, g in enumerate(st['grid']):
            n1, n2, nl = A.fixed(g['L1']), A.fixed(g['L2']), A.fixed(g['lh'])
            iv = GL.IvL(pset, n1, n2, nl, CN)
            ok, tot = iv.check()
            iv.cv = float(iv.cval())
            assert ok, (si, gi, iv.cv)
            iv.si, iv.gi = si, gi
            ivs.append(iv)
        mine = [iv for iv in ivs if iv.si == si]
        print('set %d: %d pieces, %d intervals, worst c %.6f' % (
            si, len(ps), len(mine), max(iv.cv for iv in mine)), flush=True)
    return out_sets, ivs


def piece_name(si, j):
    return 'pieceL%dR%d' % (si, j)


def lean_piece(si, pc):
    g1, gl, sg = 'g%s_one' % pc.mname, 'g%s_lam' % pc.mname, 'sig%s' % pc.mname
    txt = ('def %s : PieceL :=\n  { pr := %s.pr, S := %s.S, wl := %d, wh := %d,\n'
           '    b := %d, b\' := %d,\n    rJ := %d, rb := %d, r2 := %d,\n'
           '    k := %d, cn := %d, lamn := %d,\n'
           '    lg1 := %s.lg, lgm1 := %s.lg, lgl := %s.lg, lgml := %s.lg, sg := %s.ts.sum,\n'
           '    Sm := %d, lE := (%d : ℤ), i := %d, lV := (%d : ℤ), ly := (%d : ℤ), ln2 := (%d : ℤ),\n'
           '    li := (%d : ℤ), la := (%d : ℤ), llh := (%d : ℤ) }\n' % (
               piece_name(si, pc.row), pc.rs, pc.rs, pc.wl, pc.wh, pc.b, pc.b2, pc.rJ, pc.rb, pc.r2,
               pc.k, pc.cn, pc.lamn, g1, g1, gl, gl, sg, pc.Sm, pc.lE, pc.i, pc.lV, pc.ly, pc.ln2,
               pc.li, pc.la, pc.llh))
    txt += ('theorem %s_K (hRS : Inputs.PsiBoundRS62) : %s.ModelOK := fun _ ↦\n'
            '  model%s lemma_3_4_i_holds hRS\n' % (piece_name(si, pc.row), piece_name(si, pc.row), pc.mname))
    return txt


def lean_chunks(name, n, f, chunk):
    """theorems `name_c{i}` for `((name.drop a).take c).all f` and `name_ok : name.all f`"""
    out = []
    cs = [(a, min(chunk, n - a)) for a in range(0, n, chunk)]
    for i, (a, c) in enumerate(cs):
        out.append('theorem %s_c%d : ((%s.drop %d).take %d).all (%s) = true := by decide +kernel\n'
                   % (name, i, name, a, c, f))
    out.append('theorem %s_cEnd : (%s.drop %d).all (%s) = true := by decide +kernel\n' % (name, name, n, f))
    nest = '%s_cEnd' % name
    for i in reversed(range(len(cs))):
        a, c = cs[i]
        nest = '(SBound.all_drop_step _ _ %d %d %s_c%d %s)' % (a, c, name, i, nest)
    out.append('theorem %s_ok : %s.all (%s) = true := by\n  have hs := %s\n  rwa [List.drop_zero] at hs\n'
               % (name, name, f, nest))
    return out


def write_lean(sets, ivs):
    os.makedirs(OUTDIR, exist_ok=True)
    nset = len(sets)
    lo, hi = sets[0].si, sets[-1].si
    out = [HEADER, 'import MertensNote.Numerics.GIntervalL\nimport MertensNote.Numerics.SRSData.S14\n'
           'import MertensNote.Numerics.ModelLData.M14\nimport MertensNote.Discharge\n',
           '/-!\n# The pieces and the sets for the check of `G` on sets %d–%d of the small certificate\n\n'
           'The %d pieces and the %d sets (`GBoundL.PieceL`, `GBoundL.PSetL`). The pairs `(N, δ)` and the\n'
           'bounds `S` are those of `SRSData/`; `PieceL.ModelOK` (bounds for `G(±1)`, `G(±λ_j)` and `σ̃`)\n'
           'is `model…` of `ModelLData/`. Generated by `scripts/gen_avgl.py`.\n-/\n'
           % (lo, hi, sum(len(s.ps) for s in sets), nset),
           '-- one kernel check at a time\nset_option Elab.async false\n',
           'namespace MertensNote.GBoundL.AvLData\n',
           'open MertensNote.SBound MertensNote.Fixed MertensNote.ExpSq MertensNote.SRS.Data '
           'MertensNote.ModelL MertensNote.ModelL.Data\n']
    for s in sets:
        for pc in s.ps:
            out.append(lean_piece(s.si, pc))
    for s in sets:
        si = s.si
        names = [piece_name(si, pc.row) for pc in s.ps]
        out.append('def setL%d : PSetL :=\n  { dn := %d,\n    ps := [%s],\n    rr := %d, la := (%d : ℤ) }\n'
                   % (si, s.dn, ', '.join(names), s.rr, s.la))
        out.append('theorem setL%d_ok : setL%d.ok = true := by decide +kernel\n' % (si, si))
        n = len(s.ps)
        intro = ('  intro pc hpc\n  simp only [setL%d, List.mem_cons, List.not_mem_nil, or_false] at hpc\n'
                 '  rcases hpc with %s\n' % (si, ' | '.join(['rfl'] * n)))
        out.append(('theorem setL%d_S (hRS : Inputs.PsiBoundRS62) :\n'
                    '    ∀ pc ∈ setL%d.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S := by\n' % (si, si)) +
                   intro + ''.join('  · exact fun θ ↦ %s_sound hRS θ\n' % pc.rs for pc in s.ps))
        out.append(('theorem setL%d_K (hRS : Inputs.PsiBoundRS62) : ∀ pc ∈ setL%d.ps, pc.ModelOK := by\n'
                    % (si, si)) + intro + ''.join('  · exact %s_K hRS\n' % piece_name(si, pc.row) for pc in s.ps))
    out.append('end MertensNote.GBoundL.AvLData\n')
    open(os.path.join(OUTDIR, 'Sets.lean'), 'w').write('\n'.join(out))
    prev = 'Sets'
    for s in sets:
        si = s.si
        mine = [iv for iv in ivs if iv.si == si]
        out = [HEADER, 'import MertensNote.Numerics.AvLData.%s\n' % prev,
               '/-!\n# The intervals of set %d of the small certificate for the check of `G`\n\n'
               'Generated by `scripts/gen_avgl.py`.\n-/\n' % si,
               '-- one kernel check at a time\nset_option Elab.async false\n',
               'namespace MertensNote.GBoundL.AvLData\n',
               'open MertensNote.SBound\n']
        out.append('def ivsL%d : List IvL := [\n%s]\n' % (si, ',\n'.join(
            '  ⟨%d, %d, %d, %d, %d, %d, %d⟩' % (iv.n1, iv.n2, iv.nl, iv.j0, iv.m, iv.lL, iv.cn)
            for iv in mine)))
        out += lean_chunks('ivsL%d' % si, len(mine), 'IvL.check setL%d' % si, IVCHUNK)
        out.append('end MertensNote.GBoundL.AvLData\n')
        open(os.path.join(OUTDIR, 'Ivs%d.lean' % si), 'w').write('\n'.join(out))
        prev = 'Ivs%d' % si
    # the chain
    v = mp.log(10) * SC
    name = 'fromL%d' % lo
    rng = [s.si for s in sets]
    top = 10 ** 40 * SC
    out = [HEADER, 'import MertensNote.Numerics.AvLData.%s\n' % prev,
           '/-!\n# The chain of intervals for the check of `G` on sets %d–%d\n\n'
           'The intervals of sets %d–%d of the small certificate, with the checks that they are chained,\n'
           'that the last ends above `log x = 10^40` and that their constants are at most `1/2`. Generated by\n'
           '`scripts/gen_avgl.py`.\n-/\n' % (lo, hi, lo, hi),
           'namespace MertensNote.GBoundL.AvLData\n',
           'open MertensNote.SBound MertensNote.Fixed\n']
    first = [iv for iv in ivs if iv.si == lo][0]
    out.append('/-- The start of the chain, `%s` (in fixed point). -/\ndef n1L%d : ℕ := %d\n' % (
        mp.nstr(mp.mpf(first.n1) / SC, 20), lo, first.n1))
    out.append('def %s : List (PSetL × IvL) :=\n  %s\n' % (
        name, ' ++\n    '.join('ivsL%d.map (setL%d, ·)' % (si, si) for si in rng)))
    out.append('theorem %s_chain : chainOkL %s = true := by decide +kernel\n' % (name, name))
    out.append('theorem %s_ne : %s ≠ [] := List.ne_nil_of_length_pos (by decide +kernel)\n' % (name, name))
    out.append('theorem %s_head : %s.head?.all (fun p ↦ p.2.n1 ≤ n1L%d) = true := by decide +kernel\n'
               % (name, name, lo))
    out.append('theorem %s_last : %s.getLast?.all (fun p ↦ 10 ^ 40 * 2 ^ 64 ≤ p.2.n2) = true := by\n'
               '  decide +kernel\n' % (name, name))
    out.append('theorem %s_c : %s.all (fun p ↦ p.2.cn ≤ 2 ^ 63) = true := by decide +kernel\n' % (name, name))
    pat = ' |\n      '.join(['⟨iv, hiv, rfl⟩'] * len(rng)) if len(rng) > 1 else '⟨iv, hiv, rfl⟩'
    simp_line = '  simp only [%s, List.mem_append, List.mem_map%s] at hp\n' % (
        name, ', or_assoc' if len(rng) > 2 else '')
    out.append(('theorem %s_spec (hRS : Inputs.PsiBoundRS62) : ∀ p ∈ %s, p.1.ok = true ∧\n'
                '    (∀ pc ∈ p.1.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true := by\n'
                '  intro p hp\n' % (name, name)) + simp_line + '  rcases hp with %s\n' % pat +
               ''.join('  · exact ⟨setL%d_ok, setL%d_S hRS, List.all_eq_true.mp ivsL%d_ok iv hiv⟩\n' % (
                   si, si, si) for si in rng))
    out.append(('theorem %s_K (hRS : Inputs.PsiBoundRS62) : ∀ p ∈ %s, ∀ pc ∈ p.1.ps, pc.ModelOK := by\n'
                '  intro p hp\n' % (name, name)) + simp_line + '  rcases hp with %s\n' % pat +
               ''.join('  · exact setL%d_K hRS\n' % si for si in rng))
    out.append('end MertensNote.GBoundL.AvLData\n')
    open(os.path.join(OUTDIR, 'Chain.lean'), 'w').write('\n'.join(out))


def main():
    cert = json.load(open(CERT))
    sets, ivs = build(cert, SETS)
    if '--check-only' not in sys.argv:
        write_lean(sets, ivs)


if __name__ == '__main__':
    main()
