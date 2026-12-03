#!/usr/bin/env python3
"""Generate `MertensNote/Numerics/AvLData78/*.lean`: the check of `G` (Lemma 4.4, in the scaled fixed
point of `GBoundL`) on the intervals of sets 7 and 8 of the note's small certificate
(`cert_small.json`), from `log x = 1512.79…` to `log x = 15127984.06…` (the start of set 9).

As `gen_avgl.py` (sets 9–14), with:
- `S`: `SRSData/` for the pairs with `log N ≥ 21`; `TabData/S7_j.lean` (`STab.CertT`) for the four
  pairs of set 7 with `log N < 21`;
- `G(±1)`, `G(±λ_j)`, `σ̃`: `ModelLData/MM07.lean`, `MM08.lean`, `MM07s.lean` (`ModelLM.GItemM`,
  through `pair_soundM`), with `lg1`, `lgm1`, `lgl`, `lgml` the bounds at `1`, `-1`, `λ_j`, `-λ_j`.

Usage: python3 scripts/gen_avgl78.py [--check-only]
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
import gen_avgl as AL  # noqa: E402

mp.mp.dps = 60
ROOT = os.path.dirname(HERE)
CERT = AL.CERT
SRSD = AL.SRSD
MODD = AL.MODD
TABD = os.path.join(ROOT, 'MertensNote', 'Numerics', 'TabData')
OUTDIR = os.path.join(ROOT, 'MertensNote', 'Numerics', 'AvLData78')
SC = 2 ** 64
SETS = [7, 8]
CN = SC // 2
IVCHUNK = 20
HEADER = AL.HEADER


def build(cert):
    srs = json.load(open(os.path.join(SRSD, 'summary.json')))
    mdl = json.load(open(os.path.join(MODD, 'summaryM.json')))
    mdl.update(json.load(open(os.path.join(MODD, 'summaryMs.json'))))
    tab = json.load(open(os.path.join(TABD, 'summary.json')))
    out_sets, ivs = [], []
    for si in SETS:
        st = cert['sets'][si]
        dn = A.fixed(st['delta'])
        ps = []
        for j, r in enumerate(st['rows']):
            key = '%s|%s' % (r['logN'], st['delta'])
            m = mdl[key]
            k = m['k']
            if key in srs:
                s = srs[key]
                S, J, sname, slemma, prsrc = int(s['S']), s['J'], s['name'], s['name'] + '_sound', s['name']
                assert s['k'] == k and s['dn'] == dn
            else:
                t = tab['%d_%d' % (si, j)]
                S, J, sname = t['S'], t['J'], 'cert%d_%d' % (si, j)
                slemma, prsrc = 'sBound%d_%d' % (si, j), 'big' + m['name']
                assert t['k'] == k and t['dn'] == dn
            assert m['J'] == J and r['k'] > 0
            wl, wh = A.w_bounds(k, dn, 2, J)
            b = A.fixed(r['b1'])
            b2 = A.fixed(r['b2']) if r['b2'] is not None else 0
            pc = GL.PieceL(k, dn, wl, wh, b, b2, S, kj=r['k'], cn=A.fixed(r['c']), lamn=m['lamn'],
                           lg=(m['lg1'], m['lgm1'], m['lgl'], m['lgml']), sg=m['sg'], J=J)
            assert pc.ok(), (si, j)
            pc.sname, pc.slemma, pc.prsrc, pc.mname, pc.row = sname, slemma, prsrc, m['name'], j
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
    return 'pieceM%dR%d' % (si, j)


def lean_piece(si, pc):
    g1, gl, sg = 'gm%s_one' % pc.mname, 'gm%s_lam' % pc.mname, 'sig%s' % pc.mname
    txt = ('def %s : PieceL :=\n  { pr := %s.pr, S := %s.S, wl := %d, wh := %d,\n'
           '    b := %d, b\' := %d,\n    rJ := %d, rb := %d, r2 := %d,\n'
           '    k := %d, cn := %d, lamn := %d,\n'
           '    lg1 := %s.lgs.getD 0 0, lgm1 := %s.lgs.getD 1 0,\n'
           '    lgl := %s.lgs.getD 0 0, lgml := %s.lgs.getD 1 0, sg := %s.ts.sum,\n'
           '    Sm := %d, lE := (%d : ℤ), i := %d, lV := (%d : ℤ), ly := (%d : ℤ), ln2 := (%d : ℤ),\n'
           '    li := (%d : ℤ), la := (%d : ℤ), llh := (%d : ℤ) }\n' % (
               piece_name(si, pc.row), pc.prsrc, pc.sname, pc.wl, pc.wh, pc.b, pc.b2, pc.rJ, pc.rb, pc.r2,
               pc.k, pc.cn, pc.lamn, g1, g1, gl, gl, sg, pc.Sm, pc.lE, pc.i, pc.lV, pc.ly, pc.ln2,
               pc.li, pc.la, pc.llh))
    txt += ('theorem %s_K (hRS : Inputs.PsiBoundRS62) : %s.ModelOK := fun _ ↦\n'
            '  model%s lemma_3_4_i_holds hRS\n' % (piece_name(si, pc.row), piece_name(si, pc.row), pc.mname))
    return txt


def write_lean(sets, ivs):
    os.makedirs(OUTDIR, exist_ok=True)
    out = [HEADER, 'import MertensNote.Numerics.GIntervalL\nimport MertensNote.Numerics.SRSData.S14\n'
           'import MertensNote.Numerics.ModelLData.MM07s\nimport MertensNote.Numerics.TabData.S7_3\n'
           'import MertensNote.Discharge\n',
           '/-!\n# The pieces and the sets for the check of `G` on sets 7 and 8 of the small certificate\n\n'
           'The %d pieces and the 2 sets (`GBoundL.PieceL`, `GBoundL.PSetL`). The bounds `S` are those of\n'
           '`SRSData/` (`log N ≥ 21`) and `TabData/` (the four pairs of set 7 with `log N < 21`);\n'
           '`PieceL.ModelOK` (bounds for `G(±1)`, `G(±λ_j)` and `σ̃`) is `model…` of `ModelLData/MM07.lean`,\n'
           '`MM08.lean`, `MM07s.lean`. Generated by `scripts/gen_avgl78.py`.\n-/\n'
           % sum(len(s.ps) for s in sets),
           '-- one kernel check at a time\nset_option Elab.async false\n',
           'namespace MertensNote.GBoundL.AvLData78\n',
           'open MertensNote.SBound MertensNote.Fixed MertensNote.ExpSq MertensNote.SRS.Data '
           'MertensNote.SBound.TData MertensNote.ModelL MertensNote.ModelL.Data\n']
    for s in sets:
        for pc in s.ps:
            out.append(lean_piece(s.si, pc))
    for s in sets:
        si = s.si
        names = [piece_name(si, pc.row) for pc in s.ps]
        out.append('def setM%d : PSetL :=\n  { dn := %d,\n    ps := [%s],\n    rr := %d, la := (%d : ℤ) }\n'
                   % (si, s.dn, ', '.join(names), s.rr, s.la))
        out.append('theorem setM%d_ok : setM%d.ok = true := by decide +kernel\n' % (si, si))
        n = len(s.ps)
        intro = ('  intro pc hpc\n  simp only [setM%d, List.mem_cons, List.not_mem_nil, or_false] at hpc\n'
                 '  rcases hpc with %s\n' % (si, ' | '.join(['rfl'] * n)))
        out.append(('theorem setM%d_S (hRS : Inputs.PsiBoundRS62) :\n'
                    '    ∀ pc ∈ setM%d.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S := by\n' % (si, si)) +
                   intro + ''.join('  · exact fun θ ↦ %s hRS θ\n' % pc.slemma for pc in s.ps))
        out.append(('theorem setM%d_K (hRS : Inputs.PsiBoundRS62) : ∀ pc ∈ setM%d.ps, pc.ModelOK := by\n'
                    % (si, si)) + intro + ''.join('  · exact %s_K hRS\n' % piece_name(si, pc.row) for pc in s.ps))
    out.append('end MertensNote.GBoundL.AvLData78\n')
    open(os.path.join(OUTDIR, 'Sets.lean'), 'w').write('\n'.join(out))
    prev = 'Sets'
    for s in sets:
        si = s.si
        mine = [iv for iv in ivs if iv.si == si]
        out = [HEADER, 'import MertensNote.Numerics.AvLData78.%s\n' % prev,
               '/-!\n# The intervals of set %d of the small certificate for the check of `G`\n\n'
               'Generated by `scripts/gen_avgl78.py`.\n-/\n' % si,
               '-- one kernel check at a time\nset_option Elab.async false\n',
               'namespace MertensNote.GBoundL.AvLData78\n',
               'open MertensNote.SBound\n']
        out.append('def ivsM%d : List IvL := [\n%s]\n' % (si, ',\n'.join(
            '  ⟨%d, %d, %d, %d, %d, %d, %d⟩' % (iv.n1, iv.n2, iv.nl, iv.j0, iv.m, iv.lL, iv.cn)
            for iv in mine)))
        out += AL.lean_chunks('ivsM%d' % si, len(mine), 'IvL.check setM%d' % si, IVCHUNK)
        out.append('end MertensNote.GBoundL.AvLData78\n')
        open(os.path.join(OUTDIR, 'Ivs%d.lean' % si), 'w').write('\n'.join(out))
        prev = 'Ivs%d' % si
    # the chain
    name = 'fromM7'
    first = [iv for iv in ivs if iv.si == 7][0]
    last = [iv for iv in ivs if iv.si == 8][-1]
    out = [HEADER, 'import MertensNote.Numerics.AvLData78.%s\n' % prev,
           '/-!\n# The chain of intervals for the check of `G` on sets 7 and 8\n\n'
           'The intervals of sets 7 and 8 of the small certificate, with the checks that they are chained,\n'
           'that the first starts at `n1M7` and the last ends at `n2M8` (the start of set 9), and that their\n'
           'constants are at most `1/2`. Generated by `scripts/gen_avgl78.py`.\n-/\n',
           'namespace MertensNote.GBoundL.AvLData78\n',
           'open MertensNote.SBound MertensNote.Fixed\n']
    out.append('/-- The start of the chain, `%s` (in fixed point). -/\ndef n1M7 : ℕ := %d\n' % (
        mp.nstr(mp.mpf(first.n1) / SC, 20), first.n1))
    out.append('/-- The end of the chain, `%s` (in fixed point). -/\ndef n2M8 : ℕ := %d\n' % (
        mp.nstr(mp.mpf(last.n2) / SC, 20), last.n2))
    out.append('def %s : List (PSetL × IvL) :=\n  ivsM7.map (setM7, ·) ++ ivsM8.map (setM8, ·)\n' % name)
    out.append('theorem %s_chain : chainOkL %s = true := by decide +kernel\n' % (name, name))
    out.append('theorem %s_ne : %s ≠ [] := List.ne_nil_of_length_pos (by decide +kernel)\n' % (name, name))
    out.append('theorem %s_head : %s.head?.all (fun p ↦ p.2.n1 ≤ n1M7) = true := by decide +kernel\n'
               % (name, name))
    out.append('theorem %s_last : %s.getLast?.all (fun p ↦ n2M8 ≤ p.2.n2) = true := by decide +kernel\n'
               % (name, name))
    out.append('theorem %s_c : %s.all (fun p ↦ p.2.cn ≤ 2 ^ 63) = true := by decide +kernel\n' % (name, name))
    pat = '⟨iv, hiv, rfl⟩ |\n      ⟨iv, hiv, rfl⟩'
    simp_line = '  simp only [%s, List.mem_append, List.mem_map] at hp\n' % name
    out.append(('theorem %s_spec (hRS : Inputs.PsiBoundRS62) : ∀ p ∈ %s, p.1.ok = true ∧\n'
                '    (∀ pc ∈ p.1.ps, ∀ θ, modelX pc.pr.N pc.pr.δ θ ≤ fx P pc.S) ∧ p.2.check p.1 = true := by\n'
                '  intro p hp\n' % (name, name)) + simp_line + '  rcases hp with %s\n' % pat +
               ''.join('  · exact ⟨setM%d_ok, setM%d_S hRS, List.all_eq_true.mp ivsM%d_ok iv hiv⟩\n' % (
                   si, si, si) for si in SETS))
    out.append(('theorem %s_K (hRS : Inputs.PsiBoundRS62) : ∀ p ∈ %s, ∀ pc ∈ p.1.ps, pc.ModelOK := by\n'
                '  intro p hp\n' % (name, name)) + simp_line + '  rcases hp with %s\n' % pat +
               ''.join('  · exact setM%d_K hRS\n' % si for si in SETS))
    out.append('end MertensNote.GBoundL.AvLData78\n')
    open(os.path.join(OUTDIR, 'Chain.lean'), 'w').write('\n'.join(out))


def main():
    cert = json.load(open(CERT))
    sets, ivs = build(cert)
    if '--check-only' not in sys.argv:
        write_lean(sets, ivs)


if __name__ == '__main__':
    main()
