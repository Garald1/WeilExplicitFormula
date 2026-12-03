#!/usr/bin/env python3
"""Certificates for `σ̃` and `G(λ)` for pairs without `⌈N⌉` whose `G` goes through the moments of
the primes below `1000` (`MertensNote/Numerics/ModelLM.lean`): sets 7 and 8 of the note's small
certificate, `log N ≥ 21`.

As `gen_modell.py` (whose functions it uses), with `J0 = h` for every prime below `1000` and, for
`G`, two `ModelLM.GItemM` (at `±1` and at `±λ_j`): for each prime, a certificate by moments
(`GPrimeL`: degree `K`, `2^k` nodes, bounds `Bs`, chosen as in `gen_gmodel.py`) when
`|λ| ∑_j a_j ≤ 25` and `2^k ≤ 2^12` suffice, and otherwise the bound `e^{|λ| ∑_j a_j}`. Writes
`ModelLData/Tab.lean` (the nodes for `k ≤ 12`) and `ModelLData/MM07.lean`, `MM08.lean`.

Usage: gen_modelm.py json OUT.json      (the bounds, for a check of sets 7 and 8)
       gen_modelm.py lean               (the Lean files)
       gen_modelm.py lean-small         (`MM07s.lean`: the four pairs of set 7 with `log N < 21`)
"""
import json
import math
import os
import sys
from decimal import Decimal

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_modell as M  # noqa: E402
import gen_gmodel as GG  # noqa: E402
import mgf_ref as G  # noqa: E402
import sbound_ref as R  # noqa: E402
import gbound_ref as GB  # noqa: E402

ONE = M.ONE
P = M.P
KMAX = 12
X0 = 25
TOL = ONE // 10 ** 7
# the kernel's memory for the checks of the primes in one kernel call, in GB, as measured on the pair
# `log N = 39` of set 8: about `0.005` for each harmonic (an evaluation of `Ilo`) and `5.3·10^{-5}`
# for each node and degree of the moments; at most `KMEM` in one call (the imports take `3.9`)
KMEM_H, KMEM_K, KMEM = 0.005, 5.3e-5, 1.0
MEM = 3 * 10 ** 8      # bits of moments per prime
OUTDIR = os.path.join(M.SRS.ROOT, 'MertensNote', 'Numerics', 'ModelLData')

TAB = G.cos_tab(KMAX - 2)
assert G.tab_ok(TAB)
SVS = {k: G.sin_of(TAB[k - 2]) for k in range(2, KMAX + 1)}
NODES = GG.node_tables(TAB, SVS, KMAX)


def encs(sp, H):
    """`ModelLM.encs`: `[(aL_j, a_j)]`, `j = 1, …, H`."""
    pc = R.PrimeCert(sp.pr, sp.p, sp.ll, sp.lh, sp.h, sp.b.rs[:sp.h], 0, 0)
    return [(pc.aL(j), b[0]) for j, b in zip(range(1, H + 1), sp.bounds())]


def tailA(sp, H):
    return sum(b[0] for b in sp.bounds()[H:sp.h])


def mem_bits(K, H, k):
    """the size of the moments: `K²(H + 1)` words of `32` bits at each of `2^{k-1} + 1` nodes"""
    return 32 * K * K * (H + 1) * (2 ** (k - 1) + 1)


def gprime(sp, lams):
    """a `GPrimeL` (H, K, k, Bs, work) for the prime, or None: the largest `H ≤ J0` for which the
    moments fit in MEM bits and `2^k ≤ 2^KMAX` nodes"""
    lm = max(abs(z) for z in lams)
    for H in range(len(sp.cs), 0, -1):
        cs = encs(sp, H)
        sA = G.sumHi(cs)
        if lm * sA > X0 * ONE * ONE:
            continue
        Kk = G.choose_mom(sA, H, lm, TOL, KMAX)
        if Kk is None:
            continue
        K, k = Kk
        if mem_bits(K, H, k) > MEM:
            continue
        xs, D = NODES[k]
        bs, D2 = G.g_mom(cs, K, k, TAB, SVS[k], lams, D)
        assert D2 == D and G.gOkM(cs, K, k, D, TAB, SVS[k], list(zip(lams, bs)))
        return (H, K, k, bs, (2 ** (k - 1) + 1) * (H + K))
    return None


def prodM(t, l, gs):
    acc = ONE
    for sp, g in reversed(list(zip(l, gs))):
        if g is not None:
            acc = R.mulHi(max(g[3][t], 0), acc)
    return acc


def supM(l, gs):
    return sum(M.supH(sp) if g is None else tailA(sp, g[0]) for sp, g in zip(l, gs))


def log_up_exp(y):
    """`lgA` with `y ≤ expLo lgA`"""
    lg = int(mp.ceil(mp.log(mp.mpf(y) / ONE) * ONE)) + 2 ** 24 if y > ONE else 0
    while GB.expLo(lg) < y:
        lg += 2 ** 24
    return lg


def make_gm(c, l, lams):
    gs = [gprime(sp, lams) for sp in l]
    n = max(len(c.vb), max(sp.h for sp in l))
    ts = [M.isqrt_up((M.halfHi(0) + M.g0(c.vb, j)) * ONE) for j in range(n)]
    assert M.smallV(l, 1000) == []
    tau = sum(ts)
    S = supM(l, gs)
    lgAs, lgs = [], []
    for t, z in enumerate(lams):
        L = abs(z)
        pm = prodM(t, l, gs)
        lgA = log_up_exp(pm)
        lgAs.append(lgA)
        lgs.append(lgA + R.mulHi(L, S) + M.halfHi(R.mulHi(R.mulHi(L, L), R.mulHi(tau, tau))))
    return dict(lams=lams, gs=gs, ts=ts, lgAs=lgAs, lgs=lgs, hs=[sp.h for sp in l])


def make_pair(k, dn, lamn, allexact=False):
    d = M.make_pair(k, dn, lamn, allexact)
    d['m1'] = make_gm(d['c'], d['l'], [ONE, -ONE])
    d['ml'] = make_gm(d['c'], d['l'], [lamn, -lamn])
    return d


def pairs(sets=(7, 8), lo=21, hi=10 ** 9):
    cert = json.load(open(M.SRS.CERT))
    out = []
    for si in sets:
        st = cert['sets'][si]
        dn = M.SRS.fixed(st['delta'])
        for r in st['rows']:
            if not lo <= Decimal(r['logN']) < hi:
                continue
            out.append((si, r, dn, st['delta']))
    return out


# --- Lean --------------------------------------------------------------------------------------------

def write_tab():
    ks = list(range(2, KMAX + 1))
    sn = lambda e: '(%s, %d)' % ('true' if e[0] else 'false', e[1])  # noqa: E731
    defs = ''.join('''
set_option maxRecDepth 100000 in
/-- The nodes for `k = %d`: `x_i`, `i ≤ 2^{k-1}`. -/
def nodeXL%d : List SN := %s
''' % (k, k, GG.lean_list(NODES[k][0], sn)) for k in ks)
    thms = ''.join('''
theorem nodeL%d : nodeOk tabL (svL.getD %d (0, 0)) %d (nodeDsL.getD %d 0) (nodeXsL.getD %d []) = true := by
  decide +kernel
''' % (k, k - 2, k, k - 2, k - 2) for k in ks)
    cases = '\n'.join('  | %d, _ => exact nodeL%d' % (k - 2, k) for k in ks) + (
        '\n  | _ + %d, h => omega' % len(ks))
    txt = M.HEADER + '''import MertensNote.Numerics.ModelLM
import MertensNote.Numerics.ModelLData.Base

/-!
# The tables for the moments: `cos(π/2^{m+1})`, `sin(2π/2^k)` and the nodes, `k ≤ %d`

As `GMData/Tab.lean`, with one more `k`. Generated by `scripts/gen_modelm.py`; checked by the kernel
(`tabOk`, `nodeOk`).
-/

-- one kernel check at a time
set_option Elab.async false

namespace MertensNote.ModelL.Data

open MertensNote.MGF

/-- Entry `m`: `cos(π/2^{m+1}) ∈ [lo, hi]/2^64`. -/
def tabL : List (ℕ × ℕ) := [
%s]

/-- Entry `k - 2`: `sin(2π/2^k) ∈ [lo, hi]/2^64`. -/
def svL : List (ℕ × ℕ) := [
%s]
%s
/-- Entry `k - 2`: the nodes for `k`. -/
def nodeXsL : List (List SN) := [%s]

/-- Entry `k - 2`: the widths of the enclosures of the nodes for `k` are at most this. -/
def nodeDsL : List ℕ := %s

theorem tabL_ok : tabOk tabL = true := by decide +kernel

theorem tabL_head : tabL.headD (0, 0) = (0, 0) := rfl

theorem nodeXsL_length : nodeXsL.length = %d := rfl
%s
theorem nodesL_ok : NodesOk tabL svL nodeXsL nodeDsL := by
  intro j hj
  rw [nodeXsL_length] at hj
  match j, hj with
%s

end MertensNote.ModelL.Data
''' % (KMAX, ',\n'.join('  (%d, %d)' % e for e in TAB), ',\n'.join('  (%d, %d)' % SVS[k] for k in ks),
       defs, ', '.join('nodeXL%d' % k for k in ks), GG.lean_list([NODES[k][1] for k in ks], str),
       len(ks), thms, cases)
    open(os.path.join(OUTDIR, 'Tab.lean'), 'w').write(txt)


def lean_gm(gn, b, sm, g, lamstr):
    def og(x):
        return 'none' if x is None else 'some ⟨%d, %d, %d, [%s]⟩' % (x[0], x[1], x[2], ', '.join(
            '(%d : ℤ)' % v for v in x[3]))
    out = ['def %s : GItemM where' % gn,
           '  lams := %s' % lamstr,
           '  gs := [\n%s]' % ',\n'.join('    ' + og(x) for x in g['gs']),
           '  ts := %s' % M.lean_list(g['ts']),
           '  lgAs := [%s]' % ', '.join('(%d : ℤ)' % v for v in g['lgAs']),
           '  lgs := [%s]\n' % ', '.join('(%d : ℤ)' % v for v in g['lgs']),
           'theorem %s_top : %s.okTop %s %s = true := by decide +kernel\n' % (gn, gn, b, sm)]
    # the primes, in chunks of at most KMEM (estimated) and CHUNK_I evaluations of `Ilo`
    chunks, cur, w, ni = [], 0, 0, 0
    for i, x in enumerate(g['gs']):
        wi = 0 if x is None else KMEM_H * x[0] + KMEM_K * (2 ** (x[2] - 1) + 1) * x[1]
        hi = 0 if x is None else x[0]
        if cur > 0 and (w + wi > KMEM or ni + hi > M.CHUNK_I):
            chunks.append((i - cur, cur))
            cur, w, ni = 0, 0, 0
        cur += 1
        w += wi
        ni += hi
    chunks.append((len(g['gs']) - cur, cur))
    f = 'primeOk %s.pr %s.lams nodeXsL nodeDsL' % (b, gn)
    zl = '(%s.zip %s.gs)' % (sm, gn)
    for i, (a, n) in enumerate(chunks):
        out.append('theorem %s_p%d : ((%s.drop %d).take %d).all (%s) = true := by decide +kernel\n'
                   % (gn, i, zl, a, n, f))
    end = chunks[-1][0] + chunks[-1][1]
    out.append('theorem %s_pEnd : (%s.drop %d).all (%s) = true := by decide +kernel\n' % (gn, zl, end, f))
    nest = '%s_pEnd' % gn
    for i in reversed(range(len(chunks))):
        a, n = chunks[i]
        nest = '(SBound.all_drop_step _ _ %d %d %s_p%d %s)' % (a, n, gn, i, nest)
    out.append('theorem %s_primes : %s.okPrimes %s %s nodeXsL nodeDsL = true := by\n'
               '  have hs := %s\n  rw [List.drop_zero] at hs\n  exact hs\n' % (gn, gn, b, sm, nest))
    return '\n'.join(out)


def lean_pairm(name, d, logN, delta, setname):
    txt = M.lean_pair(name, d, logN, delta, setname, gitems=False)
    b, sm, sg = 'big' + name, 'sm' + name, 'sig' + name
    g1, gl = 'gm%s_one' % name, 'gm%s_lam' % name
    out = [txt, lean_gm(g1, b, sm, d['m1'], '[2 ^ P, -2 ^ P]'),
           lean_gm(gl, b, sm, d['ml'], '[((%d : ℕ) : ℤ), -((%d : ℕ) : ℤ)]' % (d['lamn'], d['lamn']))]
    out.append('/-- The model bounds for `N = e^{%s}`, `δ = %s`: `G(±1)`, `G(±λ)` (by moments), `σ̃`. -/'
               % (logN, delta))
    out.append('theorem model%s (hσ : lemma_3_4_i) (hRS : Inputs.PsiBoundRS62) :' % name)
    out.append('    modelG %s.pr.N %s.pr.δ 1 ≤ Real.exp (fz (%s.lgs.getD 0 0)) ∧' % (b, b, g1))
    out.append('      modelG %s.pr.N %s.pr.δ (-1) ≤ Real.exp (fz (%s.lgs.getD 1 0)) ∧' % (b, b, g1))
    out.append('      modelG %s.pr.N %s.pr.δ (fx P %d) ≤ Real.exp (fz (%s.lgs.getD 0 0)) ∧' % (
        b, b, d['lamn'], gl))
    out.append('      modelG %s.pr.N %s.pr.δ (-fx P %d) ≤ Real.exp (fz (%s.lgs.getD 1 0)) ∧' % (
        b, b, d['lamn'], gl))
    out.append('      modelSigma %s.pr.N %s.pr.δ ≤ fx P %s.ts.sum :=' % (b, b, sg))
    out.append('  pair_soundM hσ hRS %s %s_top %s_segs %s_ok %s_thl %s rfl %s_check tabL_ok tabL_head '
               'nodesL_ok\n    %s %s rfl rfl %s_top %s_primes %s_top %s_primes' % (
                   b, b, b, sm, b, sg, sg, g1, gl, g1, g1, gl, gl))
    return '\n'.join(out)


DOC = """/-!
# `σ̃` and `G(λ)` (by moments) for the pairs of set %(si)d with %(rng)s

%(n)d pairs. As `M09.lean`–`M14.lean`, with `G(±1)` and `G(±λ_j)` through `ModelLM.GItemM`: the
primes below `1000` by moments where that is feasible, `e^{|λ| ∑_j a_j}` otherwise.
Generated by `scripts/gen_modelm.py`.
-/
"""


def write_set(si, lo, hi, mod, prev, prefix, summary, allexact=False):
    """the pairs of set `si` with `lo ≤ log N < hi`, in `ModelLData/{mod}.lean` (importing `prev`);
    with `allexact`, bounds for `I(p^j)` for every `j ≤ h` (`J0 = h`)"""
    blocks = []
    for (s2, r, dn, delta) in pairs((si,), lo, hi):
        k = int(Decimal(r['logN']) * 4)
        key = '%s|%s' % (r['logN'], delta)
        lamn = M.SRS.fixed(r['lam'])
        d = make_pair(k, dn, lamn, allexact)
        name = '%s_%d' % (prefix, len(blocks))
        blocks.append(lean_pairm(name, d, r['logN'], delta, 'set %d' % si))
        summary[key] = dict(name=name, k=k, dn=dn, J=d['pr'].J, lamn=lamn,
                            lg1=d['m1']['lgs'][0], lgm1=d['m1']['lgs'][1],
                            lgl=d['ml']['lgs'][0], lgml=d['ml']['lgs'][1], sg=sum(d['ts']),
                            mgf1=sum(x is not None for x in d['m1']['gs']),
                            mgfl=sum(x is not None for x in d['ml']['gs']))
        print('set %d logN %6s mgf %d/%d' % (si, r['logN'], summary[key]['mgf1'], summary[key]['mgfl']),
              flush=True)
    text = (M.HEADER + 'import MertensNote.Numerics.ModelLData.%s\n\n' % prev +
            DOC % dict(si=si, n=len(blocks), rng=('`log N ≥ %d`' % lo) if lo else ('`log N < %d`' % hi)) +
            '\n-- one kernel check at a time\nset_option Elab.async false\n'
            '\nnamespace MertensNote.ModelL.Data\n\nopen MertensNote.Fixed MertensNote.SBound '
            'MertensNote.ExpSq MertensNote.MGF\n\n' + '\n\n'.join(blocks) +
            '\n\nend MertensNote.ModelL.Data\n')
    open(os.path.join(OUTDIR, mod + '.lean'), 'w').write(text)


def write_lean():
    write_tab()
    summary = {}
    write_set(7, 21, 10 ** 9, 'MM07', 'Tab', 'm7', summary)
    write_set(8, 21, 10 ** 9, 'MM08', 'MM07', 'm8', summary)
    json.dump(summary, open(os.path.join(OUTDIR, 'summaryM.json'), 'w'), indent=0)


def write_small():
    """the four pairs of set 7 with `log N < 21`, in `MM07s.lean`"""
    summary = {}
    write_set(7, 0, 21, 'MM07s', 'MM08', 'm7s', summary, allexact=True)
    json.dump(summary, open(os.path.join(OUTDIR, 'summaryMs.json'), 'w'), indent=0)


def main():
    if sys.argv[1] == 'lean':
        write_lean()
        return
    if sys.argv[1] == 'lean-small':
        write_small()
        return
    res = {}
    sets = tuple(int(a) for a in sys.argv[3].split(',')) if len(sys.argv) > 3 else (7, 8)
    lo = Decimal(sys.argv[4]) if len(sys.argv) > 4 else 21
    hi = Decimal(sys.argv[5]) if len(sys.argv) > 5 else 10 ** 9
    for (si, r, dn, delta) in pairs(sets, lo, hi):
        k = int(Decimal(r['logN']) * 4)
        key = '%s|%s' % (r['logN'], delta)
        d = make_pair(k, dn, M.SRS.fixed(r['lam']))
        res[key] = dict(lg1=d['m1']['lgs'][0] / ONE, lgm1=d['m1']['lgs'][1] / ONE,
                        lgl=d['ml']['lgs'][0] / ONE, lgml=d['ml']['lgs'][1] / ONE, sig=sum(d['ts']) / ONE)
        work = sum(x[4] for x in d['m1']['gs'] + d['ml']['gs'] if x is not None)
        print(si, r['logN'], 'work %.3g' % work, {a: round(b, 4) for a, b in res[key].items()}, flush=True)
    json.dump(res, open(sys.argv[2], 'w'))


if __name__ == '__main__':
    main()
