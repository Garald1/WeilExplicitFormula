#!/usr/bin/env python3
"""Certificates for `max X ≤ S` through Rosser and Schoenfeld (`MertensNote/Numerics/SRS.lean`).

For a pair `(N, δ)` = `(e^{k/4}, dn/2^64)` the bound is

  S = c₀ (√Y I(Y) + ∑_i chord_i),   chord_i ≥ ∫_{e^{s_i}}^{e^{s_{i+1}}} y^{-1/2} I(y) dy,

with nodes `log Y = s₀ < s₁ < ⋯ < s_m = log N` in fixed point (`Y < 2`). The functions below are a
line-by-line transcription of the computable part of `SRS.lean` (`nodeOk`, `piece`, `walkOk`,
`lastNode`, `chordSum`, `Cert.segOk`, `Cert.bound`, `Cert.checkTop`); they are not trusted, the
kernel recomputes everything.

Usage:
  gen_srs.py json OUT.json          S for the pairs of sets 7–14 with log N ≥ 21 (a test)
  gen_srs.py lean                   write MertensNote/Numerics/SRSData/*.lean
"""
import json
import math
import os
import sys
from decimal import Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sbound_ref as R  # noqa: E402
import gbound_ref as GB  # noqa: E402
from gen_sbound import choose_J  # noqa: E402

P = 64
ONE = 2 ** P
NSQ = 12
C0H = 19163031146091693506          # ⌈1.03883 · 2^64⌉
assert C0H * 100000 >= 103883 * ONE and (C0H - 1) * 100000 < 103883 * ONE

ROOT = os.path.dirname(HERE)
CERT = os.environ.get('MRH_CERT', '/home/claude/mrhwork/merged/cert_small.json')


# --- the computable part of SRS.lean -------------------------------------------------------------

def eLo(s):
    return GB.expLo(s // 2)


def eHi(s):
    return GB.expHi(s // 2)


def lamOk(pr):
    return pr.lam <= 2 ** (P + NSQ)


def okL(pr):
    return (0 < pr.k and 0 < pr.dn and pr.dn * pr.k % 4 == 0 and pr.xu <= ONE and pr.uh < ONE and
            0 < R.mulLo(R.natsub(ONE, pr.uh), R.natsub(ONE, pr.uh)))


def nodeOk(pr, nd):
    s, el, eh, c = nd
    return (s % 2 == 0 and 0 < s and s <= pr.lam and el <= eLo(s) and eHi(s) <= eh and
            (s == pr.lam or (pr.pointOk(s, s) and pr.Ihi(s) <= c)))


def piece(u, v):
    us, uel, ueh, uc = u
    vs, vel, veh, vc = v
    k1 = R.natsub(4 * R.divHi(R.natsub(veh, uel), vs - us), 2 * uel)
    k2 = R.natsub(2 * veh, 4 * R.divLo(R.natsub(vel, ueh), vs - us))
    return R.mulHi(uc, k1) + R.mulHi(vc, k2)


def walkOk(pr, u, l):
    for v in l:
        if not (u[0] < v[0] and nodeOk(pr, v)):
            return False
        u = v
    return True


def lastNode(u, l):
    return l[-1] if l else u


def chordSum(u, l):
    tot = 0
    for v in l:
        tot += piece(u, v)
        u = v
    return tot


def start(n0, segs, i):
    return lastNode(n0, [v for sg in segs[:i] for v in sg])


def segOk(pr, n0, segs, sums, i):
    u = start(n0, segs, i)
    sg = segs[i] if i < len(segs) else []
    return walkOk(pr, u, sg) and chordSum(u, sg) <= (sums[i] if i < len(sums) else 0)


def bound(n0, sums):
    return R.mulHi(C0H, R.mulHi(n0[2], n0[3]) + sum(sums))


def checkTop(pr, n0, segs, sums, S):
    flat = [v for sg in segs for v in sg]
    return (okL(pr) and lamOk(pr) and nodeOk(pr, n0) and n0[0] < pr.lam and
            n0[2] * n0[2] < 2 * 2 ** (2 * P) and lastNode(n0, flat)[0] == pr.lam and
            len(sums) == len(segs) and bound(n0, sums) <= S)


# --- the data ------------------------------------------------------------------------------------

def node(pr, s):
    return (s, eLo(s), eHi(s), 0 if s == pr.lam else pr.Ihi(s))


def first_node(pr):
    """The largest even `s₀ < log 2` with `e_hi(s₀)² < 2`."""
    s = int(math.log(2) * ONE) - 2 ** 20
    s -= s % 2
    while True:
        nd = node(pr, s)
        if nd[2] * nd[2] < 2 * 2 ** (2 * P):
            return nd
        s -= 2 ** 20


def grid(pr, s0, rho, hmin, hmax, far):
    """Nodes from `s₀` to `log N`: step `min(hmax, max(hmin, ρ s))`, and `4 hmax` below `L - far`."""
    out = []
    s = s0 / ONE
    L = pr.lam / ONE
    last = s0
    while True:
        h = 4 * hmax if s < L - far else min(hmax, max(hmin, rho * s))
        s += h
        if s >= L - 1e-9:
            break
        v = int(s * ONE)
        v -= v % 2
        if v <= last:
            v = last + 2
        out.append(v)
        last = v
    out.append(pr.lam)
    return out


SEG = 80   # nodes per segment (one kernel call each)


def make(k, dn, rho=0.01, hmin=0.01, hmax=1.0, far=40.0):
    pr = R.Pair(k, dn, 2, choose_J(k, dn))
    n0 = first_node(pr)
    rest = [node(pr, s) for s in grid(pr, n0[0], rho, hmin, hmax, far)]
    nseg = -(-len(rest) // SEG)
    size = -(-len(rest) // nseg)
    segs = [rest[i:i + size] for i in range(0, len(rest), size)]
    sums = []
    u = n0
    for sg in segs:
        sums.append(chordSum(u, sg))
        u = sg[-1]
    S = bound(n0, sums)
    assert checkTop(pr, n0, segs, sums, S), (k, dn)
    assert all(segOk(pr, n0, segs, sums, i) for i in range(len(segs))), (k, dn)
    return pr, n0, segs, sums, S


def fixed(d):
    return int(Decimal(d) * ONE)


def pairs(sets=range(7, 15), minlog=21):
    """The distinct pairs `(k, dn)` of the given sets with `log N ≥ minlog`, in order."""
    cert = json.load(open(CERT))
    seen = []
    for si in sets:
        st = cert['sets'][si]
        dn = fixed(st['delta'])
        for r in st['rows']:
            k = int(Decimal(r['logN']) * 4)
            key = '%s|%s' % (r['logN'], st['delta'])
            if Decimal(r['logN']) >= minlog and (k, dn) not in [(a, b) for a, b, _, _ in seen]:
                seen.append((k, dn, key, si))
    return seen


HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
"""


def lean_node(t):
    return '⟨%d, %d, %d, %d⟩' % t


def lean_cert(name, pr, n0, segs, sums, S, logN, delta, sets):
    out = ['/-- `N = e^{%s}`, `δ = %s` (%s). -/' % (logN, delta, sets),
           'def %s : Cert where' % name,
           '  pr := ⟨%d, %d, %d, %d⟩' % (pr.k, pr.dn, pr.M, pr.J),
           '  n0 := %s' % lean_node(n0),
           '  segs := [']
    for i, sg in enumerate(segs):
        body = ',\n'.join('      ' + lean_node(v) for v in sg)
        out.append('    [\n' + body + ']' + (',' if i + 1 < len(segs) else ']'))
    out.append('  sums := [%s]' % ', '.join(str(x) for x in sums))
    out.append('  S := %d' % S)
    out.append('')
    out.append('theorem %s_top : %s.checkTop = true := by decide +kernel' % (name, name))
    out.append('')
    for i in range(len(segs)):
        out.append('theorem %s_seg%d : %s.segOk %d = true := by decide +kernel' % (name, i, name, i))
        out.append('')
    out.append('/-- `max X ≤ S` for `N = e^{%s}`, `δ = %s`. -/' % (logN, delta))
    out.append('theorem %s_sound (hRS : Inputs.PsiBoundRS62) (θ : primesBelow %s.pr.N → ℝ) :' %
               (name, name))
    out.append('    modelX %s.pr.N %s.pr.δ θ ≤ fx P %s.S :=' % (name, name, name))
    out.append('  %s.sound hRS %s_top (fun i hi ↦ by' % (name, name))
    out.append('    have h : %s.segs.length = %d := rfl' % (name, len(segs)))
    out.append('    rw [h] at hi')
    out.append('    interval_cases i')
    out.append('    exacts [%s]) θ' % ', '.join('%s_seg%d' % (name, i) for i in range(len(segs))))
    return '\n'.join(out)


def write_lean(outdir):
    cert = json.load(open(CERT))
    os.makedirs(outdir, exist_ok=True)
    done = {}
    summary = {}
    prev = None
    for si in range(7, 15):
        st = cert['sets'][si]
        dn = fixed(st['delta'])
        blocks = []
        names = []
        for r in st['rows']:
            if Decimal(r['logN']) < 21:
                continue
            k = int(Decimal(r['logN']) * 4)
            if (k, dn) in done:
                names.append(done[(k, dn)])
                continue
            name = 'rs%d_%d' % (si, len(blocks))
            pr, n0, segs, sums, S = make(k, dn)
            blocks.append(lean_cert(name, pr, n0, segs, sums, S, r['logN'], st['delta'],
                                    'set %d' % si))
            done[(k, dn)] = name
            names.append(name)
            summary['%s|%s' % (r['logN'], st['delta'])] = dict(name=name, k=k, dn=dn, J=pr.J,
                                                                S=S, nodes=1 + sum(map(len, segs)))
            print('set %d logN %7s nodes %4d segs %d' % (si, r['logN'],
                                                         1 + sum(map(len, segs)), len(segs)),
                  flush=True)
        imp = 'import MertensNote.Numerics.SRS' if prev is None else \
            'import MertensNote.Numerics.SRSData.%s' % prev
        mod = 'S%02d' % si
        text = HEADER + imp + '\n\n' + DOC % dict(si=si, n=len(blocks)) + \
            '\nnamespace MertensNote.SRS.Data\n\nopen MertensNote.Fixed MertensNote.SBound\n\n' + \
            '\n\n'.join(blocks) + '\n\nend MertensNote.SRS.Data\n'
        open(os.path.join(outdir, mod + '.lean'), 'w').write(text)
        prev = mod
    json.dump(summary, open(os.path.join(outdir, 'summary.json'), 'w'), indent=0)


DOC = """/-!
# `max X ≤ S` through Rosser and Schoenfeld: the pairs of set %(si)d with `log N ≥ 21`

%(n)d certificates (`SRS.Cert`). Generated by `scripts/gen_srs.py`. Each certificate is checked by
the kernel one segment of at most 80 nodes at a time, to keep the memory of each call down; the
files import one another only so that they are checked one after the other.
-/
"""


def main():
    if len(sys.argv) >= 3 and sys.argv[1] == 'json':
        out = {}
        for k, dn, key, si in pairs():
            pr, n0, segs, sums, S = make(k, dn)
            out[key] = dict(S=S, n=1 + sum(map(len, segs)))
            print('set %d logN %7.2f nodes %4d S %.10g' % (si, k / 4, out[key]['n'], S / ONE),
                  flush=True)
        json.dump(out, open(sys.argv[2], 'w'))
    elif len(sys.argv) >= 2 and sys.argv[1] == 'lean':
        write_lean(os.path.join(ROOT, 'MertensNote', 'Numerics', 'SRSData'))
    else:
        print(__doc__)


if __name__ == '__main__':
    main()
