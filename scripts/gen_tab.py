#!/usr/bin/env python3
"""Certificates with the table of primes (`TabChecks.lean`, `STab.lean`) for the pairs of set 6 of the
small certificate (`cert_small.json`), and `S` for the four pairs of set 7 with `log N < 21`.

Writes `MertensNote/Numerics/TabData/`:
- `Points.lean`: `log p` for the primes below 1000 and `y^{-1/2}` for their powers below `max M`;
- `S6_j.lean`, `S7_j.lean` (`S ≥ max X`): `SMid.CertM` checked by `CertM.checkT` (the bins from the
  table, the last one from the sieve) when `M - 1 ≤ 2·10^7`, else `STab.CertMT` (the bins of the table
  up to `2·10^7`, and Lemma 3.4 (iii) beyond);
- for set 6: `Sig6_j.lean` (`σ̃`, `SigBound.SigCert` checked by `SigCert.checkT`), `G6_j.lean`
  (`G(λ)` for the primes below 1000, `GModel.GCert`, with the nodes of `GMData/Tab.lean`) and
  `T6_j.lean` (the primes `p ≥ 1000` in `G(λ)`, `GTail.TailCert` checked by `TailCert.checkT`).

The numbers are computed by the transcriptions of the Lean functions (`sbound_ref.py`, `mgf_ref.py`,
`gen_srs.py`); nothing here is trusted: the kernel recomputes and checks everything. Each file
imports the previous one, so that they are checked one after the other.

Usage: python3 scripts/gen_tab.py [--check-only]
"""
import json
import math
import os
import sys
from decimal import Decimal
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sbound_ref as R  # noqa: E402
import gen_sbound as GS  # noqa: E402
import gen_gmodel as GG  # noqa: E402
import gen_smid as SM  # noqa: E402
import gen_sigma as SG  # noqa: E402
import gen_srs as SRS  # noqa: E402
import mgf_ref as G  # noqa: E402

P = 64
SC = 2 ** P
P0 = 1000
YT = 20_000_000
ROOT = os.path.dirname(HERE)
CERT = os.environ.get('MRH_CERT', '/home/claude/mrhwork/merged/cert_small.json')
OUTDIR = os.path.join(ROOT, 'MertensNote', 'Numerics', 'TabData')
TABLE = os.path.join(ROOT, 'MertensNote', 'Numerics', 'PrimeTable', 'table.json')
HEADER = GS.HEADER
BCOUNT = 120                 # bins of the table per kernel call
SEGN = 80                    # nodes per segment of the tail
TSTEP = 0.01                 # step of the nodes of the tail (in log y)
# the kernel's memory for the primes of a `GCert` in one call, in GB (as `gen_modelm.py`)
KMEM_H, KMEM_K, KMEM = 0.005, 5.3e-5, 0.9


def lean_pt(pt):
    return '⟨%d, %d, %d, %d, %d⟩' % pt


def lean_bins(bins):
    return ',\n'.join('  ⟨%d, %d, %s, %d, %d, %d, %d⟩' % (A, fA, lean_pt(pt), fB, cnt, s, ch)
                      for (A, fA, pt, fB, cnt, s, ch) in bins)


def lean_node(t):
    return '⟨%d, %d, %d, %d⟩' % t


def chunks_by(items, size_of, limit, maxn=None):
    """sizes of consecutive chunks of total size at most `limit` (at least one item each)"""
    out, cur, w = [], 0, 0
    for it in items:
        s = size_of(it)
        if cur and (w + s > limit or (maxn and cur >= maxn)):
            out.append(cur)
            cur, w = 0, 0
        cur += 1
        w += s
    if cur:
        out.append(cur)
    return out


def chunked(prefix, lst, okexpr, sizes, names):
    """theorems `{prefix}{i}` for the chunks of `lst` and `{prefix}End`; returns (text, the chain)"""
    out, d = '', 0
    for ci, c in enumerate(sizes):
        out += '\ntheorem %s%d : ((%s.drop %d).take %d).all %s = true := by\n  decide +kernel\n' % (
            prefix, ci, lst, d, c, okexpr)
        d += c
    out += '\ntheorem %sEnd : (%s.drop %d).all %s = true := by decide +kernel\n' % (prefix, lst, d, okexpr)
    chain, d2 = '%sEnd' % prefix, d
    for ci in reversed(range(len(sizes))):
        d2 -= sizes[ci]
        chain = '(SBound.all_drop_step _ _ %d %d %s%d %s)' % (d2, sizes[ci], prefix, ci, chain)
    return out, chain


def bin_chunks(bins, table_ends):
    """one chunk per sieved bin, the bins of the table by `BCOUNT`"""
    out, cur = [], 0
    for b in bins:
        if (b[0], b[2][0]) in table_ends:
            cur += 1
            if cur == BCOUNT:
                out.append(cur)
                cur = 0
        else:
            if cur:
                out.append(cur)
                cur = 0
            out.append(1)
    if cur:
        out.append(cur)
    return out


# --- the pairs -----------------------------------------------------------------------------------

def the_pairs(cert):
    out = []
    for si in (6, 7):
        st = cert['sets'][si]
        for j, r in enumerate(st['rows']):
            if si == 7 and Decimal(r['logN']) >= 21:
                continue
            k = int(Fr(r['logN']) * 4)
            dn = int(Fr(st['delta']) * SC)
            m = cert['model']['%s|%s' % (r['logN'], st['delta'])]
            lams = sorted((int(Fr(l) * SC) for l in m['logG']), key=lambda z: (abs(z), z))
            out.append(dict(set=si, row=j, k=k, dn=dn, logN=r['logN'], delta=st['delta'], lams=lams,
                            M=GS.ceilN(k), J=GS.choose_J(k, dn), name='%d_%d' % (si, j)))
    return out


# --- S -------------------------------------------------------------------------------------------

def smalls_of(pr, rp, primes):
    out = []
    for (p, h, meth) in GS.methods(pr, primes):
        ll, lh = GS.log_bounds(p)
        rs = [GS.isq_bounds(p ** j) for j in range(1, h + 1)]
        pc = R.PrimeCert(rp, p, ll, lh, h, rs, meth, 0)
        if meth == 3:
            z = pc.nodeMax()
            pc.Mn = 0 if z <= 0 else (z + 2 ** R.Q - 1) // 2 ** R.Q
        assert pc.ok(), (pr['logN'], p)
        out.append((p, h, meth, pc.Mn, pc.bound(), ll))
    return out


def first_node(rp):
    """the largest even `s₀ < log Y` with `e_hi(s₀)² ≤ Y 2^128`"""
    s = int(math.log(YT) * SC) - 2 ** 20
    s -= s % 2
    while True:
        nd = SRS.node(rp, s)
        if nd[2] * nd[2] <= YT * 2 ** (2 * P):
            return nd
        s -= 2 ** 20


def tail_nodes(rp, n0):
    out, last = [], n0[0]
    s = n0[0] / SC
    while True:
        s += TSTEP
        if s >= rp.lam / SC - 1e-9:
            break
        v = int(s * SC)
        v -= v % 2
        if v <= last:
            v = last + 2
        out.append(v)
        last = v
    out.append(rp.lam)
    rest = [SRS.node(rp, v) for v in out]
    nseg = -(-len(rest) // SEGN)
    size = -(-len(rest) // nseg)
    segs = [rest[i:i + size] for i in range(0, len(rest), size)]
    sums, u = [], n0
    for sg in segs:
        sums.append(SRS.chordSum(u, sg))
        u = sg[-1]
    assert all(SRS.segOk(rp, n0, segs, sums, i) for i in range(len(segs)))
    return segs, sums


def compute_S(pr, primes, isprime, table):
    """`CertM` (`kind` 'M', for `M ≤ 1000`) or `CertT` (`kind` 'T', with a tail beyond `2·10^7` when
    `M - 1 > 2·10^7`)"""
    rp = R.Pair(pr['k'], pr['dn'], pr['M'], pr['J'])
    assert rp.ok()
    M = pr['M']
    smalls = smalls_of(pr, rp, primes)
    if M <= P0:
        sm5, a0, fA0, bins, sq, S = SM.compute_pair(pr, primes, isprime)
        assert [e[:5] for e in smalls] == sm5 and not bins and not sq
        return dict(kind='M', smalls=smalls, a0=a0, fA0=fA0, bins=[], sq=[], S=S, tail=None)
    if M - 1 <= YT:
        sm5, a0, fA0, bins, sq, S = SM.compute_pair(pr, primes, isprime)
        assert [e[:5] for e in smalls] == sm5
        sqf = [(pt, SM.fL(rp, pt)) for pt in sq]
        return dict(kind='T', smalls=smalls, a0=a0, fA0=fA0, bins=bins, sq=sqf, S=S, tail=None)
    a0 = GG.pt_wide(P0 - 1)
    assert R.ptOk(rp, a0)
    fA0 = R.fH(rp, a0)
    A, fA, bins = P0 - 1, fA0, []
    for (A_, B, cnt, s) in table:
        assert A_ == A
        pt = GG.pt_wide(B)
        assert R.ptOk(rp, pt)
        fB = R.fH(rp, pt)
        bins.append((A, fA, pt, fB, cnt, s, R.chordHi(cnt, s, A, B, fA, fB)))
        A, fA = B, fB
    assert A == YT
    pY = bins[-1][2]
    sq = [GG.pt_wide(p * p) for p in GS.primes_below(math.isqrt(M) + 1) if p >= P0 and p * p < M]
    assert all(R.ptOk(rp, pt) for pt in sq)
    sqf = [(pt, SM.fL(rp, pt)) for pt in sq]
    thl = sum(e[5] for e in smalls)
    llA = a0[1]
    for b in bins:
        thl += b[4] * llA
        llA = b[2][1]
    n0 = first_node(rp)
    assert SRS.nodeOk(rp, n0) and SRS.lamOk(rp)
    segs, sums = tail_nodes(rp, n0)
    tailB = (R.mulHi(SRS.C0H, sum(sums)) +
             R.mulHi(R.natsub(YT * SRS.C0H, thl), R.mulHi(pY[4], rp.Ihi(pY[1]))))
    st = sum(e[4] for e in smalls)
    cs = sum(b[6] for b in bins)
    sl = sum(f for _, f in sqf)
    S = max(0, (2 * (st + (cs + tailB)) - sl + 1) // 2)
    assert 2 * (st + (cs + tailB)) <= 2 * S + sl
    return dict(kind='T', smalls=smalls, a0=a0, fA0=fA0, bins=bins, sq=sqf, S=S,
                tail=dict(pY=pY, n0=n0, segs=segs, sums=sums, tailB=tailB, thl=thl))


SQCHUNK = 40                 # points `p²` per kernel call


def write_S(nm, prev, pr, d, table_ends):
    sm = ',\n'.join('  (%d, %d, %d, %d, %d)' % e[:5] for e in d['smalls'])
    a0s = lean_pt(d['a0']) if d['a0'] else '⟨0, 0, 0, 0, 0⟩'
    tl = d['tail']
    head = HEADER + """import MertensNote.Numerics.TabData.%s

/-!
# `S ≥ max X` for `N = e^{%s}`, `δ = %s` (set %d)

Generated by `scripts/gen_tab.py`; checked by the kernel in chunks.%s
-/

-- one kernel check at a time
set_option Elab.async false

namespace MertensNote.SBound.TData

/-- `N = e^{k/4}`, `δ = dn/2^64`, `M = ⌈N⌉₊`, `J` terms of (2.3). -/
def pair%s : Pair := { k := %d, dn := %d, M := %d, J := %d }

/-- The primes below `min(1000, M)`: `(p, h, method, node bound, bound)`. -/
def smalls%s : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
%s]
""" % (prev, pr['logN'], pr['delta'], pr['set'],
       '' if tl is None else ' The primes `p > 2·10^7` by Lemma 3.4 (iii).',
       nm, pr['k'], pr['dn'], pr['M'], pr['J'], nm, sm)
    ssz, cur = [], 0
    for e in d['smalls']:
        if e[2] == 3:
            if cur:
                ssz.append(cur)
                cur = 0
            ssz.append(1)
        else:
            cur += 1
            if cur == 32:
                ssz.append(cur)
                cur = 0
    if cur:
        ssz.append(cur)
    if d['kind'] == 'M':
        txt = head + """
/-- The certificate (no prime `p ≥ 1000`). -/
def cert%s : CertM :=
  { pr := pair%s, smalls := smalls%s.map mkPrime, a0 := ⟨0, 0, 0, 0, 0⟩, fA0 := 0, bins := [],
    sq := [], S := %d }

theorem cert%s_pr : cert%s.pr.ok = true := by decide +kernel

theorem cert%s_list : cert%s.checkList = true := by decide +kernel

theorem cert%s_rest : cert%s.checkRest = true := by decide +kernel
""" % (nm, nm, nm, d['S'], nm, nm, nm, nm, nm, nm)
        t1, chs = chunked('cert%s_s' % nm, 'cert%s.smalls' % nm, '(·.okB cert%s.pr)' % nm, ssz, None)
        txt += t1 + """
theorem cert%s_check : cert%s.check = true := by
  have hs := %s
  rw [List.drop_zero] at hs
  rw [CertM.check, cert%s_pr, cert%s_list, cert%s_rest, hs]
  rfl

/-- `max X ≤ S` for this pair. -/
theorem sBound%s (_hRS : Inputs.PsiBoundRS62) (θ : primesBelow cert%s.pr.N → ℝ) :
    modelX cert%s.pr.N cert%s.pr.δ θ ≤ Fixed.fx P cert%s.S :=
  cert%s.sound cert%s_check θ

end MertensNote.SBound.TData
""" % (nm, nm, chs, nm, nm, nm, nm, nm, nm, nm, nm, nm, nm)
        return txt
    sqs = ',\n'.join('  (%s, %d)' % (lean_pt(pt), f) for pt, f in d['sq'])
    if tl is None:
        tail_fields = 'pY := ⟨0, 0, 0, 0, 0⟩, n0 := ⟨0, 0, 0, 0⟩, segs := [], sums := []'
        nseg = 0
    else:
        sgs = ',\n'.join('    [\n' + ',\n'.join('      ' + lean_node(v) for v in sg) + ']' for sg in tl['segs'])
        tail_fields = 'pY := %s, n0 := %s,\n    segs := [\n%s],\n    sums := [%s]' % (
            lean_pt(tl['pY']), lean_node(tl['n0']), sgs, ', '.join(str(x) for x in tl['sums']))
        nseg = len(tl['segs'])
    txt = head + """
set_option maxRecDepth 100000 in
/-- The bins `(A, B]`: `⟨A, f_A, point B, f_B, number, sum, chord bound⟩`. -/
def bins%s : List BinCert := [%s]

set_option maxRecDepth 100000 in
/-- The points `p²`, `1000 ≤ p` prime, `p² < M`, with lower bounds for `f(p²)`. -/
def sq%s : List (Pt × ℕ) := [%s]

set_option maxRecDepth 100000 in
/-- The certificate. -/
def cert%s : CertT :=
  { pr := pair%s, smalls := smalls%s.map mkPrime, a0 := %s, fA0 := %d, bins := bins%s,
    sq := sq%s, %s,
    S := %d }

theorem cert%s_pr : cert%s.pr.ok = true := by decide +kernel

theorem cert%s_list : cert%s.base.checkList = true := by decide +kernel

theorem cert%s_rest : cert%s.checkRest = true := by decide +kernel
""" % (nm, ('\n' + lean_bins(d['bins'])) if d['bins'] else '', nm, ('\n' + sqs) if sqs else '',
       nm, nm, nm, a0s, d['fA0'], nm, nm, tail_fields, d['S'], nm, nm, nm, nm, nm, nm)
    for i in range(nseg):
        txt += '\ntheorem cert%s_seg%d : cert%s.segOk %d = true := by decide +kernel\n' % (nm, i, nm, i)
    bsz = bin_chunks(d['bins'], table_ends)
    qsz = [min(SQCHUNK, len(d['sq']) - i) for i in range(0, len(d['sq']), SQCHUNK)]
    t1, chs = chunked('cert%s_s' % nm, 'cert%s.smalls' % nm, '(·.okB cert%s.pr)' % nm, ssz, None)
    t2, chb = chunked('cert%s_b' % nm, 'cert%s.bins' % nm, '(·.okST cert%s.pr cert%s.base.ds)' % (nm, nm),
                      bsz, None)
    t3, chq = chunked('cert%s_q' % nm, 'cert%s.sq' % nm, '(CertT.sqOk cert%s.pr)' % nm, qsz, None)
    if nseg:
        segp = ('(fun i hi ↦ by\n    have h : cert%s.segs.length = %d := rfl\n    rw [h] at hi\n'
                '    interval_cases i\n    exacts [%s])' % (nm, nseg, ', '.join(
                    'cert%s_seg%d' % (nm, i) for i in range(nseg))))
    else:
        segp = '(fun i hi ↦ absurd hi (Nat.not_lt_zero i))'
    txt += t1 + t2 + t3 + """
theorem cert%s_check : cert%s.check = true := by
  have hs := %s
  have hb := %s
  have hq := %s
  rw [List.drop_zero] at hs hb hq
  rw [CertT.check, cert%s_pr, cert%s_list, cert%s_rest, hs, hb, hq]
  rfl

/-- `max X ≤ S` for this pair. -/
theorem sBound%s (hRS : Inputs.PsiBoundRS62) (θ : primesBelow cert%s.pr.N → ℝ) :
    modelX cert%s.pr.N cert%s.pr.δ θ ≤ Fixed.fx P cert%s.S :=
  cert%s.sound hRS cert%s_check %s θ

end MertensNote.SBound.TData
""" % (nm, nm, chs, chb, chq, nm, nm, nm, nm, nm, nm, nm, nm, nm, nm, segp)
    return txt


# --- σ̃ -------------------------------------------------------------------------------------------

def write_sig(nm, prev, pr, d, table_ends, kind):
    a0, gA0, bins, sq, V, t = d
    sqref = 'sq%s.map (·.1)' % nm if kind == 'T' else '[]'
    a0s = lean_pt(a0) if a0 else '⟨0, 0, 0, 0, 0⟩'
    txt = HEADER + """import MertensNote.Numerics.TabData.%s

/-!
# `σ̃` for `N = e^{%s}`, `δ = %s` (set %d)

Generated by `scripts/gen_tab.py`; checked by the kernel in chunks. The pair, the primes below `1000`
and the points `p²` are those of `S%s.lean`.
-/

-- one kernel check at a time
set_option Elab.async false

namespace MertensNote.SBound.TData

set_option maxRecDepth 100000 in
/-- The bins `(A, B]` of `g`: `⟨A, g_A, point B, g_B, number, sum, chord bound⟩`. -/
def gbins%s : List BinCert := [%s]

/-- The certificate. -/
def sig%s : SigCert :=
  { pr := pair%s, smalls := smalls%s.map mkPrime, a0 := %s, gA0 := %d, bins := gbins%s,
    sq := %s, V := [%s],
    t := [%s] }

theorem sig%s_pr : sig%s.pr.ok = true := cert%s_pr

theorem sig%s_smalls : sig%s.smalls.all (·.sigOk sig%s.pr) = true := by decide +kernel

theorem sig%s_rest : sig%s.checkRest = true := by decide +kernel
""" % (prev, pr['logN'], pr['delta'], pr['set'], nm, nm, ('\n' + lean_bins(bins)) if bins else '',
       nm, nm, nm, a0s, gA0, nm, sqref, ', '.join(str(v) for v in V), ', '.join(str(x) for x in t),
       nm, nm, nm, nm, nm, nm, nm, nm)
    bsz = bin_chunks(bins, table_ends)
    t2, chb = chunked('sig%s_b' % nm, 'sig%s.bins' % nm, '(·.okGT sig%s.pr sig%s.ds)' % (nm, nm), bsz, None)
    txt += t2 + """
theorem sig%s_check : sig%s.checkT = true := by
  have hb := %s
  rw [List.drop_zero] at hb
  rw [SigCert.checkT, sig%s_pr, sig%s_smalls, sig%s_rest, hb, Bool.or_true]
  rfl

/-- `σ̃ ≤ ∑_j t_j` for this pair. -/
theorem sigBound%s : modelSigma sig%s.pr.N sig%s.pr.δ ≤ Fixed.fx P sig%s.t.sum :=
  sig%s.sound (SigCert.check_of_checkT sig%s_check)

end MertensNote.SBound.TData
""" % (nm, nm, chb, nm, nm, nm, nm, nm, nm, nm, nm, nm)
    return txt


# --- G -------------------------------------------------------------------------------------------

def gcost(d):
    return KMEM_H * 2 * len(d['cs']) + KMEM_K * (2 ** (d['k'] - 1) + 1) * d['K']


def write_G(nm, prev, pr, res, extra_import=''):
    gtxt = ',\n'.join(GG.lean_gprime(d) for d in res['gs'])
    txt = HEADER + """import MertensNote.Numerics.TabData.%s%s

/-!
# `G(λ)` for the primes below `1000`, `N = e^{%s}`, `δ = %s` (set %d)

Generated by `scripts/gen_tab.py`; checked by the kernel in chunks.
-/

-- one kernel check at a time
set_option Elab.async false

namespace MertensNote.MGF.TData

open MertensNote.MGF.Data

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
""" % (prev, extra_import, pr['logN'], pr['delta'], pr['set'], nm, pr['k'], pr['dn'], res['M'], res['J'],
       GG.lean_list(pr['lams'], lambda z: '(%d : ℤ)' % z), gtxt, GG.lean_list(res['Gs'], str),
       nm, nm, nm, nm, nm, nm)
    sizes = chunks_by(res['gs'], gcost, KMEM)
    t, ch = chunked('g%s_c' % nm, 'g%s.gs' % nm, '(·.ok g%s.pr g%s.lams nodeXs nodeDs)' % (nm, nm), sizes, None)
    txt += t + """
theorem g%s_check : g%s.check nodeXs nodeDs = true := by
  have hs := %s
  rw [List.drop_zero] at hs
  rw [GCert.check, g%s_pr, g%s_list, hs, g%s_prod]
  rfl

end MertensNote.MGF.TData
""" % (nm, nm, ch, nm, nm, nm)
    return txt


def write_T(nm, prev, pr, tl, table_ends):
    sq = ', '.join(lean_pt(pt) for pt in tl['sq'])
    txt = HEADER + """import MertensNote.Numerics.TabData.%s

/-!
# The primes `p ≥ 1000` in `G(λ)` for `N = e^{%s}`, `δ = %s` (set %d)

Generated by `scripts/gen_tab.py`; checked by the kernel in chunks.
-/

-- one kernel check at a time
set_option Elab.async false

namespace MertensNote.MGF.TData

set_option maxRecDepth 100000 in
/-- The certificate. -/
def t%s : TailCert :=
  { a0 := %s, fA0 := %d,
    bins := [%s],
    sq := [%s],
    V1 := %d, V2 := %d, t1 := %d, t2 := %d }

theorem t%s_rest : t%s.checkRest g%s.pr = true := by decide +kernel
""" % (prev, pr['logN'], pr['delta'], pr['set'], nm, lean_pt(tl['a0']), tl['fA0'],
       ('\n' + lean_bins(tl['bins'])) if tl['bins'] else '', sq, tl['V1'], tl['V2'], tl['t1'], tl['t2'],
       nm, nm, nm)
    if not tl['bins']:
        return txt + """
theorem t%s_check : t%s.checkT g%s.pr = true := by
  rw [TailCert.checkT, t%s_rest]
  decide +kernel

end MertensNote.MGF.TData
""" % (nm, nm, nm, nm)
    bsz = bin_chunks(tl['bins'], table_ends)
    t, ch = chunked('t%s_b' % nm, 't%s.bins' % nm, '(·.okT g%s.pr (TailCert.ds g%s.pr))' % (nm, nm), bsz, None)
    return txt + t + """
theorem t%s_check : t%s.checkT g%s.pr = true := by
  have hb := %s
  rw [List.drop_zero] at hb
  rw [TailCert.checkT, t%s_rest, TailCert.binsOkT, hb, Bool.or_true]
  rfl

end MertensNote.MGF.TData
""" % (nm, nm, nm, ch, nm)


# --- main ----------------------------------------------------------------------------------------

def main():
    cert = json.load(open(CERT))
    table = json.load(open(TABLE))
    assert [b[0] for b in table[1:]] == [b[1] for b in table[:-1]] and table[-1][1] == YT
    table_ends = {(b[0], b[1]) for b in table}
    pairs = the_pairs(cert)
    maxM = max(pr['M'] for pr in pairs)
    sieveM = max(pr['M'] for pr in pairs if pr['M'] - 1 <= YT)
    primes = GS.primes_below(P0)
    isprime = bytearray(sieveM + 1)
    for p in GS.primes_below(sieveM + 1):
        isprime[p] = 1
    files = []
    summary = {}
    # S
    prev = 'Points'
    Sres = {}
    for pr in pairs:
        d = compute_S(pr, primes, isprime, table)
        Sres[pr['name']] = d
        sstar = Fr(cert['model']['%s|%s' % (pr['logN'], pr['delta'])]['Sstar'])
        print('S%s logN=%-6s M=%9d bins=%3d sq=%4d %s S/S* - 1 = %+.2e' % (
            pr['name'], pr['logN'], pr['M'], len(d['bins']), len(d['sq']),
            'tail' if d['tail'] else '    ', float(Fr(d['S'], SC) / sstar - 1)), flush=True)
        files.append(('S' + pr['name'], write_S(pr['name'], prev, pr, d, table_ends)))
        prev = 'S' + pr['name']
        summary[pr['name']] = dict(set=pr['set'], row=pr['row'], logN=pr['logN'], delta=pr['delta'],
                                   k=pr['k'], dn=pr['dn'], M=pr['M'], J=pr['J'], S=d['S'])
    # σ̃, G and the tails for set 6
    tab = G.cos_tab(GG.KMAX - 2)
    svs = {k: G.sin_of(tab[k - 2]) for k in range(2, GG.KMAX + 1)}
    nodes = GG.node_tables(tab, svs, GG.KMAX)
    import stage1_model as SM1
    for pr in pairs:
        if pr['set'] != 6:
            continue
        nm = pr['name']
        sg = SG.compute_pair(pr, primes, isprime)
        files.append(('Sig' + nm, write_sig(nm, prev, pr, sg, table_ends, Sres[nm]['kind'])))
        prev = 'Sig' + nm
        res = GG.compute(pr, tab, svs, nodes)
        tl = GG.compute_tail(pr, res)
        gfin = {z: SM1.gfin(res['Gs'][t], z, tl['t1'] + tl['t2']) for t, z in enumerate(pr['lams'])}
        first_g = not any(f[0].startswith('G') for f in files)
        files.append(('G' + nm, write_G(nm, prev, pr, res,
                                        '\nimport MertensNote.Numerics.GMData.Tab' if first_g else '')))
        prev = 'G' + nm
        files.append(('T' + nm, write_T(nm, prev, pr, tl, table_ends)))
        prev = 'T' + nm
        summary[nm].update(sig=sum(sg[5]), G={str(z): g for z, g in gfin.items()})
        print('set 6 logN=%-6s sigma %.6f, G: %s' % (pr['logN'], sum(sg[5]) / SC, ', '.join(
            '%.4f' % math.log(g / SC) for g in gfin.values())), flush=True)
    if '--check-only' in sys.argv:
        return
    os.makedirs(OUTDIR, exist_ok=True)
    SM.OUTDIR = OUTDIR
    SM.write_points(primes, maxM)
    pts = os.path.join(OUTDIR, 'Points.lean')
    s = open(pts).read()
    s = s.replace('import MertensNote.Numerics.SMid', 'import MertensNote.Numerics.STab')
    s = s.replace('namespace MertensNote.SBound.MData', 'namespace MertensNote.SBound.TData')
    s = s.replace('end MertensNote.SBound.MData', 'end MertensNote.SBound.TData')
    s = s.replace('Generated by `scripts/gen_smid.py`', 'Generated by `scripts/gen_tab.py`')
    s = s.replace('of the pairs of the small certificate', 'of the pairs of `TabData/`')
    open(pts, 'w').write(s)
    for name, txt in files:
        open(os.path.join(OUTDIR, name + '.lean'), 'w').write(txt)
    json.dump(summary, open(os.path.join(OUTDIR, 'summary.json'), 'w'), indent=1)
    print('wrote', len(files) + 1, 'files; last', prev)


if __name__ == '__main__':
    main()
