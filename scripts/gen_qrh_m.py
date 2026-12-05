#!/usr/bin/env python3
"""Certificates for sigma~* (SigQ) and G*(lambda) (GItemQ) for the pairs of the QRH certificate
(MertensNote/QRH/Num/SigQ.lean, GQ.lean). Not trusted: the kernel checks them."""
import os as _os, sys as _sys
HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, HERE)
import sys, os, json, math, time
from qrh_gen2 import *
import qrh_ref as Q
import gen_qrh_s as GS
import gen_modelm as GM
import mgf_ref as G
import gbound_ref as GB

ROOT = GS.ROOT
HALF = lambda x: (x + 1) // 2
Q54 = (TWO_P + 5622) // 5623
K211 = (211 ** 2 * TWO_P + (210 ** 2 - 1)) // 210 ** 2

def isqrt_up(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1

def powHiP(x, n):
    return Q.powHi(x, n)

def bnds(sp):
    """SigQ.lean: SQ.bnds (bWalk)"""
    th4 = powHiP(sp.th, 4)
    rH = sp.rH()
    R = mulHi(mulHi(rH, rH), th4)
    T = mulHi(sp.lh, mulHi(sp.IsH, rH))
    S = th4
    U = mulHi(mulHi(T, T), th4)
    out = []
    as_ = list(sp.as_)
    for j in range(sp.h):
        if as_:
            a = as_[0][1]
            out.append((a, mulHi(mulHi(a, a), S)))
            as_ = as_[1:]
        else:
            out.append((T, U))
        T = mulHi(T, rH); S = mulHi(S, th4); U = mulHi(U, R)
    return out

def colsum(L):
    n = max((len(l) for l in L), default=0)
    return [sum(l[i] if i < len(l) else 0 for l in L) for i in range(n)]

def r108(e): return divHi(ONE, Q.powLo(e.tl, 10))
def r148(e): return divHi(ONE, Q.powLo(e.tl, 14))

def WbVb(c):
    if c.m0 < 1000: return 0, 0
    Ye, IY = c.es[-1]
    if c.up[0] == 'part':
        e = c.up[2]; nb = sum(c.gs); cnt = Q.TABLE[nb][2]
        upW = cnt * mulHi(mulHi(e.fac(), e.fac()), mulHi(Ye.HH(IY), Ye.HH(IY)))
        upV = cnt * mulHi(mulHi(e.fac(), e.fac()), mulHi(Ye.FH(IY), Ye.FH(IY)))
    else:
        ns = c.up[1]
        D = natsub(mulHi(C0H, Ye.y * TWO_P), c.thetaLo)
        upW = mulHi(C0H, Q.tailG(ns)) + mulHi(D, mulHi(Ye.lh, mulHi(mulHi(IY, IY), r108(Ye))))
        upV = mulHi(C0H, Q.tailV(ns)) + mulHi(D, mulHi(Ye.lh, mulHi(mulHi(IY, IY), r148(Ye))))
    return c.walkG + upW, c.walkV + upV

def geoL(q, n, x):
    out = []
    for _ in range(n):
        out.append(x); x = mulHi(x, q)
    return out

def bigList(W, q, n):
    return [] if n == 0 else [W] + geoL(q, n - 1, 4 * mulHi(W, q))

def sig_ts(c, Wb):
    n = max(sp.h for sp in c.sm)
    W = colsum([[u for _, u in bnds(sp)] for sp in c.sm])
    B = bigList(Wb, Q54, n)
    ts = []
    for i in range(n):
        Wi = W[i] if i < len(W) else 0
        ts.append(isqrt_up((HALF(Wi) + HALF(B[i])) * ONE))
    return ts

def sumHi(cs): return sum(a[1] for a in cs)

def gprime(sp, lams):
    """(K, k, Bs) by moments for the prime, or None"""
    cs = list(sp.as_)
    lm = max(abs(z) for z in lams)
    sA = sumHi(cs)
    if lm * sA > GM.X0 * ONE * ONE:
        return None
    Kk = G.choose_mom(sA, len(cs), lm, GM.TOL, GM.KMAX)
    if Kk is None: return None
    K, k = Kk
    if GM.mem_bits(K, len(cs), k) > GM.MEM: return None
    xs, D = GM.NODES[k]
    bs, D2 = G.g_mom(cs, K, k, GM.TAB, GM.SVS[k], lams, D)
    assert D2 == D and G.gOkM(cs, K, k, D, GM.TAB, GM.SVS[k], list(zip(lams, bs)))
    # use the moments only if they beat the crude bound for every lambda
    sup = sA + sp.eps()
    for z, b in zip(lams, bs):
        if b <= 0: return None
        lb = math.log(b / ONE) + abs(z) / ONE * sp.eps() / ONE
        if lb >= abs(z) / ONE * sup / ONE: return None
    return (K, k, bs)

def pool_P1(c):
    """the least small prime with h = 1 (all larger ones have h = 1 too), or 1000"""
    h1 = [sp.p for sp in c.sm if sp.h == 1]
    P1 = min(h1) if h1 else 1000
    assert all(sp.p < P1 or sp.h == 1 for sp in c.sm)
    return P1

def poolV(c, P1):
    return sum(mulHi(sumHi(sp.as_) + sp.eps(), sumHi(sp.as_) + sp.eps()) for sp in c.sm if sp.p >= P1)

def make_g(c, lams, Vb):
    P1 = pool_P1(c)
    gs = [gprime(sp, lams) if sp.p < P1 else None for sp in c.sm]
    tau = isqrt_up(mulHi(HALF(Vb + poolV(c, P1)), K211) * ONE)
    # GQ.lean: supT: for λ > 0 the primes without moments count with B (max Y*_p ≤ B), else with sup
    Spos = sum(sp.eps() if g is not None else sp.B for sp, g in zip(c.sm, gs) if sp.p < P1)
    Sneg = sum(sp.eps() if g is not None else sumHi(sp.as_) + sp.eps()
               for sp, g in zip(c.sm, gs) if sp.p < P1)
    lgAs, lgs = [], []
    for t, z in enumerate(lams):
        L = abs(z)
        S = Spos if z > 0 else Sneg
        pm = ONE
        for sp, g in reversed(list(zip(c.sm, gs))):
            if g is not None and sp.p < P1: pm = mulHi(max(g[2][t], 0), pm)
        lgA = GM.log_up_exp(pm)
        lgAs.append(lgA)
        lgs.append(lgA + mulHi(L, S) + HALF(mulHi(mulHi(L, L), mulHi(tau, tau))))
    return dict(lams=lams, P1=P1, gs=gs, tau=tau, lgAs=lgAs, lgs=lgs)

def lean_g(gn, sn, g, lamstr, budget=1.0):
    def og(x):
        return 'none' if x is None else 'some ⟨%d, %d, [%s]⟩' % (x[0], x[1], ', '.join('(%d : ℤ)' % v for v in x[2]))
    out = ['def %s : GItemQ where' % gn,
           '  lams := %s' % lamstr,
           '  P1 := %d' % g['P1'],
           '  gs := [\n%s]' % ',\n'.join('    ' + og(x) for x in g['gs']),
           '  tau := %d' % g['tau'],
           '  lgAs := [%s]' % ', '.join('(%d : ℤ)' % v for v in g['lgAs']),
           '  lgs := [%s]\n' % ', '.join('(%d : ℤ)' % v for v in g['lgs']),
           'theorem %s_top : %s.okTop %s = true := by decide +kernel\n' % (gn, gn, sn)]
    chunks, cur, w = [], 0, 0.0
    for i, x in enumerate(g['gs']):
        wi = 0 if x is None else GM.KMEM_K * (2 ** (x[1] - 1) + 1) * x[0] * max(1, len(g['lams']) // 2)
        if cur > 0 and w + wi > budget:
            chunks.append((i - cur, cur)); cur, w = 0, 0.0
        cur += 1; w += wi
    chunks.append((len(g['gs']) - cur, cur))
    f = 'primeOkQ %s.lams' % gn
    zl = '(%s.sm.zip %s.gs)' % (sn, gn)
    for i, (a, n) in enumerate(chunks):
        out.append('theorem %s_p%d : ((%s.drop %d).take %d).all (%s) = true := by decide +kernel\n' % (gn, i, zl, a, n, f))
    end = chunks[-1][0] + chunks[-1][1]
    out.append('theorem %s_pEnd : (%s.drop %d).all (%s) = true := by decide +kernel\n' % (gn, zl, end, f))
    nest = '%s_pEnd' % gn
    for i in reversed(range(len(chunks))):
        a, n = chunks[i]
        nest = '(SBound.all_drop_step _ _ %d %d %s_p%d\n    %s)' % (a, n, gn, i, nest)
    out.append('theorem %s_primes : %s.okPrimes %s = true := by\n  have hs := %s\n  rw [List.drop_zero] at hs\n  exact hs\n' % (gn, gn, sn, nest))
    return '\n'.join(out)

def lam_index():
    lams = {}
    for f in ['qcert_seg0.jsonl', 'qcert_seg1.jsonl', 'qcert_seg2.jsonl']:
        for line in open(_os.path.join(HERE, 'qrh_cert', f)):
            r = json.loads(line)
            for x in r['rows']:
                key = (r['d'], x[2])
                lams.setdefault(key, set())
                if x[3] and x[3] > 0:
                    lams[key].add(x[5])
    return lams

def lamn_of(lam):
    return int(round(lam * TWO_P))

def write_pair(d, L, seg, di, lamset):
    c = make_scert2(d, L, eps=1e-6, step=1, ycap=1e7, hnode=0.25 if L <= 60 else 0.5)
    k = c.k
    sn = 's%d_%d' % (di, k)
    if not lamset:
        return None
    pre, imp = [], ''
    if c.m0 < 1000:
        # SCertQ.bigOk asks for an end of the bins, which a certificate without primes p >= 1000 lacks
        pre = ['/-- `%s` has no prime `p ≥ 1000`, hence no end of the bins for `SCertQ.bigOk`; we give\n'
               'it one (`MertensNote/QRH/Num/NoBigQ.lean`). -/\n'
               'def %sb : SCertQ := %s.withEs SCertQ.oneEs\n' % (sn, sn, sn),
               'theorem %sb_ok : %sb.check = true := SCertQ.check_withEs (by decide) rfl %s_ok _\n' % (sn, sn, sn)]
        sn = sn + 'b'
        imp = 'import MertensNote.QRH.Num.NoBigQ\n'
    Wb, Vb = WbVb(c)
    ts = sig_ts(c, Wb)
    g1 = make_g(c, [ONE, -ONE], Vb)
    lamns = sorted(lamn_of(x) for x in lamset)
    lams = []
    for z in lamns: lams += [z, -z]
    g2 = make_g(c, lams, Vb)
    name = '%d_%d' % (di, k)
    body = pre + ['def sig%s : SigQ := ⟨[\n    %s]⟩\n' % (name, ",\n    ".join(", ".join(str(t) for t in ts[i:i + 4]) for i in range(0, len(ts), 4))),
            'theorem sig%s_check : sig%s.check %s = true := by decide +kernel\n' % (name, name, sn),
            lean_g('gm%s_one' % name, sn, g1, '[2 ^ P, -2 ^ P]'),
            lean_g('gm%s_lam' % name, sn, g2, '[%s]' % ', '.join('((%d : ℕ) : ℤ)' % z if z > 0 else '-((%d : ℕ) : ℤ)' % (-z) for z in lams))]
    txt = (GS.HEADER + "import MertensNote.QRH.Num.Data.S.P%d_%d\nimport MertensNote.QRH.Num.GQ\n%s\n" % (di, k, imp) +
           "/-!\n# `σ̃*` and `G*(λ)` for `N = e^{%s}`, `δ = %r` (QRH)\n\nGenerated by `scripts/gen_qrh_m.py`.\n-/\n\n" % (k / 4, d) +
           "-- one kernel check at a time: each needs much of the memory\nset_option Elab.async false\n" +
           "set_option maxRecDepth 100000\n\nnamespace MertensNote.QRHNum.Data\n\n" +
           "open MertensNote.Fixed MertensNote.SBound MertensNote.ExpSq MertensNote.ModelL.Data\n\n" +
           "\n".join(body) + "\nend MertensNote.QRHNum.Data\n")
    os.makedirs(ROOT + '/M', exist_ok=True)
    fn = ROOT + '/M/Q%d_%d.lean' % (di, k)
    open(fn, 'w').write(txt)
    sig = sum(ts) / TWO_P
    return dict(d=d, L=L, di=di, k=k, sig=sig, lg1=g1['lgs'][0] / TWO_P, lgm1=g1['lgs'][1] / TWO_P,
                lamns=lamns, lgl=[v / TWO_P for v in g2['lgs']], nmom1=sum(1 for g in g1['gs'] if g),
                nmom2=sum(1 for g in g2['gs'] if g), file=fn)

if __name__ == '__main__':
    pairs, ds = GS.all_pairs()
    lams = lam_index()
    if sys.argv[1] == 'one':
        d = float(sys.argv[2]); L = float(sys.argv[3])
        t = time.time()
        print(write_pair(d, L, pairs[(d, L)], ds.index(d), lams[(d, L)]), '%.1fs' % (time.time() - t))
    elif sys.argv[1] == 'all':
        out = open(_os.environ.get('QRH_M_INDEX', 'm_index.jsonl'), 'w')
        for (d, L), seg in sorted(pairs.items()):
            r = write_pair(d, L, seg, ds.index(d), lams[(d, L)])
            if r: out.write(json.dumps(r) + "\n"); out.flush()
        print('done')
