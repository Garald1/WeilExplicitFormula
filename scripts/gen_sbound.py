#!/usr/bin/env python3
"""Generate the certificates for `MertensNote/Numerics/SBound.lean` (the bounds S >= max X).

Writes `MertensNote/Numerics/SData/Points.lean` (logarithms of the primes below 1000 and inverse
square roots of their powers, shared by all pairs) and one file `SData/Pnn.lean` per pair (N, delta)
of the pointwise certificate `cert_pw.json` (sets 0-3): the methods and bounds for the primes below
1000, the bins, the total S, and the kernel checks, split into chunks to keep the memory of each
kernel call down.

The numbers are computed by `scripts/sbound_ref.py`, a transcription of the Lean functions, which
also runs the checks. Nothing here is trusted: the kernel recomputes and checks everything
(`logOk`, `sqrtOk`, `nodesOk`, the sieve counts, the chord bounds, the total).

Usage: python3 scripts/gen_sbound.py --cert path/to/cert_pw.json
(`cert_pw.json` is the note's certificate without averaging; only the values of `δ` and `log N` of
its sets 0-3 are read. They are also recorded in `SData/summary.json`.)
"""
import sys, json, math, os
from fractions import Fraction as Fr
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sbound_ref as R

mp.mp.dps = 50
P = 64
SC = 2 ** P
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT = sys.argv[sys.argv.index("--cert") + 1] if "--cert" in sys.argv else "cert_pw.json"
OUTDIR = os.path.join(ROOT, "MertensNote", "Numerics", "SData")
P0 = 1000
q = 256
RATIO = Fr(102, 100)
BIN_CHUNK_WIDTH = 12000   # total width of the bins checked by one kernel call

HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Helfgott
-/
"""


def primes_below(n):
    sv = bytearray([1]) * n
    sv[0] = sv[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sv[i]:
            sv[i * i::i] = bytearray(len(range(i * i, n, i)))
    return [i for i in range(n) if sv[i]]


def log_bounds(y):
    """`log y ∈ [ll, lh]/2^64`, with room for the rounding of `expBig` in `logOk`."""
    l = mp.log(y) * SC
    return int(mp.floor(l)) - 2 ** 22, int(mp.ceil(l)) + 2 ** 22


def isq_bounds(y):
    r = SC / mp.sqrt(y)
    rl, rh = int(mp.floor(r)) - 1, int(mp.ceil(r)) + 1
    assert rl * rl * y <= SC * SC <= rh * rh * y
    return rl, rh


def pt_of(y):
    ll, lh = log_bounds(y)
    rl, rh = isq_bounds(y)
    return (y, ll, lh, rl, rh)


def I_float(y, L, d):
    """I(y) by (2.3), in floating point (only to choose the methods)."""
    l = math.log(y)
    u = math.exp(-d * L)
    a, b = math.exp(-d * l), math.exp(d * l)
    s, j, uj = 0.0, 0, 1.0
    while True:
        t = (j + 1) * (a * uj / (l + j * L) - b * uj * u * u / ((j + 2) * L - l))
        s += t
        if abs(t) < 1e-18 and j > 5:
            break
        j += 1
        uj *= u
    return s


def load_pairs():
    cert = json.load(open(CERT))
    pairs = []
    for si in range(4):
        st = cert["sets"][si]
        dn = Fr(st["delta"]) * SC
        assert dn.denominator == 1
        for ri, r in enumerate(st["rows"]):
            k = Fr(r["logN"]) * 4
            assert k.denominator == 1
            pairs.append(dict(set=si, row=ri, k=int(k), dn=int(dn), logN=r["logN"], delta=st["delta"]))
    return pairs


def ceilN(k):
    N = mp.e ** (mp.mpf(k) / 4)
    M = int(mp.ceil(N))
    frac = N - (M - 1)
    assert 1e-6 < frac < 1 - 1e-6, (k, N)
    return M


def choose_J(k, dn):
    d, L = dn / SC, k / 4
    u = math.exp(-d * L)
    J = 1
    while u ** J * (J + 1) / (1 - u) ** 2 > 1e-12:
        J += 1
    return J


def methods(pr, primes):
    """(p, h, meth) for the primes below min(P0, M); the method with the smallest bound."""
    k, dn, M = pr["k"], pr["dn"], pr["M"]
    L, d = k / 4, dn / SC
    out = []
    for p in primes:
        if p >= min(P0, M):
            break
        h = 1
        while p ** (h + 1) <= M - 1:
            h += 1
        if h == 1:
            out.append((p, h, 0))
            continue
        a = [math.log(p) / math.sqrt(p ** j) * I_float(p ** j, L, d) for j in range(1, h + 1)]
        tail = sum(a[2:])
        cands = []
        if a[0] >= 4 * a[1] * (1 + 1e-9):
            cands.append((a[0] - a[1] + tail, 1))
        cands.append((a[1] + a[0] ** 2 / (8 * a[1]) + tail, 2))
        if 3 <= h <= q:
            ts = [2 * math.atan(i / q) for i in range(q + 1)]
            best = max(-sum(a[j - 1] * math.cos(j * th) for j in range(1, h + 1))
                       for th in ts + [math.pi - t for t in ts])
            err = sum(a[j - 1] * ((j / q) ** 2 / 2 + (j / q) ** 3 / 4) for j in range(1, h + 1))
            cands.append((best + err, 3))
        cands.sort()
        out.append((p, h, cands[0][1]))
    return out


def bin_ends(M):
    """Bin endpoints after 999: ratio about 1.02, ending at M - 1."""
    ends, e = [], 999
    while True:
        nxt = max(e + 1, int(Fr(e) * RATIO))
        if nxt >= M - 1:
            break
        ends.append(nxt)
        e = nxt
    ends.append(M - 1)
    return ends


def lean_pt(pt):
    return "⟨%d, %d, %d, %d, %d⟩" % pt


def write_points(primes, maxM):
    os.makedirs(OUTDIR, exist_ok=True)
    lines = [HEADER.rstrip("\n"), "import MertensNote.Numerics.SBound", "",
             "/-!",
             "# Shared data for the bounds `S ≥ max X`",
             "",
             "Generated by `scripts/gen_sbound.py`. Fixed point with 64 bits: `log p ∈ [ll, lh]/2^64` for the",
             "primes `p < 1000`, and `y^{-1/2} ∈ [rl, rh]/2^64` for their powers `y < 2.1·10^5`. The kernel",
             "checks all of it where it is used (`logOk`, `sqrtOk`); nothing here is trusted.",
             "-/", "",
             "namespace MertensNote.SBound.Data", "",
             "/-- `(p, ll, lh)`: `log p ∈ [ll, lh]/2^64`. -/",
             "def primeLog : List (ℕ × ℕ × ℕ) := ["]
    lines.append(",\n".join("  (%d, %d, %d)" % ((p,) + log_bounds(p)) for p in primes) + "]")
    lines += ["", "/-- `(y, rl, rh)`: `y^{-1/2} ∈ [rl, rh]/2^64`, for the prime powers `y = p^j < 2.1·10^5`. -/",
              "def invSq : List (ℕ × ℕ × ℕ) := ["]
    ent = []
    for p in primes:
        y = p
        while y < maxM:
            ent.append("  (%d, %d, %d)" % ((y,) + isq_bounds(y)))
            y *= p
    lines.append(",\n".join(ent) + "]")
    lines += ["",
              "def lookLog (p : ℕ) : ℕ × ℕ := ((primeLog.find? (·.1 == p)).map (·.2)).getD (0, 0)",
              "",
              "def lookSq (y : ℕ) : ℕ × ℕ := ((invSq.find? (·.1 == y)).map (·.2)).getD (0, 0)",
              "",
              "/-- The certificate of a prime `p < 1000` from `(p, h, method, node bound, bound)`. -/",
              "def mkPrime (e : ℕ × ℕ × ℕ × ℕ × ℕ) : PrimeCert :=",
              "  { p := e.1, ll := (lookLog e.1).1, lh := (lookLog e.1).2, h := e.2.1,",
              "    rs := (List.range e.2.1).map (fun j ↦ lookSq (e.1 ^ (j + 1))), meth := e.2.2.1,",
              "    Mn := e.2.2.2.1, B := e.2.2.2.2 }",
              "",
              "end MertensNote.SBound.Data", ""]
    open(os.path.join(OUTDIR, "Points.lean"), "w").write("\n".join(lines))


def pair_name(i):
    return "P%02d" % i


def compute_pair(pr, primes, isprime):
    """All the numbers of the certificate of a pair, through `sbound_ref`."""
    rp = R.Pair(pr["k"], pr["dn"], pr["M"], pr["J"])
    assert rp.ok()
    smalls = []
    for (p, h, meth) in methods(pr, primes):
        ll, lh = log_bounds(p)
        rs = [isq_bounds(p ** j) for j in range(1, h + 1)]
        pc = R.PrimeCert(rp, p, ll, lh, h, rs, meth, 0)
        if meth == 3:
            z = pc.nodeMax()
            pc.Mn = 0 if z <= 0 else (z + 2 ** R.Q - 1) // 2 ** R.Q
        assert pc.ok(), (pr, p)
        smalls.append((p, h, meth, pc.Mn, pc.bound()))
    bins, a0, fA0 = [], None, 0
    if pr["M"] > P0:
        a0 = pt_of(999)
        assert R.ptOk(rp, a0)
        fA0 = R.fH(rp, a0)
        A, fA = 999, fA0
        for y in bin_ends(pr["M"]):
            pt = pt_of(y)
            assert R.ptOk(rp, pt) and A < y
            fB = R.fH(rp, pt)
            ps = [n for n in range(A + 1, y + 1) if isprime[n]]
            cnt, sm = len(ps), sum(ps)
            ch = R.chordHi(cnt, sm, A, y, fA, fB)
            bins.append((A, fA, pt, fB, cnt, sm, ch))
            A, fA = y, fB
    S = sum(e[4] for e in smalls) + sum(b[6] for b in bins)
    return smalls, a0, fA0, bins, S


def write_pair(i, pr, smalls, a0, fA0, bins, S):
    nm = pair_name(i)
    sm = ",\n".join("  (%d, %d, %d, %d, %d)" % e for e in smalls)
    bn = ",\n".join("  ⟨%d, %d, %s, %d, %d, %d, %d⟩" % (A, fA, lean_pt(pt), fB, cnt, s, ch)
                    for (A, fA, pt, fB, cnt, s, ch) in bins)
    a0s = lean_pt(a0) if a0 else "⟨0, 0, 0, 0, 0⟩"
    prev = "Points" if i == 0 else pair_name(i - 1)
    txt = HEADER + """import MertensNote.Numerics.SData.%s

/-!
# `S ≥ max X` for `N = e^{%s}`, `δ = %s`

Set %d, piece %d of the pointwise certificate. Generated by `scripts/gen_sbound.py`; checked by the
kernel in chunks (one call per node prime, per 32 other primes, per bins of total width at most
%d), to keep the memory of each call down. (Each file imports the previous one only so that the
files are checked one after the other: two at once can need about 10 GB of memory.)
-/

namespace MertensNote.SBound.Data

/-- `N = e^{k/4}`, `δ = dn/2^64`, `M = ⌈N⌉₊`, `J` terms of (2.3). -/
def pair%s : Pair := { k := %d, dn := %d, M := %d, J := %d }

/-- The primes below `min(1000, M)`: `(p, h, method, node bound, bound)`. -/
def smalls%s : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
%s]

/-- The bins `(A, B]`: `⟨A, f_A, point B, f_B, number, sum, chord bound⟩`. -/
def bins%s : List BinCert := [%s]

/-- The certificate. -/
def cert%s : Cert :=
  { pr := pair%s, smalls := smalls%s.map mkPrime, a0 := %s, fA0 := %d, bins := bins%s, S := %d }

theorem cert%s_pr : cert%s.pr.ok = true := by decide +kernel

theorem cert%s_list : cert%s.checkList = true := by decide +kernel

theorem cert%s_rest : cert%s.checkRest = true := by decide +kernel
""" % (prev, pr["logN"], pr["delta"], pr["set"], pr["row"], BIN_CHUNK_WIDTH,
       nm, pr["k"], pr["dn"], pr["M"], pr["J"], nm, sm, nm, ("\n" + bn) if bins else "",
       nm, nm, nm, a0s, fA0, nm, S, nm, nm, nm, nm, nm, nm)

    def chunked(field, okexpr, sizes):
        out, d = "", 0
        for ci, c in enumerate(sizes):
            out += """
theorem cert%s_%s%d : ((cert%s.%s.drop %d).take %d).all %s = true := by
  decide +kernel
""" % (nm, field[0], ci, nm, field, d, c, okexpr)
            d += c
        out += """
theorem cert%s_%sEnd : (cert%s.%s.drop %d).all %s = true := by decide +kernel
""" % (nm, field[0], nm, field, d, okexpr)
        chain, d2 = "cert%s_%sEnd" % (nm, field[0]), d
        for ci in reversed(range(len(sizes))):
            d2 -= sizes[ci]
            chain = "(all_drop_step _ _ %d %d cert%s_%s%d %s)" % (d2, sizes[ci], nm, field[0], ci, chain)
        return out, chain

    # chunks: one per node prime, the others by 32
    ssz, cur = [], 0
    for e in smalls:
        if e[2] == 3:
            if cur:
                ssz.append(cur); cur = 0
            ssz.append(1)
        else:
            cur += 1
            if cur == 32:
                ssz.append(cur); cur = 0
    if cur:
        ssz.append(cur)
    bsz, cur, w = [], 0, 0
    for b in bins:
        bw = b[2][0] - b[0]
        if cur and w + bw > BIN_CHUNK_WIDTH:
            bsz.append(cur); cur, w = 0, 0
        cur += 1; w += bw
    if cur:
        bsz.append(cur)
    t1, chain_s = chunked("smalls", "(·.okB cert%s.pr)" % nm, ssz)
    t2, chain_b = chunked("bins", "(·.ok cert%s.pr cert%s.mask)" % (nm, nm), bsz)
    txt += t1 + t2
    txt += """
theorem cert%s_check : cert%s.check = true := by
  have hs := %s
  have hb := %s
  rw [List.drop_zero] at hs hb
  rw [Cert.check, cert%s_pr, cert%s_list, cert%s_rest, hs, hb]
  rfl

/-- `max X ≤ S` for this pair. -/
theorem sBound%s (θ : primesBelow cert%s.pr.N → ℝ) :
    modelX cert%s.pr.N cert%s.pr.δ θ ≤ Fixed.fx P cert%s.S :=
  cert%s.sound cert%s_check θ

end MertensNote.SBound.Data
""" % (nm, nm, chain_s, chain_b, nm, nm, nm, nm, nm, nm, nm, nm, nm, nm)
    open(os.path.join(OUTDIR, nm + ".lean"), "w").write(txt)


def write_summary(pairs):
    names = [pair_name(i) for i in range(len(pairs))]
    rows = "\n".join("  `%s`: `N = e^{%s}`, `δ` of set %d (piece %d)." % (nm, pr["logN"], pr["set"], pr["row"])
                     for nm, pr in zip(names, pairs))
    txt = HEADER + "\n".join("import MertensNote.Numerics.SData.%s" % nm for nm in names) + """

/-!
# `S_j ≥ max X` for the pairs `(N, δ)` of the pointwise certificate below `10^1260`

The 27 pairs of sets 0–3 of the note's pointwise certificate (`cert_pw.json`):

%s

For each, `sBoundPnn` proves `∀ θ, modelX N δ θ ≤ S` from a certificate checked by the kernel
(`decide +kernel`, standard axioms only). `sBounds` collects them.
-/

namespace MertensNote.SBound.Data

/-- The 27 certificates, in the order of the pointwise certificate. -/
def pointwiseCerts : List Cert := [%s]

/-- **`max X ≤ S`** for the 27 pairs `(N, δ)` of the pointwise certificate below `10^1260`. -/
theorem sBounds : ∀ c ∈ pointwiseCerts, ∀ θ : primesBelow c.pr.N → ℝ,
    modelX c.pr.N c.pr.δ θ ≤ Fixed.fx P c.S := by
  simp only [pointwiseCerts, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨%s⟩

end MertensNote.SBound.Data
""" % (rows, ", ".join("cert%s" % nm for nm in names), ", ".join("sBound%s" % nm for nm in names))
    open(os.path.join(ROOT, "MertensNote", "Numerics", "SPairs.lean"), "w").write(txt)


def w_bounds(pr):
    """`w = -log(1 - u) ∈ [wl, wh]/2^64`, checked as `wOk` does."""
    rp = R.Pair(pr["k"], pr["dn"], pr["M"], pr["J"])
    u = mp.e ** (-mp.mpf(pr["dn"]) / SC * mp.mpf(pr["k"]) / 4)
    w = -mp.log(1 - u) * SC
    wl, wh = int(mp.floor(w)) - 2 ** 22, int(mp.ceil(w)) + 2 ** 22
    assert R.expBigHi(wh) <= SC - rp.uh and SC - rp.ul <= R.expBigLo(wl)
    return wl, wh


def write_model(pairs):
    names = [pair_name(i) for i in range(len(pairs))]
    ent = []
    for nm, pr in zip(names, pairs):
        wl, wh = w_bounds(pr)
        ent.append("  (pair%s, %d, %d)" % (nm, wl, wh))
    txt = HEADER + """import MertensNote.Numerics.SPairs
import MertensNote.Numerics.ModelBounds

/-!
# `κ`, `J₀`, `J₁`, `J_{1/2}` for the pairs of the pointwise certificate below `10^1260`

For each pair, fixed-point bounds `[wl, wh]/2^64` for `w = -log(1 - N^{-δ})`, checked by the kernel
(`Pair.wOk`). With `Pair.kappa_mem`, `Pair.weightJ_le`, `Pair.weightJ_half_le` and
`Pair.cosh_sq_le` they bound `κ`, `J₀`, `J₁`, `J_{1/2}` and `cosh²(log N/4)`. Generated by
`scripts/gen_sbound.py`.
-/

namespace MertensNote.SBound.Data

/-- `(pair, wl, wh)` for the 27 pairs, in the order of `pointwiseCerts`. -/
def modelData : List (Pair × ℕ × ℕ) := [
%s]

theorem modelData_ok : ∀ e ∈ modelData, e.1.ok = true ∧ e.1.wOk e.2.1 e.2.2 = true ∧
    0 < expBigLo (e.1.k * 2 ^ (P - 4)) := by
  decide +kernel

theorem modelData_pairs : modelData.map (·.1) = pointwiseCerts.map (·.pr) := rfl

end MertensNote.SBound.Data
""" % ",\n".join(ent)
    open(os.path.join(OUTDIR, "Model.lean"), "w").write(txt)


def main():
    pairs = load_pairs()
    for pr in pairs:
        pr["M"] = ceilN(pr["k"])
        pr["J"] = choose_J(pr["k"], pr["dn"])
    maxM = max(pr["M"] for pr in pairs)
    primes = primes_below(P0)
    isprime = bytearray(maxM + 1)
    for p in primes_below(maxM + 1):
        isprime[p] = 1
    write_points(primes, maxM)
    summary = {}
    for i, pr in enumerate(pairs):
        smalls, a0, fA0, bins, S = compute_pair(pr, primes, isprime)
        write_pair(i, pr, smalls, a0, fA0, bins, S)
        summary[pair_name(i)] = dict(set=pr["set"], row=pr["row"], logN=pr["logN"], delta=pr["delta"],
                                     k=pr["k"], dn=str(pr["dn"]), M=pr["M"], J=pr["J"], S=str(S))
        print(pair_name(i), pr["logN"], "S = %.9f" % (S / SC), "bins:", len(bins), flush=True)
    json.dump(summary, open(os.path.join(OUTDIR, "summary.json"), "w"), indent=1)
    write_summary(pairs)
    write_model(pairs)


if __name__ == "__main__":
    main()
