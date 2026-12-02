#!/usr/bin/env python3
"""The model quantities that Lean proves for the pairs (N, delta) of sets 0-5 of the small certificate:
S >= max X (`SMData/`), sigma~ (`SigData/`) and G(lambda) (`GMData/`, `GTData/`, `GCert.G_fin`).

Writes a copy of the certificate with these values in place of the model claims `Sstar`, `sig_t` and
`logG` of those pairs (rounded up to decimals), so that the note's checker `check_cert.py` can be run
on it: python3 check_cert.py <out>. The other model claims (kappa, J's, log cosh) are left as they are;
Lean proves them separately.

Usage: python3 scripts/stage1_model.py --cert path/to/cert_small.json --out path/to/out.json
"""
import argparse
import json
import math
import os
import sys
from decimal import Decimal, getcontext, ROUND_CEILING
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_gmodel as GG  # noqa: E402
import gbound_ref as B  # noqa: E402
import mgf_ref as G  # noqa: E402

getcontext().prec = 60
SC = 2 ** 64
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def dec_up(fr, digits=40):
    """a decimal string >= the fraction fr"""
    q = Decimal(fr.numerator) / Decimal(fr.denominator)
    return str(q.quantize(Decimal(1).scaleb(-digits), rounding=ROUND_CEILING) + Decimal(1).scaleb(-digits))


def log_up(n):
    """a decimal >= log(n / 2^64), n a positive integer (float log plus a safe margin)"""
    x = math.log(n) - 64 * math.log(2)
    return dec_up(Fr(x) + Fr(1, 10 ** 12))


def gfin(Gs_t, lamZ, tau):
    """`GCert.GFin`: mulHi(Gs_t, expHi(halfSq(lamZ, tau)))"""
    a = abs(lamZ)
    hs = (B.mulHi(B.mulHi(a, a), B.mulHi(tau, tau)) + 1) // 2
    return B.mulHi(Gs_t, B.expHi(hs))


def model_values(cert, sets=range(0, 6)):
    pairs = GG.stage_pairs(cert, sets)
    keys = sorted(pairs, key=lambda key: (Fr(pairs[key]["logN"]), -Fr(pairs[key]["delta"])))
    sm = json.load(open(os.path.join(ROOT, "MertensNote", "Numerics", "SMData", "summary.json")))
    sg = json.load(open(os.path.join(ROOT, "MertensNote", "Numerics", "SigData", "summary.json")))
    tab = G.cos_tab(GG.KMAX - 2)
    svs = {k: G.sin_of(tab[k - 2]) for k in range(2, GG.KMAX + 1)}
    nodes = GG.node_tables(tab, svs, GG.KMAX)
    out = {}
    for i, key in enumerate(keys):
        pr = pairs[key]
        S = int(sm["SM%02d" % i]["S"])
        sig = int(sg["SG%02d" % i]["sigma"])
        assert sm["SM%02d" % i]["logN"] == pr["logN"] and sg["SG%02d" % i]["logN"] == pr["logN"]
        res = GG.compute(pr, tab, svs, nodes)
        tl = GG.compute_tail(pr, res)
        tau = tl["t1"] + tl["t2"]
        gf = {lamZ: gfin(res["Gs"][t], lamZ, tau) for t, lamZ in enumerate(pr["lams"])}
        out[key] = dict(i=i, S=S, sig=sig, G=gf)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    cert = json.load(open(a.cert))
    vals = model_values(cert)
    worst = {"S": -1e9, "sig": -1e9, "G": -1e9}
    for key, v in vals.items():
        m = cert["model"][key]
        sS = Fr(v["S"], SC)
        worst["S"] = max(worst["S"], float(sS - Fr(m["Sstar"])))
        m["Sstar"] = dec_up(sS)
        ss = Fr(v["sig"], SC)
        worst["sig"] = max(worst["sig"], float(ss - Fr(m["sig_t"])))
        m["sig_t"] = dec_up(ss)
        newG = {}
        for lam, old in m["logG"].items():
            lamZ = Fr(lam) * SC
            assert lamZ.denominator == 1
            lg = log_up(v["G"][int(lamZ)])
            worst["G"] = max(worst["G"], float(Fr(lg) - Fr(old)))
            newG[lam] = lg
        m["logG"] = newG
    json.dump(cert, open(a.out, "w"), indent=1)
    print("largest increase over the certificate: S %+.3g, sigma %+.3g, log G %+.3g" % (
        worst["S"], worst["sig"], worst["G"]))


if __name__ == "__main__":
    main()
