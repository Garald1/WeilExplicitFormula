#!/usr/bin/env python3
"""Model data for the decade certificate (`cert_dec.json`: one parameter set for each decade
10^k <= x <= 10^(k+1), k = 12..49): S (`SMData/`), sigma~ (`SigData/`) and G(lambda) (`GMData/`, `GTData/`) for
the pairs (N, delta) that the data of sets 0-5 of the small certificate does not already provide.

The new files continue the chains of those directories (SM71, SG71, G71, T71, ...), so that the templates of
`gen_smid.py`, `gen_sigma.py`, `gen_gmodel.py` and the shared tables (`SMData/Points.lean`, `GMData/Tab.lean`) are
reused. A pair that is already in `SMData/` keeps its S and sigma~; its certificate for G is reused if its lambdas
include those that the decades need, and otherwise a new one is written.

Writes `MertensNote/Numerics/DecData/pairs.json`: for each pair of the decade certificate, the names of its files
and the values (S, sigma~, GFin at each lambda) that `scripts/gen_dec.py` puts in the pieces.

Usage: python3 scripts/gen_dec_model.py --cert cert_dec.json --old-cert cert_small.json [--check-only]
"""
import argparse
import json
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_gmodel as GG  # noqa: E402
import gen_sbound as GS  # noqa: E402
import gen_sigma as GSG  # noqa: E402
import gen_smid as GSM  # noqa: E402
import mgf_ref as G  # noqa: E402
import stage1_model as SM1  # noqa: E402

SC = 2 ** 64
P0 = 1000
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NUM = os.path.join(ROOT, "MertensNote", "Numerics")
OUT = os.path.join(NUM, "DecData", "pairs.json")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", required=True)
    ap.add_argument("--old-cert", required=True)
    ap.add_argument("--check-only", action="store_true")
    a = ap.parse_args()
    cert = json.load(open(a.cert))
    old = json.load(open(a.old_cert))
    pairs = GG.stage_pairs(cert, range(len(cert["sets"])))
    oldpairs = GG.stage_pairs(old, range(6))
    smsum = json.load(open(os.path.join(NUM, "SMData", "summary.json")))
    sgsum = json.load(open(os.path.join(NUM, "SigData", "summary.json")))
    old_idx = {"%s|%s" % (d["logN"], d["delta"]): int(nm[2:]) for nm, d in smsum.items()}
    keys = sorted(pairs, key=lambda key: (Fr(pairs[key]["logN"]), -Fr(pairs[key]["delta"])))
    for key in keys:
        pr = pairs[key]
        pr["M"] = GS.ceilN(pr["k"])
        pr["J"] = GS.choose_J(pr["k"], pr["dn"])
    maxM = max(pairs[key]["M"] for key in keys)
    primes = GS.primes_below(P0)
    isprime = bytearray(maxM + 1)
    for p in GS.primes_below(maxM + 1):
        isprime[p] = 1
    tab = G.cos_tab(GG.KMAX - 2)
    svs = {k: G.sin_of(tab[k - 2]) for k in range(2, GG.KMAX + 1)}
    nodes = GG.node_tables(tab, svs, GG.KMAX)
    nS = max(old_idx.values()) + 1
    nG = nS
    sprev, qprev = "SM%02d" % (nS - 1), "SG%02d" % (nS - 1)
    gprev, tprev = "G%02d" % (nG - 1), "T%02d" % (nG - 1)
    out = {}
    nnewS = nnewG = 0
    for key in keys:
        pr = pairs[key]
        ent = dict(logN=pr["logN"], delta=pr["delta"], k=pr["k"], dn=str(pr["dn"]), M=pr["M"], J=pr["J"])
        if key in old_idx:
            i = old_idx[key]
            snm = "SM%02d" % i
            assert smsum[snm]["M"] == pr["M"] and smsum[snm]["J"] == pr["J"]
            S, sig = int(smsum[snm]["S"]), int(sgsum["SG%02d" % i]["sigma"])
        else:
            i = nS
            nS += 1
            nnewS += 1
            snm, qnm = "SM%02d" % i, "SG%02d" % i
            smalls, a0, fA0, bins, sq, S = GSM.compute_pair(pr, primes, isprime)
            ga0, gA0, gbins, gsq, V, t = GSG.compute_pair(pr, primes, isprime)
            sig = sum(t)
            print("%s logN=%-6s M=%6d  S=%.9f  sigma=%.9f" % (snm, pr["logN"], pr["M"], S / SC, sig / SC), flush=True)
            if not a.check_only:
                GSM.write_pair(snm, sprev, pr, smalls, a0, fA0, bins, sq, S)
                GSG.write_pair(qnm, snm, qprev, pr, ga0, gA0, gbins, V, t)
                smsum[snm] = dict(set=pr["set"], logN=pr["logN"], delta=pr["delta"], k=pr["k"], dn=str(pr["dn"]),
                                  M=pr["M"], J=pr["J"], S=str(S), Sstar=cert["model"][key]["Sstar"])
                sgsum[qnm] = dict(logN=pr["logN"], delta=pr["delta"], sigma=str(sig),
                                  sig_t=cert["model"][key]["sig_t"])
            sprev, qprev = snm, qnm
        need = set(pr["lams"])
        newG = not (key in oldpairs and need <= set(oldpairs[key]["lams"]))
        if not newG:
            prG = oldpairs[key]
            prG["M"], prG["J"] = pr["M"], pr["J"]
            gi = i
        else:
            prG = pr
            gi = nG
            nG += 1
            nnewG += 1
        res = GG.compute(prG, tab, svs, nodes)
        tl = GG.compute_tail(prG, res)
        tau = tl["t1"] + tl["t2"]
        gfin = {str(z): SM1.gfin(res["Gs"][t], z, tau) for t, z in enumerate(prG["lams"])}
        if newG and not a.check_only:
            GG.write_pair("G%02d" % gi, prG, res, gprev)
            GG.write_tail("T%02d" % gi, "G%02d" % gi, prG, tl, tprev)
            gprev, tprev = "G%02d" % gi, "T%02d" % gi
        ent.update(S_idx=i, G_idx=gi, S=str(S), sig=str(sig), G={z: str(v) for z, v in gfin.items()})
        out[key] = ent
    print("pairs: %d, new S/sigma: %d, new G: %d" % (len(keys), nnewS, nnewG))
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(out, open(OUT, "w"), indent=1)
    if not a.check_only:
        json.dump(smsum, open(os.path.join(NUM, "SMData", "summary.json"), "w"), indent=1)
        json.dump(sgsum, open(os.path.join(NUM, "SigData", "summary.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
