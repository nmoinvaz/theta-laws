import json, math, multiprocessing as mp, os, sys
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import numpy as np
import dlib
from common import isprime

def job(p):
    d = dlib.prime_data(p)
    U = d["U"]
    o = dict(p=p, primary=d["primary"], w1=d["w1"], b=d["b"])
    for e in (1, 5):
        u, cc = U[e]; u7 = U[7 * e % 12][0]; ub = U[12 - e][0]
        o[f"zero{e}"] = bool(abs(u) < 1e-9 or abs(u7) < 1e-9)
        o[f"c{e}"] = cc
        B, im = dlib.Bval(d, e)
        o[f"B{e}"] = float(B); o[f"im{e}"] = float(im)
    # T = U1*U11/(c*pib) , T5 = U5*U7/(c pib)
    T = U[1][0] * U[11][0] / (U[1][1] * d["pib"]); T5 = U[5][0] * U[7][0] / (U[5][1] * d["pib"])
    o["T"] = [T.real, T.imag]; o["T5"] = [T5.real, T5.imag]
    o["U"] = {e: [U[e][0].real, U[e][0].imag] for e in U}
    o["pib"] = [d["pib"].real, d["pib"].imag]
    return o

if __name__ == "__main__":
    lo, hi, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    ps = [p for p in range(lo, hi) if p % 12 == 1 and isprime(p)]
    with mp.get_context("spawn").Pool(4) as pool:
        res = pool.map(job, ps, chunksize=1)
    json.dump(res, open(out, "w"))
    print(len(res))
