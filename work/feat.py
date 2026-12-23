import sys, json
sys.path.insert(0, "/home/sprite/w20/work")
from ray import *
from collections import defaultdict, Counter

def pe_levels(d, qs):
    E = pari.ellinit(CURVES[d]); P = pari.ellrank(E)[3][0]
    out = {}
    for q in qs:
        Eq = pari.ellinit(CURVES[d], q)
        v = 0; n = q + 1
        while n % 2 == 0: n //= 2; v += 1
        if int(pari.denominator(P[0])) % q == 0:
            out[q] = (v, v); continue   # P = O mod q: infinite divisibility
        Pq = pari([pari.Mod(P[0], q), pari.Mod(P[1], q)])
        # level k: max k<=v with P in 2^k E  <=> (q+1)/2^k * P*... : P in 2^k E(F_q) iff (q+1)/2^(k) ... use order of 2-part
        Q = pari.ellmul(Eq, Pq, n)  # 2-part of P
        o = 0
        while len(Q) != 1:   # not zero
            Q = pari.ellmul(Eq, Q, 2); o += 1
        out[q] = (v, v - o)  # divisibility level
    return out
if __name__ == "__main__":
    d = int(sys.argv[1]); ks = load(d)
    lv = pe_levels(d, ks)
    c = Counter((lv[q], ks[q]) for q in ks)
    for k in sorted(c): print(k, c[k])
