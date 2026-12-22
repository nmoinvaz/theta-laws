"""goal 3: rank of Sel_2(E^(-q1 q2 n)) for two inert q1, q2 (n = 1), against the rule from the Mazur-Rubin comparison.
usage: g3_rule.py d QMAX"""
import sys, random, itertools
sys.path.insert(0, '/home/sprite/w9/laws')
import cypari2
from multiprocessing import get_context
from inert_256_fit import setup, h1_classes, local_image
from inert_255_proof import in_span
from inert_weighted import CURVES


def fund(m):
    return m if m % 4 == 3 else 4 * m


def sq_at_deg1(pari, Lnf, u, q):
    pr = [pr for pr in pari.idealprimedec(Lnf, q) if int(pr[3]) == 1][0]
    mp = pari.nfmodprinit(Lnf, pr)
    return 0 if pari.issquare(pari.nfmodpr(Lnf, pari.Mod(u, Lnf.nf_get_pol()), mp)) else 1


def ellC(args):
    d, ms = args
    pari = cypari2.Pari(); pari.allocatemem(10**9)
    E = pari.ellinit(CURVES[d]); er = pari.ellrankinit(E)
    out = {}
    for m in ms:
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
        out[m] = int(r[1]) + int(r[2])
    return out


def ram(pari, Lnf, u, q):
    return any(int(pari.nfeltval(Lnf, pari.Mod(u, Lnf.nf_get_pol()), pr)) % 2 for pr in pari.idealprimedec(Lnf, q))


def rank2(vs):
    vs = [tuple(v) for v in vs if any(v)]
    if not vs:
        return 0
    return 2 if len(set(vs)) > 1 else 1


def main(d, QMAX):
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    L, gens, W = h1_classes(pari, Lpol, (2, d))
    rng = random.Random(1)
    l2 = local_image(pari, L, a4, a6, 1, 2, rng)
    ldm = local_image(pari, L, a4, a6, -1, d, rng)
    Am = [i for i, u in enumerate(W) if in_span(pari, L, l2, u, 2) and in_span(pari, L, ldm, u, d)]
    a = {0: 0, 3: 2}[len(Am)]
    qs = [int(q) for q in pari(f"primes([3,{QMAX}])") if int(q) != d and int(pari.kronecker(-d, int(q))) == -1]
    info = {}
    if len(sys.argv) > 3:
        qs = [q for q in qs if not any(sq_at_deg1(pari, Lnf, W[i], q) for i in Am)]
    for q in qs:
        phi = [sq_at_deg1(pari, Lnf, W[i], q) for i in Am]
        Lq, g2, sel = h1_classes(pari, Lpol, (2, d, q))
        lq = local_image(pari, Lq, a4, a6, q, q, rng)
        l2q = local_image(pari, Lq, a4, a6, 1, 2, rng)
        ldq = local_image(pari, Lq, a4, a6, -1, d, rng)
        Sq = [u for u in sel if in_span(pari, Lq, l2q, u, 2) and in_span(pari, Lq, ldq, u, d) and in_span(pari, Lq, lq, u, q)]
        info[q] = dict(phi=phi, Sq=Sq)
        assert len(Sq) + 1 == 2 ** (a - 2 * rank2([phi]) + 1) if a else len(Sq) == 1
    pairs = list(itertools.combinations(qs, 2))
    ms = sorted({fund(x * y) for x, y in pairs})
    chunks = [ms[i::12] for i in range(12)]
    with get_context("spawn").Pool(3) as pool:
        C = {}
        for part in pool.imap_unordered(ellC, [(d, c) for c in chunks]):
            C.update(part)
    bad = 0
    hist = {}
    for x, y in pairs:
        c12 = [sq_at_deg1(pari, Lnf, u, y) for u in info[x]["Sq"] if ram(pari, Lnf, u, x)]
        c21 = [sq_at_deg1(pari, Lnf, u, x) for u in info[y]["Sq"] if ram(pari, Lnf, u, y)]
        zero12, zero21 = not any(c12), not any(c21)
        assert a == 2 and any(info[x]["phi"]) + any(info[y]["phi"]) > 0 or zero12 == zero21
        if a == 0:
            pred = 2 if zero12 else 0
            v = None
        else:
            v = rank2([info[x]["phi"], info[y]["phi"]])
            pred = {2: 0, 1: 2}.get(v)
            if v == 0:
                pred = 4 if zero12 else 2
        got = C[fund(x * y)]
        hist[(v, pred, got)] = hist.get((v, pred, got), 0) + 1
        if pred != got:
            bad += 1
            print("  FAIL", x, y, pred, got, info[x]["phi"], info[y]["phi"])
    print(f"d = {d}: dim of the cell Selmer group a = {a}; {len(qs)} inert q <= {QMAX}, {len(pairs)} pairs; "
          f"rule failures {bad}; (v, predicted, ellrank r2+s) counts {sorted(hist.items(), key=str)}", flush=True)
    return bad


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
