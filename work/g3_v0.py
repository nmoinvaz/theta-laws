import sys, random, itertools
sys.path.insert(0, '/home/sprite/w9/laws'); sys.path.insert(0, '/home/sprite/w9/work')
import cypari2
from multiprocessing import get_context
from inert_256_fit import setup, h1_classes, local_image, same_class
from inert_255_proof import in_span, loc_sq
from inert_weighted import CURVES

QMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 70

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

def main(d):
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    L, gens, W = h1_classes(pari, Lpol, (2, d))
    rng = random.Random(1)
    l2 = local_image(pari, L, a4, a6, 1, 2, rng)
    ldm = local_image(pari, L, a4, a6, -1, d, rng)
    Aminus = [i for i, u in enumerate(W) if in_span(pari, L, l2, u, 2) and in_span(pari, L, ldm, u, d)]
    qs = [int(q) for q in pari(f"primes([3,{QMAX}])") if int(q) != d and int(pari.kronecker(-d, int(q))) == -1]
    qs = [q for q in qs if not any(sq_at_deg1(pari, Lnf, W[i], q) for i in Aminus)] if len(sys.argv) > 3 else qs
    info = {}
    for q in qs:
        phi = [sq_at_deg1(pari, Lnf, W[i], q) for i in Aminus]
        Lq, g2, sel = h1_classes(pari, Lpol, (2, d, q))
        lq = local_image(pari, Lq, a4, a6, q, q, rng)
        l2q = local_image(pari, Lq, a4, a6, 1, 2, rng)
        ldq = local_image(pari, Lq, a4, a6, -1, d, rng)
        Sq = [u for u in sel if in_span(pari, Lq, l2q, u, 2) and in_span(pari, Lq, ldq, u, d) and in_span(pari, Lq, lq, u, q)]
        info[q] = dict(phi=phi, Sq=Sq)
    pairs = [(a, b) for a, b in itertools.combinations(qs, 2)]
    ms = {pr: fund(pr[0] * pr[1]) for pr in pairs}
    C = ellC((d, sorted(set(ms.values()))))
    print("d", d, "A^- classes", Aminus, "qs", qs)
    for q in qs:
        print(" q", q, "phi_q on A^-", info[q]["phi"], "dim Sel(E^{(q)}) (D=+q, nonsq at d):", len(info[q]["Sq"]) + 0)
    for (a, b) in pairs:
        c12 = [sq_at_deg1(pari, Lnf, u, b) for u in info[a]["Sq"]]
        c21 = [sq_at_deg1(pari, Lnf, u, a) for u in info[b]["Sq"]]
        print("  pair", a, b, "ellrank C =", C[ms[(a, b)]], "phi", info[a]["phi"], info[b]["phi"], "c12", c12, "c21", c21, flush=True)

main(int(sys.argv[1]))
