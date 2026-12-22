"""which inert q give a constant 2-dimensional Selmer group on the family m = q n, 4 q n. usage: whichq.py d [d ...]"""
import sys, random, itertools
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from multiprocessing import get_context
from inert_256_fit import family, h1_classes, setup, two_class, same_class
from inert_256_proof import eight_classes, local_image
from inert_255_proof import in_span, loc_sq


def job(args):
    d, q = args
    pari = cypari2.Pari(); pari.allocatemem(10 ** 9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    X = 400000
    fam, cell = family(pari, E, d, q, X)
    reps = {}
    for m in sorted(fam):
        reps.setdefault((two_class(m), int(pari.kronecker(-fam[m], q))), m)
    L, gens, sel = h1_classes(pari, Lpol, (2, d, q))
    _, _, small = h1_classes(pari, Lpol, (2, d))
    rng = random.Random(1)
    groups = {}
    for key, m in sorted(reps.items(), key=str):
        W = {v: local_image(pari, L, a4, a6, -m, v, rng) for v in (2, d, q)}
        S = [i for i, u in enumerate(sel) if loc_sq(pari, L, u, 0) and all(in_span(pari, L, W[v], u, v) for v in W)]
        groups[key] = tuple(S)
    # cell Selmer classes at q: legendre of xi at the degree-1 prime over q
    pr1 = [pr for pr in pari.idealprimedec(Lnf, q) if int(pr[3]) == 1][0]
    phi = []
    for u in small:
        mp = pari.nfmodprinit(Lnf, pr1)
        phi.append(int(not pari.issquare(pari.nfmodpr(Lnf, pari.Mod(u, Lpol), mp))))
    # are the cell classes among the q-family Selmer group?
    first = next(iter(groups.values()))
    incl = [any(same_class(pari, Lnf, u, sel[i]) for i in first) for u in small]
    return dict(d=d, q=q, n=len(reps), dims=[len(g) for k, g in sorted(groups.items(), key=lambda kv: str(kv[0]))],
                same=len(set(groups.values())) == 1, sel=first, phi=phi, incl=incl, ncell=len(small))


def main():
    ds = [int(x) for x in sys.argv[1:]]
    jobs = []
    pari = cypari2.Pari()
    for d in ds:
        for q in pari.primes(25):
            q = int(q)
            if q > 2 and q != d and int(pari.kronecker(-d, q)) == -1:
                jobs.append((d, q))
    with get_context("spawn").Pool(4) as pool:
        for r in pool.imap(job, jobs):
            print(r, flush=True)


if __name__ == "__main__":
    main()
