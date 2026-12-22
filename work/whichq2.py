"""ellrank check of the rank on the family for each inert q, and the rule: q qualifies iff xi* is a square mod the degree 1 prime over q"""
import sys, random
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from multiprocessing import get_context
from inert_256_fit import family, h1_classes, setup, two_class
from inert_256_proof import local_image
from inert_255_proof import in_span, loc_sq


def job(args):
    d, q = args
    pari = cypari2.Pari(); pari.allocatemem(10 ** 9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    fam, cell = family(pari, E, d, q, 200000)
    ms = sorted(fam)
    rng = random.Random(2)
    pick = ms[:16] + rng.sample(ms[16:], min(16, len(ms) - 16))
    er = pari.ellrankinit(E)
    C = {}
    for m in pick:
        r = pari.ellrank([er, pari.ellinit(pari.elltwist(E, -m))])
        c = int(r[1]) + int(r[2])
        C[c] = C.get(c, 0) + 1
    return d, q, C


def main():
    jobs = []
    pari = cypari2.Pari()
    for d in (11, 19, 43, 67, 163):
        for q in pari.primes(25):
            q = int(q)
            if q > 2 and q != d and int(pari.kronecker(-d, q)) == -1:
                jobs.append((d, q))
    with get_context("spawn").Pool(4) as pool:
        for r in pool.imap(job, jobs):
            print(r, flush=True)


if __name__ == "__main__":
    main()
