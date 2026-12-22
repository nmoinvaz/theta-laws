import sys, random
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import h1_classes, setup, family, two_class, same_class
from inert_256_proof import local_image, eight_classes
from inert_255_proof import in_span, loc_sq

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
    for d, q in ((19, 13), (11, 13)):
        E, a4, a6, Lpol = setup(pari, d)
        Lnf = pari.nfinit(Lpol)
        L, gens, small = h1_classes(pari, Lpol, (2, d))
        fam, cell = family(pari, E, d, q, 100000)
        reps = eight_classes(pari, d, q, fam)
        rng = random.Random(1)
        print(d, q)
        for key, m in sorted(reps.items(), key=str):
            row = []
            for v in (2, d, q):
                W = local_image(pari, L, a4, a6, -m, v, rng)
                row.append([bool(in_span(pari, L, W, u, v)) for u in small])
            print("  ", key, m, "in W_2", row[0], "in W_d", row[1], "in W_q", row[2])
if __name__ == "__main__":
    main()
