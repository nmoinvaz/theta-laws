"""exploration for (257): W = H^1(G_{2,d},V), lines at 2 for the four classes, A_c, xi_E"""
import sys, random, itertools
sys.path.insert(0, '/home/sprite/w9/laws')
import cypari2
from inert_256_fit import h1_classes, setup, same_class, local_image
from inert_255_proof import in_span, loc_sq
from inert_weighted import CURVES

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
    for d in (11, 19, 43, 67, 163):
        E, a4, a6, Lpol = setup(pari, d)
        L, gens, small = h1_classes(pari, Lpol, (2, d))
        Lnf = pari.nfinit(Lpol)
        rng = random.Random(1)
        lines = {}
        for name, D in (("m3", -3), ("m7", -7), ("4n1", -4), ("4n5", -20), ("E", 1)):
            lines[name] = local_image(pari, L, a4, a6, D, 2, rng)
        Id = local_image(pari, L, a4, a6, 1, d, rng)
        same = {n: all(in_span(pari, L, lines["E"], g, 2) for g in lines[n]) for n in lines}
        dims = {n: len(lines[n]) for n in lines}
        A = {}
        for n in ("m3", "m7", "4n1", "4n5"):
            A[n] = [i for i, u in enumerate(small) if loc_sq(pari, L, u, 0) and in_span(pari, L, lines[n], u, 2) and in_span(pari, L, Id, u, d)]
        P = pari.ellrank(pari.ellinit(CURVES[d]))[3][0]
        Em = pari.ellinit(CURVES[d]); b2 = Em[5]; x = P[0]
        X = 36 * x + 3 * b2
        u = pari.lift(pari.Mod(pari.denominator(X) * (X - pari("t")), Lpol))
        cl = [i for i, s in enumerate(small) if same_class(pari, Lnf, u, s)]
        print(d, "W classes", len(small), "dims at 2", dims, "same line as E:", same, "dim Id", len(Id), "A_c", A, "xi_E idx", cl, flush=True)
main()
