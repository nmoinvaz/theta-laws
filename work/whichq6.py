import sys, random
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import h1_classes, setup, family, two_class
from inert_256_proof import local_image
from inert_255_proof import in_span, loc_sq

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
    d = 11
    E, a4, a6, Lpol = setup(pari, d)
    L, gens, small = h1_classes(pari, Lpol, (2, d))
    L3, g3, sel3 = h1_classes(pari, Lpol, (2, d, 13))
    an = pari.ellan(E, 200)
    cellp = [p for p in range(3, 200) if pari.isprime(p) and p != d and int(pari.kronecker(-d, p)) == 1 and int(an[p-1]) % 2]
    print("cell primes", cellp[:10])
    rng = random.Random(1)
    for m in [p for p in cellp if p % 4 == 3][:4] + [4*p for p in cellp if p % 4 == 1][:3]:
        W2 = local_image(pari, L, a4, a6, -m, 2, rng)
        Wd = local_image(pari, L, a4, a6, -m, d, rng)
        print(m, two_class(m), "kron(-m,d) =", int(pari.kronecker(-m, d)), "in W_2", [bool(in_span(pari, L, W2, u, 2)) for u in small], "in W_d", [bool(in_span(pari, L, Wd, u, d)) for u in small])
if __name__ == "__main__":
    main()
