import sys, random, ast
sys.path.insert(0, '/home/sprite/w8/laws')
import cypari2
from inert_256_fit import h1_classes, setup
from inert_256_proof import local_image
from inert_255_proof import in_span, loc_sq

def main():
    pari = cypari2.Pari(); pari.allocatemem(10**9); pari.setrand(1)
    rows = [ast.literal_eval(l) for l in open('whichq1.txt') if l.startswith('{')]
    jd = {}
    for d in (11, 19, 43, 67, 163):
        E, a4, a6, Lpol = setup(pari, d)
        L, gens, small = h1_classes(pari, Lpol, (2, d))
        rng = random.Random(1)
        # D = -m a square at d: m = 4*q*n etc; use D = -d*... pick D with kronecker(D,d)=1 and D=1 mod 8
        for D in (-1, -7, -3, -5):
            pass
        Ds = [D for D in range(-200, -2) if D % 4 in (0, 1) and pari.isfundamental(D) and D % d and int(pari.kronecker(D, d)) == 1]
        res = {}
        for D in Ds[:12]:
            Wd = local_image(pari, L, a4, a6, D, d, rng)
            res[D] = [bool(in_span(pari, L, Wd, u, d)) for u in small]
        print(d, "classes of cell Selmer in W_d(D) for D square at d:", set(map(tuple, res.values())))
        sets = set(map(tuple, res.values()))
        jd[d] = [i for i in range(3) if all(s[i] for s in sets)]
        print("  j_d =", jd[d])
    for r in rows:
        d = r['d']
        if len(jd[d]) == 1:
            ok = (r['phi'][jd[d][0]] == 0) == (r['dims'][0] == 3)
            print(d, r['q'], "qualifies" if r['dims'][0] == 3 else "no", "phi(xi*) =", r['phi'][jd[d][0]], "rule ok:", ok)

if __name__ == "__main__":
    main()
