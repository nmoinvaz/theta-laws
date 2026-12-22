"""fit f(p) = t(q1 q2 p) + t(q1 q2) to symbols of F(S,2), F = L(sqrt xi1), xi1 in Sel.  usage s259_fit.py d q1 q2 [R]"""
import sys, json, random, itertools
sys.path.insert(0, '/home/sprite/w11/laws')
import cypari2
from sympy import factorint
from inert_255_proof import in_span
from inert_256_fit import h1_classes, local_image, setup, f2_space, norm_square_basis, same_class
from inert_cassels import f2_solve, f2_rank, f2_kernel, symbols
import inert_258 as I


def sel_group(pari, d, a4, a6, Lpol, q1, q2):
    Lq, gens, sel = h1_classes(pari, Lpol, (2, d, q1, q2))
    rng = random.Random(1)
    ls = {2: local_image(pari, Lq, a4, a6, 1, 2, rng), d: local_image(pari, Lq, a4, a6, -1, d, rng),
          q1: local_image(pari, Lq, a4, a6, q1, q1, rng), q2: local_image(pari, Lq, a4, a6, q2, q2, rng)}
    return Lq, [u for u in sel if all(in_span(pari, Lq, ls[v], u, v) for v in ls)]


def main(d, q1, q2, which):
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lq, G = sel_group(pari, d, a4, a6, Lpol, q1, q2)
    print("Sel classes", len(G), flush=True)
    rec = json.load(open(f"/home/sprite/w11/work/s259/d{d}.json"))[f"{q1},{q2}"]
    data = {int(m): v for m, v in rec["data"].items() if v[0] % d}
    tf = (lambda s, R: int(s == R)) if which == "R" else (lambda s, R: (s // 2) % 2)
    byn = {v[0]: tf(v[3], rec["rank"]) for m, v in data.items()}
    t1 = byn[1]
    fp = {n: t ^ t1 for n, t in byn.items() if n > 1 and len(factorint(n)) == 1}
    print("primes with data", len(fp), "f=1 at", sum(fp.values()), flush=True)
    for xi in G:
        F0 = pari.bnfinit(Lpol, 1)
        rnf = pari.rnfequation(F0, pari("x") ** 2 - xi, 1)
        F = pari.bnfinit(rnf[0], 1)
        basis = f2_space(pari, F, sorted((2, d, q1, q2)))
        els = norm_square_basis(pari, F, basis)
        rows, ys = [], []
        for p, y in sorted(fp.items()):
            sy = symbols(pari, F, els, p)
            if sy is None:
                continue
            for v in sy:
                rows.append([1] + v)
                ys.append(y)
        x = f2_solve(rows, ys)
        print("xi", xi, "cyc", list(F.bnf_get_cyc()), "dim F(S,2)", len(basis), "norm-square", len(els), "rows", len(rows),
              "rank", f2_rank(rows), "consistent", x is not None, flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else "R")
