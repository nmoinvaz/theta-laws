"""for a pair: do the symbol vectors of the solutions of the norm condition contain the data f(p)?  usage s259_norm.py d q1 q2"""
import sys, json, itertools
sys.path.insert(0, '/home/sprite/w11/laws')
import cypari2
from sympy import factorint
from inert_256_fit import f2_space, norm_square_basis, combine, same_class
from inert_cassels import symbols
import inert_258 as I
from s259_fit import sel_group
from inert_256_fit import setup


def main(d, q1, q2, which="R"):
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    Lq, G = sel_group(pari, d, a4, a6, Lpol, q1, q2)
    rec = json.load(open(f"/home/sprite/w11/work/s259/d{d}.json"))[f"{q1},{q2}"]
    data = {int(m): v for m, v in rec["data"].items() if v[0] % d}
    tf = (lambda s, R: int(s == R)) if which == "R" else (lambda s, R: (s // 2) % 2)
    byn = {v[0]: tf(v[3], rec["rank"]) for m, v in data.items()}
    fp = {n: t ^ byn[1] for n, t in byn.items() if n > 1 and len(factorint(n)) == 1}
    primes = sorted(fp)
    target = tuple(fp[p] for p in primes)
    for i, xi1 in enumerate(G):
        L0 = pari.bnfinit(Lpol, 1)
        rnf = pari.rnfequation(L0, pari("x") ** 2 - xi1, 1)
        F = pari.bnfinit(rnf[0], 1)
        R = pari.rnfinit(L0, pari("x") ** 2 - xi1)
        basis = f2_space(pari, F, sorted((2, d, q1, q2)))
        els = norm_square_basis(pari, F, basis)
        symv = {}
        for p in primes:
            sy = symbols(pari, F, els, p)
            symv[p] = sy
        others = [x for x in G if x is not xi1]
        for xi2 in others:
            sols = []
            for c in itertools.product((0, 1), repeat=len(els)):
                if not any(c):
                    continue
                al = combine(pari, F, els, c)
                nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
                if same_class(pari, Lnf, nrm, xi2):
                    sols.append((c, tuple(sum(a * b for a, b in zip(c, symv[p][0])) % 2 for p in primes)))
            vecs = {}
            for c, v in sols:
                vecs.setdefault(v, []).append(c)
            prs = [pr for q in (q1, q2) for pr in pari.idealprimedec(F, q)]
            def pat(c):
                al = combine(pari, F, els, c)
                return tuple((int(pr[3]), int(pari.nfeltval(F, al, pr)) % 2) for pr in prs)
            for v, cs in vecs.items():
                tag = "DATA" if v == target else "    "
                print("   ", tag, len(cs), "patterns", sorted({pat(c) for c in cs}))
            hit = [v for v in vecs if v == target or tuple(1 - x for x in v) == target]
            hitc = [v for v in vecs if v == target]
            print(f"xi1 #{i} xi2 #{G.index(xi2)}: {len(sols)} solutions, {len(vecs)} symbol vectors, data vector among them "
                  f"{len(hitc)} (or complement {len(hit)})", flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
