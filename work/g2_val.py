import sys, json, itertools
sys.path.insert(0, '/home/sprite/w9/laws'); sys.path.insert(0, '/home/sprite/w9/work')
import cypari2
from g2_fit import init, _st
from inert_256_fit import f2_space, norm_square_basis, combine
from inert_cassels import f2_kernel, symbols

def main(d):
    init(d)
    pari, F = _st["pari"], _st["F"]
    res = json.load(open(f"/home/sprite/w9/work/g2_S_{d}.json"))
    for r in res:
        q = r["q"]
        pari.setrand(1)
        basis = f2_space(pari, F, sorted((2, d, q)))
        els = norm_square_basis(pari, F, basis)
        x = r["x"]
        # recompute kernel of symbol system on same primes as fit
        cell = _st["cell"]; cp = [p for p in cell if p != q][:110]
        rows = []
        for p in cp:
            for v in symbols(pari, F, els, p):
                rows.append([1] + v)
        ker = f2_kernel([list(c) for c in zip(*rows)])
        prs = pari.idealprimedec(F, q)
        degs = [int(pr[3]) for pr in prs]
        pats = set()
        for k in itertools.product((0, 1), repeat=len(ker)):
            y = x[:]
            for ki, kv in zip(k, ker):
                if ki:
                    y = [a ^ b for a, b in zip(y, kv)]
            al = combine(pari, F, els, y[1:])
            pats.add(tuple(int(pari.nfeltval(F, al, pr)) % 2 for pr in prs))
        print(d, q, "kappa", r["kappa"], "prime degrees", degs, "valuation patterns of solutions:", sorted(pats), flush=True)
main(int(sys.argv[1]))
