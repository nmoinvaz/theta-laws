import sys, json
sys.path.insert(0, '/home/sprite/w9/laws'); sys.path.insert(0, '/home/sprite/w9/work')
import cypari2
from g2_fit import init, _st
from inert_256_fit import f2_space, norm_square_basis
from inert_cassels import f2_rank, symbols
import numpy as np

def rank_of(rows):
    return f2_rank([list(map(int, r)) for r in rows]) if len(rows) else 0

def main(d):
    init(d)
    pari, F = _st["pari"], _st["F"]
    res = json.load(open(f"/home/sprite/w9/work/g2_S_{d}.json"))
    ps = sorted(set.intersection(*[set(map(int, r["S"].keys())) for r in res]))
    print(d, "common primes", len(ps))
    S = np.array([[r["S"][str(p)] for p in ps] for r in res], dtype=int)
    print(" rank of S_q (no const):", rank_of(S), " with const:", rank_of(np.vstack([S, np.ones(len(ps), dtype=int)])), "n_q", len(res))
    basis0 = f2_space(pari, F, [2, d])
    els0 = norm_square_basis(pari, F, basis0)
    cols = []
    for p in ps:
        sy = symbols(pari, F, els0, p)
        cols.append(sy)
    M1 = np.array([[cols[i][0][j] for i in range(len(ps))] for j in range(len(els0))], dtype=int)
    M2 = np.array([[cols[i][1][j] for i in range(len(ps))] for j in range(len(els0))], dtype=int)
    print(" fixed F({2,d},2) norm-square elements:", len(els0), "rank sym1", rank_of(M1), "rank sym1+sym2 stacked", rank_of(np.vstack([M1, M2])), "rank of diff", rank_of((M1 + M2) % 2))
    # subspace of combos with sym1 == sym2
    from inert_cassels import f2_kernel
    ker = f2_kernel([list(map(int, c)) for c in (M1 + M2) % 2])  # combos c with sum c_j (M1+M2)_j = 0
    U0 = []
    for c in ker:
        v = sum(np.array(c)[j] * M1[j] for j in range(len(els0))) % 2
        U0.append(v)
    U0 = np.array(U0, dtype=int) if U0 else np.zeros((0, len(ps)), dtype=int)
    one = np.ones((1, len(ps)), dtype=int)
    base = np.vstack([U0, one])
    rb = rank_of(base)
    print(" U0' (equal symbols at both primes) dim", rank_of(U0), "with const", rb)
    print(" rank of S_q mod (U0'+const):", rank_of(np.vstack([base, S])) - rb)
    for i, r in enumerate(res):
        print("  q", r["q"], "kappa", r["kappa"], "S_q in U0'+const:", rank_of(np.vstack([base, S[i:i+1]])) == rb, " density", round(S[i].mean(), 3))
main(int(sys.argv[1]))
