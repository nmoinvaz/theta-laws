"""rank-4 pair: model s(n) = rank(M_c + sum_{p|n} N_p), N_p(i,j) = (alpha_ij / P_p).  usage s259_r4.py d q1 q2"""
import sys, json, random, itertools
sys.path.insert(0, '/home/sprite/w11/laws'); sys.path.insert(0, '/home/sprite/w11/work')
import cypari2
from sympy import factorint, jacobi_symbol
from inert_255_proof import in_span
from inert_256_fit import h1_classes, local_image, setup, f2_space, norm_square_basis, same_class, combine
from inert_cassels import f2_rank, symbols
from s259_an import two_class, kron


def sel_masks(pari, d, a4, a6, Lpol, q1, q2):
    L, gens, _ = h1_classes(pari, Lpol, (2, d, q1, q2))
    rng = random.Random(1)
    ls = {2: local_image(pari, L, a4, a6, 1, 2, rng), d: local_image(pari, L, a4, a6, -1, d, rng),
          q1: local_image(pari, L, a4, a6, q1, q1, rng), q2: local_image(pari, L, a4, a6, q2, q2, rng)}
    out = []
    for r in range(1, len(gens) + 1):
        for sub in itertools.combinations(range(len(gens)), r):
            u = pari(1)
            for i in sub:
                u = pari.lift(pari.Mod(u * gens[i], Lpol))
            if int(pari.issquare(pari.norm(pari.Mod(u, Lpol)))) and all(in_span(pari, L, ls[v], u, v) for v in ls):
                out.append((sum(1 << i for i in sub), u))
    return L, out


def f2_basis(masks):
    basis = []
    for m in masks:
        v = m
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return basis


def rank_alt(M):
    """rank of an alternating 4x4 matrix over F2 given as dict (i,j)->bit"""
    rows = []
    for i in range(4):
        rows.append(sum(((M[(min(i, j), max(i, j))] if i != j else 0) << j) for j in range(4)))
    return f2_rank([[ (r >> j) & 1 for j in range(4)] for r in rows])


def main(d, q1, q2):
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9); pari.setrand(1)
    E, a4, a6, Lpol = setup(pari, d)
    Lnf = pari.nfinit(Lpol)
    L, G = sel_masks(pari, d, a4, a6, Lpol, q1, q2)
    print("Sel classes", len(G), flush=True)
    dm = {m: u for m, u in G}
    basis = []
    for m, u in G:
        v = m
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(m)
    # basis masks: use the first four independent classes
    chosen = []
    for m, u in G:
        if f2_rank([[ (x >> k) & 1 for k in range(40)] for x in chosen + [m]]) > len(chosen):
            chosen.append(m)
    xs = [dm[m] for m in chosen]
    assert len(xs) == 4

    def prod_class(a, b):
        return pari.lift(pari.Mod(a * b, Lpol))

    rec = json.load(open(f"/home/sprite/w11/work/s259/d{d}.json"))[f"{q1},{q2}"]
    data = {int(m): v for m, v in rec["data"].items() if v[0] % d}
    ns = {v[0]: (m, v[3]) for m, v in data.items()}
    primes = sorted({p for n in ns for p in factorint(n)})
    L0 = pari.bnfinit(Lpol, 1)
    sym = {}
    for i, j in itertools.combinations(range(4), 2):
        found = None
        for opt, xj in (("xj", xs[j]), ("xixj", prod_class(xs[i], xs[j]))):
            rnf = pari.rnfequation(L0, pari("x") ** 2 - xs[i], 1)
            F = pari.bnfinit(rnf[0], 1)
            R = pari.rnfinit(L0, pari("x") ** 2 - xs[i])
            bs = f2_space(pari, F, sorted((2, d, q1, q2)))
            els = norm_square_basis(pari, F, bs)
            sols = []
            for c in itertools.product((0, 1), repeat=len(els)):
                if not any(c):
                    continue
                al = combine(pari, F, els, c)
                nrm = pari.lift(pari.rnfeltnorm(R, pari.rnfeltabstorel(R, al)))
                if same_class(pari, Lnf, nrm, xj):
                    sols.append(c)
            print(f"pair ({i},{j}) option {opt}: {len(sols)} solutions", flush=True)
            if sols and found is None:
                c = sols[0]
                vec = {}
                for p in primes:
                    sy = symbols(pari, F, els, p)
                    vec[p] = (sum(a * b for a, b in zip(c, sy[0])) % 2, sum(a * b for a, b in zip(c, sy[1])) % 2)
                found = (opt, vec)
        assert found
        sym[(i, j)] = found[1]
        print(f"pair ({i},{j}) uses {found[0]}; the two primes over p agree at {sum(a == b for a, b in sym[(i, j)].values())}"
              f" of {len(primes)}", flush=True)
    classes = {}
    for n, (m, s) in ns.items():
        c = (two_class(m), kron(-n, q1), kron(-n, q2))
        classes.setdefault(c, []).append((n, s))
    allmat = []
    for bits in range(64):
        allmat.append({pr: (bits >> k) & 1 for k, pr in enumerate(itertools.combinations(range(4), 2))})
    tot_ok = 0
    Mc = {}
    for c, lst in sorted(classes.items()):
        good = []
        for M0 in allmat:
            ok = True
            for n, s in lst:
                M = dict(M0)
                for p in factorint(n):
                    for pr in M:
                        M[pr] ^= sym[pr][p][0]
                if rank_alt(M) != s:
                    ok = False
                    break
            if ok:
                good.append(M0)
        tot_ok += bool(good)
        if len(good) == 1:
            Mc[c] = good[0]
    print(f"classes with a consistent M_c: {tot_ok} of {len(classes)}; with exactly one: {len(Mc)}", flush=True)
    rep = {c: lst[0][0] for c, lst in classes.items()}

    def coord(c):
        n = rep[c]
        return (int(n % 4 == 3), int(n % 8 in (3, 5)), int(int(c[1]) < 0), int(int(c[2]) < 0))
    aff = 0
    for pr in itertools.combinations(range(4), 2):
        pts = [(coord(c), M[pr]) for c, M in Mc.items()]
        if len(pts) < 16:
            continue
        base = [v for x, v in pts if x == (0, 0, 0, 0)]
        b0 = dict(pts)[(0, 0, 0, 0)]
        lin = [b0 ^ dict(pts)[tuple(int(i == k) for i in range(4))] for k in range(4)]
        ok = all((b0 ^ sum(l * xk for l, xk in zip(lin, x))) % 2 == v for x, v in pts)
        aff += ok
        print(f"  entry {pr}: affine in the class: {ok}", flush=True)
    print(f"entries affine in the class: {aff} of 6")
    print("M_c with the 'two' map not guaranteed to be the group structure; see affine test")

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
