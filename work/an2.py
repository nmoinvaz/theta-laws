import pickle, sys, collections, glob
import cypari2
pari = cypari2.Pari()
def solve_rank(rows, rhs, n):
    # gaussian over F2 with ints as bitsets; return (consistent, rank, nrows)
    piv = {}
    inc = 0
    for r, b in zip(rows, rhs):
        v = r | (b << n)
        while v & ((1 << n) - 1):
            h = (v & ((1 << n) - 1)).bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
        else:
            if v >> n: inc += 1
    return inc == 0, len(piv), len(rows), inc
for fn in sorted(glob.glob("fam_*_*.pkl")):
    d, q, X = map(int, fn[4:-4].split("_"))
    rows = pickle.load(open(fn, "rb"))
    for mode in ("cls", "cls+eps", "none"):
        primes = sorted({p for m, fa, r1, r2, s in rows for p in fa})
        pidx = {p: i for i, p in enumerate(primes)}
        def key(m, fa):
            n = m // q if m % 2 else m // (4 * q)
            c2 = ("m", m % 8) if m % 2 else ("4n", (m // 4) % 8)
            eps = int(pari.kronecker(-n, q))
            return (c2, eps) if mode == "cls+eps" else (c2,) if mode == "cls" else ()
        keys = sorted({key(m, fa) for m, fa, *_ in rows}, key=str)
        kidx = {k: len(primes) + i for i, k in enumerate(keys)}
        N = len(primes) + len(keys)
        A = []; b = []
        for m, fa, r1, r2, s in rows:
            v = 1 << kidx[key(m, fa)]
            for p in fa: v ^= 1 << pidx[p]
            A.append(v); b.append(int(s == 2))
        ok, rk, ne, inc = solve_rank(A, b, N)
        print(f"d={d} q={q}: {ne} twists, {len(primes)} primes, {len(keys)} constants ({mode}): rank {rk}, equations beyond rank {ne - rk}, inconsistent {inc}")
