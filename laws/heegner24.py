"""Laws 108–109: twists of y² = x³ − x over K = Q(i) by S-units and products of split primes, by a Rédei matrix.

With O = Z[i], χ₀ and primary λ_i as in gaussian.py, distinct p_i ≡ 1 mod 4, 𝔭_i = (λ_i), 𝔫 = 𝔭₁⋯𝔭_k and k₅ the number
of p_i ≡ 5 mod 8, let u ∈ {1, i, 1 + i, 1 − i} and ε_u the quadratic character of (O/8)* with ε_u(λ) = (u/𝔭) at every
primary λ and ε_u(i) = (i/𝔫). Then φ_u((β)) = χ₀(β) ε_u(β) (β/𝔫) β is the character of the twist of y² = x³ − x over K
by u π_𝔫, of conductor (1 + i)^c 𝔫, and

    V_u(𝔫) = 2^(t/4) (2^c N𝔫)^(1/4) |L(φ_u, 1)| / (π |η(i)|²)

is an integer, with (c, t) = (5, 2) at u = 1 ± i, (4, 0) at u = i and k₅ odd, (3, 1) at u = 1 and k₅ odd. Let
c_ij = [(λ_j/𝔭_i) = −1], which is symmetric, L the k × k matrix over F₂ with L_ij = c_ij and L_ii = Σ_(j≠i) c_ij, and
s_i = [(u/𝔭_i) = −1]. Then

    (108) u = 1 ± i:          v₂(V_u) ≥ k + 1,  with equality  ⟺  det(L + diag s) = 1
    (109) u = i, k₅ odd:      v₂(V_u) ≥ k,      with equality  ⟺  det(L + diag s) = 1
          u = 1, k₅ odd:      v₂(V_u) ≥ k,      with equality  ⟺  rank L = k − 1

and with V_u ≠ 0 where they hold. (108) holds at both parities of k₅.
At k₅ even, u = 1 and u = i are open.

The script computes V_u by the approximate functional equation with the root number from two cuts, at one prime
over each p < --max and over two, three and four primes with all choices of conjugates but the first, below
--max2, --max3 and --max4. It checks ε_u against (u/𝔭) at the p < 3000 and that 2^(t/4) makes every value an integer.

Controls: s = 0; s of the other unit, 1 ∓ i for 1 ± i and 1 + i for i; and for u = 1, rank L = k and
det(L + diag m) = 1, m_i = [p_i ≡ 5 mod 8].

usage: uv run --with numpy --with cypari2 python laws/heegner24.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import gaussian
import twist
from gaussian import leg
from twist import rank2, v2

UNITS = {"1": (1, 0), "i": (0, 1), "1+i": (1, 1), "1−i": (1, -1)}
T4 = {("1+i", 1): 2, ("1+i", -1): 2, ("1−i", 1): 2, ("1−i", -1): 2, ("i", -1): 0, ("1", -1): 1}
LAWS = [("(108)", "1+i", 1, "1−i"), ("(108)", "1−i", 1, "1+i"), ("(109)", "i", 0, "1+i"), ("(109)", "1", 0, None)]

G = None
FAMS = None


def init(P):
    global G, FAMS
    G = gaussian.Gauss()
    FAMS = {}
    for u in UNITS:
        for sgn, fam in G.family(UNITS[u], P).items():
            if (u, sgn) in T4:
                FAMS[u, sgn] = fam


def conj(p, r, A, B):
    return (-r) % p, A, -B                                                   # conjugates of primary are primary


def job(w):
    ps, rs, gens = w
    sgn = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1                       # (i/𝔫)
    keys = sorted(key for key in FAMS if key[1] == sgn)
    xs = gaussian.values(G, list(ps), list(rs), [FAMS[key] for key in keys])
    ys = [x * 2 ** (T4[key] / 4) for key, x in zip(keys, xs)]
    return ps, rs, gens, {key: round(y) for key, y in zip(keys, ys)}, max(abs(y - round(y)) for y in ys)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, args.max3 // 65, args.max4 // 1105, 3000) + 1
    P = gaussian.Gauss().primes(top)
    init(P)
    for (u, sgn), (t, c) in FAMS.items():
        assert c == {"1+i": 5, "1−i": 5, "i": 4, "1": 3}[u], (u, sgn, c)
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = pool.map(job, work, chunksize=8)
    print(f"# K = Q(i): {len(rows)} 𝔫, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, all conjugates but the first; values within "
          f"{max(r[4] for r in rows):.1e} of an integer; ε_u checked against (u/𝔭) at the p < 3000")
    c = Counter()
    for ps, rs, gens, vals, _ in rows:
        k = len(ps)
        sgn = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1
        cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
              for i in range(k)]
        c["asym"] += sum(cm[i][j] != cm[j][i] for i in range(k) for j in range(k))

        def lap(s):
            return [[(sum(cm[i]) + s[i]) % 2 if i == j else cm[i][j] for j in range(k)] for i in range(k)]

        def sym(u):
            a, b = UNITS[u]
            return [int(leg(a + b * r, p) == -1) for p, r in zip(ps, rs)]
        for law, u, f, other in LAWS:
            if (u, sgn) not in vals:
                continue
            V = vals[u, sgn]
            fl = k + f
            if u == "1":
                full = rank2(lap([0] * k)) == k - 1
                alt = rank2(lap([int(p % 8 == 5) for p in ps])) == k
                ctl = [rank2(lap([0] * k)) == k, alt]
            else:
                full = rank2(lap(sym(u))) == k
                ctl = [rank2(lap([0] * k)) == k, rank2(lap(sym(other))) == k]
            key = (law, u, "even" if sgn == 1 else "odd")

            def good(x):
                return (V != 0 and v2(V) >= fl and (v2(V) == fl) == x) or (V == 0 and not x)
            c[key, k, "n"] += 1
            c[key, k, "ok"] += good(full)
            c[key, k, "eq"] += V != 0 and v2(V) == fl
            c[key, k, "zero"] += V == 0
            c[key, "ctl0"] += good(ctl[0])
            c[key, "ctl1"] += good(ctl[1])
            c[key, "N"] += 1
    print(f"# c_ij ≠ c_ji at {c['asym']} pairs")
    for law, u, f, other in LAWS:
        for par in ("even", "odd"):
            key = (law, u, par)
            if not c[key, "N"]:
                continue
            ks = sorted({x[1] for x in c if len(x) == 3 and x[0] == key and x[2] == "n"})
            line = "; ".join(f"{k}: {c[key, k, 'ok']} of {c[key, k, 'n']}, at the floor {c[key, k, 'eq']}, zeros "
                             f"{c[key, k, 'zero']}" for k in ks)
            names = ("rank L = k", "det(L + diag m) = 1") if u == "1" else ("s = 0", f"s of {other}")
            print(f"{law} u = {u}, k₅ {par}, v₂ ≥ k + {f}: {line}; controls, {names[0]} {c[key, 'ctl0']}, "
                  f"{names[1]} {c[key, 'ctl1']} of {c[key, 'N']}")


if __name__ == "__main__":
    main()
