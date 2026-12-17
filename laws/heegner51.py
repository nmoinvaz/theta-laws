"""Laws 153–154: the floors of (108) and (109) over Q(i) at every weight from 2 to 2 TOP + 2, and their differences.

With O = Z[i], 𝔫 = 𝔭₁⋯𝔭_k, k₅, u ∈ {1, i, 1 + i, 1 − i}, ε_u, the Rédei matrix L and s_i as in heegner24.py, and

    X_j(u) = j! (2^(c+t) N𝔫)^((2j+1)/4) |L(φ_u^(j), j + 1)| / (π^(j+1) |η(i)|^(2(2j+1)))

with φ_u^(j)((β)) = (χ₀ ε_u)(β)^(2j+1) (β/𝔫) β^(2j+1) as in heegner44.py and (c, t) of heegner24.py, (5, 2) at
u = 1 ± i, (4, 0) at u = i and (3, 1) at u = 1, so X₀ = V_u. Let

    F_j = 4j + 1 at u = 1 ± i,   3j + [j odd] at u = i,   3j + 2⌊(j + 2)/4⌋ at u = 1.

At u = 1 ± i at both parities of k₅, and at u = 1 and i where k₅ is odd, for every j,

    (153)  v₂(X_j(u)) ≥ k + F_j,  with equality  ⟺  the condition of (108) or (109) for v₂(V_u) = k + F_0

with X_j ≠ 0 where it holds. So X_j(u) is at its floor at one weight exactly where it is at all of them. At u = 1 ± i,
where X_j is at its floor, let Z_j = ±X_j/2^(k+F_j) with Z_j ≡ 1 mod 4 and (∇Z)_j = Z_(j+1) − Z_j. Then

    (154)  v₂(∇^ℓ Z_j) ≥ 3⌊ℓ/4⌋ + 2 [4 ∤ ℓ]

with equality at every 𝔫 and every j where ℓ ≡ 0 or 3 mod 4. The script also checks the part of Z_j that every 𝔫
shares: Z_(j+3) Z_(j+1)³ / (Z_(j+2)³ Z_j), 1 for any Z_j = a b^j c^(j²), is 13 or 5 mod 16 at even or odd j, and
29 or 5 mod 32 at one prime.

The script computes X_j by fixedpoint.py, at one prime below --max and at products of two and three below --max2
and --max3, with all choices of conjugates but the first, for j ≤ --top, with more terms and digits past 15. It
finds the least s ≥ 0 that makes 2^(s(2j+1)/4) times every value an integer and checks s = t.

Controls: in (153), the condition of the other unit, 1 ∓ i for 1 ± i and 1 + i for i, and rank L = k for u = 1. In
(154), the bound plus 1, the values unsigned, and units 1 and i in place of 1 ± i.

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner51.py [--max 2500] [--max2 1500]
       [--max3 4500] [--top 15] [--jobs 4] [--dump PREFIX | --load PREFIX]
"""

import argparse
import math
import multiprocessing
import pickle
from collections import Counter

import mpmath

import fixedpoint
import gaussian
import heegner24
import twist
from gaussian import leg
from twist import legtab, rank2, v2

T = {"1+i": 2, "1−i": 2, "i": 0, "1": 1}
C = {"1+i": 5, "1−i": 5, "i": 4, "1": 3}
OTHER = {"1+i": "1−i", "1−i": "1+i", "i": "1+i"}
KEYS = [("1+i", 1), ("1+i", -1), ("1−i", 1), ("1−i", -1), ("i", -1), ("1", -1)]

G = None
FAMS = None
TOP = 15
DPS = 120


def F(u, j):
    return {"1+i": 4 * j + 1, "1−i": 4 * j + 1, "i": 3 * j + j % 2, "1": 3 * j + 2 * ((j + 2) // 4)}[u]


def bound(ell):
    return 3 * (ell // 4) + 2 * (ell % 4 != 0)


def init(P, top):
    global G, FAMS, TOP, DPS
    G, TOP = gaussian.Gauss(), top
    FAMS = {(u, par): fam for u, x in heegner24.UNITS.items() for par, fam in G.family(x, P).items()}
    fixedpoint.S, DPS = (640, 120) if top <= 15 else (1100, 220)              # more terms and digits past j = 15


def job(w):
    """(ps, rs, gens, {u: (s, {j: X_j})}, err) at the units the laws cover"""
    ps, rs, gens = w
    par = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1
    names = [u for u, q in KEYS if q == par]
    fams = [FAMS[u, par] for u in names]
    vals = {j: [abs(x) for x, _ in fixedpoint.gauss_values(G, list(ps), list(rs), fams, j, legtab, DPS)]
            for j in range(TOP + 1)}
    out, err = {}, 0.0
    for i, u in enumerate(names):
        assert fams[i][1] == C[u], (u, fams[i][1])
        for s in range(4):
            X = {j: v[i] * mpmath.mpf(2) ** (mpmath.mpf(s * (2 * j + 1)) / 4) for j, v in vals.items()}
            if all(abs(x - mpmath.nint(x)) < 1e-8 for x in X.values()):
                break
        else:
            raise AssertionError(f"no power of 2^(1/4) makes the values integers at {ps} {u}")
        err = max([err] + [float(abs(x - mpmath.nint(x))) for x in X.values()])
        out[u] = (s, {j: int(mpmath.nint(x)) for j, x in X.items()})
    return ps, rs, gens, out, err


def condition(ps, rs, gens, u, alt=False):
    """the condition of (108) or (109) for equality at weight 2; alt: the control"""
    k = len(ps)
    cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)] for i in range(k)]

    def lap(s):
        return [[(sum(cm[i]) + s[i]) % 2 if i == j else cm[i][j] for j in range(k)] for i in range(k)]
    if u == "1":
        return rank2(lap([0] * k)) == (k if alt else k - 1)
    a, b = heegner24.UNITS[OTHER[u] if alt else u]
    return rank2(lap([int(leg(a + b * r, p) == -1) for p, r in zip(ps, rs)])) == k


def diffs(Z):
    """{ℓ: [v₂ of (∇^ℓ Z)_j over j]}"""
    out, D = {}, list(Z)
    for ell in range(1, len(Z)):
        D = [b - a for a, b in zip(D, D[1:])]
        out[ell] = [v2(x) if x else 99 for x in D]
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=2500)
    ap.add_argument("--max2", type=int, default=1500)
    ap.add_argument("--max3", type=int, default=4500)
    ap.add_argument("--top", type=int, default=15)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--dump")
    ap.add_argument("--load")
    args = ap.parse_args()
    top = args.top
    P = gaussian.Gauss().primes(max(args.max, args.max2 // 5, args.max3 // 65, 3000) + 1)
    if args.load:
        rows = pickle.load(open(args.load + ".pkl", "rb"))
    else:
        work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
        for k, t in ((2, args.max2), (3, args.max3)):
            work += list(twist.products(P, k, t, heegner24.conj))
        work.sort(key=lambda w: -math.prod(w[0]))
        with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P, top)) as pool:
            rows = list(pool.imap_unordered(job, work, chunksize=1))
        if args.dump:
            pickle.dump(rows, open(args.dump + ".pkl", "wb"))
    rows.sort(key=lambda r: (len(r[0]), r[0], r[1]))
    nk = Counter(len(r[0]) for r in rows)
    big = max(max(x for _, X in r[3].values() for x in X.values()) for r in rows)
    print(f"# K = Q(i): {len(rows)} 𝔫, {nk[1]} one prime below {args.max:,}, {nk[2]} two below {args.max2:,}, "
          f"{nk[3]} three below {args.max3:,}, all conjugates but the first; weights 2 to {2 * top + 2}; values "
          f"within {max(r[4] for r in rows):.1e} of an integer up to {float(big):.1e}")
    c = Counter()
    for ps, rs, gens, out, _ in rows:
        for u, (s, X) in out.items():
            c["s", s == T[u]] += 1
    print(f"# s = t at {c['s', True]} of {c['s', True] + c['s', False]} (𝔫, u)")

    c = Counter()
    zs = {"1+i": [], "1−i": [], "i": [], "1": []}
    reach = {u: set() for u in zs}
    ones = []
    for ps, rs, gens, out, _ in rows:
        k = len(ps)
        par = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1
        for u, (s, X) in out.items():
            key = (u, par, k)
            fl = [k + F(u, j) for j in range(top + 1)]
            at = [X[j] != 0 and v2(X[j]) == fl[j] for j in range(top + 1)]
            above = all(X[j] == 0 or v2(X[j]) >= fl[j] for j in range(top + 1))
            full = condition(ps, rs, gens, u)
            c[key, "n"] += 1
            c[key, "ok"] += above and all(a == full for a in at)
            c[key, "at"] += full
            c[key, "zero"] += any(X[j] == 0 for j in range(top + 1))
            c[key, "ctl"] += all(a == condition(ps, rs, gens, u, True) for a in at)
            if k == 1:
                reach[u] |= {j for j in range(top + 1) if at[j]}
            if all(at):
                zs[u].append([X[j] >> fl[j] for j in range(top + 1)])
                if u in ("1+i", "1−i"):
                    ones.append((k, zs[u][-1]))
    for u, par in KEYS:
        ks = sorted({key[0][2] for key in c if len(key) == 2 and key[1] == "n" and key[0][:2] == (u, par)})
        line = "; ".join(f"k = {k}: {c[(u, par, k), 'ok']} of {c[(u, par, k), 'n']}, at the floor "
                         f"{c[(u, par, k), 'at']}, a zero at {c[(u, par, k), 'zero']}" for k in ks)
        ctl = sum(c[(u, par, k), "ctl"] for k in ks)
        name = "rank L = k" if u == "1" else f"the condition of {OTHER[u]}"
        print(f"(153) u = {u}, k₅ {'odd' if par == -1 else 'even'}: {line}; control, {name} "
              f"{ctl} of {sum(c[(u, par, k), 'n'] for k in ks)}")
    print("# (153) the floor at one prime is reached at every j ≤ "
          f"{top} at u = " + ", ".join(f"{u} {'yes' if reach[u] == set(range(top + 1)) else 'no'}"
                                      for u in ("1+i", "1−i", "i", "1")))

    B = {ell: bound(ell) for ell in range(1, top + 1)}
    for name, group in (("1 ± i", zs["1+i"] + zs["1−i"]), ("i, control", zs["i"]), ("1, control", zs["1"])):
        least = {ell: 99 for ell in B}
        ok = plus = unsigned = exact = 0
        for Z in group:
            d = diffs([z if z % 4 == 1 else -z for z in Z])
            du = diffs(Z)
            for ell in B:
                least[ell] = min(least[ell], min(d[ell]))
            ok += all(min(d[ell]) >= B[ell] for ell in B)
            plus += all(min(d[ell]) >= B[ell] + 1 for ell in B if ell % 4 in (1, 2))
            unsigned += all(min(du[ell]) >= B[ell] for ell in B)
            exact += all(x == B[ell] for ell in B if ell % 4 in (0, 3) for x in d[ell])
        reached = sum(least[ell] == B[ell] for ell in B)
        print(f"(154) u = {name}: {ok} of {len(group)} 𝔫 at every ℓ ≤ {top} and j; bound reached at {reached} of "
              f"{len(B)} ℓ; equality at every j where ℓ ≡ 0, 3 mod 4 at {exact}; controls, bound + 1 where "
              f"ℓ ≡ 1, 2 mod 4 {plus}, unsigned {unsigned}; least {[least[ell] for ell in B]}")
    print(f"# (154) bound {[B[ell] for ell in B]}")
    M = 2 ** 64
    S = []
    for k, Z in ones:
        Z = [z if z % 4 == 1 else -z for z in Z]
        S.append((k, [Z[j + 3] * Z[j + 1] ** 3 * pow(Z[j + 2] ** 3 * Z[j], -1, M) % M for j in range(top - 2)]))
    mod16 = sum(all(x % 16 == (13 if j % 2 == 0 else 5) for j, x in enumerate(r)) for k, r in S)
    one = [r for k, r in S if k == 1]
    mod32 = sum(all(x % 32 == (29 if j % 2 == 0 else 5) for j, x in enumerate(r)) for r in one)
    more = sum(all(x % 32 == (29 if j % 2 == 0 else 5) for j, x in enumerate(r)) for k, r in S if k > 1)
    print(f"# (154) Z_(j+3) Z_(j+1)³ / (Z_(j+2)³ Z_j) ≡ 13 at even j and 5 at odd j mod 16 at {mod16} of {len(S)} 𝔫; "
          f"29 and 5 mod 32 at {mod32} of {len(one)} at one prime, {more} of {len(S) - len(one)} at more")


if __name__ == "__main__":
    main()
