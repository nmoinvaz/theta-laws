"""Laws 83–87: U(𝔫) and W(𝔫) at d = 7 by a Rédei matrix, and the next power of 2 by quartic symbols on its kernel.

With 𝔫 = 𝔭₁⋯𝔭_k, λ_i, U(𝔫) and W(𝔫) as in (72), at d = 7, z₇ = (1 + √−7)/2, z₇ z̄₇ = 2 and 𝔭_i = (p_i, z₇ − r_i), let
c_ij = [(λ_j/𝔭_i) = −1] and R the k × k matrix over F₂ with

    R_ii = s_i + Σ_(j≠i) c_ij,    R_ij = c_ij,

s_i = [p_i ≡ 3 mod 4] for U, where an odd number of p_i are ≡ 3 mod 4, and s_i = [λ_i ≡ −1 mod z₇²] for W. Then

    (83) v₂(U(𝔫)) ≥ k − 1, with equality ⟺ det R = 1
    (84) v₂(W(𝔫)) ≥ k,     with equality ⟺ det R = 1
    (85) v₂(U(𝔫)) ≥ k − 1 + corank R,   v₂(W(𝔫)) ≥ k + corank R

At one prime these are (52) and the line of (58) at d = 7, and at two they are (68). Let R have corank 1, y ≠ 0 with
y R = 0, and every p_i with y_i = 1 be ≡ 1 mod 4; let μ_j = ±λ_j ≡ 1 mod z₇² and m = Π_(y_j = 0) μ_j. Then

    (86) W(𝔫):  v₂ = k + 1  ⟺  Π_(y_i = 1) (√−7 m/𝔭_i)₄ (z₇/𝔭_i) = −1
    (87) U(𝔫):  v₂ = k      ⟺  Π_(y_i = 1) (m/𝔭_i)₄ (z̄₇/𝔭_i) = −1

with the quartic symbols ±1, as their arguments are squares mod 𝔭_i. At one prime (86) is (67).

The script computes the values as heegner16.py does: at one prime over each p < --max; over two, three and four
primes with all choices of conjugates but the first, below --max2, --max3, --max4; and over products of primes
≡ 1 mod 4 alone, below --one2, --one3, --one4.

Controls: in (83) and (84) s = 0, and the other case's s; in (85) the corank with s = 0; in (86) and (87) the other
prime over 2, and the quartic symbols alone.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner19.py [--max 300000] [--max2 100000]
       [--max3 300000] [--max4 4000000] [--one2 1000000] [--one3 3000000] [--one4 30000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import cypari2

from heegner import eta2, isprime
from heegner16 import lval

D = 7


def prime(pari, p):
    """(r, A, B): 𝔭 = (p, z₇ − r) = (A + B z₇), with (A + B z₇/√−7) = 1"""
    r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari("x^2 - x + 2"), p))
    A, B = (int(x) for x in pari(f"qfbsolve(Qfb(1, 1, 2), {p})"))
    if (A + B * r) % p:
        A, B = A + B, -B
    s = 1 if pow((A + 4 * B) % 7, 3, 7) == 1 else -1                    # z₇ ≡ 4 mod √−7
    return r, s * A, s * B


def job(w):
    ps, rs, gens = w
    e = 1 - sum(p % 4 == 3 for p in ps) % 2
    x = (D ** e * math.prod(ps)) ** 0.25 * abs(lval(D, list(ps), list(rs), e)) / (math.pi * eta2(D))
    return ps, rs, gens, round(x), abs(x - round(x))


def leg(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def q4(x, p):
    """the quartic symbol bit of x mod p ≡ 1 mod 4, or None if x is not a square"""
    x %= p
    if leg(x, p) != 1:
        return None
    return int(pow(x, (p - 1) // 4, p) == p - 1)


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def info(p, r, A, B):
    return {"p": p, "r": r, "A": A, "B": B, "m": int(p % 4 == 3), "u": int((A + 2 * B) % 4 == 3),
            "z": int(leg(r, p) == -1), "zb": int(leg(1 - r, p) == -1)}


def cbit(P, Q):
    return int(leg(Q["A"] + Q["B"] * P["r"], P["p"]) == -1)


def matrix(ps, s):
    return [[(s(P) + sum(cbit(P, Q) for Q in ps if Q is not P)) % 2 if P is Q else cbit(P, Q) for Q in ps]
            for P in ps]


def rank2(M):
    M = [list(row) for row in M]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((r for r in range(rk, len(M)) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                M[r] = [x ^ y for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


def left_kernel(M):
    n = len(M)
    return next(y for y in itertools.product((0, 1), repeat=n)
                if any(y) and all(sum(y[i] * M[i][j] for i in range(n)) % 2 == 0 for j in range(n)))


def second(ps, y, w, two="own"):
    """the bit of (86) (w) or (87) (not w), None where a p_i with y_i = 1 is ≡ 3 mod 4 or a symbol is undefined"""
    t = 0
    for i, P in enumerate(ps):
        if not y[i]:
            continue
        if P["m"]:
            return None
        p = P["p"]
        x = (2 * P["r"] - 1) % p if w else 1                              # √−7 ≡ 2r − 1 mod 𝔭
        for j, Q in enumerate(ps):
            if not y[j]:
                x = x * (-1 if Q["u"] else 1) * (Q["A"] + Q["B"] * P["r"]) % p
        b = q4(x, p)
        if b is None:
            return None
        z = {"own": P["z"] if w else P["zb"], "other": P["zb"] if w else P["z"], "none": 0}[two]
        t ^= b ^ z
    return t


def products(P, k, top, only1):
    keys = sorted(p for p in P if not only1 or p % 4 == 1)

    def rec(start, left, prod):
        for i in range(start, len(keys)):
            q = keys[i]
            if prod * q ** left >= top:
                return
            if left == 1:
                yield (q,)
            else:
                for rest in rec(i + 1, left - 1, prod * q):
                    yield (q,) + rest
    for ps in rec(0, k, 1):
        for flips in itertools.product((0, 1), repeat=k - 1):
            rs, gens = [], []
            for p, f in zip(ps, (0,) + flips):
                r, A, B = P[p]
                rs.append(r if not f else (1 - r) % p)
                gens.append((A, B) if not f else (A + B, -B))              # 𝔭̄ = (p, z₇ − (1 − r))
            yield ps, tuple(rs), tuple(gens)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=300000)
    ap.add_argument("--max2", type=int, default=100000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=4000000)
    ap.add_argument("--one2", type=int, default=1000000)
    ap.add_argument("--one3", type=int, default=3000000)
    ap.add_argument("--one4", type=int, default=30000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    top = max(args.max, args.max2 // 11, args.max3 // 253, args.max4 // 7337, args.one2 // 29, args.one3 // 1073,
              args.one4 // 56869) + 1
    P = {p: prime(pari, p) for p in range(3, top) if p != 7 and isprime(p) and leg(-7, p) == 1}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t, t1 in ((2, args.max2, args.one2), (3, args.max3, args.one3), (4, args.max4, args.one4)):
        work += list(products(P, k, t, False))
        work += [w for w in products(P, k, t1, True) if math.prod(w[0]) >= t]
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs) as pool:
        rows = pool.map(job, work, chunksize=16)
    print(f"# d = 7: {len(rows)} 𝔫, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, and over primes ≡ 1 mod 4 alone below {args.one2:,}, {args.one3:,}, "
          f"{args.one4:,}; values within {max(r[4] for r in rows):.1e} of an integer")

    c = Counter()
    for ps, rs, gens, V, _ in rows:
        ps = [info(p, r, A, B) for p, r, (A, B) in zip(ps, rs, gens)]
        k = len(ps)
        w = sum(P["m"] for P in ps) % 2 == 0
        case = "W" if w else "U"
        fl = k if w else k - 1
        own = (lambda P: P["u"]) if w else (lambda P: P["m"])
        other = (lambda P: P["m"]) if w else (lambda P: P["u"])
        M = matrix(ps, own)
        cr = k - rank2(M)
        for tag, s in (("law", own), ("s = 0", lambda P: 0), ("other s", other)):
            Dt = int(rank2(matrix(ps, s)) == k)
            good = (V != 0 and v2(V) >= fl and (v2(V) == fl) == bool(Dt)) or (V == 0 and not Dt)
            c[case, tag, k, "n"] += 1
            c[case, tag, k, "ok"] += good
        c[case, k, "floor"] += V != 0 and v2(V) == fl
        c[case, k, "zero"] += V == 0
        c[case, "bound", "n"] += 1
        c[case, "bound", "ok"] += V == 0 or v2(V) >= fl + cr
        c[case, "bound", "ctl"] += V == 0 or v2(V) >= fl + (k - rank2(matrix(ps, lambda P: 0)))
        c[case, "bound", "tight"] += V != 0 and cr >= 2 and v2(V) == fl + cr
        c[case, "bound", "cr2"] += cr >= 2
        if cr != 1 or V == 0:
            continue
        y = left_kernel(M)
        t = second(ps, y, w)
        if t is None:
            c[case, "second", "undefined"] += 1
            continue
        hit = v2(V) == fl + 1
        c[case, "second", k, "n"] += 1
        c[case, "second", k, "ok"] += bool(t) == hit
        c[case, "second", "hit"] += hit
        c[case, "second", "other 2"] += bool(second(ps, y, w, two="other")) == hit
        c[case, "second", "quartic alone"] += bool(second(ps, y, w, two="none")) == hit
    for name, case in (("(83)", "U"), ("(84)", "W")):
        ks = sorted(k for (cs, tag, k, x) in [key for key in c if len(key) == 4] if cs == case and tag == "law"
                    and x == "n")
        line = "; ".join(f"{k} primes: {c[case, 'law', k, 'ok']} of {c[case, 'law', k, 'n']}, v₂ = floor at "
                         f"{c[case, k, 'floor']}, zeros {c[case, k, 'zero']}" for k in ks)
        ctl = ", ".join(f"{tag} {sum(c[case, tag, k, 'ok'] for k in ks)} of {sum(c[case, tag, k, 'n'] for k in ks)}"
                        for tag in ("s = 0", "other s"))
        print(f"{name} {case}(𝔫): {line}; controls, {ctl}")
    for case in ("U", "W"):
        print(f"(85) {case}(𝔫): the bound at {c[case, 'bound', 'ok']} of {c[case, 'bound', 'n']}, attained at "
              f"{c[case, 'bound', 'tight']} of {c[case, 'bound', 'cr2']} with corank ≥ 2; control, the corank with "
              f"s = 0: {c[case, 'bound', 'ctl']}")
    for name, case in (("(86)", "W"), ("(87)", "U")):
        ks = sorted(k for key in c if len(key) == 4 and key[:2] == (case, "second") and key[3] == "n"
                    for k in [key[2]])
        n = sum(c[case, "second", k, "n"] for k in ks)
        line = "; ".join(f"{k} primes: {c[case, 'second', k, 'ok']} of {c[case, 'second', k, 'n']}" for k in ks)
        print(f"{name} {case}(𝔫), corank 1, kernel on primes ≡ 1 mod 4: {line}; v₂ = floor + 1 at "
              f"{c[case, 'second', 'hit']}; kernel on a prime ≡ 3 mod 4 at {c[case, 'second', 'undefined']}; "
              f"controls, the other prime over 2 {c[case, 'second', 'other 2']} of {n}, the quartic symbols alone "
              f"{c[case, 'second', 'quartic alone']} of {n}")


if __name__ == "__main__":
    main()
