"""Laws 77–82: twists over K = Q(√−2) by products of split primes, decided by a Rédei matrix.

O = Z[√−2]. For distinct split primes p_i ≡ 1, 3 mod 8, p_i > 3, let 𝔭_i = (p_i, √−2 − r_i), λ_i = a_i + b_i √−2 a
generator, 𝔫 = 𝔭₁⋯𝔭_k, and k₁, k₃ the numbers of p_i ≡ 1 and ≡ 3 mod 8. The classes of (O/4√−2)* are (a mod 8, b mod
4), a odd. ε_E is the character of E: y² = x³ + x² − 3x + 1, odd, of conductor (√−2)⁵; for u = 1, −1, √−2, −√−2, ε_u
is the even quadratic character mod 4√−2 with ε_u(λ) = (u/𝔭) at every split 𝔭 = (λ). With ε = ε_u where k₃ is odd and
ε = ε_E ε_u where k₃ is even, φ_u((β)) = ε(β) (β/𝔫) β is a Hecke character, of conductor (√−2)^c 𝔫, and

    V_u(𝔫) = (2^c N𝔫)^(1/4) |L(φ_u, 1)| / (π |η(√−2)|² √2)

is an integer. At k₃ even, V_u is the twist of E over K by u π_𝔫; at k₃ odd, of Hopkins' series (55) by (u/·).

Let α_i = [(2/p_i)₄ = −1], β_i = [(−4/p_i)₈ = −1] at p_i ≡ 1 mod 8, e_i = α_i there and e_i = [χ₋₈(a_i) χ₋₄(b_i) = −1]
at p_i ≡ 3 mod 8, and c_ij = [(λ_j/𝔭_i) = −1]. For a bit s, R_s is the k₁ × k₁ matrix over F₂ on the p_i ≡ 1 mod 8:

    (R_s)_ii = s_i + Σ_(j≠i) c_ij  (over all j),    (R_s)_ij = c_ij,

and R̂_z is R_(α+β) bordered by a row and column for 2, with entries α_i and corner z + Σ_j e_j (over all j). With
f = k₁ + ⌊k₃/2⌋, v₂(V_u) ≥ f + δ and

    (77) k₃ even, u = ±√−2:  v₂(V_u) = f      ⟺  det R_β = 1
    (78) k₃ odd,  u = ±1:    v₂(V_u) = f      ⟺  det R_β = 1
    (79) k₃ odd,  u = ±√−2:  v₂(V_u) = f + 1  ⟺  det R_(α+β) = 1
    (80) k₃ even, u = ±1:    v₂(V_u) = f + 1  ⟺  det R̂_z = 1,  z = [u = −1]

with the empty determinant 1. So L(φ_u, 1) ≠ 0 wherever the determinant is 1. At one prime p ≡ 1 mod 8, u = 1, R̂ is
zero in class A, (2/p)₄ = (−4/p)₈ = 1, and [[1, 0], [0, 0]] in class B, (2/p)₄ = 1 = −(−4/p)₈. There, for every
primitive 8th root of unity ζ mod p,

    (81) class A:  V_1(𝔭) ≡ 8 (mod 16)  ⟺  ((1 + ζ)/p) = −1
    (82) class B:  V_1(𝔭) ≡ 8 (mod 16)  ⟺  (2/p)₈ = 1

The script computes V_u by the approximate functional equation with the root number from two cuts, at one prime over
each p < --max, at both 𝔭₁𝔭₂ and 𝔭₁𝔭̄₂ over p₁p₂ < --max2, and at all choices of conjugates but the first over three and
four primes below --max3 and --max4. It checks ε_u(λ) = (u/𝔭) and the character of E by a_p at the split p < 3000.
(81) and (82) were found below --cut, by quartic and octic symbols of products of the 2-units of Q(ζ₈).

Controls: in (77) and (78) s = 0 and s = α for s = β; in (79) s = β for α + β; in (80) R_β without the row for 2, and
the other z; in (81) ((1 + ζ²)/p) for ((1 + ζ)/p); in (82) (−1/p)₈ for (2/p)₈.

usage: uv run --with numpy --with cypari2 python laws/heegner18.py [--max 500000] [--max2 150000] [--max3 400000]
       [--max4 3000000] [--cut 150000] [--jobs 4]
"""

import argparse
import cmath
import itertools
import math
import multiprocessing
from collections import Counter

import cypari2
import numpy as np

from heegner import isprime

CELLS = [(a, b) for a in (1, 3, 5, 7) for b in range(4)]
BASIS = [(1, 1), (1, 2), (1, 3)]                                         # 1 + √−2, 1 + 2√−2, 1 + 3√−2
EVEN = {"1": (1, 1, 1), "-sqrt-2": (1, 1, -1), "sqrt-2": (-1, 1, 1), "-1": (-1, 1, -1)}
EPS_E = (-1, -1, -1)
U = ("1", "-1", "sqrt-2", "-sqrt-2")
ETA2 = None


def mul(x, y):
    """classes mod 4√−2: (a + b√−2)(c + d√−2)"""
    return (x[0] * y[0] - 2 * x[1] * y[1]) % 8, (x[0] * y[1] + x[1] * y[0]) % 4


def character(vals):
    """the quadratic character mod 4√−2 with these values on BASIS, as a table on CELLS"""
    t = {(1, 0): 1}
    todo = [(1, 0)]
    while todo:
        x = todo.pop()
        for g, v in zip(BASIS, vals):
            y = mul(x, g)
            if y not in t:
                t[y] = t[x] * v
                todo.append(y)
            assert t[y] == t[x] * v
    assert sorted(t) == CELLS
    return t


def conductor(t):
    """c with conductor (√−2)^c at 2: the least c whose kernel classes all have value 1"""
    one = {0: lambda a, b: True, 2: lambda a, b: b % 2 == 0, 3: lambda a, b: a % 4 == 1 and b % 2 == 0,
           4: lambda a, b: a % 4 == 1 and b % 4 == 0, 5: lambda a, b: a == 1 and b == 0}
    return next(c for c in (0, 2, 3, 4, 5) if all(v == 1 for (a, b), v in t.items() if one[c](a, b)))


def series(odd):
    """u → (table, c) for the four characters of one parity"""
    out = {}
    for u in U:
        vals = EVEN[u] if not odd else tuple(x * y for x, y in zip(EVEN[u], EPS_E))
        t = character(vals)
        out[u] = (t, conductor(t))
    return out


def legtab(p):
    t = np.zeros(p)
    for x in range(1, p):
        t[x * x % p] = 1
    return np.where(t == 1, 1.0, -1.0) * (np.arange(p) != 0)


def init():
    global ETA2
    z = 1j * math.sqrt(2)
    q = cmath.exp(2j * math.pi * z)
    e = cmath.exp(2j * math.pi * z / 24)
    for n in range(1, 40):
        e *= 1 - q ** n
    ETA2 = abs(e) ** 2                                                   # |η(√−2)|²


def lval(ps, rs, t, c, phase=False, j=0):
    """L(φ, j + 1) for φ((β)) = t(β) (β/𝔫) β^(2j+1); with phase, (the value, the root number)"""
    sq = math.sqrt(8 * 2 ** c * math.prod(ps))
    M = int((12 + 3 * j) * sq) + 10
    an = np.zeros(M + 1, dtype=complex)
    A = np.array([[t[(a, b)] if a % 2 else (1 if c == 0 else 0) for b in range(4)] for a in range(8)], dtype=float)
    legs = [legtab(p) for p in ps]
    for b in range(0, int(math.sqrt(M / 2)) + 1):
        lim = int(math.sqrt(M - 2 * b * b))
        a = np.arange(-lim, lim + 1)
        if b == 0:
            a = a[a > 0]
        n = a * a + 2 * b * b
        keep = (n > 0) & (n <= M)
        a, n = a[keep], n[keep]
        chi = A[a % 8, b % 4]
        for p, r, leg in zip(ps, rs, legs):
            chi = chi * leg[(a + b * r) % p]
        np.add.at(an, n, chi * (a + 1j * b * math.sqrt(2)) ** (2 * j + 1))
    n = np.arange(1, M + 1)
    an = an[1:]
    nn = n.astype(float) ** (j + 1)

    def cut(y):
        q, s = np.ones_like(y), np.ones_like(y)
        for m in range(1, j + 1):
            q = q * y / m
            s = s + q
        return np.exp(-y) * s                                            # Γ(j + 1, y)/j!

    def half(x):
        return (np.sum(an / nn * cut(2 * np.pi * n * x / sq)),
                np.sum(np.conj(an) / nn * cut(2 * np.pi * n / (x * sq))))
    a1, b1 = half(1.0)
    a2, b2 = half(1.25)
    w = (a1 - a2) / (b2 - b1)                                            # the root number, from two cuts
    return (a1 + w * b1, w) if phase else a1 + w * b1


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 8 == 3 for p in ps)
    S = series(k3 % 2 == 0)
    vals, err = {}, 0.0
    for u in U:
        t, c = S[u]
        x = (2 ** c * math.prod(ps)) ** 0.25 * abs(lval(ps, rs, t, c)) / (math.pi * ETA2 * math.sqrt(2))
        vals[u] = round(x)
        err = max(err, abs(x - round(x)))
    return ps, rs, gens, vals, err


def split(pari, top):
    """p → (r, a, b) for split p ≡ 1, 3 mod 8, with 𝔭 = (p, √−2 − r) = (a + b√−2)"""
    out = {}
    for p in range(11, top):
        if p % 8 in (1, 3) and isprime(p):
            r = min(int(pari.lift(x)) for x in pari.polrootsmod(pari("x^2 + 2"), p))
            a, b = (int(x) for x in pari(f"qfbsolve(Qfb(1, 0, 2), {p})"))
            if (a + b * r) % p:
                b = -b
            out[p] = (r, a, b)
    return out


def leg(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p - 1) // 2, p) == 1 else -1)


def v2(n):
    return 99 if n == 0 else (n & -n).bit_length() - 1


def det2(M):
    """determinant over F₂"""
    M = [row[:] for row in M]
    n = len(M)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c]), None)
        if piv is None:
            return 0
        M[c], M[piv] = M[piv], M[c]
        for r in range(c + 1, n):
            if M[r][c]:
                M[r] = [x ^ y for x, y in zip(M[r], M[c])]
    return 1


def bits(p, r, a, b):
    if p % 8 == 1:
        al = int(pow(2, (p - 1) // 4, p) != 1)                           # (2/p)₄
        be = int(pow(p - 4, (p - 1) // 8, p) != 1)                       # (−4/p)₈
        return {"p": p, "r": r, "a": a, "b": b, "one": True, "alpha": al, "beta": be, "e": al}
    e = int((a % 8 in (5, 7)) != (b % 4 == 3))                           # χ₋₈(a) χ₋₄(b) = −1
    return {"p": p, "r": r, "a": a, "b": b, "one": False, "alpha": 0, "beta": 0, "e": e}


def cbit(P, Q):
    """[(λ_Q/𝔭_P) = −1]"""
    return int(leg(Q["a"] + Q["b"] * P["r"], P["p"]) == -1)


def redei(ps, s):
    ones = [P for P in ps if P["one"]]
    R = [[0] * len(ones) for _ in ones]
    for i, P in enumerate(ones):
        R[i][i] = (s(P) + sum(cbit(P, Q) for Q in ps if Q is not P)) % 2
        for j, Q in enumerate(ones):
            if j != i:
                R[i][j] = cbit(P, Q)
    return R


def bordered(ps, z):
    R = redei(ps, lambda P: P["alpha"] + P["beta"])
    ones = [P for P in ps if P["one"]]
    for row, P in zip(R, ones):
        row.append(P["alpha"])
    R.append([P["alpha"] for P in ones] + [(z + sum(P["e"] for P in ps)) % 2])
    return R


def det(M):
    return det2(M) if M else 1


def zeta8(p):
    g = 2
    while pow(g, (p - 1) // 2, p) == 1:
        g += 1
    z = pow(g, (p - 1) // 8, p)
    return [pow(z, j, p) for j in (1, 3, 5, 7)]


def products(P, k, top):
    keys = sorted(P)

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
        for fl in itertools.product((1, -1), repeat=k - 1):
            fl = (1,) + fl
            rs = tuple(P[p][0] if f == 1 else p - P[p][0] for p, f in zip(ps, fl))
            yield ps, rs, tuple((P[p][1], f * P[p][2]) for p, f in zip(ps, fl))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=500000)
    ap.add_argument("--max2", type=int, default=150000)
    ap.add_argument("--max3", type=int, default=400000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--cut", type=int, default=150000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    P = split(pari, max(args.max, args.max2 // 3, args.max3 // 33, args.max4 // 561) + 1)

    # the characters: ε_u(λ) = (u/𝔭), and ε_E λ + its conjugate = a_p of E
    E = pari.ellinit([0, 1, 0, -3, 1])
    tE = character(EPS_E)
    ok_u = ok_e = n_u = 0
    for p, (r, a, b) in P.items():
        if p >= 3000:
            continue
        cl = (a % 8, b % 4)
        for u, x in (("-1", -1), ("sqrt-2", r), ("-sqrt-2", -r)):
            n_u += 1
            ok_u += character(EVEN[u])[cl] == leg(x, p)
        ok_e += tE[cl] * 2 * a == int(pari.ellap(E, p))                  # a_p = ε_E(λ)(λ + λ̄)
    print(f"# K = Q(√−2); split p < 3000: ε_u(λ) = (u/𝔭) at {ok_u} of {n_u}; ε_E(λ)·2a = a_p(E) at {ok_e} of "
          f"{sum(1 for p in P if p < 3000)}")
    for u in U:
        print(f"#   u = {u}: conductor (√−2)^{series(False)[u][1]} for ε_u, (√−2)^{series(True)[u][1]} for ε_E ε_u")

    work = [((p,), (r,), ((a, b),)) for p, (r, a, b) in P.items() if p < args.max]
    for k, top in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(products(P, k, top))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init) as pool:
        rows = pool.map(job, work, chunksize=16)
    print(f"# {len(rows)} 𝔫: one prime below {args.max:,}, two below {args.max2:,}, three below {args.max3:,}, four "
          f"below {args.max4:,}; V within {max(r[4] for r in rows):.1e} of an integer")

    def r_beta(ps, u):
        return redei(ps, lambda P: P["beta"])

    plain = [("s = 0", lambda ps, u: redei(ps, lambda P: 0)), ("s = α", lambda ps, u: redei(ps, lambda P: P["alpha"]))]
    laws = {
        "(77)": (lambda k3, u: k3 % 2 == 0 and u in ("sqrt-2", "-sqrt-2"), 0, r_beta, plain),
        "(78)": (lambda k3, u: k3 % 2 == 1 and u in ("1", "-1"), 0, r_beta, plain),
        "(79)": (lambda k3, u: k3 % 2 == 1 and u in ("sqrt-2", "-sqrt-2"), 1,
                 lambda ps, u: redei(ps, lambda P: P["alpha"] + P["beta"]),
                 [("s = β", r_beta)]),
        "(80)": (lambda k3, u: k3 % 2 == 0 and u in ("1", "-1"), 1,
                 lambda ps, u: bordered(ps, int(u == "-1")),
                 [("R_β", r_beta),
                  ("the other z", lambda ps, u: bordered(ps, int(u != "-1")))]),
    }
    for name, (where, delta, mat, controls) in laws.items():
        c = Counter()
        for ps, rs, gens, vals, _ in rows:
            ps = [bits(p, r, a, b) for p, r, (a, b) in zip(ps, rs, gens)]
            k1 = sum(P["one"] for P in ps)
            k3 = len(ps) - k1
            for u in U:
                if not where(k3, u):
                    continue
                f = k1 + k3 // 2 + delta
                V = vals[u]
                k = len(ps)
                for tag, m in [("law", mat)] + controls:
                    D = det(m(ps, u))
                    good = (V != 0 and v2(V) >= f and (v2(V) == f) == bool(D)) or (V == 0 and not D)
                    c[tag, k, "n"] += 1
                    c[tag, k, "ok"] += good
                    if tag == "law":
                        c[k, "floor"] += V != 0 and v2(V) == f
                        c[k, "zero"] += V == 0
        ks = sorted({k for key in c for k in key if isinstance(k, int)})
        line = "; ".join(f"{k} primes: {c['law', k, 'ok']} of {c['law', k, 'n']}, v₂ = floor at {c[k, 'floor']}, "
                         f"zeros {c[k, 'zero']}" for k in ks)
        ctl = "; ".join(f"{tag} {sum(c[tag, k, 'ok'] for k in ks)} of {sum(c[tag, k, 'n'] for k in ks)}"
                        for tag, _ in controls)
        print(f"{name} the floor and the determinant: {line}; controls, {ctl}")

    # (81) and (82) at one prime p ≡ 1 mod 8, u = 1
    c = Counter()
    for ps, rs, gens, vals, _ in rows:
        if len(ps) != 1 or ps[0] % 8 != 1 or vals["1"] == 0:
            continue
        p = ps[0]
        B = bits(p, rs[0], *gens[0])
        side = "fit" if p < args.cut else "test"
        hit = v2(vals["1"]) == 3
        if B["alpha"] == 0 and B["beta"] == 0:
            zs = zeta8(p)
            sym = {leg(1 + z, p) for z in zs}
            c["A", side, "n"] += 1
            c["A", "same at every ζ"] += len(sym) == 1
            c["A", side, "law"] += (sym.pop() == -1) == hit
            c["A", side, "control"] += (leg(1 + zs[0] * zs[0], p) == -1) == hit
            c["A", side, "low"] += hit
        if B["alpha"] == 0 and B["beta"] == 1:
            c["B", side, "n"] += 1
            c["B", side, "law"] += (pow(2, (p - 1) // 8, p) == 1) == hit
            c["B", side, "control"] += (pow(p - 1, (p - 1) // 8, p) == 1) == hit
            c["B", side, "low"] += hit
    for name, cl in (("(81)", "A"), ("(82)", "B")):
        print(f"{name} class {cl}, u = 1: below {args.cut:,} {c[cl, 'fit', 'law']} of {c[cl, 'fit', 'n']}, from "
              f"{args.cut:,} {c[cl, 'test', 'law']} of {c[cl, 'test', 'n']}; V ≡ 8 mod 16 at "
              f"{c[cl, 'fit', 'low'] + c[cl, 'test', 'low']}"
              + (f"; the symbol the same at all four ζ at {c['A', 'same at every ζ']}" if cl == "A" else "")
              + f"; control {c[cl, 'fit', 'control'] + c[cl, 'test', 'control']}")


if __name__ == "__main__":
    main()
