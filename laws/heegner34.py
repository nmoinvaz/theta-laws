"""Law 124: the floor of the twists of y² = x³ + 1 over Q(√−3) by S-units, for every unit and parity, by the 2-Selmer
group.

Notation as in heegner26.py. For u ∈ ⟨−1, √−3, 2⟩ and each parity of k₃, Y_u(𝔫) = 2^(2/3) V_u(𝔫)² is the value of
heegner26.py. Let w = ±1 where k₃ is even and w = ±√−3 where k₃ is odd, with the sign making w π_𝔫 ≡ 1 mod 4,
π_𝔫 = Π λ_i, and D = u w π_𝔫. Then φ_u is the character of the twist E_D: y² = x³ + D³ of y² = x³ + 1 over K, as the
script checks by the traces at the split q < 1500. Let Sel₂ be the 2-Selmer group of E_D over K and
ρ = (dim Sel₂ − 2)/2. Then

    (124)  v₂(Y_u(𝔫)) ≥ 2k + f_u + 2ρ,  and  v₂(Y_u(𝔫)) = 2k + f_u  ⟺  ρ = 0

for one integer f_u per unit and parity, which the script prints. So Y_u(𝔫) ≠ 0 wherever Sel₂ is E_D[2].

Sel₂ is computed in coordinates on −1, 2, √−3, λ_1, …, λ_k for each of x + D and x + Dζ, ζ = ω² a cube root of 1, by
the local conditions. At 𝔭_i the image is spanned by those of the 2-torsion. At 2 and √−3 it is the image of E_D(K_v),
found by a search for points for each class of D in K_v*/K_v*², and checked to be a group of order 16 and 4.

Controls: w = 1 in D; the image at 2 cut to the 2-torsion; and the bound with 4ρ for 2ρ.

usage: uv run --with numpy --with cypari2 python laws/heegner34.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter, defaultdict
from fractions import Fraction

import eisenstein
import heegner26 as H
import twist
from heegner33 import ann, isgroup, rows_of
from twist import leg, rank2, v2

GEN = [(-1, 0), (2, 0), (-1, 2)]                                        # −1, 2, √−3 as a + b ω
ZETA = (-1, 1)                                                          # ω² = ω − 1


def km(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c + b * d                         # ω² = ω − 1


def ks(x, y):
    return x[0] - y[0], x[1] - y[1]


def unit_coords():
    """a basis of (O/8)* mod squares, and the coordinates of each unit mod 8 on it"""
    us = [(a, b) for a in range(8) for b in range(8) if (a * a + a * b + b * b) % 2]
    sq = {tuple(v % 8 for v in km(u, u)) for u in us}
    basis, span = [], {(1, 0)}
    for u in us:
        if u not in {tuple(v % 8 for v in km(s, h)) for s in span for h in sq}:
            basis.append(u)
            span |= {tuple(v % 8 for v in km(s, u)) for s in span}
    coord = {}
    for e in itertools.product((0, 1), repeat=len(basis)):
        g = (1, 0)
        for bit, b in zip(e, basis):
            g = km(g, b) if bit else g
        for h in sq:
            coord[tuple(v % 8 for v in km(g, h))] = sum(bit << i for i, bit in enumerate(e))
    assert len(basis) == 3 and len(coord) == len(us)
    return basis, coord


B2, C2 = unit_coords()


def cls2(x):
    a, b = x
    v = 0
    while a % 2 == 0 and b % 2 == 0:
        a, b, v = a // 2, b // 2, v + 1
    return (v & 1) | (C2[a % 8, b % 8] << 1)


def rep2(c):
    x = (2, 0) if c & 1 else (1, 0)
    for j in range(3):
        x = km(x, B2[j]) if c >> (j + 1) & 1 else x
    return x


def roots(d):
    return [(-d[0], -d[1]), km((-d[0], -d[1]), ZETA), km((-d[0], -d[1]), km(ZETA, ZETA))]


def torsion(r, cls, mul):
    t1 = (cls(mul(ks(r[0], r[1]), ks(r[0], r[2]))), cls(ks(r[0], r[1])))
    t2 = (cls(ks(r[1], r[0])), cls(mul(ks(r[1], r[0]), ks(r[1], r[2]))))
    return {(0, 0), t1, t2, (t1[0] ^ t2[0], t1[1] ^ t2[1])}


def image2(c, R=24, T=7, tors=False):
    """the image of E_D(Q₂(ω)) for D of class c, from x = (a + b ω)/2^t and the 2-torsion"""
    r = roots(rep2(c))
    W = torsion(r, cls2, km)
    for t in range(0 if tors else T):
        s = 1 << t
        rs = [(s * x[0], s * x[1]) for x in r]
        for a in range(-R, R + 1):
            for b in range(-R, R + 1):
                fs = [ks((a, b), y) for y in rs]
                if (0, 0) not in fs and cls2(km(km(fs[0], fs[1]), fs[2])) ^ (t & 1) == 0:
                    W.add((cls2(fs[0]) ^ (t & 1), cls2(fs[1]) ^ (t & 1)))
    return W


def to3(x):
    return Fraction(2 * x[0] + x[1], 2), Fraction(x[1], 2)                # a + b ω = A + B √−3


def mul3(x, y):
    return x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def v3(q):
    if q == 0:
        return 10 ** 9
    n, d, v = q.numerator, q.denominator, 0
    while n % 3 == 0:
        n, v = n // 3, v + 1
    while d % 3 == 0:
        d, v = d // 3, v - 1
    return v


def cls3(x):
    A, B = x
    v = min(2 * v3(A), 2 * v3(B) + 1)
    res = (A if v % 2 == 0 else B) / Fraction(-3) ** (v // 2)
    return (v & 1) | (int(res.numerator * pow(res.denominator, -1, 3) % 3 == 2) << 1)


def image3(c, R=10, T=3):
    d = (Fraction(2 if c >> 1 else 1), Fraction(0))
    d = mul3(d, (Fraction(0), Fraction(1))) if c & 1 else d
    z = to3(ZETA)
    m = (-d[0], -d[1])
    r = [m, mul3(m, z), mul3(m, mul3(z, z))]
    W = torsion(r, cls3, mul3)
    for t in range(-T, T + 1):
        for a in range(-R, R + 1):
            for b in range(-R, R + 1):
                x = (Fraction(a) * Fraction(3) ** t, Fraction(b) * Fraction(3) ** t)
                fs = [ks(x, y) for y in r]
                if (0, 0) not in fs and cls3(mul3(mul3(fs[0], fs[1]), fs[2])) == 0:
                    W.add((cls3(fs[0]), cls3(fs[1])))
    return W


def tables():
    W2 = {c: image2(c) for c in range(16)}
    T2 = {c: image2(c, tors=True) for c in range(16)}
    W3 = {c: image3(c) for c in range(4)}
    assert all(len(W) == 16 and isgroup(W) for W in W2.values())
    assert all(len(W) == 4 and isgroup(W) for W in W3.values())
    return ({c: ann(W, 4) for c, W in W2.items()}, {c: ann(W, 4) for c, W in T2.items()},
            {c: ann(W, 2) for c, W in W3.items()})


def twist_unit(gens, k3odd, plain=False):
    pi = (1, 0)
    for g in gens:
        pi = km(pi, g)
    if plain:
        return (1, 0), pi
    for w in ([(-1, 2), (1, -2)] if k3odd else [(1, 0), (-1, 0)]):
        d = km(w, pi)
        if d[0] % 4 == 1 and d[1] % 4 == 0:
            return w, d
    raise AssertionError(gens)


def selmer(ps, rs, gens, u, k3odd, A2, A3, plain=False):
    """dim of the 2-Selmer group of E_D over K"""
    w, wpi = twist_unit(gens, k3odd, plain)
    delta = km(u, wpi)
    basis = GEN + list(gens)
    cl = [cls2(g) for g in basis]
    rows = [rows_of(f, 4, cl) for f in A2[cls2(delta)]]
    cl = [cls3(to3(g)) for g in basis]
    rows += [rows_of(f, 2, cl) for f in A3[cls3(to3(delta))]]
    three = km(ks(ZETA, (1, 0)), ks(km(ZETA, ZETA), (1, 0)))
    for j, (p, r) in enumerate(zip(ps, rs)):
        def c(x, v=0):
            return v | (int(leg((x[0] + x[1] * r) % p, p) == -1) << 1)
        unit = km(u, w)                                                 # D = λ_j · unit
        for i, g in enumerate(gens):
            unit = km(unit, g) if i != j else unit
        t1 = (c(three), c(km(unit, ks(ZETA, (1, 0))), 1))
        t2 = (c(km(unit, ks((1, 0), ZETA)), 1), c(km(ks((1, 0), ZETA), ks(km(ZETA, ZETA), ZETA))))
        Wp = {(0, 0), t1, t2, (t1[0] ^ t2[0], t1[1] ^ t2[1])}
        cl = [c(g) for g in GEN] + [1 if i == j else c(g) for i, g in enumerate(gens)]
        rows += [rows_of(f, 2, cl) for f in ann(Wp, 2)]
    return 2 * len(basis) - rank2(rows)


def check_twist(P):
    """φ_u is the character of E_D: (D/𝔮) a_q = 2 Re φ_u(𝔮) at the split q < 1500, at a few 𝔫"""
    import cypari2
    pari = cypari2.Pari()
    E0 = pari.ellinit([0, 0, 0, 0, 1])
    ap = {q: int(pari.ellap(E0, q)) for q in P if q < 1500}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if 1500 < p < 2500]
    work += list(itertools.islice(twist.products(P, 2, 2500, H.conj), 60))
    n = 0
    for ps, rs, gens in work:
        k3 = sum(p % 12 == 7 for p in ps) % 2 == 1
        for name, x in H.UNITS.items():
            T, _ = H.FAMS[name, k3]
            delta = km(x, twist_unit(gens, k3)[1])
            for q, (r, A, B) in P.items():
                if q >= 1500 or q in ps or ap[q] == 0:
                    continue
                s = round(T[A % 24, B % 24].real) * math.prod(leg(A + B * rr, p) for p, rr in zip(ps, rs))
                assert leg((delta[0] + delta[1] * r) % q, q) * ap[q] == s * (2 * A + B), (name, ps, q)
                n += 1
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 7, args.max3 // 91, args.max4 // 1729, 2500) + 1
    P = eisenstein.Eisen().primes(top)
    H.init(P)
    ntr = check_twist(P)
    A2, T2, A3 = tables()
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, H.conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=H.init, initargs=(P,)) as pool:
        rows = pool.map(H.job, work, chunksize=8)
    print(f"# K = Q(√−3): {len(rows)} 𝔫, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, all conjugates but the first; values within "
          f"{max(r[4] for r in rows):.1e} of an integer, relative to their square root; E_D has the character φ_u "
          f"at {ntr} traces")
    tab = defaultdict(Counter)
    seven = Counter()
    for ps, rs, gens, vals, _ in rows:
        k = len(ps)
        gens = [tuple(g) for g in gens]
        for (name, k3), Y in vals.items():
            x = H.UNITS[name]
            e = None if Y == 0 else v2(Y) - 2 * k
            t = tab[name, k3]
            rho = (selmer(ps, rs, gens, x, k3, A2, A3) - 2) // 2
            t[None, rho, e] += 1
            if name in ("√−3", "−√−3") and not k3:
                seven[any(p % 12 == 7 for p in ps), rho > 0] += 1
            t["plain", (selmer(ps, rs, gens, x, k3, A2, A3, plain=True) - 2) // 2, e] += 1
            t["tors", (selmer(ps, rs, gens, x, k3, T2, A3) - 2) // 2, e] += 1
    total = Counter()
    for (name, k3), t in sorted(tab.items()):
        f = min(e for (c, sig, e) in t if c is None and sig == 0 and e is not None)

        def law(ctl, m=2):
            return sum(n for (c, sig, e), n in t.items() if c == ctl and
                       ((e is None and sig > 0) or (e is not None and e >= f + m * sig and (e == f) == (sig == 0))))
        own = {(sig, e): n for (c, sig, e), n in t.items() if c is None}
        cnt = {"n": sum(own.values()), "ok": law(None), "eq": own.get((0, f), 0),
               "hi": sum(n for (sig, e), n in own.items() if sig > 0),
               "att": sum(n for (sig, e), n in own.items() if sig > 0 and e == f + 2 * sig),
               "z": sum(n for (sig, e), n in own.items() if e is None),
               "plain": law("plain"), "tors": law("tors"), "4ρ": law(None, 4)}
        total.update(cnt)
        print(f"(124) u = {name}, k₃ {'odd' if k3 else 'even'}, f = {f}: {cnt['ok']} of {cnt['n']}, at the floor "
              f"{cnt['eq']}, ρ > 0 at {cnt['hi']}, attained there {cnt['att']}, zeros {cnt['z']}; controls, w = 1 "
              f"{cnt['plain']}, torsion at 2 {cnt['tors']}, 4ρ {cnt['4ρ']}")
    print(f"# all: {total['ok']} of {total['n']}, at the floor {total['eq']}, ρ > 0 at {total['hi']}, attained there "
          f"{total['att']}, zeros {total['z']}; controls, w = 1 {total['plain']}, torsion at 2 {total['tors']}, 4ρ "
          f"{total['4ρ']}")
    print(f"# ±√−3, k₃ even: ρ > 0 at {seven[False, True]} of {seven[False, True] + seven[False, False]} with no "
          f"p_i ≡ 7 mod 12, and at {seven[True, True]} of {seven[True, True] + seven[True, False]} with one")


if __name__ == "__main__":
    main()
