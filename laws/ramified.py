"""Law (212): over Q(√−3), Q(√−2) and Q(i), the transform e of (209) at each lattice L is read off the endomorphism
of the supersingular curve in characteristic 3, or 2, whose kernel is the subgroup of L.

Let K = Q(√−3), B = K + K·i the quaternion algebra with i² = −1 and i·u = ū·i, ramified at 3 and ∞, and
O = O_K + O_K·i its maximal order, the endomorphism ring of y² = x³ − x over F̄_3 with i as in (207). At n built
from primes ≡ 1 mod 3, let λ = ∏ π̄_p^e as in (198), M the n-torsion, a simple module over O/nO, and P a generator
of the kernel of λ on M. The lattice L ⊃ nZ² gives the subgroup ℓ_L = {(l + k·i)·P : (k, l) ∈ L}, as in (207), and
at cyclic L an α_L ∈ O of norm n with kernel ℓ_L, unique up to the units on the left. With α_L = u + v·i:

    (212) e(L) ≡ y mod 3 at odd ψ,   e(L) = 2/3 − y² at even ψ,   u·v = x + y·√−3

with x and y in ½Z. At L = p^j·L′, α_L = p^j·α_L′ and e(L) = e(L′). So e factors through the class of α_L in
O^×\\(O/3O)^×, three classes with y ≡ 0, 1, −1: the Brandt graph of (211) over Q(√−3), with no sign at any depth.

Over Q(√−2), with O maximal in (−1, −2), K = Q(j), 𝔓 = √−2·O and λ = x + y√−2 as in (200), one function F on the
16 classes of α_L in O^×\\(O/𝔓^5)^× at norms ≡ 1, 3 mod 8, with values ±2, gives e on every line:

    e(L) = (−1)^((x−1)/2)·F(α_L) on the θ line,   (−1)^((x−1)/2)·σ(b)·F(α_L) on the ϑ lines

with σ(b) = 1 at b ≡ 1, 2 mod 4 and −1 at b ≡ 3, 0 mod 4, the θ line 0 on eight classes and the ϑ lines on the other
eight. Over Q(i), with the Hurwitz order, K = Q(j), 𝔓 = (1 + i)·O and λ = ∏ π_p^e, π_p primary with π_p | b − i,
e(L) = F_0(α_L) at even ψ and F_1(α_L) at odd ψ, with F_0 and F_1 functions on the classes in O^×\\(O/𝔓^7)^×, once
the subgroup at each q = p^e ∥ n is ℓ_L = (l + t_q·k·i)·P: t_q = s_q at odd ψ and s_q·(2/q) at even ψ, with s_q = 1
when π_p^e = x + yi has y ≡ 2, 4 mod 8 and −1 when y ≡ 6, 0 mod 8. At a prime, s_p = −(2/π_p)_4 at p ≡ 1 mod 8
and i·(2/π_p)_4 at p ≡ 5 mod 8.

Checks: (212) at every lattice of every n < TOP built from primes ≡ 1 mod 3, both parities. Over Q(√−2) and Q(i),
F is read off at the split primes below TOP_P2 and TOP and checked at every cyclic lattice of the other n < TOP, and
over Q(i) also at EXTRA, with three primes each.

Controls, counted where they predict a different value: λ̄ for λ; the lattice of (2k, l) for that of (k, l); over
Q(√−2), the formula without (−1)^((x−1)/2); over Q(i), t_q = 1.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/ramified.py
"""

import itertools
import math
import multiprocessing as mp
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import brandt  # noqa: E402
import cyclotomic  # noqa: E402
from common import isprime  # noqa: E402

TOP = 1000
TOP_P2 = 1200
TOP_Q4 = 20000
EXTRA = [[(5, 1), (13, 1), (17, 1)], [(5, 1), (13, 1), (29, 1)], [(5, 1), (13, 1), (37, 1)],
         [(5, 2), (13, 1), (17, 1)]]


class Algebra:
    """(−1, −d) with elements as doubled coordinates (A, B, C, D) = 2(a, b, c, d) on 1, i, j, k, j² = −d, k = ij,
    and the maximal order spanned by gens"""

    def __init__(self, d, gens):
        self.d = d
        self.order = self.span(gens)
        self.inv = inverse(self.order)
        self.units = self.elements(1)

    def mul(self, x, y):
        a1, b1, c1, d1 = x
        a2, b2, c2, d2 = y
        d = self.d
        r = (a1 * a2 - b1 * b2 - d * c1 * c2 - d * d1 * d2,
             a1 * b2 + b1 * a2 + d * c1 * d2 - d * d1 * c2,
             a1 * c2 + c1 * a2 - b1 * d2 + d1 * b2,
             a1 * d2 + d1 * a2 + b1 * c2 - c1 * b2)
        return tuple(v // 2 for v in r)

    def span(self, gens):
        basis = hnf([(2, 0, 0, 0)] + list(gens))
        while True:
            new = hnf(basis + [self.mul(a, b) for a in basis for b in basis])
            if new == basis:
                return basis
            basis = new

    def coords(self, x):
        """the coordinates of x on the order's basis, or None"""
        den, M = self.inv
        c = [sum(M[i][k] * x[k] for k in range(4)) for i in range(4)]
        return tuple(v // den for v in c) if all(v % den == 0 for v in c) else None

    def elements(self, m):
        """every element of the order of reduced norm m"""
        out, r, d = [], math.isqrt(4 * m), self.d
        for A in range(-r, r + 1):
            for B in range(-r, r + 1):
                rest = 4 * m - A * A - B * B
                for C in range(-math.isqrt(max(rest, 0) // d), math.isqrt(max(rest, 0) // d) + 1):
                    t = rest - d * C * C
                    D = math.isqrt(t // d) if t >= 0 and t % d == 0 else -1
                    if D >= 0 and d * D * D == t:
                        out += [x for x in {(A, B, C, D), (A, B, C, -D)} if self.coords(x) is not None]
        return out

    def ideal(self, gamma, r):
        """the two-sided ideal γ^r·O on the order's basis, upper triangular: column j has entries in rows ≤ j"""
        g = (2, 0, 0, 0)
        for _ in range(r):
            g = self.mul(g, gamma)
        cols = [self.coords(self.mul(g, b)) for b in self.order]
        return hnf_columns(cols)

    def reduce(self, x, H):
        v = list(self.coords(x))
        for j in range(3, -1, -1):
            q = v[j] // H[j][j]
            v = [v[i] - q * H[j][i] for i in range(4)]
        return tuple(v)

    def cls(self, x, H):
        return min(self.reduce(self.mul(u, x), H) for u in self.units)


def hnf(vs):
    """a Z-basis of the lattice the vectors span, canonical"""
    import cypari2
    pari = cypari2.Pari()
    H = pari.mathnf(pari.matrix(4, len(vs), [vs[j][i] for i in range(4) for j in range(len(vs))]))
    return sorted(tuple(int(H[i, j]) for i in range(4)) for j in range(int(pari.matsize(H)[1])))


def hnf_columns(vs):
    import cypari2
    pari = cypari2.Pari()
    H = pari.mathnf(pari.matrix(4, len(vs), [vs[j][i] for i in range(4) for j in range(len(vs))]))
    return [[int(H[i, j]) for i in range(4)] for j in range(4)]


def inverse(basis):
    """(den, M) with M/den the inverse of the matrix whose columns are the basis vectors"""
    import cypari2
    pari = cypari2.Pari()
    B = pari.matrix(4, 4, [basis[j][i] for i in range(4) for j in range(4)])
    den = abs(int(pari.matdet(B)))
    M = pari.matsolve(B, pari.matid(4)) * den
    return den, [[int(M[i, k]) for k in range(4)] for i in range(4)]


def sqrt_mod(a, q, p):
    """a square root of a mod q = p^e, p odd"""
    y = next(t for t in range(1, p) if (t * t - a) % p == 0)
    m = p
    while m < q:
        m *= p
        y = (y - (y * y - a) * pow(2 * y, -1, m)) % m
    return y % q


def matrix(x, q, r):
    """x acting on (Z/q)², with i = [[0, −1], [1, 0]] and j = [[0, r], [r, 0]], r² ≡ −d"""
    h = pow(2, -1, q)
    A, B, C, D = (v * h % q for v in x)
    return ((A - D * r) % q, (C * r - B) % q), ((B + C * r) % q, (A + D * r) % q)


def act(M, v, q):
    return tuple(sum(m * w for m, w in zip(row, v)) % q for row in M)


def point(v, q, p):
    """the line of a vector of (Z/q)² as a point of P¹(Z/q)"""
    if v[1] % p:
        return ("g", v[0] * pow(v[1], -1, q) % q)
    return ("h", v[1] * pow(v[0], -1, q) % q)


def kernel(M, q, p):
    """the kernel of a matrix of rank one mod p, as a point of P¹(Z/q)"""
    for m0, m1 in M:
        if m0 % p or m1 % p:
            return point((m1 % q, -m0 % q), q, p)
    return None


def base(lam, q, p, r):
    """a generator of the kernel of lam on (Z/q)²"""
    M = matrix(lam, q, r)
    return next(v for v in [(1, t) for t in range(q)] + [(t, 1) for t in range(0, q, p)]
                if act(M, v, q) == (0, 0))


def subgroup(k, m, P, q, p, r):
    """the line of (m + k·i)·P, from the generator (k, m) of a lattice"""
    return point(act(matrix((2 * m, 2 * k, 0, 0), q, r), P, q), q, p)


def generator(g, q):
    """(k, l) generating the cyclic lattice of cyclotomic.local at g, index q"""
    return (g, 1) if g < q else (1, g - q)


HEX = Algebra(3, [(0, 2, 0, 0), (1, 0, 1, 0)])


def y3(x):
    """y mod 3 of u·v = x + y√−3, α = u + v·i, for α = a + bi + cj + dk with √−3 = −j: y = ad − bc"""
    A, B, C, D = x
    t = (A * D - B * C) % 3  # 4·y ≡ y mod 3
    return t if t < 2 else -1


def job(fac):
    """(212) at every lattice of index n = ∏ p^e, both parities; and the controls"""
    from hexagon import primary
    _, _, out = brandt.values(("Q(√−3)", [tuple(t) for t in fac]))
    alg = HEX
    loc = []
    for p, e in fac:
        a, b = primary(p)
        lam, bar = (-2 * a + b, 0, -b, 0), (-2 * a + b, 0, b, 0)
        entries = []
        for j, g, _, _ in cyclotomic.local(p, e):
            q = p ** (e - 2 * j)
            entries.append((q, g))
        loc.append((p, e, lam, bar, entries))
    cache = {}

    def predict(combo, which, shift):
        levels = tuple(q for _, q, _ in combo)
        m = math.prod(levels)
        key = (levels, which)
        if key not in cache:
            table = {}
            info = []
            for (p, e, lam, bar, _), q in zip(loc, levels):
                if q == 1:
                    info.append(None)
                    continue
                r = sqrt_mod(-3, q, p)
                lp = (2, 0, 0, 0)
                for _ in range(round(math.log(q, p))):
                    lp = alg.mul(lp, bar if which else lam)
                info.append((p, q, r, base(lp, q, p, r)))
            for x in alg.elements(m):
                ks = tuple(None if t is None else kernel(matrix(x, t[1], t[2]), t[1], t[0]) for t in info)
                table.setdefault(ks, set()).add(y3(x))
            cache[key] = (info, table)
        info, table = cache[key]
        ks = []
        for t, (p, q, g) in zip(info, combo):
            if t is None:
                ks.append(None)
                continue
            k, m = generator(g, q)
            ks.append(subgroup(2 * k if shift else k, m, t[3], q, p, t[2]))
        got = table.get(tuple(ks), set())
        return next(iter(got)) if len(got) == 1 else None

    c = Counter()
    combos = [[(p, q, g) for q, g in ent] for p, e, lam, bar, ent in loc]
    for idx, combo in enumerate(itertools.product(*combos)):
        y = predict(combo, False, False)
        ybar = predict(combo, True, False)
        ysh = predict(combo, False, True)
        cyc = all(q == p ** e for (p, q, _), (_, e, _, _, _) in zip(combo, loc))
        for line in ("1", "0"):
            v = out[line][0][idx]

            def want(z):
                return z if line == "1" else (2 - 3 * z * z) / 3
            c[(line, "n")] += 1
            c[(line, "cyclic n")] += cyc
            c[(line, "ok")] += y is not None and abs(float(v) - want(y)) < 1e-9
            if y is not None and ybar is not None and want(ybar) != want(y):
                c[(line, "bar n")] += 1
                c[(line, "bar")] += abs(float(v) - want(ybar)) < 1e-9
            if y is not None and ysh is not None and want(ysh) != want(y):
                c[(line, "shift n")] += 1
                c[(line, "shift")] += abs(float(v) - want(ysh)) < 1e-9
    return fac, dict(c)


SQ2 = Algebra(2, [(0, 2, 0, 0), (0, 0, 2, 0), (1, 1, 1, 0)])
QI = Algebra(1, [(0, 2, 0, 0), (0, 0, 2, 0), (1, 1, 1, 1)])
LINES = ["θ, b odd", "ϑ, b odd", "ϑ, b ≡ 0 mod 8", "ϑ, b ≡ 2 mod 8", "ϑ, b ≡ 4 mod 8", "ϑ, b ≡ 6 mod 8"]


def quarter(m):
    """1 at m ≡ 1, 2 mod 4 and −1 at m ≡ 3, 0 mod 4"""
    return 1 if m % 4 in (1, 2) else -1


def cyclic(fac, info, table, flips):
    """[(index, class of α_L)] at the cyclic lattices, with ℓ_L = (l + t·k·i)·P at each prime power, t from flips"""
    out = []
    for idx, combo in enumerate(itertools.product(*[cyclotomic.local(p, e) for p, e in fac])):
        if any(j for j, _, _, _ in combo):
            continue
        ks = []
        for (_, g, _, _), (p, q, r, P), t in zip(combo, info, flips):
            k, m = generator(g, q)
            ks.append(subgroup(k * t % q, m, P, q, p, r))
        out.append((idx, table[tuple(ks)]))
    return out


def classes(alg, fac, lam, d, r):
    """the kernel data at each prime power and {kernels: class of α in O^×\\(O/𝔓^r)^×} over the α of norm n"""
    H = alg.ideal((0, 0, 2, 0) if d == 2 else (2, 2, 0, 0), r)
    info = []
    for p, e in fac:
        q = p ** e
        rt = sqrt_mod(-d, q, p)
        info.append((p, q, rt, base(lam, q, p, rt)))
    table = {}
    for a in alg.elements(math.prod(p ** e for p, e in fac)):
        ks = tuple(kernel(matrix(a, q, rt), q, p) for p, q, rt, _ in info)
        if None not in ks and ks not in table:
            table[ks] = alg.cls(a, H)
    return info, table


def sq2_job(fac):
    """over Q(√−2) at n = ∏ p^e: the sign of λ = x + y√−2, b mod 4 in each setting, and (class mod 𝔓^5,
    {line: e}) at every cyclic lattice"""
    import sqrt2_orbits
    fac = [tuple(t) for t in fac]
    _, _, out = brandt.values(("Q(√−2)", fac))
    ps, es = [p for p, _ in fac], [e for _, e in fac]
    _, (x, y) = sqrt2_orbits.point(ps, 1, 2, es)
    bs = {ln: sqrt2_orbits.point(ps, res, mod, es)[0] % 4 for ln, (_, res, mod) in zip(LINES, sqrt2_orbits.SETTINGS)}
    info, table = classes(SQ2, fac, (2 * x, 0, 2 * y, 0), 2, 5)
    res = [(c, {ln: int(out[ln][0][idx]) for ln in LINES}) for idx, c in cyclic(fac, info, table, [1] * len(fac))]
    return fac, x % 4, bs, res, (SQ2.cls((2 * x, 0, 2 * y, 0), SQ2.ideal((0, 0, 2, 0), 5)), y % 4)


def qi_job(fac):
    """over Q(i) at n = ∏ p^e, λ = ∏ π_p^e with π_p primary: (line, class mod 𝔓^7 with ℓ_L = (l + t·k·i)·P, class
    with t = 1, e) at every cyclic lattice, t = s_q·(2/q) at even ψ and s_q at odd ψ"""
    from quartic import point
    fac = [tuple(t) for t in fac]
    _, _, out = brandt.values(("Q(i)", fac))
    lam, flips = (2, 0, 0, 0), {"0": [], "1": []}
    for p, e in fac:
        _, (x, y) = point(p)
        z = (x, y)
        for _ in range(e - 1):
            z = (z[0] * x - z[1] * y, z[0] * y + z[1] * x)
        s = quarter(z[1] % 8 // 2)
        flips["1"].append(s)
        flips["0"].append(s * (1 if p ** e % 8 == 1 else -1))
        for _ in range(e):
            lam = QI.mul(lam, (2 * x, 0, 2 * y, 0))
    info, table = classes(QI, fac, lam, 1, 7)
    plain = cyclic(fac, info, table, [1] * len(fac))
    res = []
    for ln in ("0", "1"):
        res += [(ln, c, c0, Fraction(out[ln][0][idx]))
                for (idx, c), (_, c0) in zip(cyclic(fac, info, table, flips[ln]), plain)]
    return fac, res


def sq2_sign(line, x4, b4, plain=False):
    s = 1 if plain or x4 == 1 else -1
    return s if line == "θ, b odd" else s * quarter(b4)


def sq2(pool):
    ps = [p for p in range(3, TOP_P2) if isprime(p) and brandt.split("Q(√−2)", p)]
    learn = list(pool.imap_unordered(sq2_job, [[(p, 1)] for p in ps], chunksize=2))
    rest = [f for f in brandt.factored([p for p in ps if p < TOP], TOP) if sum(e for _, e in f) > 1]
    test = list(pool.imap_unordered(sq2_job, rest, chunksize=2))
    G = defaultdict(set)
    for _, x4, bs, res, _ in learn:
        for c, vals in res:
            for ln, v in vals.items():
                G[("θ" if ln == "θ, b odd" else "ϑ", c)].add(sq2_sign(ln, x4, bs[ln]) * v)
    single = all(len(v) == 1 for v in G.values())
    cl = sorted({c for _, c in G})
    g = {k: next(iter(v)) for k, v in G.items()}
    F = {c: g[("θ", c)] + g[("ϑ", c)] for c in cl}
    theta = {c for c in cl if g[("θ", c)]}
    split = all(bool(g[("θ", c)]) != bool(g[("ϑ", c)]) for c in cl)

    def predict(ln, x4, b4, c, plain=False):
        if c not in F:
            return None
        return sq2_sign(ln, x4, b4, plain) * F[c] if (c in theta) == (ln == "θ, b odd") else 0
    hit = Counter()
    for _, x4, bs, res, _ in test:
        for c, vals in res:
            for ln, v in vals.items():
                hit["n"] += 1
                hit["ok"] += predict(ln, x4, bs[ln], c) == v
                if x4 == 3 and v:
                    hit["ctl n"] += 1
                    hit["ctl"] += predict(ln, x4, bs[ln], c, True) == v
    H = SQ2.ideal((0, 0, 2, 0), 5)
    reps = {}
    for p in ps[:8]:
        for x in SQ2.elements(p):
            reps.setdefault(SQ2.cls(x, H), (p, x))
    print(f"Q(√−2), O maximal in (−1, −2), 𝔓 = √−2·O: at the {len(ps)} split primes below {TOP_P2:,}, "
          f"sign·e {'one function' if single else 'not one function'} of the class of α_L in O^×\\(O/𝔓^5)^× on the θ "
          f"line and one on the five ϑ lines, {len(cl)} classes, the θ line on {len(theta)} and the ϑ lines on "
          f"{'the other ' + str(len(cl) - len(theta)) if split else 'overlapping sets'}; F = ±2 at "
          f"{sum(abs(v) == 2 for v in F.values())} of {len(F)}")
    print(f"  the formula at every cyclic lattice of the {len(rest)} other n < {TOP:,}, every line: {hit['ok']} of "
          f"{hit['n']}; control, without (−1)^((x−1)/2), {hit['ctl']} of {hit['ctl n']}")
    l0 = sum(res[0][0] == lc for _, _, _, res, (lc, _) in learn + test)
    rule = sum(res[0][1]["θ, b odd"] == (-2 if y4 == 2 else 2) for _, _, _, res, (_, y4) in learn)
    print(f"  at L_0, α = λ at {l0} of {len(learn) + len(test)} n; on the θ line e(L_0) = −2 exactly at y ≡ 2 mod 4 at "
          f"{rule} of {len(learn)} primes")
    print("  F at a representative α = (A + Bi + Cj + Dk)/2 of each class, with the line on which e ≠ 0:")
    for c in sorted(cl, key=lambda c: reps[c]):
        p, x = reps[c]
        print(f"    N(α) = {p:2}, (A, B, C, D) = {str(x):17} F = {F[c]:2}  {'θ' if c in theta else 'ϑ'}")


def qi(pool):
    ps = [p for p in range(5, TOP) if isprime(p) and p % 4 == 1]
    rest = [f for f in brandt.factored([p for p in ps if p < TOP], TOP) if sum(e for _, e in f) > 1] + EXTRA
    learn = list(pool.imap_unordered(qi_job, [[(p, 1)] for p in ps], chunksize=2))
    test = list(pool.imap_unordered(qi_job, rest, chunksize=1))
    F = defaultdict(set)
    for _, res in learn:
        for ln, c, _, v in res:
            F[(ln, c)].add(v)
    single = all(len(v) == 1 for v in F.values())
    hit = Counter()
    for _, res in test:
        for ln, c, c0, v in res:
            hit[(ln, "n")] += 1
            hit[(ln, "ok")] += F.get((ln, c)) == {v}
            if F.get((ln, c0)) != F.get((ln, c)):
                hit[(ln, "ctl n")] += 1
                hit[(ln, "ctl")] += F.get((ln, c0)) == {v}
    print(f"Q(i), the Hurwitz order, 𝔓 = (1 + i)·O: at the {len(ps)} primes ≡ 1 mod 4 below {TOP:,}, e "
          f"{'one function' if single else 'not one function'} of the class of α_L in O^×\\(O/𝔓^7)^× at each parity, "
          f"{len({c for _, c in F})} classes")
    print(f"  at every cyclic lattice of the {len(rest)} other n, those below {TOP:,} and "
          + ", ".join(str(math.prod(p ** e for p, e in f)) for f in EXTRA) + ":")
    for ln, name in (("0", "even ψ, t = s_q·(2/q)"), ("1", "odd ψ, t = s_q")):
        print(f"    {name}: {hit[(ln, 'ok')]} of {hit[(ln, 'n')]}; control, t = 1, {hit[(ln, 'ctl')]} of "
              f"{hit[(ln, 'ctl n')]}")
    cls = {c for _, c in F}
    one = sum((F.get(("0", c), {0}) != {0}) != (F.get(("1", c), {0}) != {0}) for c in cls)
    print(f"  exactly one of F_0, F_1 is 0 at {one} of {len(cls)} classes")
    from quartic import point
    q4 = Counter()
    for p in range(5, TOP_Q4):
        if isprime(p) and p % 4 == 1:
            b, (_, y) = point(p)
            sym = [1, 1j, -1, -1j][next(k for k in range(4) if pow(b, k, p) == pow(2, (p - 1) // 4, p))]
            want = -sym if p % 8 == 1 else 1j * sym
            q4[(p % 8, "n")] += 1
            q4[(p % 8, "ok")] += quarter(y % 8 // 2) == want
    print(f"  s_p = −(2/π_p)_4 at p ≡ 1 mod 8: {q4[(1, 'ok')]} of {q4[(1, 'n')]}; s_p = i·(2/π_p)_4 at p ≡ 5 mod 8: "
          f"{q4[(5, 'ok')]} of {q4[(5, 'n')]}, at the primes below {TOP_Q4:,}")


def main():
    ps = [p for p in range(7, TOP) if isprime(p) and p % 3 == 1]
    facs = brandt.factored(ps, TOP)
    tot = Counter()
    with mp.get_context("spawn").Pool(8) as pool:
        for fac, c in pool.imap_unordered(job, facs, chunksize=2):
            tot.update(c)
    print(f"Q(√−3): (212) at every lattice of index n < {TOP:,} built from primes ≡ 1 mod 3, {len(facs)} n:")
    for line, name in (("1", "odd ψ, e ≡ y mod 3"), ("0", "even ψ, e = 2/3 − y²")):
        print(f"  {name}: {tot[(line, 'ok')]} of {tot[(line, 'n')]} lattices, {tot[(line, 'cyclic n')]} cyclic; "
              f"controls, λ̄ for λ {tot[(line, 'bar')]} of {tot[(line, 'bar n')]}, (2k, l) for (k, l) "
              f"{tot[(line, 'shift')]} of {tot[(line, 'shift n')]}")
    H = HEX.ideal((0, 0, 2, 0), 2)
    ys = defaultdict(set)
    for p in ps[:6]:
        for x in HEX.elements(p):
            ys[HEX.cls(x, H)].add(y3(x))
    print(f"  the classes of α in O^×\\(O/3O)^× at the norms {ps[0]}–{ps[5]}: {len(ys)}, with y "
          + ", ".join(str(sorted(v)) for v in ys.values()))
    with mp.get_context("spawn").Pool(8) as pool:
        sq2(pool)
        qi(pool)


if __name__ == "__main__":
    main()
