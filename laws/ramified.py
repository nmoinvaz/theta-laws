"""Law (212): over Q(√−3), the transform e of (209) at each lattice L is read off the endomorphism of the
supersingular curve in characteristic 3 whose kernel is the subgroup of L.

Let K = Q(√−3), B = K + K·i the quaternion algebra with i² = −1 and i·u = ū·i, ramified at 3 and ∞, and
O = O_K + O_K·i its maximal order, the endomorphism ring of y² = x³ − x over F̄_3 with i as in (207). At n built
from primes ≡ 1 mod 3, let λ = ∏ π̄_p^e as in (198), M the n-torsion, a simple module over O/nO, and P a generator
of the kernel of λ on M. The lattice L ⊃ nZ² gives the subgroup ℓ_L = {(l + k·i)·P : (k, l) ∈ L}, as in (207), and
at cyclic L an α_L ∈ O of norm n with kernel ℓ_L, unique up to the units on the left. With α_L = u + v·i:

    (212) e(L) ≡ y mod 3 at odd ψ,   e(L) = 2/3 − y² at even ψ,   u·v = x + y·√−3

with x and y in ½Z. At L = p^j·L′, α_L = p^j·α_L′ and e(L) = e(L′). So e factors through the class of α_L in
O^×\\(O/3O)^×, three classes with y ≡ 0, 1, −1: the Brandt graph of (211) over Q(√−3), with no sign at any depth.

Over Q(√−2), with O maximal in (−1, −2) and 𝔓 = √−2·O, the class of α_L in O^×\\(O/𝔓^4)^× fixes |e(L)| on every
line at every prime, the same function at all of them; the θ line vanishes on half the classes and the ϑ lines on
the other half. The class mod 𝔓^5 fixes e at each prime, but not with one sign at all of them. Over Q(i), with the
Hurwitz order and 𝔓 = (1 + i)·O, the class mod 𝔓^5 fixes |e| in the same way, the two parities of ψ vanishing on
complementary halves, and no 𝔓^r with r ≤ 5 fixes e.

Checks: (212) at every lattice of every n < TOP built from primes ≡ 1 mod 3, both parities; the classes at primes
below TOP_P over Q(√−2) and Q(i).

Controls, counted where they predict a different value: λ̄ for λ; the lattice of (2k, l) for that of (k, l).

usage: uv run --with numpy --with cypari2 --with mpmath python laws/ramified.py
"""

import itertools
import math
import multiprocessing as mp
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import brandt  # noqa: E402
import cyclotomic  # noqa: E402
from common import isprime  # noqa: E402

TOP = 1000
TOP_P = 200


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


def classes(field, d, gens, gamma, rs):
    """at each split p < TOP_P and each r: the number of classes of α_g mod γ^r·O that occur, and whether e, |e| are
    functions of the class, per line and at all p together"""
    alg = Algebra(d, gens)
    ideals = {r: alg.ideal(gamma, r) for r in rs}
    per = defaultdict(lambda: defaultdict(set))
    seen = defaultdict(set)
    within = Counter()
    ps = [p for p in range(3, TOP_P) if isprime(p) and brandt.split(field, p)]
    for p in ps:
        _, _, out = brandt.values((field, [(p, 1)]))
        r = sqrt_mod(-d, p, p)
        if field == "Q(√−2)":
            import sqrt2_orbits
            _, (lx, ly) = sqrt2_orbits.point([p], 1, 2)
            lam = (2 * lx, 0, 2 * ly, 0)
        else:
            lam = next(x for x in alg.elements(p) if x[1] == 0 and x[3] == 0)
        P = base(lam, p, p, r)
        kers = defaultdict(list)
        for x in alg.elements(p):
            kers[kernel(matrix(x, p, r), p, p)].append(x)
        for rr, H in ideals.items():
            loc = defaultdict(lambda: defaultdict(set))
            for g in range(p + 1):
                pt = subgroup(*generator(g, p), P, p, p, r)
                cl = alg.cls(kers[pt][0], H)
                seen[rr].add(cl)
                for line, rs_ in out.items():
                    v = int(rs_[0][g])
                    loc[line][cl].add(v)
                    per[(rr, line)][cl].add(abs(v))
            for line, t in loc.items():
                within[(rr, line, p >= 17)] += all(len(v) == 1 for v in t.values())
                within[(rr, line, p >= 17, "n")] += 1
    lines = sorted({line for (_, line) in per})
    out, zeros = [], None
    for rr in rs:
        e_ok = all(within[(rr, ln, True)] == within[(rr, ln, True, "n")] for ln in lines)
        a_ok = all(all(len(v) == 1 for v in per[(rr, ln)].values()) for ln in lines)
        out.append(f"𝔓^{rr}: {len(seen[rr])} classes, e a function of the class at each p ≥ 17 "
                   f"{'on every line' if e_ok else 'not on every line'}, |e| one function at all p "
                   f"{'on every line' if a_ok else 'not on every line'}")
        if a_ok and zeros is None:
            zeros = rr, {ln: frozenset(c for c, v in per[(rr, ln)].items() if v == {0}) for ln in lines}
    return out, zeros, len(ps)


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
    for field, d, gens, gamma, rs in (("Q(√−2)", 2, [(0, 2, 0, 0), (0, 0, 2, 0), (1, 1, 1, 0)], (0, 0, 2, 0),
                                       (3, 4, 5)),
                                      ("Q(i)", 1, [(0, 2, 0, 0), (0, 0, 2, 0), (1, 1, 1, 1)], (2, 2, 0, 0),
                                       (3, 4, 5, 6))):
        lines, (top, zeros), n = classes(field, d, gens, gamma, rs)
        print(f"{field}, at the {n} split primes below {TOP_P}: " + "; ".join(lines))
        if field == "Q(i)":
            z0, z1 = zeros["0"], zeros["1"]
            print(f"  at 𝔓^{top}: e = 0 on {len(z0)} classes at even ψ and on "
                  + (f"the other {len(z1)} at odd ψ" if not z0 & z1 else f"{len(z1)} at odd ψ"))
        if field == "Q(√−2)":
            th = zeros["θ, b odd"]
            other = [z for ln, z in zeros.items() if ln != "θ, b odd"]
            same = all(z == other[0] for z in other) and not other[0] & th
            print(f"  at 𝔓^{top}: e = 0 on {len(th)} classes on the θ line; every ϑ line vanishes on "
                  + (f"the other {len(other[0])}" if same else "other sets"))


if __name__ == "__main__":
    main()
