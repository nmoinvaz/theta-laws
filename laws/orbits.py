"""Laws (195) and (197): at squarefree n built from primes ≡ 1 mod 4 and a character ψ mod n of any order m ∤ 4, the
product of the S_ψ(w) of law (178) over the conjugates of ψ over Q(i) has a fourth power with its sign, and at every
m > 2 the product over all of (Z/m)^× is an integer times a power of one number that hardly depends on ψ.

Let n be squarefree with every prime ≡ 1 mod 4, b with b² ≡ −1 mod n², π_p = x + yi primary with π_p | b − i,
w = (b + i)/(16n²), and S_ψ(w) as in (188). At each p let g_p be a primitive root with g_p^((p−1)/4) ≡ b mod p and
χ_p(g_p) = e^(2πi/(p−1)), so that χ_p^((p−1)/4) is the quartic φ_p of (185). Let ψ = ∏ χ_p^((p−1)a_p/m_p) with ψ_p of
order m_p > 1 and a_p prime to m_p, m the lcm of the m_p, G the c mod m prime to m with c ≡ 1 mod 4 when 4 | m, so
that the ψ^c, c ∈ G, are the conjugates of ψ over Q(i), and N_ψ = ∏_(c ∈ G) S_ψ^c(w). Then

    (195) N_ψ⁴ = s_ψ·(i^b)^|G|·2^k·B²·θ₃(i)^(4|G|)·∏ π_p^(e_p),   e_p = Σ_(c ∈ G) 4·(1 − ⟨a_p·c/m_p⟩)

with B an integer, k = −|G|/2 at b even and 3|G| at b odd, ⟨·⟩ the fractional part, and s_ψ = 1 unless m is a power
of 2, where s_ψ = (−1)^ω(n_o)·(n_q/n_o) with n_o the product of the primes where ψ_p has order m and n_q = n/n_o.
At m = 8 it contains (193). The odd part of B is a square, and B is a square when m is not a power of 2.

The product over all of (Z/m)^×, the orbit G at 4 ∤ m and the two orbits over Q(i) together at 4 | m, is fixed
itself. With Π = ∏ π_p and Y = Σ y_p over π_p = x_p + y_p·i at the p with 4 ∤ m_p:

    (197) ∏_(c ∈ (Z/m)^×) S_ψ^c(w) = T·Q^(φ(m)/2),
          Q = 2^(−1/4)·ζ₈^(b+Y)·θ₃(i)²·Π at b even,   2^(3/2)·ζ₈^b·θ₃(i)²·Π at b odd

with T an integer, m > 2 and ζ₈ = e^(πi/4). At 4 ∤ m, T² is the B of (195). The sign of T is not fixed by p mod 32,
b mod 64 or the quartic characters of small primes.

Checks: every prime ≡ 1 mod 4 below 3000 at every order, every n < 20,000 with two primes and four n with three at
every order m ≤ 48, both parities of b; B an integer wherever it is below 10⁹, and T wherever it is below 10⁷.

Controls, counted where they predict a different value: π̄_p for π_p; s_ψ = 1 at 2-power m; no Jacobi symbol in s_ψ;
n_o the primes where ψ_p has 2-power order at least 8; s_ψ = −1 at every m divisible by 8; e_p of χ̄_p for χ_p,
Σ 4·⟨a_p·c/m_p⟩. For (197): Π̄ for Π; the ζ₈ power of the other parity of b; Y over every p at 4 | m.

Law (201), that each pair ϑ_ψ·ϑ_ψ̄/(ε·Q) of (197) lies in Z[ζ_m]⁺, and laws (202), (203), (205), (206) and (208) on their
character transform e are checked on the same range by cyclotomic.py, and laws (209) and (210) over the lattices
of index n at every n below TOP_LATTICE, at even b. For (202), Q takes Y over the p
where ψ_p is even, and the sign (−1)^((p−1)(q−1)/16) for each pair p, q with ψ_p and ψ_q odd; the Y of (197),
without the sign, is the control.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/orbits.py
"""

import itertools
import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import cyclotomic  # noqa: E402
from common import isprime, jacobi  # noqa: E402
from hexcomposite import crt  # noqa: E402
from quartic import point  # noqa: E402
from square import TH3, primary  # noqa: E402
from theta_square import lift  # noqa: E402

TOP_PRIME = 3000
TOP_PAIR = 20000
TRIPLES = ([5, 13, 17], [5, 13, 29], [5, 17, 41], [13, 17, 29])
TOP_M = 48
TOP_LATTICE = 3000


def two_power(m):
    return m & (m - 1) == 0


def side(ph, tol=1e-6):
    """1 or −1 when e^(i·ph) is, else 0"""
    t = math.remainder(ph, 2 * math.pi)
    return 1 if abs(t) < tol else -1 if abs(abs(t) - math.pi) < tol else 0


def near(t, q, tol):
    return abs(t - q) < tol


def integer_square(t, k):
    """B ≥ 0 with t = 2^k·B², B below 10⁹, or None; −1 when B is too large to test"""
    u = t / 2 ** k
    q = round(math.sqrt(u))
    if q >= 10 ** 9:
        return -1
    return q if abs(u - q * q) < 0.05 * max(1, q) else None


def root(p, r):
    """a primitive root g mod p with g^((p−1)/4) ≡ r"""
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                           if (p - 1) % q == 0 and isprime(q)))
    return g if pow(g, (p - 1) // 4, p) == r else pow(g, -1, p)


def exponents(orbit, ds, flip):
    out = []
    for i, d in enumerate(ds):
        t = sum(4 * (o[i] if flip else d - o[i]) for o in orbit)
        assert t % d == 0
        out.append(t // d)
    return out


def gpow(z, e):
    r = (1, 0)
    for _ in range(e):
        r = (r[0] * z[0] - r[1] * z[1], r[0] * z[1] + r[1] * z[0])
    return r


def lattice_only(fac):
    """(209) at n = ∏ p^e, b even, with Q of each parity of ψ at each prime power; π^e at p^e stands for a prime of
    norm p^e in the factors of Q, as π does at squarefree n"""
    ps, es = [p for p, _ in fac], [e for _, e in fac]
    qs = [p ** e for p, e in fac]
    n, w = math.prod(qs), len(fac)
    pts, ys1 = [], []
    for p, e in fac:
        b1, z = point(p)
        pts.append((lift(b1, 1, p ** (2 * e)), primary(gpow(z, e))))
        ys1.append(e * z[1])
    Pi = math.prod(complex(*z) for _, z in pts)
    b = crt([b1 for b1, _ in pts], [q * q for q in qs]) if w > 1 else pts[0][0]
    b = b if b % 2 == 0 else b + n * n
    m2 = 16 * n * n
    ks = list(range(-10 * n, 10 * n + 1))
    k = np.array(ks, dtype=np.int64)
    chi4 = np.where(k % 2 == 0, 0, np.where(k % 4 == 1, 1, -1))
    base = (np.exp(2j * np.pi * np.array([v * v * b % m2 for v in ks], dtype=float) / m2)
            * np.exp(-2 * np.pi * k.astype(float) ** 2 / m2))
    lq = math.log(TH3 ** 2 * abs(Pi)) - 0.25 * math.log(2)
    c, rs = Counter(), {}
    for par, wt in ((1, chi4), (0, np.abs(chi4))):
        G = np.zeros(tuple(qs), dtype=complex)
        np.add.at(G, tuple(k % q for q in qs), 0.5 * wt * base)
        parts = {}
        for eps in itertools.product((0, 1), repeat=w):
            if sum(eps) % 2 != par:
                continue
            A = cyclotomic.parity_part(G, qs, eps)
            for tag, nn, yy, ang in (("", qs, [z[1] for _, z in pts], np.angle(Pi)),
                                     ("Π̄", qs, [z[1] for _, z in pts], -np.angle(Pi)), ("p", ps, ys1, np.angle(Pi))):
                ys = sum(y for y, x in zip(yy, eps) if x == 0)
                sign = (-1) ** sum((q - 1) // 4 * ((r - 1) // 4)
                                   for (q, x), (r, y) in itertools.combinations(zip(nn, eps), 2) if x and y)
                odd8 = sum(x for q, x in zip(nn, eps) if q % 8 == 1) % 2
                q = np.exp(lq + 1j * (math.pi * (b + ys) / 4 + ang)) * (1j if odd8 else 1)
                parts.setdefault(tag, []).append((A, sign / q))
        rs[par] = cyclotomic.lattices(c, ("lattice", par), parts[""], ps, parts["Π̄"], es)
        if max(es) > 1:
            cyclotomic.lattices(c, ("reading", par), parts["p"], ps, None, es)
    if None not in rs.values():
        mixed = len({q % 8 for q in qs}) > 1
        c[("both", mixed, "n")] += 1
        c[("both", mixed, "mod 2")] += all((x - y) % 2 == 0 for x, y in zip(rs[0], rs[1]))
    return c


def run(ps):
    n, w = math.prod(ps), len(ps)
    pts = [point(p) for p in ps]
    pis = [complex(*z) for _, z in pts]
    Y = sum(z[1] for _, z in pts)
    Pi = math.prod(pis)
    b0 = crt([b for b, _ in pts], [p * p for p in ps]) if w > 1 else pts[0][0]
    powers = [[pow(root(p, b0 % p), e, p) for e in range(p - 1)] for p in ps]
    m2 = 16 * n * n
    ks = list(range(-10 * n, 10 * n + 1))
    k = np.array(ks, dtype=np.int64)
    chi4 = np.where(k % 2 == 0, 0, np.where(k % 4 == 1, 1, -1))
    gauss = np.exp(-2 * np.pi * k.astype(float) ** 2 / m2)
    res = tuple(k % p for p in ps)
    top_m = None if w == 1 else TOP_M
    divs = [[d for d in range(2, p) if (p - 1) % d == 0] for p in ps]
    c = Counter()
    for b in (b0 if b0 % 2 else b0 + n * n, b0 if b0 % 2 == 0 else b0 + n * n):
        line = "b odd" if b % 2 else "b even"
        lq = math.log(TH3 ** 2 * abs(Pi)) + (1.5 if b % 2 else -0.25) * math.log(2)
        base = np.exp(2j * np.pi * np.array([v * v * b % m2 for v in ks], dtype=float) / m2) * gauss
        S = {}
        for parity, wt in ((1, chi4), (0, np.abs(chi4))):
            W = np.zeros(tuple(ps), dtype=complex)
            np.add.at(W, res, 0.5 * wt * base)
            S[parity] = math.prod(p - 1 for p in ps) * np.fft.ifftn(W[np.ix_(*powers)])
        A0 = W[(0,) * w]
        if b % 2 == 0:
            beta = np.zeros(tuple(p - 1 for p in ps), dtype=complex)
            old = np.zeros(tuple(p - 1 for p in ps), dtype=complex)
            for js in itertools.product(*[range(p - 1) for p in ps]):
                ys = (sum(z[1] for (_, z), j in zip(pts, js) if j % 2 == 0),
                      sum(z[1] for (p, (_, z)), j in zip(zip(ps, pts), js) if (p - 1) // math.gcd(j, p - 1) % 4))
                q, q0 = (np.exp(lq + 1j * (math.pi * (b + yq) / 4 + np.angle(Pi))) for yq in ys)
                sign = (-1) ** sum((p - 1) // 4 * ((r - 1) // 4)
                                   for (p, j), (r, k) in itertools.combinations(zip(ps, js), 2) if j % 2 and k % 2)
                odd8 = sum(j for p, j in zip(ps, js) if p % 8 == 1) % 2
                neg = tuple((-j) % (p - 1) for p, j in zip(ps, js))
                pair = S[sum(js) % 2][js] * S[sum(js) % 2][neg] / (1j if odd8 else 1)
                beta[js], old[js] = sign * pair / q, pair / q0
            for par in (1, 0):
                tag = "" if par else ", even ψ"
                if w == 1:
                    e0 = None if par else 2 * A0 * beta[(0,)] / S[0][(0,)]
                    p = ps[0]
                    rule = tuple(-1 if p % 8 == 5 else 0 if pow(a, (p - 1) // 4, p) == 1 else 2 for a in (2, 3))
                    cyclotomic.ring(c, (line + tag, w), list(beta), p, par, e0, rule)
                    cyclotomic.ring(c, (line + tag + ", Y of (197)", w), list(old), ps[0], par)
                else:
                    cyclotomic.ring_composite(c, (line + tag, w), beta, ps, par)
                    cyclotomic.ring_composite(c, (line + tag + ", Y of (197)", w), old, ps, par)
            if w == 1:
                cyclotomic.first(c, (line, w), list(beta), ps[0], 0 if ps[0] % 8 == 1 else -1, 1)
                x, y = pts[0][1]
                cyclotomic.conductor(c, (line, w), list(beta), ps[0], powers[0][1], x * x + y * y, x, y, 1, 8)
                cyclotomic.conductor(c, (line + ", even ψ", w), list(beta), ps[0], powers[0][1], x * x + y * y, x, y,
                                     0, 4, e0=2 * A0 * beta[(0,)] / S[0][(0,)])
        for ds in itertools.product(*divs):
            m = math.lcm(*ds)
            if top_m and m > top_m:
                continue
            if m % 4 == 0:
                full = [h for h in range(1, m) if math.gcd(h, m) == 1]
                for As in itertools.product(*[[a for a in range(1, d) if math.gcd(a, d) == 1] for d in ds]):
                    orbit = [tuple(a * h % d for a, d in zip(As, ds)) for h in full]
                    if min(orbit) != As:
                        continue
                    vals = [S[sum(js) % 2][js] for js in
                            (tuple(x * (p - 1) // d for x, p, d in zip(o, ps, ds)) for o in orbit)]
                    if all(abs(v) > 1e-9 * n for v in vals):
                        yq = sum(z[1] for (_, z), d in zip(pts, ds) if d % 4)
                        alts = {"swap": b + yq if b % 2 else b, "every y": b if b % 2 else b + Y}
                        root_law(c, (line, w), vals, len(full) // 2, b if b % 2 else b + yq, alts, Pi, lq, "full ")
                        q = np.exp(lq + 1j * (math.pi * (b if b % 2 else b + yq) / 4 + np.angle(Pi)))
                        cyclotomic.pairs(c, (line, w), dict(zip(full, vals)), m, q, unit(b, ps, ds, As),
                                         unit(b, ps, ds, As, True))
            if 4 % m == 0:
                continue
            G = [h for h in range(1, m) if math.gcd(h, m) == 1 and (m % 4 or h % 4 == 1)]
            for As in itertools.product(*[[a for a in range(1, d) if math.gcd(a, d) == 1] for d in ds]):
                orbit = [tuple(a * h % d for a, d in zip(As, ds)) for h in G]
                if min(orbit) != As:
                    continue
                vals = []
                for o in orbit:
                    js = tuple(x * (p - 1) // d for x, p, d in zip(o, ps, ds))
                    vals.append(S[sum(js) % 2][js])
                c[(line, w, "n")] += 1
                if any(abs(v) < 1e-9 * n for v in vals):
                    continue
                c[(line, w, "nz")] += 1
                es, ebs = exponents(orbit, ds, False), exponents(orbit, ds, True)
                ph = 4 * sum(np.angle(v) for v in vals)
                lg = 4 * sum(math.log(abs(v)) for v in vals) - 4 * len(G) * math.log(TH3)
                kk = -len(G) / 2 if b % 2 == 0 else 3 * len(G)
                ib = (-1) ** (len(G) // 2) if b % 2 else 1
                no = math.prod(p for p, d in zip(ps, ds) if d == m)
                big = math.prod(p for p, d in zip(ps, ds) if two_power(d) and d >= 8)
                if two_power(m):
                    s = (-1) ** sum(d == m for d in ds) * jacobi(n // no, no)
                    s_nojac = (-1) ** sum(d == m for d in ds)
                    s_big = (-1) ** sum(two_power(d) and d >= 8 for d in ds) * jacobi(n // big, big)
                else:
                    s = s_nojac = s_big = 1
                sign = side(ph - sum(e * np.angle(q) for e, q in zip(es, pis)))
                lr = lg - sum(e * math.log(p) for e, p in zip(es, ps)) / 2
                B = (integer_square(math.exp(lr), kk) if lr < 200 else -1) if sign else None
                c[(line, w, "law")] += sign == s * ib and B is not None
                c[(line, w, "B tested")] += B is not None and B >= 0
                if s != 1:
                    c[(line, w, "s=1 n")] += 1
                    c[(line, w, "s=1")] += sign == ib
                if s_nojac != s:
                    c[(line, w, "nojac n")] += 1
                    c[(line, w, "nojac")] += sign == s_nojac * ib
                if s_big != s:
                    c[(line, w, "big n")] += 1
                    c[(line, w, "big")] += sign == s_big * ib
                if m % 8 == 0 and not two_power(m):
                    c[(line, w, "8 | m n")] += 1
                    c[(line, w, "8 | m")] += sign == -ib
                c[(line, w, "conj")] += side(ph + sum(e * np.angle(q) for e, q in zip(es, pis))) != 0
                if ebs != es:
                    c[(line, w, "orient n")] += 1
                    c[(line, w, "orient")] += side(ph - sum(e * np.angle(q) for e, q in zip(ebs, pis))) != 0
                if B is not None and B >= 0 and sign == s * ib:
                    odd = B >> ((B & -B).bit_length() - 1) if B else 0
                    c[(line, w, "odd sq")] += math.isqrt(odd) ** 2 == odd
                    if not two_power(m):
                        c[(line, w, "sq n")] += 1
                        c[(line, w, "sq")] += math.isqrt(B) ** 2 == B
                if m % 4:
                    root_law(c, (line, w), vals, len(G) // 2, b if b % 2 else b + Y,
                             {"swap": b + Y if b % 2 else b}, Pi, lq, "")
                    q = np.exp(lq + 1j * (math.pi * (b if b % 2 else b + Y) / 4 + np.angle(Pi)))
                    cyclotomic.pairs(c, (line, w), dict(zip(G, vals)), m, q, unit(b, ps, ds, As),
                                     unit(b, ps, ds, As, True))
                c[(line, w, f"m {m}")] += 1
    return n, c


def unit(b, ps, ds, As, every=False):
    """ε of (201): i at b even when ψ is odd on the primes ≡ 1 mod 8 (on every prime with every)"""
    odd = sum(a * (p - 1) // d for a, p, d in zip(As, ps, ds) if every or p % 8 == 1) % 2
    return 1j if b % 2 == 0 and odd else 1


def root_law(c, key, vals, half, law, alts, Pi, lq, tag):
    """count (197) at one product of `2·half` values, Q with ζ₈^law, and the ζ₈ powers of `alts` as controls"""
    sv = sum(np.angle(v) for v in vals)
    st = side(sv - half * (math.pi * law / 4 + np.angle(Pi)), 1e-5)
    lt = sum(math.log(abs(v)) for v in vals) - half * lq
    T = st * math.exp(lt) if lt < math.log(1e7) else None
    c[key + (tag + "197 n",)] += 1
    c[key + (tag + "197",)] += st != 0 and (T is None or near(T, round(T), 1e-3))
    c[key + (tag + "T tested",)] += st != 0 and T is not None and near(T, round(T), 1e-3)
    c[key + (tag + "T>0",)] += st > 0
    c[key + (tag + "Pi bar",)] += side(sv - half * (math.pi * law / 4 - np.angle(Pi)), 1e-5) != 0
    for name, e in alts.items():
        if (e - law) * half % 4:
            c[key + (tag + name + " n",)] += 1
            c[key + (tag + name,)] += side(sv - half * (math.pi * e / 4 + np.angle(Pi)), 1e-5) != 0


def lattice_jobs(PR):
    """every n < TOP_LATTICE built from the primes PR, as [(p, e)]"""
    out = []
    for n in range(2, TOP_LATTICE):
        fac = [(p, next(e for e in range(1, n) if n % p ** (e + 1))) for p in PR if n % p == 0]
        if math.prod(p ** e for p, e in fac) == n:
            out.append(fac)
    return out


def main():
    PR = [p for p in range(5, TOP_PRIME, 4) if isprime(p)]
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP_PAIR]
    jobs = [[p] for p in PR if p > 5] + pairs + [list(t) for t in TRIPLES]
    tot = Counter()
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, c in pool.imap_unordered(run, jobs, chunksize=4):
            tot.update(c)
        for c in pool.imap_unordered(lattice_only, lattice_jobs(PR), chunksize=4):
            tot.update(c)
    for w, what in ((1, f"{len(PR) - 1} primes ≡ 1 mod 4 below {TOP_PRIME:,}, every order"),
                    (2, f"{len(pairs)} n with two primes below {TOP_PAIR:,}, m ≤ {TOP_M}"),
                    (3, f"{len(TRIPLES)} n with three primes, m ≤ {TOP_M}")):
        orders = sorted({int(key[2][2:]) for key in tot if key[1] == w and str(key[2]).startswith("m ")})
        print(f"\n{what}: {len(orders)} orders m from {orders[0]} to {orders[-1]}")
        for line in ("b even", "b odd"):
            t = Counter({key[2]: v for key, v in tot.items() if key[0] == line and key[1] == w})
            print(f"  {line}: {t['n']} orbits, {t['nz']} with every S ≠ 0; (195) at {t['law']}; B tested an "
                  f"integer at {t['B tested']}")
            print(f"    controls: s_ψ = 1 at 2-power m {t['s=1']} of {t['s=1 n']}; no Jacobi symbol {t['nojac']} of "
                  f"{t['nojac n']}; n_o every prime of order ≥ 8 {t['big']} of {t['big n']}; s_ψ = −1 at 8 | m "
                  f"{t['8 | m']} of {t['8 | m n']}; π̄_p for π_p real at {t['conj']}; e_p of χ̄_p {t['orient']} of "
                  f"{t['orient n']}")
            print(f"    the odd part of B a square at {t['odd sq']} of {t['B tested']}; B a square at {t['sq']} of "
                  f"{t['sq n']} with m not a power of 2")
            for tag, what in (("", "at 4 ∤ m"), ("full ", "over all of (Z/m)^× at 4 | m")):
                extra = f"; Y over every p {t['full every y']} of {t['full every y n']}" if tag else ""
                print(f"    (197) {what}: {t[tag + '197']} of {t[tag + '197 n']}; T below 10⁷ an integer at "
                      f"{t[tag + 'T tested']}; T > 0 at {t[tag + 'T>0']}; controls: Π̄ for Π {t[tag + 'Pi bar']}; "
                      f"the ζ₈ power of the other parity {t[tag + 'swap']} of {t[tag + 'swap n']}{extra}")
            print("    " + cyclotomic.report(t))
            if t["202 n"]:
                print("    " + cyclotomic.ring_report(t, "e" if w == 1 else "D"))
                if w == 1:
                    print("    " + cyclotomic.moment(t, 64))
                    print("    " + cyclotomic.first_report(t, "0 at p ≡ 1 mod 8, −1 at p ≡ 5 mod 8", "+1 for −1"))
                    print("    " + cyclotomic.conductor_report(t, "e", "8(a² + c²)"))
            if line == "b even":
                for tag in (", even ψ", ", Y of (197)", ", even ψ, Y of (197)"):
                    t = Counter({key[2]: v for key, v in tot.items() if key[0] == line + tag and key[1] == w})
                    print(f"    b even{tag}: " + cyclotomic.ring_report(t, "e" if w == 1 else "D"))
                    if w == 1 and tag == ", even ψ":
                        print("    " + cyclotomic.p1_report(t, "−1 at p ≡ 5 mod 8; 0 where 2 is a fourth power mod p, "
                                                              "else 2, at p ≡ 1 mod 8", "3 for 2"))
                        print("    " + cyclotomic.moment(t, 256, old=True))
                        print("    " + cyclotomic.conductor_report(t, "e − e_0", "4(a² + c²)"))
    print(f"\nb even, every n < {TOP_LATTICE:,} built from primes ≡ 1 mod 4, the lattices of index n, with Q of each "
          f"parity of ψ at each prime:")
    for par, name in ((0, "even"), (1, "odd")):
        t = Counter({k[2]: v for k, v in tot.items() if k[0] == "lattice" and k[1] == par})
        print(f"  {name} ψ: " + (cyclotomic.lattice_report(t, 64, name="Π̄ for Π") if par else
                                 cyclotomic.lattice_report(t, 256, old=True, name="Π̄ for Π")))
        print("    " + (cyclotomic.level_report(t, 64) if par else cyclotomic.level_report(t, 256, old=True)))
        r = Counter({k[2]: v for k, v in tot.items() if k[0] == "reading" and k[1] == par})
        print(f"    control, p for p^e and e·y(π) for y(π^e) in Q: e(L) − e(L_0) integral at {r['209']} of "
              f"{r['209 n']} n with a square factor")
    print(f"  (210) at every L, the even e(L) − e(L_0) the same as the odd mod 2 at {tot['both', False, 'mod 2']} of "
          f"{tot['both', False, 'n']} n with every p^e in one class mod 8, and at {tot['both', True, 'mod 2']} of "
          f"{tot['both', True, 'n']} with p^e ≡ 1 and 5 mod 8")


if __name__ == "__main__":
    main()
