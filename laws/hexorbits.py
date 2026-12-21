"""Laws (196) and (198): at squarefree n built from primes ≡ 1 mod 6 and a character ψ mod n of any order m ∤ 6, the
U_ψ of law (184) have a product over the conjugates of ψ over Q(√−3) whose sixth power has the form of (184), and at
every m > 2 the product over all of (Z/m)^× is an integer times a power of c·∏ π̄_p.

Let n, π̄_p, b′, U_ψ and c be as in (184): c = 9 at even ψ and 4 at odd ψ. At each p let g_p be a primitive root with
g_p^((p−1)/6) ≡ −w₁² mod p and χ_p(g_p) = e^(2πi/(p−1)), so that χ_p^((p−1)/6) is (·/π_p)₆. Let ψ = ∏ χ_p^((p−1)a_p/m_p)
with ψ_p of order m_p > 1, m the lcm of the m_p, G the h mod m prime to m with h ≡ 1 mod 3 when 3 | m, so that the
ψ^h, h ∈ G, are the conjugates of ψ over Q(√−3), and N_ψ = ∏_(h ∈ G) U_ψ^h. Then

    (196) N_ψ⁶ = ε_ψ·c^(3|G|)·S³·∏ π̄_p^(f_p),   f_p = Σ_(h ∈ G) 6·⟨a_p·h/m_p⟩,   S a positive integer

with ⟨·⟩ the fractional part. When |G| is even, ε_ψ = 1 and S = B² is a square. |G| is odd exactly when m is 3^k or
2·3^k, and there ε_ψ = (−1)^ω(n₂)·(n₂/n₁)·∏_(p | n₁) λ_p as in (184), with n₁ the product of the primes where ψ_p has
even order and n₂ = n/n₁. At m | 6, |G| = 1 and it is (184); at m = 4 and 12 it is (194).

The product over all of (Z/m)^×, the orbit G at 3 ∤ m and the two orbits over Q(√−3) together at 3 | m, is fixed
itself. With Π̄ = ∏ π̄_p:

    (198) ∏_(h ∈ (Z/m)^×) U_ψ^h = T·(c·Π̄)^(φ(m)/2),   T an integer, m > 2

At 3 ∤ m, T² = S, and at m = 4 T is the T_ψ of (194). At 3 | m the product over one orbit is a cube root of unity
times a real number, and no residue symbol found fixes which.

Checks: every prime ≡ 1 mod 6 below 1500 at every order, every n < 12,000 with two primes and four n with three at
every m ≤ 54; S an integer wherever it is below 10⁹, and B = √S and T wherever they are below 10⁷.

Controls, counted where they predict a different value: π_p for π̄_p; f_p of χ̄_p, Σ 6·(1 − ⟨a_p·h/m_p⟩); ε_ψ = 1 at
odd |G|; the symbol turned, (n₁/n₂); n₁ the primes where ψ_p has order m. For (198): Π for Π̄.

Law (201), that each pair ϑ_ψ·ϑ_ψ̄/(ε·Q) of (198) lies in Z[ζ_m]⁺, and laws (202), (203), (205), (206) and (208) on their
character transform e are checked on the same range by cyclotomic.py, and laws (209) and (210) over the lattices
of index n at every n below TOP_LATTICE.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/hexorbits.py
"""

import itertools
import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import fermatcomposite as FC  # noqa: E402
import sexticcomposite as SC  # noqa: E402
import cyclotomic  # noqa: E402
from common import isprime  # noqa: E402
from hexagon import W, primary  # noqa: E402

TOP_PRIME = 1500
TOP_PAIR = 12000
TRIPLES = ([7, 13, 19], [7, 13, 37], [7, 19, 31], [13, 19, 37])
TOP_M = 54
TOP_LATTICE = 3000


def side(ph, tol=1e-6):
    """1 or −1 when e^(i·ph) is, else 0"""
    t = math.remainder(ph, 2 * math.pi)
    return 1 if abs(t) < tol else -1 if abs(abs(t) - math.pi) < tol else 0


def near(t, q, tol):
    return abs(t - q) < tol


def root(p, r6):
    """a primitive root g mod p with g^((p−1)/6) ≡ r6"""
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                           if (p - 1) % q == 0 and isprime(q)))
    return next(pow(g, j, p) for j in range(1, p - 1)
                if math.gcd(j, p - 1) == 1 and pow(g, j * (p - 1) // 6, p) == r6)


def exponents(orbit, ds, flip):
    out = []
    for i, d in enumerate(ds):
        t = sum(6 * (d - o[i] if flip else o[i]) for o in orbit)
        assert t % d == 0
        out.append(t // d)
    return out


def epsilon(ps, ds, odd_order):
    """(−1)^ω(n₂)·(n₂/n₁)·∏ λ_p over n₁, with n₁ the primes where odd_order(d) is False; and the turned symbol"""
    n1 = [p for p, d in zip(ps, ds) if not odd_order(d)]
    n2 = [p for p, d in zip(ps, ds) if odd_order(d)]
    rest = (-1) ** len(n2) * math.prod(SC.local_sign(p) for p in n1)
    return rest * SC.jacobi(math.prod(n2), n1), rest * SC.jacobi(math.prod(n1), n2)


def zmul(x, y):
    (a, b), (c, d) = x, y
    return (a * c - b * d, a * d + b * c - b * d)


def lattice_only(fac):
    """(209) at n = ∏ p^e, with π^e at p^e: b and Π as FC.point and run give them at squarefree n"""
    ps, es = [p for p, _ in fac], [e for _, e in fac]
    qs = [p ** e for p, e in fac]
    n = math.prod(qs)
    w2s, m2, pib = [], [], []
    for p, e in fac:
        a, b = primary(p)
        z = (1, 0)
        for _ in range(2 * e):
            z = zmul(z, (-a, -b))
        w2s.append((-z[0] * pow(z[1], -1, p ** (2 * e))) % p ** (2 * e))
        m2.append(p ** (2 * e))
        pib.append((-(a + b * W.conjugate())) ** e)
    b = (2 * FC.R.crt(w2s, m2) + 1) % (n * n)
    b = next(x for x in range(b, b + 6 * n * n + 1, n * n) if x % 2 and x % 3 == 0)
    b = next(x for x in range(b, b + 36 * n * n, 6 * n * n) if x % 36 == 9)
    th, va = SC.thetas(n, b)
    c, rs = Counter(), {}
    for par, arr in ((0, th), (1, va)):
        grid = np.zeros(tuple(qs), dtype=complex)
        for k in range(n):
            grid[tuple(k % q for q in qs)] = arr[k]
        G = cyclotomic.total_part(grid, qs, par)
        q = (4 if par else 9) * math.prod(pib) / 3
        rs[par] = cyclotomic.lattices(c, ("lattice", par), [(G, 1 / q)], ps,
                                      [(G, 3 / ((4 if par else 9) * math.prod(z.conjugate() for z in pib)))], es)
    if None not in rs.values():
        c[("both", "n")] += 1
        c[("both", "mod 2")] += all((x - y) % 2 == 0 for x, y in zip(rs[0], rs[1]))
        c[("both", "−odd²")] += all(x == -y * y for x, y in zip(rs[0], rs[1]))
    return c


def run(ps):
    n, b, w1 = FC.point(ps)
    b = next(x for x in range(b, b + 36 * n * n, 6 * n * n) if x % 36 == 9)
    th, va = SC.thetas(n, b)
    pib = []
    for p in ps:
        x, y = primary(p)
        pib.append(-(x + y * W.conjugate()))
    powers = [[pow(root(p, (-w1 * w1) % p), e, p) for e in range(p - 1)] for p in ps]
    U, A0 = {}, {}
    for parity, arr in ((0, th), (1, va)):
        grid = np.zeros(tuple(ps), dtype=complex)
        for k in range(n):
            grid[tuple(k % p for p in ps)] = arr[k]
        U[parity] = math.prod(p - 1 for p in ps) * np.fft.ifftn(grid[np.ix_(*powers)])
        A0[parity] = grid[(0,) * len(ps)]
    w = len(ps)
    top_m = None if w == 1 else TOP_M
    divs = [[d for d in range(2, p) if (p - 1) % d == 0] for p in ps]
    c = Counter()
    for par in (0, 1):
        q = (4 if par else 9) * math.prod(pib) / 3
        if w == 1:
            p = ps[0]
            beta = [U[par][(j,)] * U[par][((-j) % (p - 1),)] / q for j in range(p - 1)]
            rule = (0 if pow(2, (p - 1) // 3, p) == 1 else 1, 0 if pow(3, (p - 1) // 3, p) == 1 else 1)
            e0 = None if par else 2 * A0[0] * U[0][(0,)] / q
            cyclotomic.ring(c, (w, f"ring {par}"), beta, p, par, e0, rule)
            x, y = primary(p)
            if par:
                cyclotomic.first(c, (w, f"ring {par}"), beta, p, cyclotomic.kappa(y - 2 * x, y),
                                 cyclotomic.kappa(y - 2 * x, -y))
            cyclotomic.conductor(c, (w, f"ring {par}"), beta, p, root(p, (-w1 * w1) % p),
                                 x * x - x * y + y * y, -x, y, par, e0=e0)
        else:
            neg = U[par][tuple(np.ix_(*[(-np.arange(s)) % s for s in U[par].shape]))]
            cyclotomic.ring_composite(c, (w, f"ring {par}"), U[par] * neg / q, ps, par)
    for ds in itertools.product(*divs):
        m = math.lcm(*ds)
        if top_m and m > top_m:
            continue
        if m % 3 == 0:
            full = [h for h in range(1, m) if math.gcd(h, m) == 1]
            for As in itertools.product(*[[a for a in range(1, d) if math.gcd(a, d) == 1] for d in ds]):
                orbit = [tuple(a * h % d for a, d in zip(As, ds)) for h in full]
                if min(orbit) != As:
                    continue
                js = [tuple(x * (p - 1) // d for x, p, d in zip(o, ps, ds)) for o in orbit]
                vals = [U[sum(j) % 2][j] for j in js]
                if all(abs(v) > 1e-9 for v in vals):
                    cc = 4 if sum(js[0]) % 2 else 9
                    root_law(c, (w, "G even"), vals, len(full) // 2, pib, ps, cc, "full ")
                    cyclotomic.pairs(c, (w, "G even"), dict(zip(full, vals)), m, cc * math.prod(pib))
        if 6 % m == 0:
            continue
        G = [h for h in range(1, m) if math.gcd(h, m) == 1 and (m % 3 or h % 3 == 1)]
        even_g = len(G) % 2 == 0
        if not even_g:
            eps, eps_turned = epsilon(ps, ds, lambda d: d % 2 == 1)
            eps_top = epsilon(ps, ds, lambda d: d != m)[0]
        for As in itertools.product(*[[a for a in range(1, d) if math.gcd(a, d) == 1] for d in ds]):
            orbit = [tuple(a * h % d for a, d in zip(As, ds)) for h in G]
            if min(orbit) != As:
                continue
            vals = []
            for o in orbit:
                js = tuple(x * (p - 1) // d for x, p, d in zip(o, ps, ds))
                vals.append(U[sum(js) % 2][js])
            key = "G even" if even_g else "G odd"
            c[(w, key, "n")] += 1
            if any(abs(v) < 1e-9 for v in vals):
                continue
            c[(w, key, "nz")] += 1
            odd = sum(o * (p - 1) // d for o, p, d in zip(orbit[0], ps, ds)) % 2
            cc = 4 if odd else 9
            fs, fbs = exponents(orbit, ds, False), exponents(orbit, ds, True)
            ph = 6 * sum(np.angle(v) for v in vals)
            lg = 6 * sum(math.log(abs(v)) for v in vals) - 3 * len(G) * math.log(cc)
            sign = side(ph - sum(f * np.angle(q) for f, q in zip(fs, pib)))
            ls = (lg - sum(f * math.log(p) for f, p in zip(fs, ps)) / 2) / 3
            S = math.exp(ls)
            if even_g:
                B = math.sqrt(S)
                tested = B < 1e7
                good = near(B, round(B), 1e-3)
            else:
                tested = S < 1e9
                good = near(S, round(S), 1e-3)
            want = 1 if even_g else eps
            c[(w, key, "law")] += sign == want and (good or not tested)
            c[(w, key, "tested")] += tested and sign == want and good
            c[(w, key, "pi")] += side(ph - sum(f * np.angle(q.conjugate()) for f, q in zip(fs, pib))) != 0
            if fbs != fs:
                c[(w, key, "flip n")] += 1
                c[(w, key, "flip")] += side(ph - sum(f * np.angle(q) for f, q in zip(fbs, pib))) != 0
            if not even_g:
                for name, alt in (("eps 1", 1), ("turned", eps_turned), ("n1 top", eps_top)):
                    if alt != eps:
                        c[(w, key, name + " n")] += 1
                        c[(w, key, name)] += sign == alt
            if m % 3:
                root_law(c, (w, key), vals, len(G) // 2, pib, ps, cc, "")
                cyclotomic.pairs(c, (w, key), dict(zip(G, vals)), m, cc * math.prod(pib))
            c[(w, key, f"m {m}")] += 1
    return n, c


def root_law(c, key, vals, half, pib, ps, cc, tag):
    """count (198) at one product of `2·half` values, with its control"""
    sv = sum(np.angle(v) for v in vals)
    st = side(sv - half * sum(np.angle(q) for q in pib), 1e-5)
    lt = sum(math.log(abs(v)) for v in vals) - half * (math.log(cc) + sum(math.log(p) for p in ps) / 2)
    T = st * math.exp(lt) if lt < math.log(1e7) else None
    good = T is None or near(T, round(T), 1e-3)
    c[key + (tag + "198 n",)] += 1
    c[key + (tag + "198",)] += st != 0 and good
    c[key + (tag + "T tested",)] += st != 0 and T is not None and good
    c[key + (tag + "T>0",)] += st > 0
    c[key + (tag + "198 pi",)] += side(sv + half * sum(np.angle(q) for q in pib), 1e-5) != 0


def lattice_jobs(PR):
    """every n < TOP_LATTICE built from the primes PR, as [(p, e)]"""
    out = []
    for n in range(2, TOP_LATTICE):
        fac = [(p, next(e for e in range(1, n) if n % p ** (e + 1))) for p in PR if n % p == 0]
        if math.prod(p ** e for p, e in fac) == n:
            out.append(fac)
    return out


def main():
    PR = [p for p in range(7, TOP_PRIME, 6) if isprime(p)]
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP_PAIR]
    jobs = [[p] for p in PR] + pairs + [list(t) for t in TRIPLES]
    tot = Counter()
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, c in pool.imap_unordered(run, jobs, chunksize=4):
            tot.update(c)
        for c in pool.imap_unordered(lattice_only, lattice_jobs(PR), chunksize=4):
            tot.update(c)
    for w, what in ((1, f"{len(PR)} primes ≡ 1 mod 6 below {TOP_PRIME:,}, every order"),
                    (2, f"{len(pairs)} n with two primes below {TOP_PAIR:,}, m ≤ {TOP_M}"),
                    (3, f"{len(TRIPLES)} n with three primes, m ≤ {TOP_M}")):
        orders = sorted({int(key[2][2:]) for key in tot if key[0] == w and str(key[2]).startswith("m ")})
        print(f"\n{what}: {len(orders)} orders m from {orders[0]} to {orders[-1]}")
        for key in ("G even", "G odd"):
            t = Counter({k[2]: v for k, v in tot.items() if k[0] == w and k[1] == key})
            if not t["n"]:
                continue
            what_int = "B = √S below 10⁷" if key == "G even" else "S below 10⁹"
            print(f"  |{key[2:]}|: {t['n']} orbits, {t['nz']} with every U ≠ 0; (196) at {t['law']}; {what_int} an "
                  f"integer at {t['tested']}")
            extra = "" if key == "G even" else (
                f"; ε_ψ = 1 {t['eps 1']} of {t['eps 1 n']}; (n₁/n₂) {t['turned']} of {t['turned n']}; n₁ the "
                f"primes of order m {t['n1 top']} of {t['n1 top n']}")
            print(f"    controls: π_p for π̄_p real at {t['pi']}; f_p of χ̄_p {t['flip']} of {t['flip n']}" + extra)
            for tag, what in (("", "at 3 ∤ m"), ("full ", "over all of (Z/m)^× at 3 | m")):
                if t[tag + "198 n"]:
                    print(f"    (198) {what}: {t[tag + '198']} of {t[tag + '198 n']}; T below 10⁷ an integer at "
                          f"{t[tag + 'T tested']}; T > 0 at {t[tag + 'T>0']}; control: Π for Π̄ real at "
                          f"{t[tag + '198 pi']}")
            if t["201 n"]:
                print("    " + cyclotomic.report(t))
        for par, name in ((0, "even"), (1, "odd")):
            t = Counter({k[2]: v for k, v in tot.items() if k[0] == w and k[1] == f"ring {par}"})
            print(f"  {name} ψ, with Q/3: " + cyclotomic.ring_report(t, "e" if w == 1 else "D"))
            if w == 1:
                if not par:
                    print("    " + cyclotomic.p1_report(t, "0 where 2 is a cube mod p, else 1", "3 for 2"))
                print("    " + cyclotomic.moment(t, 27))
                if par:
                    print("    " + cyclotomic.first_report(t, "κ(λ), λ = −(x + y·ζ₃⁻¹) of q", "λ̄ for λ"))
                print("    " + cyclotomic.conductor_report(t, "e" if par else "e − e_0"))
    print(f"\nevery n < {TOP_LATTICE:,} built from primes ≡ 1 mod 6, the lattices of index n:")
    for par, name in ((0, "even"), (1, "odd")):
        t = Counter({k[2]: v for k, v in tot.items() if k[0] == "lattice" and k[1] == par})
        print(f"  {name} ψ: " + cyclotomic.lattice_report(t, 27, name="Π for Π̄"))
        print("    " + cyclotomic.level_report(t, 27))
    print(f"  (210) at every L, the even e(L) − e(L_0) the same as the odd mod 2 at {tot['both', 'mod 2']} of "
          f"{tot['both', 'n']} n, and minus its square at {tot['both', '−odd²']}")


if __name__ == "__main__":
    main()
