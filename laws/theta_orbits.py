"""Law (199): over the six fields Q(√−d) of law (189), the theta values of laws (176) and (177) at a character φ of any
order m > 2 have a product over the conjugates of φ that is an integer times a power of the number that law (189)
gives θ_n(τ)² as a multiple of.

Let d, n, b, τ, λ, ϖ and ω be as in (189), with n odd and squarefree, every prime split in K = Q(√−d), and either
parity of n. θ_φ(τ) = Σ_k φ(k)·e^(2πik²τ) at d = 7 and ϑ_φ(τ) = Σ_k (−4/k)·φ(k)·e^(2πik²τ) at the inert d. Let
φ = ∏ φ_p with every φ_p nontrivial, m > 2 the order of φ, and φ even at d = 7, odd at the inert d, so that the
sum does not vanish by symmetry. G = (Z/m)^× gives the conjugates φ^h: over K at d ∤ m, and the two orbits over K
together at d | m. N_φ = ∏_(h ∈ G) θ_(φ^h)(τ). Then

    (199) N_φ = T·Q^(|G|/2),   T an integer,
          Q = ζ₈^(χ₋₄(b))·ϖ·(7^(1/4)·ω/π)·λ at d = 7,   ζ₈^(b + 2)·(ω/(π·d^(1/4)))·λ at the inert d

so (189) is θ_n(τ)² = ±B·Q at the quadratic φ = (·/n). Where θ_n(τ) ≠ 0, N_φ/θ_n(τ)^|G| is rational. The sign of T
is not that of (189) to the power |G|/2: it is + at about half the values.

Checks: every prime below 2000 at d = 7 and 1500 at the inert d, split in K, at every order; n < 12,000 with two
primes at m ≤ 48; every b; T an integer wherever it is below 10⁷.

Controls, counted where they predict a different value: λ̄ for λ; ϖ̄ for ϖ and ζ₈^(−χ₋₄(b)) at d = 7; ζ₈^b for
ζ₈^(b + 2) at the inert d.

Law (201), that each pair ϑ_ψ·ϑ_ψ̄/(ε·Q) of (199) lies in Z[ζ_m]⁺, and laws (202), (203), (205), (206) and (208) on their
character transform e at a prime are checked on the same range by cyclotomic.py; law (204), |e| as a function on the
supersingular j mod d, and law (207), e mod √−d as the Eisenstein series of weight (d + 1)/2 at the curves isogenous
to j = 1728, by supersingular.py at the n below its TOP_P. Laws (209), (203) over the lattices of index n at
every n built from split primes, and (210), its level sets, by cyclotomic.py below TOP_LATTICE.

usage: uv run --with numpy --with cypari2 python laws/theta_orbits.py
"""

import cmath
import itertools
import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from cm_division import setup  # noqa: E402
import cyclotomic  # noqa: E402
import supersingular  # noqa: E402
from common import isprime, jacobi  # noqa: E402
from theta_square import Z8, chi4, divisor, roots  # noqa: E402

DS = (7, 11, 19, 43, 67, 163)
TOP_P = {7: 2000, 11: 1500, 19: 1500, 43: 1500, 67: 1500, 163: 1500}
LEVEL = {7: 49, 11: 11, 19: 19, 43: 43, 67: 67, 163: 163}
M = {11: 2, 19: 2, 43: 4, 67: 6, 163: 20}
TOP_PAIR = 12000
TOP_PAIR_P = 1000
TOP_LATTICE = 3000
TOP_M = 48


def side(ph, tol=1e-5):
    """1 or −1 when e^(i·ph) is, else 0"""
    t = math.remainder(ph, 2 * math.pi)
    return 1 if abs(t) < tol else -1 if abs(abs(t) - math.pi) < tol else 0


def prim_root(p):
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                              if (p - 1) % q == 0 and isprime(q)))


def units(d, b, w):
    """the unit of Q, and the controls"""
    if d == 7:
        pw = complex(0.5, math.sqrt(7) / 2)
        pw = pw if (b - 3) % 8 == 0 else pw.conjugate()
        c = 7 ** 0.25 * w / math.pi
        return Z8 ** chi4(b) * pw * c, {"ϖ̄": Z8 ** chi4(b) * pw.conjugate() * c, "ζ₈^(−χ)": Z8 ** -chi4(b) * pw * c}
    c = w / (math.pi * d ** 0.25)
    return Z8 ** (b + 2) * c, {"ζ₈^b": Z8 ** b * c}


def run(job):
    try:
        return check(job)
    except cypari2.PariError as ex:
        raise RuntimeError(f"{job}: {ex}") from None


def terms(d, n):
    """the k of the theta sums at n, their weights times the Gaussian, and 16n²"""
    m16 = 16 * n * n
    ks = list(range(-8 * n - 10, 8 * n + 11))
    k = np.array(ks)
    if d == 7:
        wt = np.ones(len(ks))
        gs = np.exp(-2 * np.pi * k.astype(float) ** 2 * math.sqrt(7) / (8 * n * n))
    else:
        wt = np.where(k % 2 == 0, 0, np.where(k % 4 == 1, 1, -1)).astype(float)
        gs = np.exp(-2 * np.pi * k.astype(float) ** 2 * math.sqrt(d) / m16)
    return ks, k, wt * gs, m16


def lattice_only(job):
    """(209) at n = ∏ p^e, the n that check does not reach"""
    d, fac, w = job
    ps, es = [p for p, _ in fac], [e for _, e in fac]
    qs = [p ** e for p, e in fac]
    n = math.prod(qs)
    ks, k, wg, m16 = terms(d, n)
    mult = 2 if d == 7 else 1
    c = Counter()
    for b in roots(n, d):
        base = wg * np.exp(2j * np.pi * np.array([mult * t * t * b % m16 for t in ks], dtype=float) / m16)
        grid = np.zeros(tuple(qs), dtype=complex)
        np.add.at(grid, tuple(k % q for q in qs), base)
        u, t = divisor(n, b, d)
        lam = complex(u, t * math.sqrt(7)) if d == 7 else complex(u, t * math.sqrt(d)) / 2
        unit, _ = units(d, b, w)
        cyclotomic.lattices(c, (d, "lattice"), [(grid, 1 / (unit * lam))], ps, [(grid, 1 / (unit * lam.conjugate()))],
                            es)
    return c


def check(job):
    d, ps, w = job
    n = math.prod(ps)
    ks, k, wg, m16 = terms(d, n)
    want = 0 if d == 7 else 1
    powers = [[pow(prim_root(p), e, p) for e in range(p - 1)] for p in ps]
    res = tuple(k % p for p in ps)
    divs = [[x for x in range(2, p) if (p - 1) % x == 0] for p in ps]
    top_m = None if len(ps) == 1 else TOP_M
    c = Counter()
    for b in roots(n, d):
        mult = 2 if d == 7 else 1
        base = wg * np.exp(2j * np.pi * np.array([mult * t * t * b % m16 for t in ks], dtype=float) / m16)
        grid = np.zeros(tuple(ps), dtype=complex)
        np.add.at(grid, res, base)
        TH = math.prod(p - 1 for p in ps) * np.fft.ifftn(grid[np.ix_(*powers)])
        u, t = divisor(n, b, d)
        lam = complex(u, t * math.sqrt(7)) if d == 7 else complex(u, t * math.sqrt(d)) / 2
        unit, alts = units(d, b, w)
        alts = dict(alts, **{"λ̄": unit * lam.conjugate() / lam})
        Q = unit * lam
        lat = None
        if n < TOP_LATTICE:
            lat = cyclotomic.lattices(c, (d, "lattice"), [(grid, 1 / Q)], ps, [(grid, 1 / (unit * lam.conjugate()))])
        if len(ps) == 1:
            p = ps[0]
            beta = [TH[(j,)] * TH[((-j) % (p - 1),)] / Q for j in range(p - 1)]
            r = cyclotomic.ring(c, (d, 1), beta, p, want, 2 * grid[(0,)] * TH[(0,)] / Q if d == 7 else None)
            if r is not None and p < supersingular.TOP_P:
                at = {x: r[i] for i, x in enumerate(powers[0])}
                c[(d, 1, ("207", (p,), u, t, tuple(at[g] for g in range(1, p)), lat))] += 1
            if d == 7:
                cyclotomic.conductor(c, (d, 1), beta, p, prim_root(p), u * u + 7 * t * t, u - t, 2 * t, 0,
                                     sign=jacobi(u % 7, 7))
            else:
                sm = M[d] * (1 if (d + 1) // 4 % 4 == 1 else -1)
                cyclotomic.first(c, (d, 1), beta, p, sm * cyclotomic.kappa(u, t), sm * cyclotomic.kappa(u, -t))
                cyclotomic.conductor(c, (d, 1), beta, p, prim_root(p), (u * u + d * t * t) // 4, (u - t) // 2, t)
        else:
            neg = TH[tuple(np.ix_(*[(-np.arange(s)) % s for s in TH.shape]))]
            r = cyclotomic.ring_composite(c, (d, len(ps)), TH * neg / Q, ps, want)
            if r is not None and n < supersingular.TOP_P:
                at = {sum(x * (n // p) * pow(n // p, -1, p) for x, p in zip(xs, ps)) % n: int(r[idx])
                      for idx, xs in zip(itertools.product(*[range(p - 1) for p in ps]),
                                         itertools.product(*powers))}
                c[(d, 2, ("207", tuple(ps), u, t, tuple(at.get(g, 0) for g in range(1, n)), lat))] += 1
        for ds in itertools.product(*divs):
            m = math.lcm(*ds)
            if m == 2 or (top_m and m > top_m):
                continue
            G = [h for h in range(1, m) if math.gcd(h, m) == 1]
            half = len(G) // 2
            for As in itertools.product(*[[a for a in range(1, x) if math.gcd(a, x) == 1] for x in ds]):
                orbit = [tuple(a * h % x for a, x in zip(As, ds)) for h in G]
                if min(orbit) != As:
                    continue
                js = [tuple(o * (p - 1) // x for o, p, x in zip(oo, ps, ds)) for oo in orbit]
                if sum(js[0]) % 2 != want:
                    continue
                vals = [TH[j] for j in js]
                c[(d, len(ps), "n")] += 1
                if any(abs(v) < 1e-9 for v in vals):
                    continue
                c[(d, len(ps), "nz")] += 1
                sv = sum(cmath.phase(v) for v in vals)
                st = side(sv - half * cmath.phase(Q))
                lt = sum(math.log(abs(v)) for v in vals) - half * math.log(abs(Q))
                T = st * math.exp(lt) if lt < math.log(1e7) else None
                good = T is None or abs(T - round(T)) < 1e-3
                c[(d, len(ps), "law")] += st != 0 and good
                c[(d, len(ps), "tested")] += st != 0 and T is not None and good
                c[(d, len(ps), "T>0")] += st > 0
                cyclotomic.pairs(c, (d, len(ps)), dict(zip(G, vals)), m, Q)
                for name, alt in alts.items():
                    if side(half * (cmath.phase(alt) - cmath.phase(unit))) == 0:
                        c[(d, len(ps), name + " n")] += 1
                        c[(d, len(ps), name)] += side(sv - half * cmath.phase(alt * lam)) != 0
    return c


def main():
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9, silent=True)
    pari.set_real_precision(40)
    jobs, rest = [], []
    for d in DS:
        setup(pari, d)
        w = complex(pari("E.omega[1]")).real
        ps = [p for p in range(3, TOP_P[d]) if isprime(p) and p != d and jacobi(-d, p) == 1]
        jobs += [(d, [p], w) for p in ps if p > 5]
        small = [p for p in ps if p < TOP_PAIR_P]
        jobs += [(d, list(q), w) for q in itertools.combinations(small, 2) if q[0] * q[1] < TOP_PAIR]
        for n in range(3, TOP_LATTICE):
            fac = [(p, next(e for e in range(1, n) if n % p ** (e + 1))) for p in ps if n % p == 0]
            if math.prod(p ** e for p, e in fac) == n and not (len(fac) == 1 and fac[0] == (n, 1) and n > 5) and not (
                    len(fac) == 2 and fac[0][1] == fac[1][1] == 1):
                rest.append((d, fac, w))
    tot = Counter()
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for c in pool.imap_unordered(run, jobs, chunksize=2):
            tot.update(c)
        for c in pool.imap_unordered(lattice_only, rest, chunksize=4):
            tot.update(c)
        es = [k for k in tot if k[1] == 1 and isinstance(k[2], tuple) and k[2][0] == "204"]
        brandt = [(d, {k[2][1]: k[2][2] for k in es if k[0] == d}) for d in DS if d != 7]
        lines204 = {job[0]: lines for job, lines in zip(brandt, pool.map(supersingular.check, brandt, chunksize=1))}
        cases = {}
        for k in tot:
            if isinstance(k[2], tuple) and k[2][0] == "207":
                cases.setdefault((k[0], k[2][1]), []).append(list(k[2][2:]))
        found = {}
        for d, ps, out in pool.imap_unordered(supersingular.models, [(d, ps, v) for (d, ps), v in cases.items()]):
            found.setdefault(d, []).append((ps, out))
        lines207 = {d: supersingular.report207(d, v) for d, v in found.items()}
    for d in DS:
        for w in (1, 2):
            t = Counter({key[2]: v for key, v in tot.items() if key[0] == d and key[1] == w})
            what = "primes, every order" if w == 1 else f"n < {TOP_PAIR:,} with two primes, m ≤ {TOP_M}"
            names = sorted(k for k in t if isinstance(k, str))
            ctl = "; ".join(f"{key[:-2]} {t[key[:-2]]} of {t[key]}" for key in names
                            if key.endswith(" n") and key != "n" and key[:3] not in ("201", "202", "205", "208"))
            print(f"d = {d}, {what}: {t['n']} orbits, {t['nz']} nonzero; (199) at {t['law']}; T below 10⁷ an integer "
                  f"at {t['tested']}; T > 0 at {t['T>0']}; controls: {ctl}")
            print("  " + cyclotomic.report(t))
            if t["202 n"]:
                print("  " + cyclotomic.ring_report(t, "e" if w == 1 else "D"))
            if w == 1:
                print("  " + cyclotomic.moment(t, LEVEL[d]))
                if d == 7:
                    print("  " + cyclotomic.conductor_report(t, "(u/7)·(e − e_1)"))
                    print("  " + cyclotomic.p1_report(t))
                else:
                    print("  " + cyclotomic.first_report(t, f"s·{M[d]}·κ(λ), s = {1 if (d + 1) // 4 % 4 == 1 else -1}",
                                                         "λ̄ for λ"))
                    print("  " + cyclotomic.conductor_report(t))
                for line in lines204.get(d, []):
                    print("  " + line.lstrip())
                for line in lines207.get(d, []):
                    print("  " + line)
        t = Counter({key[2]: v for key, v in tot.items() if key[0] == d and key[1] == "lattice"})
        print(f"d = {d}, every n < {TOP_LATTICE:,} built from split primes, the lattices of index n:")
        print("  " + cyclotomic.lattice_report(t, LEVEL[d]))
        print("  " + cyclotomic.level_report(t, LEVEL[d]))


if __name__ == "__main__":
    main()
