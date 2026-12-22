"""Numerical checks of proofs/atkin-lehner.md: Theorem AL and the constants it gives at the Heegner points.

Theorem AL: for N = mn squarefree, odd, N ≡ 3 mod 4, gcd(m, n) = 1, W_m = [mα, β; N, m] with mα − nβ = 1, and every
class Q of discriminant −N,

    θ_Q(W_m z) = C_m χ_m(Q) (Nz + m) θ_(Q A_m)(z),    C_m = −i ε_n (m/n)/√m,    ε_n = 1 or i at n ≡ 1 or 3 mod 4.

Part 0 checks the Gauss sum Σ_(x mod n) e(ax²/n) = (a/n) ε_n √n at every odd n below --nmax and a prime to n.
Part 1 checks Theorem AL at a random point for every class, every m | N with N below --nmax. Controls: without χ_m(Q);
θ_Q for θ_(Q A_m) where they differ; +i for −i.

Part 2 checks the constant of (236) at the Heegner points, θ_Q(τ′) = F χ_m(Q) θ_(Q A_m)(τ) at every class with
F = (m/n′) χ_(−L)(δ) ψ(𝔪)/√m* and δ from Lemma H, as signs.py builds it; at m = d and N ≡ 1 mod 4 the pairing of
(233), F = (d/N) χ_(−dN)(2Nc − b). Control: ψ(𝔪̄) for ψ(𝔪).

Part 3 checks (250): a√−N θ_Q(τ_X)/conj θ_Q(τ_X) = χ_(−N)(−B) λ₀ at every class Q with θ_Q(τ_X) ≠ 0, at X = Y.
Control: λ₀.

usage: uv run --with numpy --with cypari2 python proofs/atkin-lehner/theta.py [--nmax 700] [--max2 3000]
"""

import argparse
import cmath
import itertools
import math
import random
import sys
from collections import Counter
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))

import signs  # noqa: E402
from common import jacobi  # noqa: E402


def theta(f, z):
    """Σ e(z Q(x, y)) over Z², to e^(−16π)"""
    a, b, c = f
    D = b * b - 4 * a * c
    top = 8.0 / z.imag
    tot = 0j
    ymax = int(math.sqrt(4 * a * top / -D)) + 2
    for y in range(-ymax, ymax + 1):
        disc = b * b * y * y - 4 * a * (c * y * y - top)
        if disc < 0:
            continue
        x0 = (-b * y - math.sqrt(disc)) / (2 * a)
        x = np.arange(math.floor(x0), math.ceil(x0 + math.sqrt(disc) / a) + 1)
        tot += np.sum(np.exp(2j * np.pi * z * (a * x * x + b * x * y + c * y * y)))
    return tot


def chi(f, m):
    a, b, c = f
    return next(jacobi(v, m) for v in (a, c, a + b + c, a - b + c) if math.gcd(v, m) == 1)


def part0(nmax, o):
    for n in range(1, nmax, 2):
        x2 = np.arange(n) ** 2 % n
        a = np.array([a for a in range(n) if math.gcd(a, n) == 1])
        g = np.exp(2j * np.pi * np.outer(a, x2) / n).sum(axis=1)
        eps = 1 if n % 4 == 1 else 1j
        want = np.array([jacobi(int(x), n) for x in a]) * eps * math.sqrt(n)
        o["n"] += 1
        o["Gauss"] += bool(np.all(np.abs(g - want) < 1e-7 * n))
        o["control ε_n = 1"] += bool(np.all(np.abs(g - want / eps) < 1e-7 * n))


def part1(nmax, o):
    rng = random.Random(1)
    for N in range(3, nmax, 4):
        fac = signs.pari().factor(N)
        ps = [int(p) for p in fac[0]]
        if any(int(e) > 1 for e in fac[1]):
            continue
        fs = signs.reduced_forms(-N)
        for size in range(1, len(ps) + 1):
            for ms in itertools.combinations(ps, size):
                m = math.prod(ms)
                n = N // m
                al = pow(m, -1, n) if n > 1 else 1
                be = (m * al - 1) // n
                eps = 1 if n % 4 == 1 else 1j
                Cm = -1j * eps * jacobi(m, n) / math.sqrt(m)
                Am = (m, m, (m + n) // 4)
                z = complex(rng.uniform(-0.5, 0.5), rng.uniform(0.5, 1.5)) / math.sqrt(N)
                wz = (m * al * z + be) / (N * z + m)
                th = {f: theta(f, z) for f in fs}
                o["pairs"] += 1
                for f in fs:
                    g = signs.comp(f, Am)
                    g = g if g in th else (g[0], -g[1], g[2])
                    lhs = theta(f, wz)
                    tol = 1e-8 * max(1.0, abs(lhs))
                    rhs = Cm * (N * z + m) * th[g]
                    o["classes"] += 1
                    o["AL"] += abs(lhs - chi(f, m) * rhs) < tol
                    o["control without χ_m"] += abs(lhs - rhs) < tol
                    if g != f and abs(th[g] - th[f]) > 1e-6:
                        o["control n"] += 1
                        o["control θ_Q"] += abs(lhs - chi(f, m) * Cm * (N * z + m) * th[f]) < tol
                    o["control +i"] += abs(lhs + chi(f, m) * rhs) < tol


def part2(max2, o):
    for d in signs.FIELDS:
        P = signs.split_primes(d, max2 // 3 + 1)
        primes = sorted(P)
        for k in (1, 2):
            for ps in signs.products(primes, k, max2):
                N = math.prod(ps)
                dn = N % 4 == 1
                L = d * N if dn else N
                if dn and k == 1 and N > 600:
                    continue
                b = signs.root(d, L, ps, P, (), dn)
                fs = signs.reduced_forms(-L)
                tau = complex(-b, math.sqrt(d)) / (2 * L)
                th = {f: theta(f, tau) for f in fs}
                scale = max(abs(x) for x in th.values())
                if scale < 1e-6:
                    o["zero"] += 1
                    continue
                ms_all = [ms for size in range(1, k + 1) for ms in itertools.combinations(ps, size)]
                for ms in ms_all:
                    m = math.prod(ms)
                    n1 = L // m
                    b2 = signs.root(d, L, ps, P, ms, dn)
                    mu = (2, 0)
                    for p in ms:
                        mu = signs.gmul(mu, P[p][1], d)
                    delta = signs.lemma_h(d, L, m, b, b2, mu, Counter(), "x")
                    tau2 = complex(-b2, math.sqrt(d)) / (2 * L)
                    th2 = {f: theta(f, tau2) for f in fs}
                    root = cmath.sqrt(m if m % 4 == 1 else -m)
                    g = complex(mu[0], mu[1] * math.sqrt(d)) / 2
                    F = jacobi(m, n1) * jacobi(delta, L) * g / root
                    Fbar = jacobi(m, n1) * jacobi(delta, L) * g.conjugate() / root
                    Am = (m, m, (m + n1) // 4)
                    ok = okb = True
                    for f in fs:
                        h = signs.comp(f, Am)
                        h = h if h in th else (h[0], -h[1], h[2])
                        ok &= abs(th2[f] - F * chi(f, m) * th[h]) < 1e-8 * scale
                        okb &= abs(th2[f] - Fbar * chi(f, m) * th[h]) < 1e-8 * scale
                    o["(236) pairs"] += 1
                    o["(236)"] += ok
                    o["control ψ(𝔪̄)"] += okb
                if dn:
                    c = (b * b + d) // (4 * L)
                    e = jacobi(d, N) * jacobi(2 * N * c - b, L)
                    Ad = (d, d, (d + N) // 4)
                    ok = True
                    for f in fs:
                        h = signs.comp(f, Ad)
                        h = h if h in th else (h[0], -h[1], h[2])
                        ok &= abs(th[h] - e * chi(f, d) * th[f]) < 1e-8 * scale
                    o["(233) cases"] += 1
                    o["(233)"] += ok


def part3(o):
    for q in [q for q in range(7, 200, 4) if signs.isprime(q)]:
        D = -q
        cl = signs.reduced_forms(D)
        a_all = math.prod(f[0] for f in cl)
        nf = signs.pari().bnfinit(signs.pari()(f"y^2 + {q}"), 1)
        w = signs.pari()(f"Mod(y, y^2 + {q})")
        primes = [p for p in range(3, 120) if signs.isprime(p) and D % p and jacobi(D % p, p) == 1 and a_all % p]
        Ns = [(p,) for p in primes if p % 4 == 3]
        Ns += [ps for ps in itertools.combinations(primes, 2) if (ps[0] * ps[1]) % 4 == 3 and ps[0] * ps[1] < 600]
        for ps in Ns:
            N = math.prod(ps)
            bs = []
            for p in ps:
                x = next(x for x in range(p) if (x * x - D) % p == 0)
                bs.append(x if (x - D) % 2 == 0 else x + p)
            x = sum(b * (N // p) * pow(N // p, -1, p) for p, b in zip(ps, bs)) % N
            bn = x if (x - D) % 2 == 0 else x + N
            frm = signs.red((N, bn, (bn * bn - D) // (4 * N)))
            qs = signs.reduced_forms(-N)
            for f in cl:
                if signs.comp(signs.comp(f, f), frm) != (1, 1, (1 + q) // 4):
                    continue
                a1 = f[0]
                b = signs.heegner_b(D, f, N, ps, bs)
                c = (b * b - D) // (4 * a1 * N)
                ideal = signs.pari().idealhnf(nf, 1)
                for aa, bb in [(a1, f[1]), (a1, f[1])] + list(zip(ps, bs)):
                    ideal = signs.pari().idealmul(nf, ideal, signs.pari().idealhnf(nf, aa, (-bb + w) / 2))
                gen = signs.pari().lift(signs.pari().nfbasistoalg(nf, signs.pari().bnfisprincipal(nf, ideal, 1)[1]))
                u, v = int(2 * signs.pari().polcoef(gen, 0)), int(-2 * signs.pari().polcoef(gen, 1))
                k = (u - v * b) // (2 * a1 * N)
                B = -(v * c + k * b) // a1
                lam = jacobi(-B, N) * complex(u, v * math.sqrt(q)) / 2
                lam0 = complex(u, v * math.sqrt(q)) / 2
                tau = complex(-b, math.sqrt(q)) / (2 * a1 * N)
                vals = [theta(g, tau) for g in qs]
                big = [t for t in vals if abs(t) > 1e-6 * max(abs(x) for x in vals)]
                if not big:
                    continue
                r = [a1 * 1j * math.sqrt(N) * t / t.conjugate() for t in big]
                o["(250) points"] += 1
                o["(250)"] += all(abs(x - lam) < 1e-7 * abs(lam) for x in r)
                o["control λ₀"] += all(abs(x - lam0) < 1e-7 * abs(lam) for x in r)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmax", type=int, default=700)
    ap.add_argument("--max2", type=int, default=3000)
    args = ap.parse_args()
    o = Counter()
    part0(args.nmax, o)
    print(f"# Part 0: the Gauss sum at every odd n below {args.nmax:,}")
    print(f"Gauss sum at {o['Gauss']} of {o['n']} n, every a; control ε_n = 1 at {o['control ε_n = 1']}")
    o = Counter()
    part1(args.nmax, o)
    print(f"# Part 1: N ≡ 3 mod 4 squarefree below {args.nmax:,}, every m | N, every class, at a random z")
    print(f"Theorem AL at {o['AL']} of {o['classes']} classes, {o['pairs']} pairs (N, m); controls: without χ_m "
          f"at {o['control without χ_m']}, θ_Q at {o['control θ_Q']} of {o['control n']}, +i at {o['control +i']}")
    o = Counter()
    part2(args.max2, o)
    print(f"# Part 2: the six fields, N of one prime or two below {args.max2:,}, every m | N, every class")
    print(f"(236) with F from Lemma H at {o['(236)']} of {o['(236) pairs']} pairs (N, m); control ψ(𝔪̄) at "
          f"{o['control ψ(𝔪̄)']}; (233) pairing at {o['(233)']} of {o['(233) cases']}; {o['zero']} N where every term "
          "vanishes skipped")
    o = Counter()
    part3(o)
    print("# Part 3: q ≡ 3 mod 4 prime below 200, N of one prime below 120 or two below 600, X = Y")
    print(f"(250): λ = χ_(−N)(−B) λ₀ at {o['(250)']} of {o['(250) points']} points; control λ₀ at {o['control λ₀']}")


if __name__ == "__main__":
    main()
