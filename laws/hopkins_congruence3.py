"""Law 231: the congruences of (228) and (230) at a conductor of three primes.

In the setting of (229) with n = 3, N = ℓ_1 ℓ_2 ℓ_3 ≡ 3 mod 4, 𝔑 = 𝔩_1 𝔩_2 𝔩_3 and U(N) = |Σ_Q θ_Q(τ)|/(N^¼ |η(z)|²), as
in (226). For each ℓ = ℓ_i let 𝔫 = 𝔑/𝔩 and n = N/ℓ, and e_k(𝔫) = Σ'_{λ ∈ Λ} (λ/Ω / 𝔫) λ^(−k) over the lattice of E. Then

    (231) U(N)² ≡ (π_𝔩/𝔫) (−d)^(−k/2) π_𝔫^k e_k(𝔫)² mod 𝔩,          k = (ℓ + 1)/2, at ℓ ≡ 3 mod 4
          U(N)² ≡ (−d)^((ℓ−1)/4) π*_𝔫/√−d · e_k(𝔫)² mod 𝔩,         k = (ℓ + 1)/2, at ℓ ≡ 1 mod 4

with π_𝔩, π_𝔫 generators, and π*_𝔫 = u + vz the generator of 𝔫 normalized as in (230): u ≡ 1 mod 4 at d = 7, and
where 2 is inert v ≡ 1 mod 4, or u ≡ 1 mod 4 where v is even. These are (228) and (230) with 𝔫 composite.

Mod ℓ, π_𝔫^k e_k(𝔫) = Σ_{a mod n} (a/n) ℘^(k−2)(aP)/(k − 1)! at P = P_1 + P_2, P_j of order ℓ_j on the line where
Frobenius acts as π_𝔩 mod 𝔩_j. Cases where Frobenius does not separate a pair of lines are skipped, and so are those
with n above --nmax or ℓ above --lmax. Controls: π̄_𝔫 for π_𝔫 at ℓ ≡ 3 mod 4; the product of the normalized
generators of the two primes for π*_𝔫 at ℓ ≡ 1 mod 4.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_congruence3.py [--max 400000]
       [--nmax 1500] [--lmax 1200] [--jobs 6]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from common import isprime
from heegner import CURVES
from heegner3 import eta2, gen, roots
from hopkins_composite import pderiv, star
from hopkins_dp import theta
from hopkins_signs import forms

FIELDS = (7, 11, 19, 43, 67, 163)


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def mul(x, y, c0):
    """(u + vz)(u′ + v′z), z² = z − c₀"""
    return (x[0] * y[0] - c0 * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def point(pari, x, a4, a6, Y):
    """x with a y on y² = x³ + a4 x + a6, in an extension where needed, and the map into it"""
    f = x ** 3 + a4 * x + a6
    if pari.issquare(f):
        return x, pari.sqrt(f), None
    y, m = pari.ffextend(x, Y ** 2 - f, "e")
    return pari.ffmap(m, x), y, m


def esum(pari, d, ell, rl, ul, vl, others):
    """(π_𝔫^k e_k(𝔫))² mod ℓ for 𝔫 the product of the primes in others, [(prime, root)]; None where lines clash"""
    _, c4, c6 = CURVES[d]
    g2, g3 = c4 * pow(12, -1, ell) % ell, c6 * pow(216, -1, ell) % ell
    a4, a6 = -g2 * pow(4, -1, ell) % ell, -g3 * pow(4, -1, ell) % ell
    E = pari.ellinit([0, 0, 0, a4, a6], ell)
    Gs = []
    for q, r in others:
        al, alb = (ul + vl * r) % q, (ul + vl * (1 - r)) % q
        if al in (alb, (-alb) % q):
            return None
        psi = pari.elldivpol(E, q)
        nx = pari.ellxn(E, min(al, q - al))
        G = pari.gcd(psi, pari.lift(pari.Mod(pari("'x"), psi) ** ell * nx[1] - nx[0]))
        assert int(pari.poldegree(G)) == (q - 1) // 2
        Gs.append(G)
    Y = pari("'Y")
    x1, y1, _ = point(pari, pari.ffgen(pari.factor(Gs[0])[0][0], "a"), a4, a6, Y)
    h = pari.factor(pari.Pol([x1 ** 0 * c for c in pari.Vec(Gs[1])], "x"))[0][0]
    if int(pari.poldegree(h)) == 1:
        x2 = -pari.polcoef(h, 0) / pari.polcoef(h, 1)
    else:
        x2, m = pari.ffextend(x1, h, "c")
        x1, y1 = pari.ffmap(m, x1), pari.ffmap(m, y1)
    x2, y2, m = point(pari, x2, a4, a6, Y)
    if m is not None:
        x1, y1 = pari.ffmap(m, x1), pari.ffmap(m, y1)
    EF = pari.ellinit([0, 0, 0, a4, a6], x2)
    (l1, _), (l2, _) = others
    M1, M2 = [None, [x1, y1]], [None, [x2, y2]]
    for _ in range(2, l1):
        M1.append(pari.elladd(EF, M1[-1], M1[1]))
    for _ in range(2, l2):
        M2.append(pari.elladd(EF, M2[-1], M2[1]))
    k = (ell + 1) // 2
    if k % 2 == 0:
        A = pari.Pol([pari.Mod(c, ell) for c in reversed(pderiv(ell, g2, g3, (k - 2) // 2))], "x")
    else:
        B = pderiv(ell, g2, g3, (k - 3) // 2)
        A = pari.Pol([pari.Mod(i * c, ell) for i, c in reversed(list(enumerate(B)))][:-1], "x")   # ℘^(k−2) = ℘′ A(℘)
    T = 0
    for a1 in range(1, (l1 - 1) // 2 + 1):
        for a2 in range(1, l2):
            Q = pari.elladd(EF, M1[a1], M2[a2])
            val = pari.subst(A, "x", Q[0])
            T += leg(a1, l1) * leg(a2, l2) * (val * 2 * Q[1] if k % 2 else val)
    T2 = pari("e -> e.pol")(4 * T * T)                                  # a and −a both count
    assert T2 == 0 or int(pari.poldegree(T2)) == 0
    return int(pari.lift(pari.polcoef(T2, 0))) * pow(math.factorial(k - 1) % ell, -2, ell) % ell if T2 != 0 else 0


def job(args):
    d, ps, nmax, lmax = args
    try:
        import cypari2
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10**9, silent=True)
        c0 = (d + 1) // 4
        N = math.prod(ps)
        rs = [(-roots(d, x)[0]) % x for x in ps]
        gens = [gen(d, x, r) for x, r in zip(ps, rs)]
        t = next(x for x in range(1, 2 * N, 2) if all(x % p == (2 * r - 1) % p for p, r in zip(ps, rs)))
        tau = (-t + 1j * math.sqrt(d)) / (2 * N)
        U = round(abs(sum(theta(f, tau, N) for f in forms(-N))) / (N ** 0.25 * eta2(d)))
        o = Counter(cases=1)
        for i, ell in enumerate(ps):
            js = [j for j in range(3) if j != i]
            if N // ell > nmax or ell > lmax:
                continue
            e2 = esum(pari, d, ell, rs[i], *gens[i], [(ps[j], rs[j]) for j in js])
            par = "3" if ell % 4 == 3 else "1"
            if e2 is None:
                o[f"{par} skipped"] += 1
                continue
            o[f"{par} n"] += 1
            o[f"{par} zeros"] += U % ell == 0
            X = U * U % ell
            k = (ell + 1) // 2
            pn = pnb = (1, 0)
            for j in js:
                pn = mul(pn, gens[j], c0)
                pnb = mul(pnb, (gens[j][0] + gens[j][1], -gens[j][1]), c0)
            if par == "3":
                sym = 1
                for j in js:
                    sym *= leg(gens[i][0] + gens[i][1] * rs[j], ps[j])
                base = sym * pow(-d % ell, -(k // 2), ell) * e2 % ell
                o["3 (231)"] += X == base * pow(pn[0] + pn[1] * rs[i], -k, ell) % ell
                o["3 control"] += X != 0 and X == base * pow(pnb[0] + pnb[1] * rs[i], -k, ell) % ell
            else:
                s = (2 * rs[i] - 1) % ell
                base = leg(s, ell) * pow(s, -1, ell) * e2 % ell
                us, vs = star(d, *pn)
                o["1 (231)"] += X == base * pow(us + vs * rs[i], 1 - 2 * k, ell) % ell
                ps_ = (1, 0)
                for j in js:
                    ps_ = mul(ps_, star(d, *gens[j]), c0)
                o["1 control"] += X != 0 and X == base * pow(ps_[0] + ps_[1] * rs[i], 1 - 2 * k, ell) % ell
        return d, o
    except Exception as ex:
        raise RuntimeError(f"{d} {ps} {ex!r}") from None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max", type=int, default=400000)
    parser.add_argument("--nmax", type=int, default=1500)
    parser.add_argument("--lmax", type=int, default=1200)
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    tasks = []
    for d in FIELDS:
        sp = [p for p in range(5, args.max // 35 + 1) if p != d and isprime(p) and pow(-d % p, (p - 1) // 2, p) == 1]
        for i, a in enumerate(sp):
            for j in range(i + 1, len(sp)):
                b = sp[j]
                if a * b * b >= args.max:
                    break
                for c in sp[j + 1:]:
                    N = a * b * c
                    if N >= args.max:
                        break
                    if N % 4 == 3 and any(N // x <= args.nmax and x <= args.lmax for x in (a, b, c)):
                        tasks.append((d, (a, b, c), args.nmax, args.lmax))
    tot = {d: Counter() for d in FIELDS}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, o in pool.imap_unordered(job, tasks):
            tot[d].update(o)
    print(f"# N = ℓ₁ℓ₂ℓ₃ below {args.max:,}, split primes, N ≡ 3 mod 4; the congruence at each ℓ ≤ {args.lmax:,} "
          f"with N/ℓ ≤ {args.nmax:,}")
    for d in FIELDS:
        c = tot[d]
        print(f"(231) d = {d}: {c['cases']} cases; at ℓ ≡ 3 mod 4, {c['3 (231)']} of {c['3 n']} ({c['3 zeros']} with "
              f"ℓ | U), π̄_𝔫 for π_𝔫 (control) at {c['3 control']}, {c['3 skipped']} skipped; at ℓ ≡ 1 mod 4, "
              f"{c['1 (231)']} of {c['1 n']} ({c['1 zeros']} with ℓ | U), the product of the normalized generators "
              f"(control) at {c['1 control']}, {c['1 skipped']} skipped")


if __name__ == "__main__":
    main()
