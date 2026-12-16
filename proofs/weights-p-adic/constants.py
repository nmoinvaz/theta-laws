"""Finite checks for proofs/weights-p-adic.md.

A. The period ratio r = π Ω / |c_E|, with Λ_E = c_E O_K the Néron lattice of a CM curve E over Q and Ω the
   normalizing period of docs/cm8.md: r⁴ is rational at each field.
B. The root numbers W_j of L(φ_u^(j), s), from the approximate functional equation: W_(j+1)/W_j = −γ/γ̄ with
   (γ) = 𝔡_K 𝔠, which is (−1)^e λ/λ̄ for 𝔫 = (λ) prime.
C. Over Q(i) at p = 5: a_𝔮 = ±a_𝔮̄ in every family.
D. (138) with E_j = 1 at j ≥ 1 fails at (p, d) = (7, 19): X₇ ≡ ±a_𝔮² X₁, a_𝔮² ≡ 2 mod 7.
E. A spot check of (148): ∇^ℓ Z ≡ 0 mod p^ℓ at (d, p) = (11, 3) and (19, 5) for a few 𝔫.
"""
import math
import os
import sys

import cypari2
import mpmath

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
import fixedpoint  # noqa: E402
import gaussian  # noqa: E402
import heegner23  # noqa: E402
import heegner24  # noqa: E402
import twist  # noqa: E402
from twist import leg, legtab  # noqa: E402

pari = cypari2.Pari()
pari.set_real_precision(60)


def part_a():
    print("A. r = π Ω/|c_E|, Λ_E = c_E O_K")
    rows = [(1, "[0,0,0,1,0]", "abs(eta(I,1))^2", "1"),
            (2, "[0,1,0,-3,1]", "abs(eta(sqrt(-2),1))^2*sqrt(2)", "sqrt(2)"),
            (7, "[1,-1,0,-2,-1]", "abs(eta((1+sqrt(-7))/2,1))^2", "sqrt(7)/2"),
            (11, "[0,-1,1,-7,10]", "abs(eta((1+sqrt(-11))/2,1))^2", "sqrt(11)/2"),
            (19, "[0,0,1,-38,90]", "abs(eta((1+sqrt(-19))/2,1))^2", "sqrt(19)/2"),
            (43, "[0,0,1,-860,9707]", "abs(eta((1+sqrt(-43))/2,1))^2", "sqrt(43)/2")]
    for d, ai, om, cov in rows:
        E = pari.ellinit(pari(ai))
        N = pari.ellglobalred(E)[0]
        disc = E.disc()
        w = E.omega()
        area = abs((w[0] * pari.conj(w[1])).imag())
        c = pari.sqrt(area / pari(cov))
        r4 = (pari.Pi() * pari(om) / c) ** 4
        q = pari.bestappr(r4, 10 ** 6)
        err = abs(r4 - q)
        cm = E.j()
        print(f"   d = {d}: E = {ai}, conductor {N}, Δ = {disc}, j = {cm}; r⁴ = {q} (error {float(err):.1e})")


def part_b():
    print("B. W_(j+1)/W_j = (−1)^e λ/λ̄, j = 0, 1")
    for d in (11, 19, 43):
        F = twist.Field(d)
        P = F.primes(3000)
        names = sorted(heegner23.UNITS)
        worst, cnt = 0.0, 0
        for p in [q for q in sorted(P) if 7 < q < 200][:8]:
            r, A, B = P[p]
            fams = [F.family(heegner23.UNITS[u], P, p % 4 == 3) for u in names]
            vals = {j: twist.values(F, [p], [r], fams, j=j, phase=True) for j in (0, 1, 2)}
            lam = complex(A + B / 2, B * math.sqrt(d) / 2)
            for i, (T, ex, e) in enumerate(fams):
                pred = (-1) ** e * lam / lam.conjugate()
                for j in (0, 1):
                    (x0, w0), (x1, w1) = vals[j][i], vals[j + 1][i]
                    if abs(x0) > 1e-6 and abs(x1) > 1e-6:
                        worst = max(worst, abs(w1 / w0 - pred))
                        cnt += 1
        print(f"   d = {d}: {cnt} ratios, largest error {worst:.1e}")


def part_c():
    print("C. over Q(i), p = 5: |a_𝔮| = |a_𝔮̄| in every family")
    G = gaussian.Gauss()
    P = {p: v for p, v in G.primes(3000).items() if p > 5}
    seen = set()
    for u, x in heegner24.UNITS.items():
        for par, (t, c) in G.family(x, P).items():
            a1 = round((complex(t[2, 1]) * complex(2, 1)).real * 2)
            a2 = round((complex(t[2, 7]) * complex(2, -1)).real * 2)
            seen.add((u, par, abs(a1), abs(a2)))
    for s in sorted(seen):
        print(f"   u = {s[0]}, ε(i) = {s[1]}: |a_𝔮| = {s[2]}, |a_𝔮̄| = {s[3]}")
    print(f"   all equal: {all(a == b for _, _, a, b in seen)}")


def xs(F, fams, ps, rs, js):
    out = {}
    for j in js:
        if j <= 2:
            out[j] = twist.values(F, list(ps), list(rs), fams, j=j)
        else:
            out[j] = [abs(x) for x, _ in fixedpoint.twist_values(F, list(ps), list(rs), fams, j, legtab)]
    return {j: [int(mpmath.nint(x)) for x in v] for j, v in out.items()}, out


def part_d():
    print("D. (138) at (p, d) = (7, 19), j = 1")
    d = 19
    F = twist.Field(d)
    P = {p: v for p, v in F.primes(3000).items() if p > 7}
    names = sorted(heegner23.UNITS)
    shown = 0
    for p in sorted(P)[:3]:
        r, A, B = P[p]
        fams = [F.family(heegner23.UNITS[u], P, p % 4 == 3) for u in names]
        n, raw = xs(F, fams, [p], [r], (1, 7))
        for i, u in enumerate(names):
            x1, x7 = n[1][i], n[7][i]
            assert abs(raw[7][i] - x7) < 1e-6 and abs(raw[1][i] - x1) < 1e-6
            if x1 % 7 == 0 or shown >= 4:
                continue
            ok1 = (x7 - x1) % 7 == 0 or (x7 + x1) % 7 == 0
            ok9 = (x7 - 9 * x1) % 7 == 0 or (x7 + 9 * x1) % 7 == 0
            print(f"   𝔫 over {p}, u = {u}: X₁ = {x1}, X₇ = {x7}; X₇ ≡ ±X₁ mod 7: {ok1}; X₇ ≡ ±9X₁ mod 7: {ok9}")
            shown += 1


def padic_root(c, p, k):
    """the roots of x² − x + c in Z/p^k, Hensel lifted"""
    out = []
    for r0 in range(p):
        if (r0 * r0 - r0 + c) % p:
            continue
        r, m = r0, p
        while m < p ** k:
            m *= p
            r = (r - (r * r - r + c) * pow(2 * r - 1, -1, m)) % m
        out.append(r)
    return out


def euler(F, T, e, ps, rs, gen, p, j, k):
    """E_j mod p^k: the product over 𝔮 | p of 1 − φ(𝔮)/p^(j+1), each read in K_𝔮"""
    d, c = F.d, F.c
    m = p ** k
    val = 1
    for (a, b) in gen:
        v = int(T[a % 8, b % 8]) * (int(F.legd[(a + b * (d + 1) // 2) % d]) if e else 1)
        for q, rq in zip(ps, rs):
            v *= leg(a + b * rq, q)
        roots = padic_root(c, p, k + 2 * j + 4)
        rho = next(x for x in roots if (a + b * x) % p == 0)
        M = p ** (k + 2 * j + 4)
        pi = (a + b * rho) % M
        pib = (a + b * (1 - rho)) % M
        term = v * pow(pi, j, M) * pow(pow(pib, j + 1, M), -1, M) % M
        val = val * (1 - term) % m
    return val


def teich(x, p, k):
    m = p ** k
    y = x % m
    for _ in range(k + 1):
        y = pow(y, p, m)
    return y


def part_e():
    print("E. (148): ∇^ℓ Z ≡ 0 mod p^ℓ")
    for d, p, gen, tr, js in ((11, 3, [(0, 1), (1, -1)], 1, (1, 3, 5, 7)),
                              (19, 5, [(0, 1), (1, -1)], 1, (1, 5, 9))):
        F = twist.Field(d)
        P = {q: v for q, v in F.primes(3000).items() if q > 7 and q != p}
        names = sorted(heegner23.UNITS)
        K = len(js)
        a2 = teich(tr * tr, p, K + 1)
        tot = good = 0
        for q in sorted(P)[:4]:
            r, A, B = P[q]
            fams = [F.family(heegner23.UNITS[u], P, q % 4 == 3) for u in names]
            n, _ = xs(F, fams, [q], [r], js)
            for i, (T, ex, e) in enumerate(fams):
                m = p ** (K + 1)
                Z = []
                for t, j in enumerate(js):
                    E = euler(F, T, e, [q], [r], gen, p, j, K + 1)
                    Z.append(E * n[j][i] * pow(a2, -t, m) % m)
                if Z[0] % p == 0:
                    continue
                Z = [z if (z - Z[0]) % p == 0 else (-z) % m for z in Z]
                assert all((z - Z[0]) % p == 0 for z in Z)
                for ell in range(1, K):
                    for s in range(K - ell):
                        diff = sum((-1) ** (ell - i2) * math.comb(ell, i2) * Z[s + i2] for i2 in range(ell + 1))
                        tot += 1
                        good += diff % p ** ell == 0
        print(f"   (d, p) = ({d}, {p}), j in {js}: {good} of {tot} differences pass")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
