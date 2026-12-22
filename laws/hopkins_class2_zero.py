"""Law 246: the terms of Hopkins's sum that vanish at class number 2.

Let D be one of the 11 odd discriminants of class number 2, K = Q(√D), B = [a_B, ·, ·] the other class, and N, 𝔑,
τ_A, τ_B and 𝔞 = [a_B, (b_B + √D)/2] as in (243). Give O the form z z̄′ and 𝔞 the form z z̄′/a_B, so that O ⊥ O,
O ⊥ 𝔞 and 𝔞 ⊥ 𝔞 are the unimodular hermitian lattices of rank 2 that split into lines. Where 2 is inert in K, at the
10 discriminants D ≡ 5 mod 8, every class Q = [a, b, c] of discriminant −N has θ_Q(τ_A) = 0 ⇔ θ_Q(τ_B) = 0, and

    (246) θ_Q(τ_A) = 0 for some 𝔑 of norm N  ⇔  there are u, v in O ⊥ O, O ⊥ 𝔞 or 𝔞 ⊥ 𝔞 with
          h(u, u) = 2c, h(v, v) = 2a and h(u, v) = −b.

At one prime 𝔭 and 𝔭̄ give the same zeros, so there (246) is θ_Q(τ_A) = 0 at 𝔑 = 𝔭, and exactly one of the three
lattices holds such u, v. At D = −15, where 2 splits, no term vanishes.

Control: O ⊥ O alone, the lattice of (214).

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_class2_zero.py [--max1 1500] [--max2 6000]
       [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from hopkins_class2 import heegner, leg
from hopkins_dn import products

DS = (-15, -35, -51, -91, -115, -123, -187, -235, -267, -403, -427)


def field(D):
    c0 = (1 - D) // 4

    def norm(z):
        return z[0] * z[0] + z[0] * z[1] + c0 * z[1] * z[1]

    def mul(z, w):
        return (z[0] * w[0] - c0 * z[1] * w[1], z[0] * w[1] + z[1] * w[0] + z[1] * w[1])

    def conj(z):
        return (z[0] + z[1], -z[1])

    return norm, mul, conj


def pairs(D, aB, bb, s, nu, nv, b, by):
    """are there u, v in L_1 ⊥ L_2, L_i = O at s_i = 1 and 𝔞 at s_i = a_B, with h(u) = nu, h(v) = nv, h(u, v) = −b"""
    norm, mul, conj = field(D)
    e = (bb - 1) // 2

    def ina(z):
        return (z[0] - z[1] * e) % aB == 0

    def lines(si):
        if si == 1:
            return by
        return {n // aB: [z for z in zs if ina(z)] for n, zs in by.items() if n % aB == 0}
    L1, L2 = lines(s[0]), lines(s[1])
    for n1 in range(nv + 1):
        for v1 in L1.get(n1, []):
            for v2 in L2.get(nv - n1, []):
                for m in range(nu + 1):
                    for u1 in L1.get(m, []):
                        x = mul(u1, conj(v1))
                        t = (-b * s[0] - x[0], -x[1])                   # s_1 · h_2(u_2, v_2)
                        if v2 == (0, 0):
                            if t == (0, 0) and L2.get(nu - m):
                                return True
                            continue
                        q = mul(t, v2)
                        den = s[0] * norm(v2)
                        if (q[0] * s[1]) % den == 0 and (q[1] * s[1]) % den == 0:
                            u2 = (q[0] * s[1] // den, q[1] * s[1] // den)
                            if (s[1] == 1 or ina(u2)) and norm(u2) == s[1] * (nu - m):
                                return True
    return False


def job(args):
    D, ps, bs = args
    try:
        from hopkins_dp import theta
        from hopkins_signs import forms
        N = math.prod(ps)
        aB = forms(D)[1][0]
        choices = [[bs[0]] + [b if (j >> i) & 1 == 0 else -b % p for i, (p, b) in enumerate(zip(ps[1:], bs[1:]))]
                   for j in range(2 ** (len(ps) - 1))]
        pts = [(heegner(D, 1, ps, c)[0], heegner(D, aB, ps, c)[0]) for c in choices]
        bb = heegner(D, aB, ps, bs)[1]
        fs = forms(-N)
        norm, _, _ = field(D)
        top = 2 * max(max(f[0], f[2]) for f in fs) * aB
        by = {}
        r = math.isqrt(4 * top // -D + 4) + 2
        for y in range(-r, r + 1):
            for x in range(-math.isqrt(4 * top) - 2 - abs(y), math.isqrt(4 * top) + 3 + abs(y)):
                n = norm((x, y))
                if n <= top:
                    by.setdefault(n, []).append((x, y))
        o = Counter(cases=1)
        for f in fs:
            a, b, c = f
            zs = [(abs(theta(f, tA, N)) < 1e-9, abs(theta(f, tB, N)) < 1e-9) for tA, tB in pts]
            z = any(zA for zA, _ in zs)
            got = [pairs(D, aB, bb, s, 2 * c, 2 * a, b, by) for s in ((1, 1), (1, aB), (aB, aB))]
            o["classes"] += 1
            o["A ⇔ B"] += all(zA == zB for zA, zB in zs)
            o["zeros"] += zs[0][0]
            o["some zero"] += z
            o["pairs"] += any(got)
            o["(246)"] += z == any(got)
            o["one lattice"] += sum(got) == 1 if any(got) else 0
            o["control"] += z == got[0]
            o["control at zeros"] += z and got[0]
        return (D, len(ps)), o
    except Exception as ex:
        raise RuntimeError(f"{D} {ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max1", type=int, default=1500)
    ap.add_argument("--max2", type=int, default=6000)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    from hopkins_signs import forms
    tasks = []
    for D in DS:
        aB = forms(D)[1][0]
        primes = [p for p in range(3, max(a.max1, a.max2 // 3)) if all(p % j for j in range(2, math.isqrt(p) + 1))
                  and D % p and aB % p and leg(D, p) == 1]
        roots = {p: next(r for r in range(p) if (r * r - D) % p == 0) for p in primes}
        tasks += [(D, (p,), [roots[p]]) for p in primes if p % 4 == 3 and p < a.max1]
        tasks += [(D, ps, [roots[x] for x in ps]) for ps in products(primes, 2, a.max2) if math.prod(ps) % 4 == 3]
    tasks.sort(key=lambda t: -math.prod(t[1]))
    tot = {}
    with multiprocessing.Pool(a.jobs) as pool:
        for key, o in pool.imap_unordered(job, tasks, chunksize=2):
            tot.setdefault(key, Counter()).update(o)
    print(f"# N ≡ 3 mod 4 with one prime below {a.max1:,} or two below {a.max2:,}")
    for key in sorted(tot, key=lambda t: (-t[0], t[1])):
        D, n = key
        o = tot[key]
        print(f"D = {D}, {n} prime{'s' if n > 1 else ''}: {o['cases']} cases, {o['classes']:,} classes, {o['zeros']:,} "
              f"zeros at 𝔑, {o['some zero']:,} at some 𝔑, {o['pairs']:,} with u, v; τ_A ⇔ τ_B at {o['A ⇔ B']:,}; "
              f"(246) at {o['(246)']:,}; one lattice at {o['one lattice']:,} of those with u, v; O ⊥ O alone (control) "
              f"at {o['control']:,}, at {o['control at zeros']:,} of the zeros")


if __name__ == "__main__":
    main()
