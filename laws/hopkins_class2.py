"""Laws 243 to 245: Hopkins's sum where the class number is 2.

Let D be one of the 18 discriminants of class number 2, with classes A (principal) and B = [a_B, ·, ·], and let N =
p_1 ⋯ p_n ≡ 3 mod 4 be a product of distinct primes split in K = Q(√D), prime to a_B, with 𝔭_i = (p_i, (√D − b_i)/2)
and 𝔑 = ∏ 𝔭_i. For X = A, B let τ_X = (−b_X + √D)/(2 a_X N) with b_X ≡ b_i mod p_i and b_X² ≡ D mod 4 a_X N, the
Heegner points over 𝔑 in the two classes, and η_X = η at the CM point of X. Let 𝔞 = [a_B, (b_B + √D)/2], a prime of
norm a_B, with 𝔞² = (α). Let φ((β)) = (β/𝔑) β on principal ideals, extended by either root φ(𝔞) = ±√((α/𝔑) α). With
S_X = Σ_Q θ_Q(τ_X) over the classes Q of discriminant −N, [1, 1, 1] counted 1/3 at N = 3,

    (243) L(φ, 1) = π/√N · (conj(S_A) + φ(𝔞)/a_B · conj(S_B)),

Hecke's formula with one lattice per class. At every Q,

    (244) |θ_Q(τ_A) θ_Q(τ_B)| = 2√N |η_A η_B|² · u_D · m(Q),

with m(Q) an integer and u_D = 2^(−(D/2)), the Kronecker symbol, times √k at D = −4k with k ≡ 1 mod 4 and (2/N) = −1.
Every prime factor of m(Q) is inert or ramified in K and below |D|/4. Where 𝔑 is not principal,

    (245) |θ_Q(τ_B)|² Im τ_B = |θ_Q(τ_A)|² Im τ_A.

The script lists the values of m by D and the class of 𝔑, and those first seen above N = 1,500.

(244) and (245) were fit at one prime below 1,500. Controls: −φ(𝔞)/a_B in (243), where S_B ≠ 0; |η_A|⁴ for |η_A η_B|²
in (244); (245) where 𝔑 is principal.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_class2.py [--max1 6000] [--max2 30000]
       [--jobs 8] [--ds -15,-20,...]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import numpy as np

from hopkins_dn import products

DS = (-15, -20, -24, -35, -40, -51, -52, -88, -91, -115, -123, -148, -187, -232, -235, -267, -403, -427)
FIT = 1500


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def eta2(z):
    q = np.exp(2j * np.pi * z)
    return abs(np.exp(2j * np.pi * z / 24) * np.prod(1 - q ** np.arange(1, 200))) ** 2


def heegner(D, a0, ps, bs):
    N = math.prod(ps)
    x = sum(b * (N // p) * pow(N // p, -1, p) for p, b in zip(ps, bs)) % N
    b = next(y for y in range(x, 4 * a0 * N, N) if (y * y - D) % (4 * a0 * N) == 0)
    return (-b + 1j * math.sqrt(-D)) / (2 * a0 * N), b


def unit(D, chi2):
    if D % 4 == 0:
        return math.sqrt(-D // 4) if (-D // 4) % 4 == 1 and chi2 == -1 else 1
    return 2 if D % 8 == 5 else 0.5


def kron(D, q):
    if q == 2:
        return 0 if D % 2 == 0 else (1 if D % 8 == 1 else -1)
    return leg(D, q)


def prime_factors(m):
    out, q = set(), 2
    while q * q <= m:
        while m % q == 0:
            out.add(q)
            m //= q
        q += 1
    return out | ({m} if m > 1 else set())


def near_int(x):
    return abs(x - round(x)) < 1e-6 * max(1, abs(x))


def lval(D, aB, bb, ps, bs, phia):
    """L(φ, 1) from two cuts of the functional equation, over β = x + yω with ω = (D mod 2 + √D)/2, the ideals of the
    other class as (β)𝔞⁻¹ for β ∈ 𝔞 = [a_B, (bb + √D)/2]"""
    N = math.prod(ps)
    e = D % 2
    sq = math.sqrt(-D * N)
    M = int(14 * sq) + 50
    c0 = (e - D) // 4
    ls = [np.array([leg(x, p) for x in range(p)]) for p in ps]
    ws = [(e + b) * pow(2, -1, p) % p for p, b in zip(ps, bs)]
    an = np.zeros(aB * M + 2, dtype=complex)
    Y = int(math.sqrt(4 * aB * M / -D)) + 2
    for y in range(-Y, Y + 1):
        X = int(math.sqrt(aB * M)) + abs(y) + 2
        x = np.arange(-X, X + 1)
        n = x * x + e * x * y + c0 * y * y
        keep = (n > 0) & (n <= aB * M)
        x, n = x[keep], n[keep]
        val = (x + y * e / 2 + 1j * y * math.sqrt(-D) / 2).astype(complex)
        for p, w, lp in zip(ps, ws, ls):
            val = val * lp[(x + y * w) % p]
        prin = n <= M
        np.add.at(an, n[prin], val[prin] / 2)
        in_a = (x - y * ((bb - e) // 2)) % aB == 0
        np.add.at(an, n[in_a] // aB, val[in_a] / phia / 2)
    an = an[1:M + 1]
    nn = np.arange(1, M + 1)

    def half(t):
        return (np.sum(an / nn * np.exp(-2 * np.pi * nn * t / sq)),
                np.sum(np.conj(an) / nn * np.exp(-2 * np.pi * nn / (t * sq))))
    a1, c1 = half(1.0)
    a2, c2 = half(1.3)
    w = (a1 - a2) / (c2 - c1)
    return a1 + w * c1


def phi_a2(D, aB, bb, ps, bs):
    """φ(𝔞²) = (α/𝔑) α for the generator α of 𝔞², 𝔞 = [a_B, (bb + √D)/2]"""
    e = D % 2
    c0 = (e - D) // 4
    al = [(x, y) for y in range(-2 * aB, 2 * aB + 1) for x in range(-3 * aB, 3 * aB + 1)
          if x * x + e * x * y + c0 * y * y == aB * aB and (x - y * ((bb - e) // 2)) % aB == 0 and y]
    x, y = al[0] if al and D % aB else (aB, 0)
    chi = math.prod(leg(x + y * (e + b) * pow(2, -1, p), p) for p, b in zip(ps, bs))
    return chi * complex(x + y * e / 2, y * math.sqrt(-D) / 2)


def job(args):
    D, ps, bs = args
    try:
        from hopkins_dp import theta
        from hopkins_signs import forms
        N = math.prod(ps)
        cm = forms(D)
        etas = [eta2((-f[1] + 1j * math.sqrt(-D)) / (2 * f[0])) for f in cm]
        G = math.prod(etas)
        aB = cm[1][0]
        chi2 = math.prod(leg(2, p) for p in ps)
        f0 = cm[0]
        prin = sum(not any(f0[0] * x * x + f0[1] * x * y + f0[2] * y * y == q
                           for y in range(math.isqrt(4 * q // -D) + 2)
                           for x in range(-math.isqrt(q) - 1, math.isqrt(q) + 2)) for q in ps) % 2 == 0
        (tA, _), (tB, bb) = heegner(D, 1, ps, bs), heegner(D, aB, ps, bs)
        fs = forms(-N)
        thA, thB = [theta(f, tA, N) for f in fs], [theta(f, tB, N) for f in fs]
        o = Counter(cases=1, classes=len(fs))
        u = unit(D, chi2)
        cs = []
        for t1, t2 in zip(thA, thB):
            c = abs(t1 * t2) / (2 * math.sqrt(N) * G)
            if c < 1e-9:
                o["zeros"] += 1
                continue
            cs.append(c)
            o["(244) n"] += 1
            o["(244)"] += near_int(c / u)
            if len(ps) > 1 or N > FIT:
                o["(244) held out n"] += 1
                o["(244) held out"] += near_int(c / u)
            o["control η_A⁴"] += near_int(abs(t1 * t2) / (2 * math.sqrt(N) * etas[0] ** 2) / u)
            eq = abs(abs(t2) ** 2 * tB.imag - abs(t1) ** 2 * tA.imag) < 1e-7 * abs(t1) ** 2 * tA.imag
            if prin:
                o["control principal n"] += 1
                o["control principal"] += eq
            else:
                o["(245) n"] += 1
                o["(245)"] += eq
                if len(ps) > 1 or N > FIT:
                    o["(245) held out n"] += 1
                    o["(245) held out"] += eq
        wt = 1 / 3 if N == 3 else 1
        SA, SB = wt * sum(thA), wt * sum(thB)
        for sg in (1, -1):
            phia = sg * cmath.sqrt(phi_a2(D, aB, bb, ps, bs))
            L = lval(D, aB, bb, ps, bs, phia)
            tol = 1e-7 * max(1, abs(L))
            fit, flip = (math.pi / math.sqrt(N) * (SA.conjugate() + e * phia / aB * SB.conjugate()) for e in (1, -1))
            o["(243)"] += abs(fit - L) < tol
            o["(243) n"] += 1
            if abs(SB) > 1e-7:
                o["control n"] += 1
                o["control sign"] += abs(flip - L) < tol
        vals = sorted({round(c / u) for c in cs if near_int(c / u)})
        return (D, len(ps)), o, ((D, prin, chi2 if D % 4 == 0 else 0), vals, N > FIT)
    except Exception as ex:
        raise RuntimeError(f"{D} {ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max1", type=int, default=6000)
    ap.add_argument("--max2", type=int, default=30000)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--ds", default=",".join(map(str, DS)))
    a = ap.parse_args()
    tasks = []
    for D in map(int, a.ds.split(",")):
        aB = __import__("hopkins_signs").forms(D)[1][0]
        primes = [p for p in range(3, max(a.max1, a.max2 // 3)) if all(p % j for j in range(2, math.isqrt(p) + 1))
                  and D % p and aB % p and leg(D, p) == 1]
        if D % 4 == 0:
            roots = {p: 2 * next(r for r in range(p) if (r * r - D // 4) % p == 0) % p for p in primes}
        else:
            roots = {p: next(r for r in range(p) if (r * r - D) % p == 0) for p in primes}
        tasks += [(D, (p,), [roots[p]]) for p in primes if p % 4 == 3 and p < a.max1]
        tasks += [(D, ps, [roots[x] for x in ps]) for ps in products(primes, 2, a.max2) if math.prod(ps) % 4 == 3]
    tasks.sort(key=lambda t: -math.prod(t[1]))
    with multiprocessing.Pool(a.jobs) as pool:
        res = pool.map(job, tasks, chunksize=2)
    tot, vals, low = {}, {}, {}
    for key, o, (vk, v, high) in res:
        tot.setdefault(key, Counter()).update(o)
        vals.setdefault(vk, set()).update(v)
        low.setdefault(vk, set()).update(set() if high else v)
    print(f"# N ≡ 3 mod 4 with one prime below {a.max1:,} or two below {a.max2:,}")
    for key in sorted(tot, key=lambda t: (-t[0], t[1])):
        D, n = key
        o = tot[key]
        line = (f"D = {D}, {n} prime{'s' if n > 1 else ''}: {o['cases']} cases, {o['classes']:,} classes, "
                f"{o['zeros']} zeros; (244) at {o['(244)']} of {o['(244) n']}, {o['(244) held out']} of "
                f"{o['(244) held out n']} held out, with |η_A|⁴ (control) at {o['control η_A⁴']}; (245) at "
                f"{o['(245)']} of {o['(245) n']}, {o['(245) held out']} of {o['(245) held out n']} held out, where 𝔑 "
                f"is principal (control) at {o['control principal']} of {o['control principal n']}")
        if o["(243) n"]:
            line += (f"; (243) at {o['(243)']} of {o['(243) n']}, with −φ(𝔞)/a_B (control) at {o['control sign']} of "
                     f"{o['control n']} where S_B ≠ 0")
        print(line)
    for D, prin, chi2 in sorted(vals, key=lambda t: (-t[0], t[1:])):
        v = sorted(vals[D, prin, chi2])
        ps = sorted(set().union(*map(prime_factors, v)))
        ok = all(kron(D, q) != 1 and 4 * q < -D for q in ps)
        print(f"D = {D}, 𝔑 {'principal' if prin else 'not principal'}" + (f", χ(2) = {chi2:+d}" if chi2 else "")
              + f": m in {{{', '.join(map(str, v))}}}"
              + f"; first seen above N = {FIT:,}: {{{', '.join(map(str, sorted(set(v) - low[D, prin, chi2])))}}}"
              + f"; primes {ps}, none split in K and all below |D|/4: {ok}")


if __name__ == "__main__":
    main()
