"""Law 57: (53) at p ≡ 1 mod 4, with the character of 2-power order mod 𝔭 and the 2^v-th subfield of Q(ζ_p).

Let K, z_d, E, c₄, c₆ and e_k be as in (53), or (55) at d = 2, and let p ≡ 1 mod 4 split in K, 𝔭 over p, and
2^v ‖ p − 1. Let χ be a character of (O_K/𝔭)^× = F_p^× of order 2^v. It is odd, so φ_e((β)) = χ(β)^e β is a Hecke
character of conductor 𝔭 for each odd e < 2^v, and mod 𝔭 it is β^(k_e), k_e = e(p − 1)/2^v + 1, which is even. Let

    U_e(p) = p^¼ |L(φ_e, 1)| / (π |η(z_d)|²)        (√2 times this at d = 2, as U = 2n in (55))

and N(p) = Π_e U_e(p), over the 2^(v−1) odd e. At v = 1 this is U(p) of (53). Then N(p) is an integer, and

    (57) N(p)² ≡ Π_e (−d)^(−k_e/2) e_(k_e)²  ≡  4^(2^(v−1) − 1) h⁻(F_v)² Π_e (−d)^(−k_e/2) E_(k_e)(c₄, c₆)²   (mod p)

with F_v the imaginary subfield of Q(ζ_p) of degree 2^v and h⁻ its relative class number, h(−p) at v = 1. The
second form is the first with e_k = ±(B_k/k!) E_k(c₄, c₆) of (53) and Π_e B_(k_e)/k_e! ≡ ±2^(2^(v−1) − 1) h⁻(F_v),
from h⁻ = 2 Π_χ odd (−B_(1,χ)/2), B_(1,ω^(k−1)) ≡ B_k/k and Wilson's theorem, which the script checks.

v₂(N(p)) ≥ 2^(v−1) + c with c = −1 at d = 7, 0 at d = 11, 19, 67, 1 at d = 43, 163 and 2^(v−2) at d = 2, as at
v = 1 by (52), (54) and (55). At d = 7 it is equal at every p, and at d = 11, 19, 67 exactly where the 2-division cubic
f of (54) has no root mod p, so L(φ_e, 1) ≠ 0 there for every e.

The script computes the L-values by an approximate functional equation, checked at a third cut, h⁻(F_v) from the
generalized Bernoulli numbers, and B_k mod p from Σ a^k ≡ p B_k mod p².

Controls: e_(k_e + 2) for e_(k_e); the e = 1 factor alone, to the power 2^(v−1); (−d)^(1 − k_e/2) for (−d)^(−k_e/2).

usage: uv run --with numpy --with sympy python laws/heegner4.py [--max 6000] [--v 3] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime
from heegner import eis
from heegner2 import roots as croots
from heegner3 import FIELDS, eta2, field, roots


def primroot(p):
    qs = [q for q in range(2, p) if (p - 1) % q == 0 and isprime(q)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in qs))


def lval(d, p, r, ind, e, order):
    """L(χ^e β, 1), χ(x) = exp(2πi ind(x)/order) on (O/𝔭)^×, 𝔭 = (p, z_d − r), with the third-cut distance"""
    z, b1, c, D = field(d)
    sq = math.sqrt(D * p)
    M = int(12 * sq) + 10
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(4 * M / D)) + 3):
        disc = b1 * b1 * b * b - 4 * (c * b * b - M)
        if disc < 0:
            break
        a = np.arange(math.floor((-b1 * b - math.sqrt(disc)) / 2), math.ceil((-b1 * b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]                                                 # one β per ±β
        n = a * a + b1 * a * b + c * b * b
        keep = (n > 0) & (n <= M)
        a, n = a[keep], n[keep]
        t = (a + b * r) % p
        chi = np.where(t != 0, np.exp(2j * np.pi * e * ind[t] / order), 0)
        np.add.at(an, n, chi * (a + b * z))
    nn = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / nn * np.exp(-2 * np.pi * nn * x / sq)),
                np.sum(np.conj(an) / nn * np.exp(-2 * np.pi * nn / (x * sq))))
    a1, c1 = half(1.0)
    a2, c2 = half(1.25)
    w = (a1 - a2) / (c2 - c1)                                           # the root number, from two cuts
    a3, c3 = half(0.8)
    return a1 + w * c1, abs(a3 + w * c3 - a1 - w * c1)


def bern(p, n):
    """B_n mod p, 2 ≤ n ≤ p − 3, from Σ a^n ≡ p B_n mod p²"""
    q = p * p
    return (sum(pow(a, n, q) for a in range(1, p)) % q // p) % p


def hminus(p, v, ind):
    """h⁻ of the imaginary subfield of Q(ζ_p) of degree 2^v, 2 Π_χ odd (−B_(1,χ)/2), exactly: Π_e Σ_a χ^e(a) a is
    the norm from Q(ζ_(2^v)) of Σ_a ζ^(ind a) a, computed mod x^(2^(v−1)) + 1"""
    m = 2 ** (v - 1)

    def red(e):                                                         # ζ^e as (sign, power < m)
        e %= 2 * m
        return (1, e) if e < m else (-1, e - m)

    def mul(f, g):
        h = [0] * m
        for i, x in enumerate(f):
            if x:
                for j, y in enumerate(g):
                    sg, k = red(i + j)
                    h[k] += sg * x * y
        return h

    def conj(f, e):                                                     # ζ ↦ ζ^e
        h = [0] * m
        for i, x in enumerate(f):
            sg, k = red(i * e)
            h[k] += sg * x
        return h

    s1 = [0] * m
    for t in range(1, p):
        sg, k = red(int(ind[t]))
        s1[k] += sg * t
    nm = [1] + [0] * (m - 1)
    for e in range(1, 2 * m, 2):
        nm = mul(nm, conj(s1, e))
    assert all(x == 0 for x in nm[1:])
    q, rem = divmod(2 * nm[0], (-2 * p) ** m)
    assert rem == 0
    return q


def v2(n):
    return (n & -n).bit_length() - 1


def tally(job):
    d, p = job
    _, c4, c6 = FIELDS[d]
    v = v2(p - 1)
    g = primroot(p)
    ind = np.zeros(p, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i
        x = x * g % p
    r = (-roots(d, p)[0]) % p                                          # z_d ≡ r mod 𝔭
    E2 = eta2(d)
    Nf, err = 1.0, 0.0
    law = ctrl_e = ctrl_d = 1
    bprod = 1
    for e in range(1, 2 ** v, 2):
        L, chk = lval(d, p, r, ind, e, 2 ** v)
        Nf *= p ** 0.25 * abs(L) / (math.pi * E2) * (math.sqrt(2) if d == 2 else 1)
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)            # relative, or absolute at a zero
        ke = e * (p - 1) // 2 ** v + 1
        ek = eis(p, ke, c4, c6)
        sk = pow(pow(-d, ke // 2, p), -1, p)
        law = law * ek * ek % p * sk % p
        try:
            ctrl_e = ctrl_e * pow(eis(p, ke + 2, c4, c6), 2, p) % p * sk % p
        except ValueError:                                              # p | 2n + 3 at the top of the recursion
            ctrl_e = None
        ctrl_d = ctrl_d * ek * ek % p * sk * (-d) % p
        if e == 1:
            one = pow(ek * ek % p * sk % p, 2 ** (v - 1), p)
        fac = 1
        for i in range(2, ke + 1):
            fac = fac * i % p
        bprod = bprod * bern(p, ke) % p * pow(fac, -1, p) % p
    o = Counter()
    o["n"] += 1
    o["err"] = err
    N = round(Nf)
    if abs(Nf - N) > 0.01 or Nf * err > 0.01:
        return d, v, o                                                  # beyond double precision
    o["res"] += 1
    o["ferr"] = abs(Nf - N)
    sq = N * N % p
    o["law"] += sq == law
    o["e(k+2)"] += ctrl_e is not None and sq == ctrl_e
    o["e = 1 alone"] += sq == one
    o["(−d)^(1−k/2)"] += sq == ctrl_d
    h = hminus(p, v, ind)
    t = pow(2, 2 ** (v - 1) - 1, p) * h % p
    o["bern"] += bprod in (t, (-t) % p)
    o["zero"] += N == 0
    if N:
        o["v2", v2(N) - 2 ** (v - 1)] += 1
    if d in (11, 19, 67):
        o["cubic"] += (N != 0 and v2(N) == 2 ** (v - 1)) == (croots(d, p) == 0)
    return d, v, o


def primes(d, top, vmax):
    return [p for p in range(31, top) if p % 4 == 1 and isprime(p) and p != d and v2(p - 1) <= vmax
            and 2 ** v2(p - 1) + 1 != p and roots(d, p)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=6000)
    ap.add_argument("--v", type=int, default=3)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    jobs = sorted(((d, p) for d in FIELDS for p in primes(d, args.max, args.v)), key=lambda t: -t[1])
    with multiprocessing.Pool(args.jobs) as pool:
        parts = pool.map(tally, jobs, chunksize=1)
    print(f"# primes p ≡ 1 mod 4 split in Q(√−d) below {args.max:,} with 2^v ‖ p − 1, 2 ≤ v ≤ {args.v}, p > 30 and not "
          f"of the form 2^v + 1; N(p) = Π_e U_e(p) over the odd e < 2^v")
    tot = Counter()
    for d in sorted(FIELDS):
        for v in range(2, args.v + 1):
            c = Counter()
            err = ferr = 0.0
            for dd, vv, o in parts:
                if (dd, vv) == (d, v):
                    err, ferr = max(err, o.pop("err")), max(ferr, o.pop("ferr", 0))
                    c.update(o)
            if not c["n"]:
                continue
            tot.update({k: c[k] for k in ("res", "law", "bern")})
            vs = ", ".join(f"{k[1]:+d} at {c[k]}" for k in sorted((k for k in c if isinstance(k, tuple)),
                                                                  key=lambda k: k[1]))
            print(f"(57) d = {d}, v = {v}: {c['n']} p, N resolved in double precision at {c['res']} "
                  f"(L within {err:.0e}, N within {ferr:.0e} of an integer); "
                  f"N² ≡ Π_e (−d)^(−k_e/2) e_(k_e)² at {c['law']} of {c['res']}; "
                  f"controls e_(k_e+2) {c['e(k+2)']}, e = 1 alone {c['e = 1 alone']}, (−d)^(1−k_e/2) "
                  f"{c['(−d)^(1−k/2)']}; N = 0 at {c['zero']}; v₂(N) − 2^(v−1): {vs}"
                  + (f"; v₂(N) = 2^(v−1) exactly where f has no root mod p at {c['cubic']} of {c['res']}"
                     if d in (11, 19, 67) else ""))
    print(f"(57) in all: the law at {tot['law']} of {tot['res']} (d, p); Π_e B_(k_e)/k_e! ≡ ±2^(2^(v−1)−1) h⁻(F_v) at "
          f"{tot['bern']} of {tot['res']}, h⁻ exact")


if __name__ == "__main__":
    main()
