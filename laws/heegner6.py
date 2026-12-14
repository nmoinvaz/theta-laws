"""Law 59: (57) at inert p, where E is supersingular, with p² − 1 in place of p − 1.

Let K, z_d, E, c₄, c₆ and e_k be as in (53), or (55) at d = 2, and let p ≥ 11 be inert in K, so that O_K/p = F_(p²) and
the reduction of E mod p is supersingular. Let 2^w ‖ p² − 1, so w ≥ 3, and χ a character of F_(p²)^× of order 2^w. As
(p² − 1)/2 is an odd multiple of 2^(w−1), χ(−1) = −1, so φ_e((β)) = χ(β)^e β is a Hecke character of conductor (p)
for each odd e < 2^w. Mod p it is β^(k_e), k_e = e(p² − 1)/2^w + 1, which is even and up to p². Let

    U_e(p) = p^½ |L(φ_e, 1)| / (π |η(z_d)|²)        (√2 times this at d = 2)

and N(p) = Π_e U_e(p), over the 2^(w−1) odd e. Then N(p) is an integer, e_(k_e) is p-integral, and

    (59) N(p) ≡ ε_w (−d)^(−Σ_e k_e/4) Π_e e_(k_e)   (mod p),    ε_3 = −1, ε_w = 1 for w ≥ 4

with Σ_e k_e ≡ 0 mod 4. Squared, this is (57) with N𝔭 − 1 = p² − 1 in place of p − 1, N(p)² ≡ Π_e (−d)^(−k_e/2)
e_(k_e)². At split p the sign of (57) is not fixed in this way: with --split the script tallies it at v = 3, 4, where
Σ_e k_e ≡ 0 mod 4 as well, and with --max 0 it skips the inert primes.

Also N(p) = 2M² for an integer M. v₂(N) = 2^(w−1) − 1 at every p at d = 7, so L(φ_e, 1) ≠ 0 there, and
v₂(N) ≥ 2^(w−1) + 1 at d = 11, 19, 43, 67, 163.

The script computes the L-values by an approximate functional equation, checked at a third cut, in double precision,
and with --mp again by mpmath where N is beyond it. It computes e_k by the ℘ recursion in Q_p by PARI, as the
recursion divides by p at weights above p.

Controls: e_(k_e + 2) for e_(k_e); (−d)^(1 − k_e/2) for (−d)^(−k_e/2) at e = 1, a non-residue factor; the weights
k_e = e(p − 1)/2^v + 1 of (57), with 2^v ‖ p − 1.

usage: uv run --with numpy --with sympy --with cypari2 [--with mpmath] python laws/heegner6.py [--max 200] [--w 4]
       [--jobs 4] [--mp] [--split 0]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime
from heegner3 import FIELDS, eta2, field

PARI = None
MP = False


def v2(n):
    return (n & -n).bit_length() - 1


def logtable(d, p, m):
    """T[a, b] = ind(a + b z_d) mod m for a generator of F_(p²)^×, with z_d² = b₁z_d − c, and −1 at 0"""
    z, b1, c, D = field(d)
    q = p * p - 1
    fac = [f for f in range(2, q + 1) if q % f == 0 and isprime(f)]

    def mul(x, y):
        return ((x[0] * y[0] - c * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0] + b1 * x[1] * y[1]) % p)

    def pw(x, n):
        r = (1, 0)
        while n:
            if n & 1:
                r = mul(r, x)
            x = mul(x, x)
            n >>= 1
        return r
    g = next((a, b) for b in range(1, p) for a in range(p) if all(pw((a, b), q // f) != (1, 0) for f in fac))
    T = np.full((p, p), -1, dtype=np.int64)
    x = (1, 0)
    for i in range(q):
        T[x] = i % m
        x = mul(x, g)
    return T


def lval(d, p, T, e, m):
    """L(χ^e β, 1), χ(x) = exp(2πi T(x)/m) on (O/p)^×, with the third-cut distance"""
    z, b1, c, D = field(d)
    sq = math.sqrt(D) * p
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
        t = T[a % p, b % p]
        np.add.at(an, n, np.where(t >= 0, np.exp(2j * np.pi * e * t / m), 0) * (a + b * z))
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


def lval_mp(d, p, T, m, dps):
    """|L(χ^e β, 1)| for all odd e < m by mpmath, with the largest third-cut distance relative to |L|"""
    import mpmath as mp
    mp.mp.dps = dps
    z, b1, c, D = field(d)
    zz = mp.mpc(0, mp.sqrt(2)) if d == 2 else mp.mpc(mp.mpf(1) / 2, mp.sqrt(d) / 2)
    sq = mp.sqrt(D) * p
    M = int(14 * math.sqrt(D) * p) + 10
    pts = []
    for b in range(int(math.sqrt(4 * M / D)) + 3):
        disc = b1 * b1 * b * b - 4 * (c * b * b - M)
        if disc < 0:
            break
        for a in range(math.floor((-b1 * b - math.sqrt(disc)) / 2), math.ceil((-b1 * b + math.sqrt(disc)) / 2) + 1):
            n = a * a + b1 * a * b + c * b * b
            if (b > 0 or a > 0) and 0 < n <= M and T[a % p, b % p] >= 0:
                pts.append((n, int(T[a % p, b % p]), a + b * zz))
    cuts = {x: [(mp.exp(-2 * mp.pi * n * x / sq) / n, mp.exp(-2 * mp.pi * n / (x * sq)) / n) for n, _, _ in pts]
            for x in (mp.mpf(1), mp.mpf(5) / 4, mp.mpf(4) / 5)}
    out, worst = [], mp.mpf(0)
    for e in range(1, m, 2):
        zeta = [mp.expjpi(mp.mpf(2 * e * t) / m) for t in range(m)]
        an = [zeta[t] * beta for _, t, beta in pts]
        h = {x: (mp.fsum(a * u for a, (u, _) in zip(an, cuts[x])),
                 mp.fsum(mp.conj(a) * v for a, (_, v) in zip(an, cuts[x]))) for x in cuts}
        (a1, c1), (a2, c2), (a3, c3) = h[mp.mpf(1)], h[mp.mpf(5) / 4], h[mp.mpf(4) / 5]
        w = (a1 - a2) / (c2 - c1)
        L = a1 + w * c1
        out.append(abs(L))
        chk = abs(a3 + w * c3 - L)
        worst = max(worst, chk / abs(L) if abs(L) > mp.mpf(10) ** (-dps // 2) else chk)
    return out, worst


def eisp(p, ks, c4, c6):
    """e_k mod p for each k, from the ℘ recursion in Q_p; None where e_k is not p-integral"""
    global PARI
    if PARI is None:
        import cypari2
        PARI = cypari2.Pari()
        PARI.allocatemem(10**9, silent=True)
        PARI("eisp(p, M, N, c4, c6) = {my(c = vector(N)); c[1] = c4/240 + O(p^M); c[2] = c6/6048 + O(p^M); "
             "for (k = 3, N, my(s = 2 * sum(i = 1, (k - 2) \\ 2, c[i] * c[k - 1 - i]) "
             "+ if (k % 2, c[(k - 1)/2]^2, 0)); c[k] = 3 * s / ((2*k + 3) * (k - 2))); "
             "vector(N, n, c[n] / (2*n + 1))}")                          # e_(2n+2) = c_n/(2n + 1)
    E = PARI(f"eisp({p}, {p + 40}, {max(ks) // 2 - 1}, {c4}, {c6})")
    out = []
    for k in ks:
        x = E[k // 2 - 2]
        v = PARI.valuation(x, p)
        out.append(None if str(v) == "+oo" or int(v) < 0 else int(PARI.lift(x + PARI(f"O({p})"))))
    return out


def tally(job):
    d, p = job
    _, c4, c6 = FIELDS[d]
    w = v2(p * p - 1)
    m = 2 ** w
    T = logtable(d, p, m)
    E2 = eta2(d)
    Nf, err = 1.0, 0.0
    for e in range(1, m, 2):
        L, chk = lval(d, p, T, e, m)
        Nf *= math.sqrt(p) * abs(L) / (math.pi * E2) * (math.sqrt(2) if d == 2 else 1)
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)            # relative, or absolute at a zero
    o = Counter()
    o["n"] += 1
    N = round(Nf)
    fe = abs(Nf - N)
    if abs(Nf - N) > 0.01 or Nf * err > 0.01 or Nf > 2 ** 50:
        if not MP:
            return d, w, o, 0.0                                         # beyond double precision
        import mpmath as mp
        dps = int(math.log10(max(Nf, 10))) + 30
        Ls, err = lval_mp(d, p, T, m, dps)
        Nm = mp.mpf(1)
        E2m = abs(mp.exp(2j * mp.pi * zz_mp(d) / 24) * mp.qp(mp.exp(2j * mp.pi * zz_mp(d)))) ** 2
        for L in Ls:
            Nm *= mp.sqrt(p) * L / (mp.pi * E2m) * (mp.sqrt(2) if d == 2 else 1)
        N = int(mp.nint(Nm))
        fe = float(abs(Nm - N))
        if fe > 0.01 or float(Nm * err) > 0.01:
            return d, w, o, 0.0
        o["mp"] += 1
    o["res"] += 1
    q = p * p - 1
    ks = [e * q // m + 1 for e in range(1, m, 2)]
    v = v2(p - 1)
    ks57 = [e * (p - 1) // 2 ** v + 1 for e in range(1, 2 ** v, 2)]
    if min(ks57) < 4:                                                   # p = 2^v + 1: weight 2 has no e_k
        ks57 = []
    ek = eisp(p, ks + [k + 2 for k in ks] + ks57, c4, c6)
    if any(x is None for x in ek):
        o["not integral"] += 1
        return d, w, o, fe
    n = len(ks)
    law = ctrl_e = sgn = 1
    for i in range(n):
        sgn = sgn * ek[i] % p
    sgn = sgn * pow(pow(-d, sum(ks) // 4, p), -1, p) % p
    if N % p:
        o["sign", 1 if N % p == sgn else -1 if N % p == -sgn % p else 0] += 1
    for i, k in enumerate(ks):
        s = pow(pow(-d, k // 2, p), -1, p)
        law = law * ek[i] ** 2 * s % p
        ctrl_e = ctrl_e * ek[n + i] ** 2 * s % p
    ctrl_57 = 1
    for i, k in enumerate(ks57):
        ctrl_57 = ctrl_57 * ek[2 * n + i] ** 2 * pow(pow(-d, k // 2, p), -1, p) % p
    sq = N * N % p
    o["law"] += sq == law
    o["e(k+2)"] += sq == ctrl_e
    o["(−d)^(1−k/2)"] += sq == law * (-d) % p
    o["(57) weights"] += bool(ks57) and sq == ctrl_57
    o["zero"] += N == 0
    o["p | N"] += N % p == 0
    if N:
        t = N >> v2(N)
        o["2M²"] += v2(N) % 2 == 1 and math.isqrt(t) ** 2 == t
        o["v2", v2(N) - 2 ** (w - 1)] += 1
    return d, w, o, fe


def zz_mp(d):
    import mpmath as mp
    return mp.mpc(0, mp.sqrt(2)) if d == 2 else mp.mpc(mp.mpf(1) / 2, mp.sqrt(d) / 2)


def init(mp_):
    global MP
    MP = mp_


def split_job(job):
    """the sign ε of (57) at a split p with 2^v ‖ p − 1, v ≥ 3, or None where N is unresolved or p | N"""
    from heegner import eis
    from heegner3 import roots
    from heegner4 import lval as lval57, primroot
    d, p = job
    _, c4, c6 = FIELDS[d]
    v = v2(p - 1)
    m = 2 ** v
    g = primroot(p)
    ind = np.zeros(p, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i
        x = x * g % p
    r = (-roots(d, p)[0]) % p
    Nf, err, ks = 1.0, 0.0, []
    for e in range(1, m, 2):
        L, chk = lval57(d, p, r, ind, e, m)
        Nf *= p ** 0.25 * abs(L) / (math.pi * eta2(d)) * (math.sqrt(2) if d == 2 else 1)
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)
        ks.append(e * (p - 1) // m + 1)
    N = round(Nf)
    if abs(Nf - N) > 0.01 or Nf * err > 0.01 or N % p == 0:
        return d, None
    R = 1
    for k in ks:
        R = R * eis(p, k, c4, c6) % p
    R = R * pow(pow(-d, sum(ks) // 4, p), -1, p) % p
    return d, 1 if N % p == R else -1 if N % p == -R % p else 0


def primes(d, top):
    _, b1, c, _ = field(d)
    return [p for p in range(11, top) if isprime(p) and p != d and all((x * x + b1 * x + c) % p for x in range(p))]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=200)
    ap.add_argument("--w", type=int, default=4)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--mp", action="store_true")
    ap.add_argument("--split", type=int, default=0)
    args = ap.parse_args()
    if args.max:
        inert(args)
    if args.split:
        split(args)


def inert(args):
    jobs = sorted(((d, p) for d in FIELDS for p in primes(d, args.max) if v2(p * p - 1) <= args.w), key=lambda t: -t[1])
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(args.mp,)) as pool:
        parts = pool.map(tally, jobs, chunksize=1)
    print(f"# primes 11 ≤ p < {args.max:,} inert in Q(√−d), with 2^w ‖ p² − 1, w ≤ {args.w}; N(p) = Π_e U_e(p) over "
          f"the odd e < 2^w")
    tot = Counter()
    for d in sorted(FIELDS):
        for w in range(3, args.w + 1):
            c = Counter()
            fe = 0.0
            for dd, ww, o, f in parts:
                if (dd, ww) == (d, w):
                    c.update(o)
                    fe = max(fe, f)
            if not c["n"]:
                continue
            tot.update({k: c[k] for k in ("res", "law", "2M²", "zero")})
            tot.update({k: c[k] for k in c if isinstance(k, tuple) and k[0] == "sign"} if w == 3 else
                       {("sign≥4", k[1]): c[k] for k in c if isinstance(k, tuple) and k[0] == "sign"})
            v2s = sorted((k for k in c if isinstance(k, tuple) and k[0] == "v2"), key=lambda k: k[1])
            vs = ", ".join(f"{k[1]:+d} at {c[k]}" for k in v2s)
            sg = f"ε = −1 at {c['sign', -1]}, +1 at {c['sign', 1]}, neither at {c['sign', 0]}"
            print(f"(59) d = {d}, w = {w}: {c['n']} p, N resolved at {c['res']}, {c['mp']} of them by mpmath (within "
                  f"{fe:.0e} of an integer); N ≡ ε (−d)^(−Σk_e/4) Π_e e_(k_e) with p ∤ N: {sg}; "
                  f"N² ≡ Π_e (−d)^(−k_e/2) e_(k_e)² at {c['law']} of {c['res']}; controls "
                  f"e_(k_e+2) {c['e(k+2)']}, (−d)^(1−k_1/2) {c['(−d)^(1−k/2)']}, (57)'s weights "
                  f"{c['(57) weights']}; e_k not p-integral at {c['not integral']}; N = 0 at {c['zero']}, p | N at "
                  f"{c['p | N']}; N = 2M² at {c['2M²']} of {c['res'] - c['zero']}; v₂(N) − 2^(w−1): {vs}")
    print(f"(59) in all: N² ≡ Π_e (−d)^(−k_e/2) e_(k_e)² at {tot['law']} of {tot['res']} (d, p); ε = −1 at "
          f"{tot['sign', -1]} of {tot['sign', -1] + tot['sign', 1] + tot['sign', 0]} with w = 3 and p ∤ N, ε = +1 at "
          f"{tot['sign≥4', 1]} of {tot['sign≥4', -1] + tot['sign≥4', 1] + tot['sign≥4', 0]} with w ≥ 4; "
          f"N = 2M² at {tot['2M²']} of {tot['res'] - tot['zero']}")


def split(args):
    from heegner4 import primes as primes57
    jobs = [(d, p) for d in FIELDS for p in primes57(d, args.split, 4) if v2(p - 1) >= 3]
    with multiprocessing.Pool(args.jobs) as pool:
        res = Counter(pool.map(split_job, jobs, chunksize=1))
    print(f"(59) at split p ≡ 1 mod 8 below {args.split:,} with 2^v ‖ p − 1, v ≤ 4, (57)'s N ≡ ε (−d)^(−Σk_e/4) Π_e "
          f"e_(k_e) with p ∤ N: "
          + "; ".join(f"d = {d}: ε = +1 at {res[d, 1]}, −1 at {res[d, -1]}, neither at {res[d, 0]}"
                      for d in sorted(FIELDS)))

if __name__ == "__main__":
    main()
