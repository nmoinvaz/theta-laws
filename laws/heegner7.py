"""Law 60: (57) and (59) for every odd character mod 𝔭, of any order.

Let K, z_d, E, c₄, c₆ and e_k be as in (53), or (55) at d = 2, and 𝔭 a prime of K over p, of norm q = p at split p
and q = p² at inert p. Let χ be a character of (O_K/𝔭)^× = F_q^× of order n with (q − 1)/n odd. Then χ(−1) = −1,
so φ_e((β)) = χ(β)^e β is a Hecke character of conductor 𝔭 for each e prime to n, and mod 𝔭 it is β^(k_e),
k_e = e(q − 1)/n + 1, which is even. Let

    U_e = (N𝔭)^¼ |L(φ_e, 1)| / (π |η(z_d)|²)        (√2 times this at d = 2)

and N = Π_e U_e over the φ(n) residues e prime to n. At n = 2^v this is (57) and (59). Then N is an integer, and

    (60) N² ≡ Π_e (−d)^(−k_e/2) e_(k_e)²   (mod p)

At inert p, where Σ_e k_e ≡ 0 mod 4, the sign is fixed as in (59) where p ∤ N: N ≡ ε (−d)^(−Σ_e k_e/4) Π_e e_(k_e)
with ε = (−1)^(φ(n)/4), which is −1 only at n = 8. Also v₂(N) ≥ φ(n), as in (57). The script skips n = N𝔭 − 1,
where χ is the Teichmüller character, k_e = p − 1 at e = n − 1, and e_(p−1) has p in its denominator, as B_(p−1) does.

The script computes the L-values by an approximate functional equation, checked at a third cut, in double precision,
and with --mp by mpmath at inert p where N is beyond it. It computes e_k mod p by the ℘ recursion, in Q_p by PARI at
inert p.

Controls: e_(k_e + 2) for e_(k_e); (−d)^(1 − k/2) at the least e, a factor −d; at inert p the opposite sign.

usage: uv run --with numpy --with sympy --with cypari2 [--with mpmath] python laws/heegner7.py [--max 3000]
       [--imax 150] [--phi 8] [--iphi 16] [--jobs 4] [--mp]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime
from heegner import eis
from heegner3 import FIELDS, eta2, field, roots
from heegner4 import lval as lval_split, primroot
from heegner6 import eisp, logtable, lval as lval_inert, primes as inert_primes, zz_mp

MP = False


def phi(n):
    return sum(1 for e in range(1, n) if math.gcd(e, n) == 1)


def orders(q, top_phi):
    """n with (q − 1)/n odd and at least 3, n not a power of 2, n ≤ 120 and φ(n) ≤ top_phi"""
    return [n for n in range(3, 121) if (q - 1) % n == 0 and ((q - 1) // n) % 2 and (q - 1) // n > 1 and n & (n - 1)
            and phi(n) <= top_phi]


def lvals_mp(d, p, T, n, es, dps):
    """|L(χ^e β, 1)| for e in es by mpmath, at inert p, with the largest third-cut distance relative to |L|"""
    import mpmath as mp
    mp.mp.dps = dps
    z, b1, c, D = field(d)
    zz = zz_mp(d)
    sq = mp.sqrt(D) * p
    M = int(14 * math.sqrt(D) * p) + 10
    pts = []
    for b in range(int(math.sqrt(4 * M / D)) + 3):
        disc = b1 * b1 * b * b - 4 * (c * b * b - M)
        if disc < 0:
            break
        for a in range(math.floor((-b1 * b - math.sqrt(disc)) / 2), math.ceil((-b1 * b + math.sqrt(disc)) / 2) + 1):
            m = a * a + b1 * a * b + c * b * b
            if (b > 0 or a > 0) and 0 < m <= M and T[a % p, b % p] >= 0:
                pts.append((m, int(T[a % p, b % p]), a + b * zz))
    xs = (mp.mpf(1), mp.mpf(5) / 4, mp.mpf(4) / 5)
    cuts = [[(mp.exp(-2 * mp.pi * m * x / sq) / m, mp.exp(-2 * mp.pi * m / (x * sq)) / m) for m, _, _ in pts]
            for x in xs]
    out, worst = [], mp.mpf(0)
    for e in es:
        zeta = [mp.expjpi(mp.mpf(2 * e * t) / n) for t in range(n)]
        an = [zeta[t] * beta for _, t, beta in pts]
        h = [(mp.fsum(a * u for a, (u, _) in zip(an, cu)), mp.fsum(mp.conj(a) * v for a, (_, v) in zip(an, cu)))
             for cu in cuts]
        (a1, c1), (a2, c2), (a3, c3) = h
        w = (a1 - a2) / (c2 - c1)
        L = a1 + w * c1
        out.append(abs(L))
        chk = abs(a3 + w * c3 - L)
        worst = max(worst, chk / abs(L) if abs(L) > mp.mpf(10) ** (-dps // 2) else chk)
    return out, worst


def split_job(job):
    d, p, n = job
    _, c4, c6 = FIELDS[d]
    g = primroot(p)
    ind = np.zeros(p, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i
        x = x * g % p
    r = (-roots(d, p)[0]) % p                                          # z_d ≡ r mod 𝔭
    es = [e for e in range(1, n) if math.gcd(e, n) == 1]
    Nf, err = 1.0, 0.0
    for e in es:
        L, chk = lval_split(d, p, r, ind, e, n)
        Nf *= p ** 0.25 * abs(L) / (math.pi * eta2(d)) * (math.sqrt(2) if d == 2 else 1)
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)
    o = Counter()
    o["n"] += 1
    N = round(Nf)
    if abs(Nf - N) > 0.01 or Nf * err > 0.01 or Nf > 2 ** 50:
        return "split", d, n, o
    o["res"] += 1
    ks = [e * (p - 1) // n + 1 for e in es]
    law = ctrl = 1
    for k in ks:
        ek = eis(p, k, c4, c6)
        s = pow(pow(-d, k // 2, p), -1, p)
        law = law * ek * ek * s % p
        try:
            ctrl = ctrl * pow(eis(p, k + 2, c4, c6), 2, p) * s % p
        except ValueError:                                              # p | 2m + 3 at the top of the recursion
            ctrl = None
    sq = N * N % p
    o["law"] += sq == law
    o["e(k+2)"] += ctrl is not None and sq == ctrl
    o["(−d)^(1−k/2)"] += sq == law * (-d) % p
    o["zero"] += N == 0
    o["p | N"] += N != 0 and N % p == 0
    o["v₂ ≥ φ(n)"] += N == 0 or (N & -N).bit_length() - 1 >= len(ks)
    if N:
        o["v2", (N & -N).bit_length() - 1] += 1
    return "split", d, n, o


def inert_job(job):
    d, p, n = job
    _, c4, c6 = FIELDS[d]
    T = logtable(d, p, n)
    es = [e for e in range(1, n) if math.gcd(e, n) == 1]
    E2 = eta2(d)
    Nf, err = 1.0, 0.0
    for e in es:
        L, chk = lval_inert(d, p, T, e, n)
        Nf *= math.sqrt(p) * abs(L) / (math.pi * E2) * (math.sqrt(2) if d == 2 else 1)
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)
    o = Counter()
    o["n"] += 1
    N = round(Nf)
    if abs(Nf - N) > 0.01 or Nf * err > 0.01 or Nf > 2 ** 50:
        if not MP:
            return "inert", d, n, o
        import mpmath as mp
        Ls, err = lvals_mp(d, p, T, n, es, int(math.log10(max(Nf, 10))) + 30)
        z2 = zz_mp(d)
        E2m = abs(mp.exp(2j * mp.pi * z2 / 24) * mp.qp(mp.exp(2j * mp.pi * z2))) ** 2
        Nm = mp.mpf(1)
        for L in Ls:
            Nm *= mp.sqrt(p) * L / (mp.pi * E2m) * (mp.sqrt(2) if d == 2 else 1)
        N = int(mp.nint(Nm))
        if float(abs(Nm - N)) > 0.01 or float(Nm * err) > 0.01:
            return "inert", d, n, o
        o["mp"] += 1
    o["res"] += 1
    ks = [e * (p * p - 1) // n + 1 for e in es]
    ek = eisp(p, ks + [k + 2 for k in ks], c4, c6)
    if any(x is None for x in ek):
        o["not integral"] += 1
        return "inert", d, n, o
    m = len(ks)
    law = ctrl = R = 1
    for i, k in enumerate(ks):
        s = pow(pow(-d, k // 2, p), -1, p)
        law = law * ek[i] ** 2 * s % p
        ctrl = ctrl * ek[m + i] ** 2 * s % p
        R = R * ek[i] % p
    sq = N * N % p
    o["law"] += sq == law
    o["e(k+2)"] += sq == ctrl
    o["(−d)^(1−k/2)"] += sq == law * (-d) % p
    o["zero"] += N == 0
    o["p | N"] += N != 0 and N % p == 0
    o["v₂ ≥ φ(n)"] += N == 0 or (N & -N).bit_length() - 1 >= m
    if N % p and sum(ks) % 4 == 0:
        R = R * pow(pow(-d, sum(ks) // 4, p), -1, p) % p
        eps = (-1) ** (phi(n) // 4)
        o["sign"] += N % p == eps * R % p
        o["opposite sign"] += N % p == -eps * R % p
        o["signed"] += 1
    if N:
        o["v2", (N & -N).bit_length() - 1] += 1
    return "inert", d, n, o


def init(mp_):
    global MP
    MP = mp_


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--imax", type=int, default=150)
    ap.add_argument("--phi", type=int, default=8)
    ap.add_argument("--iphi", type=int, default=16)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--mp", action="store_true")
    args = ap.parse_args()
    jobs = [("s", d, p, n) for d in FIELDS for p in range(31, args.max) if isprime(p) and p != d and roots(d, p)
            for n in orders(p, args.phi)]
    jobs += [("i", d, p, n) for d in FIELDS for p in inert_primes(d, args.imax) for n in orders(p * p, args.iphi)]
    jobs.sort(key=lambda t: -t[2] ** (2 if t[0] == "i" else 1))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(args.mp,)) as pool:
        parts = pool.map(run, jobs, chunksize=1)
    print(f"# split p < {args.max:,} with φ(n) ≤ {args.phi}, and inert p < {args.imax:,} with φ(n) ≤ {args.iphi}: "
          f"orders n with (N𝔭 − 1)/n odd, n not a power of 2; N = Π_e U_e over e prime to n")
    tot = Counter()
    for kind in ("split", "inert"):
        for n in sorted({x[2] for x in parts if x[0] == kind}):
            c = Counter()
            for kd, d, nn, o in parts:
                if (kd, nn) == (kind, n):
                    c.update(o)
            c["tested"] = c["res"] - c["not integral"]
            tot.update({(kind, k): c[k] for k in ("tested", "law", "sign", "signed", "v₂ ≥ φ(n)")})
            v2s = sorted((k for k in c if isinstance(k, tuple)), key=lambda k: k[1])
            vs = ", ".join(f"{k[1]} at {c[k]}" for k in v2s)
            extra = ("" if kind == "split" else
                     f"; {c['mp']} by mpmath, e_k not p-integral at {c['not integral']}; with p ∤ N, the sign "
                     f"(−1)^(φ(n)/4) at {c['sign']} of {c['signed']}, the opposite at {c['opposite sign']}")
            print(f"(60) {kind}, n = {n}, φ(n) = {phi(n)}: {c['n']} (d, p), N resolved at {c['res']}{extra}; "
                  f"N² ≡ Π_e (−d)^(−k_e/2) e_(k_e)² at {c['law']} of {c['tested']}; controls e_(k_e+2) "
                  f"{c['e(k+2)']}, (−d)^(1−k/2) {c['(−d)^(1−k/2)']}; N = 0 at {c['zero']}, p | N at {c['p | N']}; "
                  f"v₂(N) ≥ φ(n) at {c['v₂ ≥ φ(n)']}; v₂(N): {vs}")
    print(f"(60) in all: the law at {tot['split', 'law']} of {tot['split', 'tested']} split and "
          f"{tot['inert', 'law']} of {tot['inert', 'tested']} inert (d, p, n); the inert sign at "
          f"{tot['inert', 'sign']} of {tot['inert', 'signed']}; v₂(N) ≥ φ(n) at "
          f"{tot['split', 'v₂ ≥ φ(n)'] + tot['inert', 'v₂ ≥ φ(n)']}")


def run(job):
    kind, d, p, n = job
    return split_job((d, p, n)) if kind == "s" else inert_job((d, p, n))


if __name__ == "__main__":
    main()
