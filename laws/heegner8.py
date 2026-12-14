"""Law 61: (57), (59) and (60) with their sign, from the complex L-values.

In the setting of (60), let 𝔭 = (π_𝔭) be a prime of K prime to 2d, of norm q, χ an odd character of F_q^× of order n
with (q − 1)/n odd, φ_e = χ^e β and k_e = e(q − 1)/n + 1 for e prime to n. Now keep the phase of each L-value:

    V_e = q^¼ L(φ_e, 1) / (π |η(z_d)|²)        (√2 times this at d = 2)

so that |V_e| = U_e. Where 4 | φ(n),

    Ñ = (−1)^(φ(n)/4) (π̄_𝔭/π_𝔭)^(φ(n)/4) Π_e V_e

does not depend on the generator π_𝔭, is an integer, ±N, and

    (61) Ñ ≡ (−d)^(−Σ_e k_e/4) Π_e e_(k_e)   (mod p)

with no ±. At inert p, π̄_𝔭/π_𝔭 = 1, and (61) is the fixed sign of (59) and (60). At split p it gives the sign of (57)
and (60), which no class of π_𝔭 mod 32, of p mod 128, power residue symbol or class number tried decides: it is the
sign of the real number (π̄_𝔭/π_𝔭)^(φ(n)/4) Π_e L(φ_e, 1). 4 | φ(n) holds at every n = 2^v ≥ 8, so (61) covers (57)
at 8 | p − 1 and all of (59).

The script computes V_e by the approximate functional equation of (57), (59) and (60), with mpmath at inert p where
the product is beyond double precision. It counts where Ñ is within 0.01 of an integer, and where Ñ ≡ ±R.

Controls: −R for R, as in (57) at split p, where both signs occur; at split p, (π̄_𝔭/π_𝔭)^(φ(n)/4 + 1) for the
power, which leaves Ñ off the real line except where it is 0.

usage: uv run --with numpy --with sympy --with cypari2 [--with mpmath] python laws/heegner8.py [--max 3000]
       [--phi 8] [--imax 150] [--iphi 16] [--jobs 4] [--mp]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime
from heegner import eis
from heegner3 import FIELDS, eta2, field, gen, roots
from heegner4 import lval as lval_split, primroot
from heegner6 import eisp, logtable, lval as lval_inert, primes as inert_primes, zz_mp
from heegner7 import lvals_mp, phi

MP = False


def orders(q, top_phi):
    """n with (q − 1)/n odd and at least 3, 4 | φ(n) ≤ top_phi, n ≤ 128"""
    return [n for n in range(3, 129) if (q - 1) % n == 0 and ((q - 1) // n) % 2 and (q - 1) // n > 1
            and phi(n) % 4 == 0 and phi(n) <= top_phi]


def law(d, p, ks, kind):
    """R = (−d)^(−Σk/4) Π e_k mod p, or None where some e_k is not p-integral"""
    _, c4, c6 = FIELDS[d]
    ek = [eis(p, k, c4, c6) for k in ks] if kind == "split" else eisp(p, ks, c4, c6)
    if any(x is None for x in ek):
        return None
    R = 1
    for x in ek:
        R = R * x % p
    return R * pow(pow(-d, sum(ks) // 4, p), -1, p) % p


def values(kind, d, p, n, es):
    """the V_e in double precision, or by mpmath at inert p, with π_𝔭; None where unresolved"""
    s2 = math.sqrt(2) if d == 2 else 1
    if kind == "split":
        g = primroot(p)
        ind = np.zeros(p, dtype=np.int64)
        x = 1
        for i in range(p - 1):
            ind[x] = i
            x = x * g % p
        r = (-roots(d, p)[0]) % p                                      # z_d ≡ r mod 𝔭
        V, err = [], 0.0
        for e in es:
            L, chk = lval_split(d, p, r, ind, e, n)
            V.append(p ** 0.25 * L / (math.pi * eta2(d)) * s2)
            err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)
        A, B = gen(d, p, r)
        return V, err, A + B * complex(field(d)[0])
    T = logtable(d, p, n)
    V, err = [], 0.0
    for e in es:
        L, chk = lval_inert(d, p, T, e, n)
        V.append(math.sqrt(p) * L / (math.pi * eta2(d)) * s2)
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)
    N = abs(np.prod(V))
    if (abs(N - round(N)) > 0.01 or N * err > 0.01 or N > 2 ** 50) and MP:
        import mpmath as mp
        Ls, err = lvals_mp(d, p, T, n, es, int(math.log10(max(N, 10))) + 30)
        z2 = zz_mp(d)
        E2 = abs(mp.exp(2j * mp.pi * z2 / 24) * mp.qp(mp.exp(2j * mp.pi * z2))) ** 2
        V = [mp.sqrt(p) * L / (mp.pi * E2) * (mp.sqrt(2) if d == 2 else 1) for L in Ls]
    return V, err, complex(p)


def job(job):
    kind, d, p, n = job
    es = [e for e in range(1, n) if math.gcd(e, n) == 1]
    m4 = phi(n) // 4
    V, err, pi = values(kind, d, p, n, es)
    o = Counter()
    o["n"] += 1
    P = 1
    for v in V:
        P *= v
    big = not isinstance(P, complex)
    if big:
        import mpmath as mp
        w = complex(pi.conjugate() / pi)
        Y = (-1) ** m4 * P * mp.mpc(w.real, w.imag) ** m4 if kind == "split" else (-1) ** m4 * P
        Y1 = Y * mp.mpc(w.real, w.imag)
        Yr, Yi, Y1i = mp.re(Y), mp.im(Y), mp.im(Y1)
        Nt = int(mp.nint(Yr))
        off = float(abs(Yr - Nt) + abs(Yi))
        far = float(abs(Y1i)) > 0.5
        o["mp"] += 1
    else:
        Y = (-1) ** m4 * P * (pi.conjugate() / pi) ** m4
        Y1 = Y * (pi.conjugate() / pi)
        Nt = round(Y.real)
        off = abs(Y.real - Nt) + abs(Y.imag)
        far = abs(Y1.imag) > 0.5
    if off > 0.01 or abs(Nt) * err > 0.01 or (not big and abs(Nt) > 2 ** 50):
        return kind, d, n, o
    o["res"] += 1
    o["far"] += far
    R = law(d, p, [e * ((p if kind == "split" else p * p) - 1) // n + 1 for e in es], kind)
    if R is None:
        o["not integral"] += 1
        return kind, d, n, o
    o["tested"] += 1
    o["+R"] += Nt % p == R
    o["−R"] += Nt % p == -R % p
    o["both"] += Nt % p == 0
    o["positive"] += Nt > 0
    return kind, d, n, o


def init(mp_):
    global MP
    MP = mp_


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--phi", type=int, default=8)
    ap.add_argument("--imax", type=int, default=150)
    ap.add_argument("--iphi", type=int, default=16)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--mp", action="store_true")
    args = ap.parse_args()
    jobs = [("split", d, p, n) for d in FIELDS for p in range(11, args.max) if isprime(p) and p != d and roots(d, p)
            for n in orders(p, args.phi)]
    jobs += [("inert", d, p, n) for d in FIELDS for p in inert_primes(d, args.imax) for n in orders(p * p, args.iphi)]
    jobs.sort(key=lambda t: -t[2] ** (2 if t[0] == "inert" else 1))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(args.mp,)) as pool:
        parts = pool.map(job, jobs, chunksize=1)
    print(f"# split p < {args.max:,} with 4 | φ(n) ≤ {args.phi}, inert p < {args.imax:,} with 4 | φ(n) ≤ {args.iphi}; "
          f"Ñ = (−1)^(φ(n)/4) (π̄/π)^(φ(n)/4) Π_e V_e, R = (−d)^(−Σk_e/4) Π_e e_(k_e)")
    tot = Counter()
    for kind in ("split", "inert"):
        for n in sorted({x[2] for x in parts if x[0] == kind}):
            c = Counter()
            for kd, d, nn, o in parts:
                if (kd, nn) == (kind, n):
                    c.update(o)
            tot.update({(kind, k): v for k, v in c.items()})
            mp_ = f", {c['mp']} by mpmath" if c["mp"] else ""
            far = (f"; with (π̄/π)^(φ(n)/4+1), off the real line at {c['far']} of {c['res']} (control)"
                   if kind == "split" else "")
            print(f"(61) {kind}, n = {n}, φ(n) = {phi(n)}: {c['n']} (d, p), Ñ within 0.01 of an integer at {c['res']}"
                  f"{mp_}; e_k not p-integral at {c['not integral']}; Ñ ≡ +R at {c['+R']} of {c['tested']}, ≡ −R at "
                  f"{c['−R']} (control), both at {c['both']}; Ñ > 0 at {c['positive']}{far}")
    for kind in ("split", "inert"):
        print(f"(61) {kind} in all: Ñ ≡ +R at {tot[kind, '+R']} of {tot[kind, 'tested']} (d, p, n), −R at "
              f"{tot[kind, '−R']}, both at {tot[kind, 'both']}; Ñ > 0 at {tot[kind, 'positive']}")


if __name__ == "__main__":
    main()
