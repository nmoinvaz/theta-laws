"""Law 63: (58) for every even character mod 𝔭, of any order, with its sign.

In the setting of (58), with d = 7, 11, 19, 43, 67, 163, let p be split in K, 𝔭 = (p, z_d − r) = (π_𝔭), and χ a
character of (O_K/𝔭)^× = F_p^× of order n ≥ 3 with (p − 1)/n even, so that χ(−1) = 1. Then φ_e = ψ χ^e, with
ψ((β)) = (β/√−d) β the Hecke character of E, is a Hecke character of conductor √−d 𝔭 for each e prime to n, and mod 𝔭
it is (β/√−d) β^(k_e), k_e = 1 + e(p − 1)/n, which is odd. Let

    V_e = (dp)^¼ L(φ_e, 1) / (π |η(z_d)|²),    N = Π_e |V_e|

over the φ(n) residues e prime to n, and T_k = 2 Σ_s ℘^(k−2)(P_s)/(k − 1)! with P_s as in (58), so that
S_k = ±(√−d)^(−k) T_k. With μ of (62) where φ(n) ≡ 2 mod 4, and μ = 1 where 4 | φ(n),

    Ñ = μ(π_𝔭) (π̄_𝔭/√p)^(φ(n)/2) Π_e V_e

is an integer, ±N, and

    (63) Ñ ≡ (√−d)^(−Σ_e (k_e+1)/2) Π_e T_(k_e)   (mod 𝔭),    so N² ≡ Π_e −(−d)^((k_e−1)/2) S_(k_e)²   (mod p)

with √−d ≡ 2r − 1 mod 𝔭. At n = 2 the square is (58). This is (61) and (62) for even characters, with π̄_𝔭 in place
of i π̄_𝔭: the same μ, read from π_𝔭³ mod 4, and no (−1)^(φ(n)/4).

The script computes V_e by the approximate functional equation of (58), in double precision, and T_k mod 𝔭 by the
trace of (58).

Controls: −R for R; μ = 1 where φ(n) ≡ 2 mod 4, with the generator of positive B; i π̄_𝔭 for π̄_𝔭, as in (61) and (62),
where 8 ∤ φ(n); for the square, S_(k_e+2) for S_(k_e), and a factor −d where p ∤ d + 1.

usage: uv run --with numpy --with sympy --with cypari2 python laws/heegner10.py [--max 3000] [--phi 8] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

import heegner5
from common import isprime
from heegner3 import eta2, field, gen, roots
from heegner4 import primroot
from heegner7 import phi
from heegner9 import mu

FIELDS = (7, 11, 19, 43, 67, 163)


def lval(d, p, r, ind, e, n):
    """L(ψ χ^e, 1), χ(x) = exp(2πi ind(x)/n) on (O/𝔭)^×, 𝔭 = (p, z_d − r), with the third-cut distance"""
    z, b1, c, D = field(d)
    sq = math.sqrt(D * d * p)
    M = int(12 * sq) + 10
    sym = np.array([0] + [1 if pow(t, (d - 1) // 2, d) == 1 else -1 for t in range(1, d)])
    half_d = (d + 1) // 2                                               # z_d ≡ 1/2 mod √−d
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(4 * M / D)) + 3):
        disc = b1 * b1 * b * b - 4 * (c * b * b - M)
        if disc < 0:
            break
        a = np.arange(math.floor((-b1 * b - math.sqrt(disc)) / 2), math.ceil((-b1 * b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]                                                 # one β per ±β
        m = a * a + b1 * a * b + c * b * b
        keep = (m > 0) & (m <= M)
        a, m = a[keep], m[keep]
        t = (a + b * r) % p
        chi = np.where(t != 0, np.exp(2j * np.pi * e * ind[t] / n), 0)
        np.add.at(an, m, chi * sym[(a + b * half_d) % d] * (a + b * z))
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


def job(job):
    d, p, n = job
    es = [e for e in range(1, n) if math.gcd(e, n) == 1]
    g = primroot(p)
    ind = np.zeros(p, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i
        x = x * g % p
    r = (-roots(d, p)[0]) % p                                          # z_d ≡ r mod 𝔭
    s = (2 * r - 1) % p                                                 # √−d mod 𝔭
    P, err = 1 + 0j, 0.0
    for e in es:
        L, chk = lval(d, p, r, ind, e, n)
        P *= (d * p) ** 0.25 * L / (math.pi * eta2(d))
        err = max(err, chk / abs(L) if abs(L) > 1e-6 else chk)
    o = Counter()
    o["n"] += 1
    N = round(abs(P))
    if abs(abs(P) - N) > 0.01 or N * err > 0.01 or N > 2 ** 50:
        return d, n, o
    o["res"] += 1
    ks = [1 + e * (p - 1) // n for e in es]
    rhs = ctrl = 1
    Rs = 1
    for k in ks:
        X = heegner5.esum(d, p, s, k)
        rhs = rhs * (-pow(s, -k - 1, p) * X * X) % p                    # −(−d)^((k−1)/2) S_k², S_k² = (−d)^(−k) X²
        Rs = Rs * X * pow(s, -(k + 1) // 2, p) % p
        X2 = heegner5.esum(d, p, s, k + 2)
        ctrl = ctrl * (-pow(s, -k - 3, p) * X2 * X2) % p
    sq = N * N % p
    o["square"] += sq == rhs
    o["S(k+2)"] += sq == ctrl
    o["−d"] += sq == rhs * (-d) % p and (d + 1) % p != 0                 # −d ≡ 1 mod p at p | d + 1
    o["zero"] += N == 0
    o["p | N"] += N != 0 and N % p == 0
    z = complex(field(d)[0])
    A, B = gen(d, p, r)
    pi = A + B * z
    m = phi(n) // 2
    u = mu(d, p, A, B) if m % 2 else 1
    Y = u * P * (pi.conjugate() / math.sqrt(p)) ** m
    Nt = round(Y.real)
    o["integer"] += abs(Y - Nt) < 0.01
    o["+R"] += Nt % p == Rs
    o["−R"] += Nt % p == -Rs % p
    o["both"] += Nt % p == 0
    if m % 2:
        o["half"] += 1
        o["μ = 1"] += round((Y / u).real) % p == Rs and abs((Y / u).imag) < 0.01
    if m % 4:                                                          # i^m = 1 where 8 | φ(n)
        Yi = Y * 1j ** m
        o["iπ̄ cases"] += 1
        o["iπ̄"] += abs(Yi.imag) < 0.01 and round(Yi.real) % p == Rs
    return d, n, o


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--phi", type=int, default=8)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    tors = {d: heegner5.torsion(d) for d in FIELDS}
    jobs = [(d, p, n) for d in FIELDS for p in range(11, args.max) if isprime(p) and p != d and roots(d, p)
            for n in range(3, 129) if (p - 1) % n == 0 and ((p - 1) // n) % 2 == 0 and phi(n) <= args.phi]
    jobs.sort(key=lambda t: -t[1] * phi(t[2]))
    with multiprocessing.Pool(args.jobs, initializer=heegner5.init, initargs=(tors,)) as pool:
        parts = pool.map(job, jobs, chunksize=2)
    print(f"# split p < {args.max:,}, even characters of order n ≥ 3, φ(n) ≤ {args.phi}; "
          f"Ñ = μ(π) (π̄/√p)^(φ(n)/2) Π_e V_e, R = (√−d)^(−Σ(k_e+1)/2) Π_e T_(k_e) mod 𝔭")
    tot = Counter()
    for d in FIELDS:
        for n in sorted({x[1] for x in parts}):
            c = Counter()
            for dd, nn, o in parts:
                if (dd, nn) == (d, n):
                    c.update(o)
            if not c["n"]:
                continue
            tot.update(c)
            half = f", μ = 1 at {c['μ = 1']} of {c['half']}" if c["half"] else ""
            print(f"(63) d = {d}, n = {n}: {c['n']} p, N resolved at {c['res']}; Ñ an integer at {c['integer']}, "
                  f"≡ +R at {c['+R']}, −R at {c['−R']}, both at {c['both']}; controls iπ̄ at {c['iπ̄']} of "
                  f"{c['iπ̄ cases']}{half}; the square at {c['square']}, with S_(k_e+2) at {c['S(k+2)']}, −d at "
                  f"{c['−d']}; N = 0 at {c['zero']}, p | N at {c['p | N']}")
    print(f"(63) in all: Ñ an integer at {tot['integer']} of {tot['res']} (d, p, n), ≡ +R at {tot['+R']}, −R at "
          f"{tot['−R']}, both at {tot['both']}; controls iπ̄ at {tot['iπ̄']} of {tot['iπ̄ cases']}, μ = 1 at "
          f"{tot['μ = 1']} of {tot['half']}; the square at {tot['square']}, S_(k+2) at {tot['S(k+2)']}, −d at "
          f"{tot['−d']}; N = 0 at {tot['zero']}, p | N at {tot['p | N']}")

if __name__ == "__main__":
    main()
