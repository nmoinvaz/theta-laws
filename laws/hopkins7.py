"""Law 52: Hopkins's signed class numbers over Q(√−7), mod p, as Eisenstein values of 49a1.

Let p ≡ 3 mod 4 be prime with (p/7) = 1, 𝔭 a prime of K = Q(√−7) over p, and φ((α)) = (α/𝔭) α, Hopkins's character
of conductor 𝔭. With Ω as in RVZ's formula of (17),

    H(p) = (7p)^¼ |L(φ, 1)| / (π Ω)

is an odd integer. It is |h^ε(−p)| in Hopkins's Corollary 3.9, a sum of ±1 over the classes of discriminant −p.
|L(φ, 1)|² is L(1) of the twist of 49a1 over K by the γ = ±√−7·π_𝔭 ≡ 1 mod 4, for π_𝔭 a generator of 𝔭, so H(p)²
is its analytic Ш.
Let H* = ±H(p) ≡ 1 mod 4, m = (p − 3)/4, s ≡ √−7 mod 𝔭, λ = (1 + s)/2, and e_j = Σ' ω^(−j) over the period lattice
of y² + xy = x³ − x² − 2x − 1, so e₄ = c₄/720 and e₆ = c₆/30240 with c₄ = 105, c₆ = 1323. Then

    (52) H* ≡ (λ/𝔭) s^(−(m+1)) e_(2m+2)   (mod 𝔭)

with (λ/𝔭) = λ^((p−1)/2) = ±1. The line holds at 𝔭 and at 𝔭̄. As |H| < p/2, it gives H(p), as h(−p) ≡ −2 B_((p+1)/2)
gives the class number.

The script computes L(φ, 1) from the approximate functional equation, with numpy, and e_j mod p from the Laurent
series of ℘, at every such prime below --max. With --sha it checks, by PARI, L(1) and the analytic Ш of the twist over
K at the primes below that bound.

The script also compares H(p) with Hopkins's Table 1, for p < 200.

Controls: λ̄ for λ, without (λ/𝔭), H for H*, and e_(2m) or e_(2m+4) for e_(2m+2).

usage: uv run --with numpy [--with cypari2] python laws/hopkins7.py [--max 20000] [--jobs 4] [--sha 0]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime

S7 = math.sqrt(7)
C4, C6 = 105, 1323
OMEGA = math.gamma(1 / 7) * math.gamma(2 / 7) * math.gamma(4 / 7) / (4 * math.pi ** 2)
HOPKINS = {11: -1, 23: -1, 43: 1, 67: -1, 71: -3, 79: -1, 107: -3, 127: 1, 151: -1, 163: 1, 179: -3, 191: -5}  # Table 1


def lval(p, r):
    """L(φ, 1) for φ((α)) = (α/𝔭) α, 𝔭 = (p, ω − r), ω = (1 + √−7)/2, of conductor 7p and weight 2"""
    sq = math.sqrt(7 * p)
    M = int(12 * sq) + 10
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(4 * M / 7)) + 2):
        disc = 4 * M - 7 * b * b                                        # a² + ab + 2b² ≤ M
        if disc < 0:
            break
        a = np.arange(math.floor((-b - math.sqrt(disc)) / 2), math.ceil((-b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]                                                 # one α per ±α
        n = a * a + a * b + 2 * b * b
        keep = (n > 0) & (n <= M)
        a, n = a[keep], n[keep]
        chi = np.array([0 if t == 0 else (1 if pow(int(t), (p - 1) // 2, p) == 1 else -1) for t in (a + b * r) % p])
        np.add.at(an, n, chi * (a + b / 2 + 1j * b * S7 / 2))
    n = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / n * np.exp(-2 * np.pi * n * x / sq)),
                np.sum(np.conj(an) / n * np.exp(-2 * np.pi * n / (x * sq))))
    a1, b1 = half(1.0)
    a2, b2 = half(1.25)
    w = (a1 - a2) / (b2 - b1)                                           # the root number, from two cuts
    return a1 + w * b1


def eis(p, j):
    """e_j mod p from ℘ = z⁻² + Σ c_n z^(2n), c₁ = g₂/20, c₂ = g₃/28, e_(2n+2) = c_n/(2n + 1)"""
    n0 = j // 2 - 1
    inv = lambda x: pow(int(x) % p, -1, p)                              # noqa: E731
    c = np.zeros(max(n0, 2) + 1, dtype=np.int64)
    c[1] = C4 * inv(12 * 20) % p
    c[2] = C6 * inv(216 * 28) % p
    for k in range(3, n0 + 1):
        c[k] = 3 * int(np.dot(c[1:k - 1], c[k - 2:0:-1]) % p) * inv((2 * k + 3) * (k - 2)) % p
    return int(c[n0]) * inv(2 * n0 + 1) % p


def tally(p):
    """the counters of main at one prime p"""
    c = Counter()
    m = (p - 3) // 4
    e0, em, ep = eis(p, 2 * m + 2), eis(p, 2 * m), eis(p, 2 * m + 4)
    for r in (x for x in range(p) if (x * x - x + 2) % p == 0):          # 𝔭 and 𝔭̄
        L = lval(p, r)
        Hf = (7 * p) ** 0.25 * abs(L) / (math.pi * OMEGA)
        H = round(Hf)
        c["err"] = max(c["err"], abs(Hf - H))
        c["odd"] += H % 2
        Hs = H if H % 4 == 1 else -H
        s = (2 * r - 1) % p
        lam, lamb = (1 + s) * pow(2, -1, p) % p, (1 - s) * pow(2, -1, p) % p
        si = pow(s, -(m + 1), p)
        law = lambda h, la, e: h % p == pow(la, (p - 1) // 2, p) * si * e % p  # noqa: E731
        c["n"] += 1
        c["law"] += law(Hs, lam, e0)
        c["λ̄"] += law(Hs, lamb, e0)
        c["no λ"] += Hs % p == si * e0 % p
        c["H"] += law(H, lam, e0)
        c["e(2m)"] += law(Hs, lam, em)
        c["e(2m+4)"] += law(Hs, lam, ep)
        c["H", H] += 1
        if p in HOPKINS:
            c["table"] += 1
            c["table ok"] += H == abs(HOPKINS[p])
    c["primes"] += 1
    return c


def sha(top):
    """L(1) and the analytic Ш of the twist of 49a1 over K by γ ≡ 1 mod 4, against H(p), by PARI"""
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9, silent=True)
    pari("K = nfinit(t^2 + 7)")
    ok, n = 0, 0
    for p in range(11, top, 4):
        if not isprime(p) or p % 7 not in (1, 2, 4):
            continue
        r = next(x for x in range(p) if (x * x - x + 2) % p == 0)
        H = round((7 * p) ** 0.25 * abs(lval(p, r)) / (math.pi * OMEGA))
        A = next(a for a in range(0, math.isqrt(p) + 1, 2)
                 if (p - a * a) % 7 == 0 and math.isqrt((p - a * a) // 7) ** 2 == (p - a * a) // 7)
        B = math.isqrt((p - A * A) // 7)                                # p = A² + 7B², A even, B odd
        # γ = ±√−7 (A + B√−7) = ±(A t − 7B), the sign with γ ≡ 1 mod 4 at both primes over 2
        cands = [f"{sg}*({A}*t - {7 * B})" for sg in (1, -1)]
        val = lambda x, i: int(pari(f"nfeltval(K, {x} - 1, idealprimedec(K, 2)[{i}])"))  # noqa: E731
        g = next(x for x in cands if val(x, 1) >= 2 and val(x, 2) >= 2)
        try:
            pari(f"d = Mod({g}, t^2 + 7); E = ellinit([0, 0, 0, -27*{C4}*d^2, -54*{C6}*d^3], K)")
            L1 = float(pari("lfun(lfuncreate(E), 1)"))
            S = float(pari(f"{L1} / ellbsd(E)"))
        except cypari2.PariError:
            continue
        n += 1
        ok += abs(S - H * H) < 1e-6
    return ok, n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--sha", type=int, default=0)
    args = ap.parse_args()
    ps = [p for p in range(11, args.max, 4) if isprime(p) and p % 7 in (1, 2, 4)][::-1]
    with multiprocessing.Pool(args.jobs) as pool:
        parts = pool.map(tally, ps, chunksize=1)
    err = max(x["err"] for x in parts)
    c = sum(parts, Counter())
    n = c["n"]
    top = max(k[1] for k in c if isinstance(k, tuple) and k[0] == "H")
    print(f"# primes p ≡ 3 mod 4 with (p/7) = 1 below {args.max:,}, at both primes over p; H(p) within {err:.1e} "
          f"of an integer, odd at {c['odd']} of {n}, largest {top}")
    print(f"(52) {c['primes']} p: H* ≡ (λ/𝔭) s^(−(m+1)) e_(2m+2) at {c['law']} of {n} (p, 𝔭); λ̄ for λ (control) at "
          f"{c['λ̄']}; without (λ/𝔭) (control) at {c['no λ']}; H for H* (control) at {c['H']}; e_(2m) (control) at "
          f"{c['e(2m)']}; e_(2m+4) (control) at {c['e(2m+4)']}")
    print(f"(52) H(p) = |h^ε(−p)| of Hopkins's Table 1 at {c['table ok']} of {c['table']} (p, 𝔭)")
    if args.sha:
        ok, k = sha(args.sha)
        print(f"(52) the analytic Ш of the twist of 49a1 over Q(√−7) by γ ≡ 1 mod 4 is H(p)² at {ok} of {k} p below "
              f"{args.sha:,}, by PARI")


if __name__ == "__main__":
    main()
