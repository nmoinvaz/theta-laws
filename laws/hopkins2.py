"""Law 55: Hopkins's character over Q(√−2), mod p, with its sign.

Let p ≡ 3 mod 8 be prime, so that p splits in K = Q(√−2), 𝔭 = (A + B√−2) a prime over p, and φ((β)) = (β/𝔭) β, of
conductor 𝔭. Let E be y² = x³ + x² − 3x + 1, the minimal model of y² = x³ + 4x² + 2x, of conductor 256 with CM by
Z[√−2], and e_k = Σ' λ^(−k) over its period lattice, c₄ = 160, c₆ = −1792. With k = (p + 1)/2,

    n(p) = p^¼ |L(φ, 1)| / (√2 π |η(√−2)|²)

is an odd integer. Let n* = ±n(p) ≡ 1 mod 4 and s ≡ √−2 mod 𝔭, so A + Bs ≡ 0. Then

    (55) 2n* ≡ −χ₋₄(A) χ₋₈(B) s^(−k/2) e_k   (mod 𝔭)

with χ₋₄(A) = (−1)^((A−1)/2) and χ₋₈(B) = 1 at B ≡ 1, 3 mod 8 and −1 at B ≡ 5, 7; A and B are odd, and the sign
does not depend on the choice of ±(A + B√−2). |L(φ, 1)|² is L(1) of the twist E_γ of E over K by γ = ±√−2 π_𝔭 of
conductor 𝔭², and with --sha the script checks, by PARI, that its analytic Ш is n(p)².

Controls: without χ₋₄(A), without χ₋₈(B), n for n*, and e_(k−2) or e_(k+2) for e_k.

usage: uv run --with numpy [--with cypari2] python laws/hopkins2.py [--max 20000] [--jobs 4] [--sha 0]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import numpy as np

from common import isprime, legendre
from heegner import eis

C4, C6 = 160, -1792


def eta2():
    """|η(√−2)|²"""
    q = math.exp(-2 * math.pi * math.sqrt(2))
    e = cmath.exp(-2 * math.pi * math.sqrt(2) / 24)
    for n in range(1, 40):
        e *= 1 - q ** n
    return abs(e) ** 2


def lval(p, r):
    """L(φ, 1) for φ((β)) = (β/𝔭) β, 𝔭 = (p, √−2 − r), of conductor 8p and weight 2"""
    sq = math.sqrt(8 * p)
    M = int(12 * sq) + 10
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(M / 2)) + 2):
        rem = M - 2 * b * b                                             # a² + 2b² ≤ M
        if rem < 0:
            break
        a = np.arange(-math.isqrt(rem), math.isqrt(rem) + 1)
        if b == 0:
            a = a[a > 0]                                                 # one β per ±β
        n = a * a + 2 * b * b
        keep = (n > 0) & (n <= M)
        a, n = a[keep], n[keep]
        chi = np.array([legendre(int(t), p) for t in (a + b * r) % p])
        np.add.at(an, n, chi * (a + 1j * b * math.sqrt(2)))
    n = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / n * np.exp(-2 * np.pi * n * x / sq)),
                np.sum(np.conj(an) / n * np.exp(-2 * np.pi * n / (x * sq))))
    a1, b1 = half(1.0)
    a2, b2 = half(1.25)
    w = (a1 - a2) / (b2 - b1)                                           # the root number, from two cuts
    a3, b3 = half(0.8)
    return a1 + w * b1, abs(a3 + w * b3 - a1 - w * b1)


def gen(p, r):
    """(A, B) with A² + 2B² = p and A + B r ≡ 0 mod p"""
    for b in range(1, math.isqrt(p // 2) + 1):
        rem = p - 2 * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            for A, B in ((a, b), (-a, b)):
                if (A + B * r) % p == 0:
                    return A, B


def chi4(a):
    return 1 if a % 4 == 1 else -1


def chi8(b):
    return 1 if b % 8 in (1, 3) else -1


def tally(p):
    c = Counter()
    k = (p + 1) // 2
    e0, em, ep = eis(p, k, C4, C6), eis(p, k - 2, C4, C6), eis(p, k + 2, C4, C6)
    for r in (x for x in range(p) if (x * x + 2) % p == 0):            # 𝔭 and 𝔭̄
        L, chk = lval(p, r)
        nf = p ** 0.25 * abs(L) / (math.sqrt(2) * math.pi * eta2())
        n = round(nf)
        c["err"] = max(c["err"], abs(nf - n), chk)
        c["odd"] += n % 2
        ns = n if n % 4 == 1 else -n
        A, B = gen(p, r)
        si = pow(r, -(k // 2), p)
        law = lambda m, sg, e: 2 * m % p == sg * si * e % p             # noqa: E731
        c["n"] += 1
        c["law"] += law(ns, -chi4(A) * chi8(B), e0)
        c["no χ4"] += law(ns, -chi8(B), e0)
        c["no χ8"] += law(ns, -chi4(A), e0)
        c["n for n*"] += law(n, -chi4(A) * chi8(B), e0)
        c["e(k−2)"] += law(ns, -chi4(A) * chi8(B), em)
        c["e(k+2)"] += law(ns, -chi4(A) * chi8(B), ep)
        c["N", n] += 1
    c["primes"] += 1
    return c


def sha(top):
    """n(p)² against the analytic Ш of the twist of conductor 𝔭², by PARI"""
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9, silent=True)
    pari("K = nfinit(t^2 + 2)")
    ok = cnt = 0
    for p in (q for q in range(11, top, 8) if isprime(q)):
        r = next(x for x in range(p) if (x * x + 2) % p == 0)
        n = round(p ** 0.25 * abs(lval(p, r)[0]) / (math.sqrt(2) * math.pi * eta2()))
        A, B = gen(p, r)
        for sg in (1, -1):
            try:
                pari(f"g = Mod({sg}*t*({A} + {B}*t), t^2 + 2); "
                     f"E = ellinit([0, 0, 0, -27*{C4}*g^2, -54*{C6}*g^3], K); gr = ellglobalred(E)")
                if int(pari("idealnorm(K, gr[1])")) != p * p:
                    continue
                S = float(pari("lfun(lfuncreate(E), 1) / ellbsd(E)"))
            except cypari2.PariError:
                continue
            cnt += 1
            ok += abs(S - n * n) < 1e-6
    return ok, cnt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--sha", type=int, default=0)
    args = ap.parse_args()
    ps = [p for p in range(11, args.max, 8) if isprime(p)][::-1]
    with multiprocessing.Pool(args.jobs) as pool:
        parts = pool.map(tally, ps, chunksize=1)
    err = max(x["err"] for x in parts)
    c = sum(parts, Counter())
    n = c["n"]
    top = max(k[1] for k in c if isinstance(k, tuple) and k[0] == "N")
    print(f"# primes p ≡ 3 mod 8 below {args.max:,}, at both primes over p; n(p) within {err:.1e} of an integer, "
          f"odd at {c['odd']} of {n}, largest {top}")
    print(f"(55) {c['primes']} p: 2n* ≡ −χ₋₄(A) χ₋₈(B) s^(−k/2) e_k at {c['law']} of {n} (p, 𝔭); without χ₋₄(A) "
          f"(control) at {c['no χ4']}; without χ₋₈(B) (control) at {c['no χ8']}; n for n* (control) at "
          f"{c['n for n*']}; e_(k−2) (control) at {c['e(k−2)']}; e_(k+2) (control) at {c['e(k+2)']}")
    if args.sha:
        ok, k = sha(args.sha)
        print(f"(55) the analytic Ш of the twist of E over Q(√−2) of conductor 𝔭² is n(p)² at {ok} of {k} p "
              f"below {args.sha:,}, by PARI")


if __name__ == "__main__":
    main()
