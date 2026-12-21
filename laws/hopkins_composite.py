"""Laws 226 and 227: Hopkins's sum at a conductor of two primes.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, z = (1 + √−d)/2. Let p ≡ 3 and q ≡ 1 mod 4 be primes split in K, N = pq,
𝔭 = (p, z − r_p) and 𝔮 = (q, z − r_q), s_p = 2r_p − 1 ≡ √−d mod 𝔭 and s_q likewise. φ((β)) = (β/𝔭)(β/𝔮) β is a Hecke
character of conductor 𝔭𝔮, as (−1/𝔭𝔮) = −1. Let t be odd with t ≡ s_p mod p and t ≡ s_q mod q, τ = (−t + √−d)/(2N), and
θ_Q(τ) = Σ e(τ Q(x, y)) over the classes Q of discriminant −N. Then

    (226) L(φ, 1) = π/√N · conj(Σ_Q θ_Q(τ)),    |θ_Q(τ)| = c(Λ_Q) N^¼ |η(z)|²

with c of (215) on the class of Λ_Q = Z² + τ M_Q Z², the ratios real, θ_Q(τ) = 0 exactly where Λ_Q ≅ O_K², and, where
2 is inert, the zeros counted by the ternary of (215) at N with the factor ¼. Let A = [p, p, (p + q)/4], π_𝔭 = u + vz a
generator of 𝔭 and π̄_𝔭 its conjugate. Then

    (227) θ_A(τ) = (π̄_𝔭/𝔮) θ_Q₀(τ) at d = 7

and where 2 is inert, c(Λ_Q₀) = 0 exactly where π_𝔭π_𝔮 ≡ ±1 mod 2, c(Λ_A) = 0 exactly where π_𝔭π̄_𝔮 ≡ ±1 mod 2, both
are c₂ otherwise, and where both are nonzero θ_A(τ) = (π̄_𝔭/𝔮) θ_Q₀(τ), with −1 more where p = x² + dy².

So U(N) = N^¼ |L(φ, 1)|/(π |η(z)|²) is even, 4 | U(N) exactly where (π_𝔭/𝔮) = 1 at d = 7, and U(N) ≡ c(Λ_Q₀) + c(Λ_A)
mod 4 where 2 is inert: at d = 11, 19, 67, U(N) ≡ 2 mod 4 exactly where neither p nor q is x² + dy².

Controls: L against the theta sum without the conjugate; the zeros with ½ for ¼; (π_𝔭/𝔮) for (π̄_𝔭/𝔮); at the inert d,
the sign without its factor at p = x² + dy². The counts for (227) are split at N = 8,000, below which it was fit.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_composite.py [--max 60000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

import hopkins_gross
from common import isprime
from heegner3 import eta2, field, gen, roots
from hopkins_dp import char0, theta
from hopkins_signs import forms

FIELDS = (7, 11, 19, 43, 67, 163)
FIT = 8000
C2 = {11: 2, 19: 2, 43: 4, 67: 6, 163: 20}


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def lval(d, p, q, rp, rq):
    """L(φ, 1) for φ((β)) = (β/𝔭)(β/𝔮) β, from two cuts of the functional equation"""
    z, b1, c, D = field(d)
    sq = math.sqrt(D * p * q)
    M = int(12 * sq) + 10
    lp = np.array([leg(x, p) for x in range(p)])
    lq = np.array([leg(x, q) for x in range(q)])
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(4 * M / D)) + 3):
        disc = b1 * b1 * b * b - 4 * (c * b * b - M)
        if disc < 0:
            break
        a = np.arange(math.floor((-b1 * b - math.sqrt(disc)) / 2), math.ceil((-b1 * b + math.sqrt(disc)) / 2) + 1)
        if b == 0:
            a = a[a > 0]
        m = a * a + b1 * a * b + c * b * b
        keep = (m > 0) & (m <= M)
        a, m = a[keep], m[keep]
        np.add.at(an, m, lp[(a + b * rp) % p] * lq[(a + b * rq) % q] * (a + b * z))
    nn = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / nn * np.exp(-2 * np.pi * nn * x / sq)),
                np.sum(np.conj(an) / nn * np.exp(-2 * np.pi * nn / (x * sq))))
    a1, c1 = half(1.0)
    a2, c2 = half(1.25)
    w = (a1 - a2) / (c2 - c1)
    return a1 + w * c1


def job(args):
    d, p, q = args
    try:
        import cypari2
        pari = cypari2.Pari()
        pari.allocatemem(400 * 10**6, silent=True)
        rp, rq = (-roots(d, p)[0]) % p, (-roots(d, q)[0]) % q
        N = p * q
        t = next(x for x in range(1, 2 * N, 2) if x % p == (2 * rp - 1) % p and x % q == (2 * rq - 1) % q)
        assert (t * t + d) % (4 * N) == 0
        tau = (-t + 1j * math.sqrt(d)) / (2 * N)
        fs = forms(-N)
        h = len(fs)
        th = {f: theta(f, tau, N) for f in fs}
        unit = N ** 0.25 * eta2(d)
        S = sum(th.values())
        L = lval(d, p, q, rp, rq)
        o = Counter(cases=1, classes=h)
        o["L"] += abs(L - math.pi * S.conjugate() / math.sqrt(N)) < 1e-6 * max(1, abs(L))
        o["L control"] += abs(L - math.pi * S / math.sqrt(N)) < 1e-6 * max(1, abs(L))
        o["char 0"] += sum(char0(f, tau) for f in fs)
        cs = {f: abs(th[f]) / unit for f in fs}
        labels = [(hopkins_gross.label(pari, f, tau), cs[f]) for f in fs]
        nz = [f for f in fs if cs[f] > 1e-6]
        o["nonzero"] += len(nz)
        o["real"] += sum(abs((th[f] / th[nz[0]]).imag) < 1e-6 for f in nz)
        U = abs(S) / unit
        o["U integer"] += abs(U - round(U)) < 1e-6
        U = round(U)
        o["U even"] += U % 2 == 0
        if d != 7:
            z, r3 = sum(cs[f] < 1e-6 for f in fs), hopkins_gross.ternary(d, N)
            o["zeros"] += 4 * z == r3
            o["zeros control"] += 2 * z == r3
        Af = pari.qfbred(pari.Qfb(p, p, (p + q) // 4))
        A = (int(Af[0]), int(Af[1]), int(Af[2]))
        A = A if A in th else (A[0], -A[1], A[2])
        Q0 = fs[0]
        up, vp = gen(d, p, rp)
        uq, vq = gen(d, q, rq)
        bar = leg(up + vp * (1 - rq), q)
        res = leg(up + vp * rq, q)
        part = "fit" if N < FIT else "held out"
        if d == 7:
            o[f"{part} (227)"] += abs(th[A] - bar * th[Q0]) < 1e-6 * abs(th[Q0])
            o[f"{part} (227) control"] += abs(th[A] - res * th[Q0]) < 1e-6 * abs(th[Q0])
            o[f"{part} n"] += 1
            o["4 | U iff (π_𝔭/𝔮) = 1"] += (U % 4 == 0) == (res == 1)
        else:
            def unit2(u, v):
                return v % 2 == 0
            ppq = (up * uq - ((d + 1) // 4) * vp * vq, up * vq + vp * uq + vp * vq)
            ppqb = (up * (uq + vq) - ((d + 1) // 4) * vp * (-vq), up * (-vq) + vp * (uq + vq) - vp * vq)
            c0, cA = round(cs[Q0]), round(cs[A])
            o["c(Q0) = 0 iff π_𝔭π_𝔮 ≡ ±1"] += (c0 == 0) == unit2(*ppq)
            o["c(A) = 0 iff π_𝔭π̄_𝔮 ≡ ±1"] += (cA == 0) == unit2(*ppqb)
            o["c(Q0), c(A) in {0, c₂}"] += c0 in (0, C2[d]) and cA in (0, C2[d])
            o["U ≡ c(Q0) + c(A) mod 4"] += (U - c0 - cA) % 4 == 0
            if d in (11, 19, 67):
                o["U ≡ 2 mod 4 rule"] += (U % 4 == 2) == (vp % 2 == 1 and vq % 2 == 1)
            if c0 and cA:
                sg = bar * (-1 if vp % 2 == 0 else 1)
                o[f"{part} n"] += 1
                o[f"{part} (227)"] += abs(th[A] - sg * th[Q0]) < 1e-6 * abs(th[Q0])
                o[f"{part} (227) control"] += abs(th[A] - bar * th[Q0]) < 1e-6 * abs(th[Q0])
        return d, o, labels
    except Exception as ex:
        raise RuntimeError(f"{d} {p} {q} {ex!r}") from None


def reference(args):
    d, p, z, r, r0, out = hopkins_gross.job(args)
    return d, [(lab, v) for lab, v, _ in out]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=60000)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()

    def split(p, d):
        return isprime(p) and p != d and p > 3 and pow(-d % p, (p - 1) // 2, p) == 1
    tasks = sorted(((d, p, q) for d in FIELDS for p in range(7, args.max // 5 + 1) if p % 4 == 3 and split(p, d)
                    for q in range(5, args.max // p + 1) if q % 4 == 1 and split(q, d) and p * q < args.max),
                   key=lambda x: -x[1] * x[2])
    rtasks = [(d, p, False) for d in FIELDS for p in range(5, 800) if p % 4 == 3 and split(p, d)]
    ref = {d: {} for d in FIELDS}
    tot = {d: Counter() for d in FIELDS}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, out in pool.imap_unordered(reference, rtasks):
            for lab, v in out:
                ref[d].setdefault(lab, set()).add(round(v, 6))
        for d, o, labels in pool.imap_unordered(job, tasks):
            tot[d].update(o)
            for lab, v in labels:
                tot[d]["known label"] += lab in ref[d]
                tot[d]["c of the label"] += lab in ref[d] and ref[d][lab] == {round(v, 6)}
                tot[d]["zero iff O_K²"] += (v < 1e-6) == (ref[d].get(lab) == {0.0})
    print(f"# N = pq below {args.max:,}, p ≡ 3 and q ≡ 1 mod 4 split in Q(√−d); classes of discriminant −N at "
          "τ = (−t + √−d)/(2N)")
    for d in FIELDS:
        c = tot[d]
        line = (f"(226) d = {d}: {c['cases']} cases, {c['classes']} classes; L(φ, 1) = π conj(Σ θ_Q)/√N at {c['L']}, "
                f"without conj (control) at {c['L control']}; characteristic 0 at {c['char 0']}; labels known at "
                f"{c['known label']}, |θ_Q| = c of the label at {c['c of the label']}, θ_Q = 0 iff Λ_Q ≅ O_K² at "
                f"{c['zero iff O_K²']}; ratios real at {c['real']} of {c['nonzero']} nonzero; U an integer at "
                f"{c['U integer']}, even at {c['U even']}")
        if d != 7:
            line += f"; zeros = r(N)/4 at {c['zeros']}, r(N)/2 (control) at {c['zeros control']}"
        print(line)
        fit = f"{c['fit (227)']} of {c['fit n']} below {FIT:,}, {c['held out (227)']} of {c['held out n']} above"
        ctl = c["fit (227) control"] + c["held out (227) control"]
        if d == 7:
            print(f"(227) d = 7: θ_A = (π̄_𝔭/𝔮) θ_Q0 at {fit}; (π_𝔭/𝔮) (control) at {ctl}; "
                  f"4 | U iff (π_𝔭/𝔮) = 1 at {c['4 | U iff (π_𝔭/𝔮) = 1']}")
        else:
            extra = f"; U ≡ 2 mod 4 iff neither p nor q is x² + dy² at {c['U ≡ 2 mod 4 rule']}" if d in (11, 19, 67) \
                else ""
            print(f"(227) d = {d}: c(Q0) = 0 iff π_𝔭π_𝔮 ≡ ±1 mod 2 at {c['c(Q0) = 0 iff π_𝔭π_𝔮 ≡ ±1']}, c(A) = 0 iff "
                  f"π_𝔭π̄_𝔮 ≡ ±1 at {c['c(A) = 0 iff π_𝔭π̄_𝔮 ≡ ±1']}, both in {{0, c₂}} at "
                  f"{c['c(Q0), c(A) in {0, c₂}']}; the sign at {fit}, without the factor at p = x² + dy² (control) "
                  f"at {ctl}; U ≡ c(Q0) + c(A) mod 4 at {c['U ≡ c(Q0) + c(A) mod 4']}{extra}")


if __name__ == "__main__":
    main()
