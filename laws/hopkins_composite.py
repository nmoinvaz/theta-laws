"""Laws 226 to 228 and 230: Hopkins's sum at a conductor of two primes.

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

With k = (p + 1)/2, E and its period lattice Λ = Ω O_K as in (53), and e_k(𝔮) = Σ'_{λ ∈ Λ} (λ/Ω / 𝔮) λ^(−k),

    (228) U(N)² ≡ (π_𝔭/𝔮) (−d)^(−k/2) π_𝔮^k e_k(𝔮)² mod 𝔭,

the twin of (53). Mod p, π_𝔮^k e_k(𝔮) = 2T/(k − 1)!, T = Σ_{a ≤ (q−1)/2} (a/q) ℘^(k−2)(aP), for P of order q on the
line where Frobenius acts as π_𝔭 mod 𝔮. The check skips the cases where π_𝔭 ≡ ±π̄_𝔭 mod 𝔮, where Frobenius does not
tell the two lines apart, and those with q above --qmax.

Mod 𝔮 the weight k′ = (q + 1)/2 is odd. Let π*_𝔭 = u + vz be the generator of 𝔭 with u ≡ 1 mod 4 at d = 7, and
where 2 is inert with v ≡ 1 mod 4, or u ≡ 1 mod 4 where v is even, and e_k′(𝔭) = Σ'_{λ ∈ Λ} (λ/Ω / 𝔭) λ^(−k′). Then

    (230) U(N)² ≡ (−d)^((q−1)/4) π*_𝔭/√−d · e_k′(𝔭)² mod 𝔮,

computed in the same way on E mod q at the 𝔭-torsion, for p up to --pmax. With it holds (ψ(𝔮)/𝔭) = (ψ(𝔭)/𝔮)(√−d/𝔮)
for ψ(𝔭) and ψ(𝔮), the generators of trace a_p and a_q.

Controls: L against the theta sum without the conjugate; the zeros with ½ for ¼; (π_𝔭/𝔮) for (π̄_𝔭/𝔮); at the inert d,
the sign without its factor at p = x² + dy²; π̄_𝔮 for π_𝔮 in (228); π̄*_𝔭 for π*_𝔭, and ψ(𝔭), in (230). The counts for
(227) are split at N = 8,000, below which it was fit, those for (228) at p < 400 and q ≤ 53, and those for (230) at
p < 1,000 and q < 600.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_composite.py [--max 60000] [--qmax 400]
       [--pmax 400] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

import hopkins_gross
from common import isprime
from heegner import CURVES
from heegner3 import ap, eta2, field, gen, roots
from hopkins_dp import char0, theta
from hopkins_signs import forms

FIELDS = (7, 11, 19, 43, 67, 163)
FIT = 8000
C2 = {11: 2, 19: 2, 43: 4, 67: 6, 163: 20}


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def pderiv(p, g2, g3, m):
    """A with ℘^(2m) = A(℘) mod p, low to high"""
    F = np.array([-g3 % p, -g2 % p, 0, 4], dtype=np.int64)                # ℘'² = F(℘)
    F1 = np.array([-g2 * pow(2, -1, p) % p, 0, 6], dtype=np.int64)       # ℘'' = F'(℘)/2
    A = np.array([0, 1], dtype=np.int64)
    for _ in range(m):
        A1 = np.arange(1, len(A)) * A[1:] % p
        A2 = np.arange(1, len(A1)) * A1[1:] % p if len(A1) > 1 else np.zeros(1, dtype=np.int64)
        t, u = np.convolve(A2, F) % p, np.convolve(A1, F1) % p
        n = max(len(t), len(u))
        A = (np.pad(t, (0, n - len(t))) + np.pad(u, (0, n - len(u)))) % p
    return [int(x) for x in A]


def esq(pari, d, p, q, rq, up, vp):
    """(2T/(k − 1)!)² mod p, or None where π_𝔭 ≡ ±π̄_𝔭 mod 𝔮"""
    _, c4, c6 = CURVES[d]
    g2, g3 = c4 * pow(12, -1, p) % p, c6 * pow(216, -1, p) % p
    E = pari.ellinit([0, 0, 0, -g2 * pow(4, -1, p) % p, -g3 * pow(4, -1, p) % p], p)
    al, alb = (up + vp * rq) % q, (up + vp * (1 - rq)) % q
    if al in (alb, (-alb) % q):
        return None
    psi = pari.elldivpol(E, q)
    nx = pari.ellxn(E, al)
    G = pari.gcd(psi, pari.lift(pari.Mod(pari("'x"), psi) ** p * nx[1] - nx[0]))
    assert int(pari.poldegree(G)) == (q - 1) // 2
    w = pari.ffgen(pari.factor(G)[0][0], "w")                          # x(P)
    k = (p + 1) // 2
    A = pari.Pol([pari.Mod(c, p) for c in reversed(pderiv(p, g2, g3, (k - 2) // 2))], "x")
    T = 0
    for a in range(1, (q - 1) // 2 + 1):
        na = pari.ellxn(E, a)
        T += leg(a, q) * pari.subst(A, "x", pari.subst(na[0], "x", w) / pari.subst(na[1], "x", w))
    T2 = pari("e -> e.pol")(T * T)
    assert T2 == 0 or int(pari.poldegree(T2)) == 0
    return 4 * int(pari.lift(pari.polcoef(T2, 0))) * pow(math.factorial(k - 1) % p, -2, p) % p


def esq_odd(pari, d, p, q, rp, uq, vq):
    """(π_𝔭^k′ e_k′(𝔭))² mod q, k′ = (q + 1)/2, from the 𝔭-torsion of E mod q; None where π_𝔮 ≡ ±π̄_𝔮 mod 𝔭"""
    _, c4, c6 = CURVES[d]
    g2, g3 = c4 * pow(12, -1, q) % q, c6 * pow(216, -1, q) % q
    a4, a6 = -g2 * pow(4, -1, q) % q, -g3 * pow(4, -1, q) % q
    E = pari.ellinit([0, 0, 0, a4, a6], q)
    al, alb = (uq + vq * rp) % p, (uq + vq * (1 - rp)) % p
    if al in (alb, (-alb) % p):
        return None
    psi = pari.elldivpol(E, p)
    nx = pari.ellxn(E, min(al, p - al))
    G = pari.gcd(psi, pari.lift(pari.Mod(pari("'x"), psi) ** q * nx[1] - nx[0]))
    assert int(pari.poldegree(G)) == (p - 1) // 2
    k = (q + 1) // 2
    A = pderiv(q, g2, g3, (k - 3) // 2)
    R = pari.Pol([pari.Mod(i * c, q) for i, c in reversed(list(enumerate(A)))][:-1], "x") % G   # ℘^(k′−2) = ℘′ R(℘)
    w = pari.ffgen(pari.factor(G)[0][0], "w")
    fw = w ** 3 + a4 * w + a6
    if pari.issquare(fw):
        x, y = w, pari.sqrt(fw)
    else:
        y, m = pari.ffextend(w, pari("'Y^2") - fw, "v")
        x = pari.ffmap(m, w)
    Ex = pari.ellinit([0, 0, 0, a4, a6], x)
    P = Q = [x, y]
    T = 0
    for a in range(1, (p - 1) // 2 + 1):
        T += leg(a, p) * 4 * Q[1] * pari.subst(R, "x", Q[0])                # ℘′ = 2Y, and a, −a both count
        Q = pari.elladd(Ex, Q, P)
    T2 = pari("e -> e.pol")(T * T)
    assert T2 == 0 or int(pari.poldegree(T2)) == 0
    return int(pari.lift(pari.polcoef(T2, 0))) * pow(math.factorial(k - 1) % q, -2, q) % q if T2 != 0 else 0


def star(d, u, v):
    """±(u, v) with u ≡ 1 mod 4 at d = 7; where 2 is inert, v ≡ 1 mod 4, or u ≡ 1 mod 4 where v is even"""
    w = u if d == 7 or v % 2 == 0 else v
    return (u, v) if w % 4 == 1 else (-u, -v)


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
    d, p, q, qmax, pmax = args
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
        if q <= qmax:
            e2 = esq(pari, d, p, q, rq, up, vp)
            if e2 is None:
                o["(228) skipped"] += 1
            else:
                k = (p + 1) // 2
                part8 = "fit" if p < 400 and q <= 53 else "held out"
                base = res * pow(-d % p, -(k // 2), p) * e2 % p
                o[f"{part8} (228) n"] += 1
                o[f"{part8} (228)"] += U * U % p == base * pow(uq + vq * rp, -k, p) % p
                o["(228) control"] += U != 0 and U * U % p == base * pow(uq + vq * (1 - rp), -k, p) % p
                o["(228) zeros"] += U == 0
        if 2 * up + vp != ap(d, p):
            up, vp = -up, -vp
        if 2 * uq + vq != ap(d, q):
            uq, vq = -uq, -vq
        sq = (2 * rq - 1) % q
        o["reciprocity"] += leg(uq + vq * rp, p) == leg(up + vp * rq, q) * leg(sq, q)
        if p <= pmax:
            e2 = esq_odd(pari, d, p, q, rp, uq, vq)
            if e2 is None:
                o["(230) skipped"] += 1
            else:
                k = (q + 1) // 2
                us, vs = star(d, up, vp)
                part0 = "fit" if p < 1000 and q < 600 else "held out"
                base = leg(sq, q) * pow(sq, -1, q) * e2 % q
                o[f"{part0} (230) n"] += 1
                o[f"{part0} (230)"] += U * U % q == base * pow(us + vs * rq, 1 - 2 * k, q) % q
                o["(230) control"] += U != 0 and U * U % q == base * pow(us + vs * (1 - rq), 1 - 2 * k, q) % q
                o["(230) control ψ"] += U % q != 0 and U * U % q == base * pow(up + vp * rq, 1 - 2 * k, q) % q
                o["(230) U ≢ 0"] += U % q != 0
                o["(230) zeros"] += U == 0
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
    parser = argparse.ArgumentParser()
    parser.add_argument("--max", type=int, default=60000)
    parser.add_argument("--qmax", type=int, default=400)
    parser.add_argument("--pmax", type=int, default=400)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()

    def split(p, d):
        return isprime(p) and p != d and p > 3 and pow(-d % p, (p - 1) // 2, p) == 1
    tasks = sorted(((d, p, q, args.qmax, args.pmax) for d in FIELDS for p in range(7, args.max // 5 + 1)
                    if p % 4 == 3 and split(p, d)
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
        n8 = c["fit (228) n"] + c["held out (228) n"]
        print(f"(228) d = {d}: {n8} cases with q ≤ {args.qmax}, {c['(228) zeros']} with U = 0, {c['(228) skipped']} "
              f"skipped; U² ≡ (π_𝔭/𝔮) (−d)^(−k/2) π_𝔮^k e_k(𝔮)² at {c['fit (228)']} of {c['fit (228) n']} with "
              f"p < 400 and q ≤ 53, {c['held out (228)']} of {c['held out (228) n']} beyond; π̄_𝔮 for π_𝔮 (control) at "
              f"{c['(228) control']} of the {n8 - c['(228) zeros']} with U ≠ 0")
        n0 = c["fit (230) n"] + c["held out (230) n"]
        print(f"(230) d = {d}: {n0} cases with p ≤ {args.pmax}, {c['(230) zeros']} with U = 0, "
              f"{c['(230) skipped']} skipped; U² ≡ (−d)^((q−1)/4) π*_𝔭/√−d e_k′(𝔭)² at {c['fit (230)']} of "
              f"{c['fit (230) n']} with p < 1,000 and q < 600, {c['held out (230)']} of {c['held out (230) n']} "
              f"beyond; π̄*_𝔭 for π*_𝔭 (control) at {c['(230) control']} of the {n0 - c['(230) zeros']} with U ≠ 0, "
              f"ψ(𝔭) for π*_𝔭 (control) at {c['(230) control ψ']} of the {c['(230) U ≢ 0']} with q ∤ U; "
              f"(ψ(𝔮)/𝔭) = (ψ(𝔭)/𝔮)(√−d/𝔮) at {c['reciprocity']} of {c['cases']}")


if __name__ == "__main__":
    main()
