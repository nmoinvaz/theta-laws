"""Laws 240 and 241: Hopkins's sum over Q(√−2), and its congruences.

K = Q(√−2), O = Z[√−2]. Let N = p_1 ⋯ p_n ≡ 3 mod 4 be a product of distinct primes split in K (p ≡ 1, 3 mod 8),
𝔭_i = (p_i, √−2 − r_i), 𝔑 = ∏ 𝔭_i and φ((β)) = (β/𝔑) β, a Hecke character of conductor 𝔑 as (−1/N) = −1. Let b be
even with b ≡ 2r_i mod p_i and b² ≡ −8 mod 4N, so that ω_b = −b/2 + √−2 lies in 𝔑, and τ = (−b + √−8)/(2N). Over the
classes Q of discriminant −N, with [1, 1, 1] counted 1/3 at N = 3,

    (240) L(φ, 1) = π/√N · conj(Σ_Q θ_Q(τ)),   |θ_Q(τ)| = √2 N^(1/4) |η(√−2)|²   at every class.

So W(N) = |Σ_Q θ_Q(τ)|/(√2 N^(1/4) |η(√−2)|²) is a sum of h(−N) signs, odd at a prime. The ratios are real, as in
proofs/theta-ratios.md. Normalized by the principal class the sum at a prime is ≡ h(−p) mod 4, as in (217).

Let Λ = Ω O be the period lattice of E: y² = x³ + 4x² + 2x, ψ its Grössencharakter, ψ(𝔭) = a_p/2 + b√−2 ∈ 𝔭, and
N = ℓ n with 𝔑 = 𝔩 𝔫, ℓ > 3, k = (ℓ + 1)/2, ψ(𝔫) = ∏ ψ(𝔮) and e_k(𝔫) = Σ′ (β/𝔫) (Ωβ)^(−k). Then

    (241) W(N)² ≡ (√−2/𝔑) ψ(𝔫) e_k(𝔫)² / (4√−2)   (mod 𝔩),

the first line of (235) at d = 8; at n = 1 it has the form of (53). At n = 1, e_k is the Eisenstein series of Λ.
Otherwise ψ(𝔫)^k e_k(𝔫) ≡ Σ_{a mod n} (a/n) ℘^(k−2)(aP)/(k − 1)! with P = Ω/ψ(𝔫), which mod ℓ is the sum of points
P_j of order q_j on the lines where Frobenius acts as ψ(𝔩) mod 𝔮_j. Cases where those lines are not cut out are
skipped, and so are those whose points need degree above --degmax over F_ℓ.

(241) was fit at one prime below 4,000 and at two primes with N below 20,000, ℓ ≤ 400 and q ≤ 120. Controls: the
Heegner point over 𝔑̄ (b ≡ −2r_i); the opposite sign in (241); ψ(𝔫̄) for ψ(𝔫).

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_sqrt2.py [--max1 20000] [--max2 60000]
       [--max3 200000] [--cmax 12000] [--lmax 1000] [--qmax 300] [--nmax3 1500] [--degmax 700] [--jobs 8]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import numpy as np

from hopkins_dn import products

FIT, FIT2 = 4000, 20000
C4, C6 = 160, -1792                                                     # y² = x³ + 4x² + 2x
Z = 1j * math.sqrt(2)


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def eta2():
    """|η(√−2)|²"""
    q = cmath.exp(2j * math.pi * Z)
    return abs(q ** (1 / 24) * np.prod([1 - q ** k for k in range(1, 60)])) ** 2


def lval(ps, rs):
    """L(φ, 1) from two cuts of the functional equation"""
    N = math.prod(ps)
    sq = math.sqrt(8 * N)
    M = int(12 * sq) + 10
    ls = [np.array([leg(x, p) for x in range(p)]) for p in ps]
    an = np.zeros(M + 1, dtype=complex)
    for b in range(int(math.sqrt(M / 2)) + 2):
        amax = int(math.sqrt(max(M - 2 * b * b, 0)))
        a = np.arange(-amax, amax + 1)
        if b == 0:
            a = a[a > 0]
        m = a * a + 2 * b * b
        keep = (m > 0) & (m <= M)
        a, m = a[keep], m[keep]
        val = (a + b * Z).astype(complex)
        for p, r, lp in zip(ps, rs, ls):
            val = val * lp[(a + b * r) % p]
        np.add.at(an, m, val)
    nn = np.arange(1, M + 1)
    an = an[1:]

    def half(x):
        return (np.sum(an / nn * np.exp(-2 * np.pi * nn * x / sq)),
                np.sum(np.conj(an) / nn * np.exp(-2 * np.pi * nn / (x * sq))))
    a1, c1 = half(1.0)
    a2, c2 = half(1.25)
    w = (a1 - a2) / (c2 - c1)
    return a1 + w * c1


def ek(p):
    """e_k(Λ) mod p, k = (p + 1)/2, from the expansion ℘ = z^(−2) + Σ c_m z^(2m−2), G_2m = c_m/(2m − 1)"""
    g2, g3 = C4 * pow(12, -1, p) % p, C6 * pow(216, -1, p) % p
    n = (p + 1) // 4
    c = {2: g2 * pow(20, -1, p) % p, 3: g3 * pow(28, -1, p) % p}
    for m in range(4, n + 1):
        c[m] = 3 * sum(c[j] * c[m - j] for j in range(2, m - 1)) * pow((2 * m + 1) * (m - 3), -1, p) % p
    return c[n] * pow(2 * n - 1, -1, p) % p


def ordpm(a, q):
    """the order of a in (Z/q)^×/±1"""
    a %= q
    x, k = a, 1
    while x not in (1, q - 1):
        x = x * a % q
        k += 1
    return k


def esum(pari, ell, lines):
    """(ψ(𝔫)^k e_k(𝔫))² mod ℓ from the points of order q on the lines [(q, α)] where Frobenius acts as α"""
    from hopkins_composite import pderiv
    from hopkins_congruence3 import point
    g2, g3 = C4 * pow(12, -1, ell) % ell, C6 * pow(216, -1, ell) % ell
    a4, a6 = -g2 * pow(4, -1, ell) % ell, -g3 * pow(4, -1, ell) % ell
    E = pari.ellinit([0, 0, 0, a4, a6], ell)
    Gs = []
    for q, al in lines:
        dq = pari.elldivpol(E, q)
        nx = pari.ellxn(E, min(al, q - al))
        G = pari.gcd(dq, pari.lift(pari.Mod(pari("'x"), dq) ** ell * nx[1] - nx[0]))
        assert int(pari.poldegree(G)) == (q - 1) // 2
        Gs.append(G)
    Y = pari("'Y")
    x1, y1, _ = point(pari, pari.ffgen(pari.factor(Gs[0])[0][0], "a"), a4, a6, Y)
    pts = [[x1, y1]]
    for G in Gs[1:]:
        top = pts[0][0]
        h = pari.factor(pari.Pol([top ** 0 * c for c in pari.Vec(G)], "x"))[0][0]
        if int(pari.poldegree(h)) == 1:
            xn = -pari.polcoef(h, 0) / pari.polcoef(h, 1)
        else:
            xn, m = pari.ffextend(top, h, "c")
            pts = [[pari.ffmap(m, a), pari.ffmap(m, b)] for a, b in pts]
        xn, yn, m = point(pari, xn, a4, a6, Y)
        if m is not None:
            pts = [[pari.ffmap(m, a), pari.ffmap(m, b)] for a, b in pts]
        pts.append([xn, yn])
    EF = pari.ellinit([0, 0, 0, a4, a6], pts[-1][0])
    mult = []
    for pt, (q, _) in zip(pts, lines):
        M = [[0], pt]
        for _ in range(2, q):
            M.append(pari.elladd(EF, M[-1], pt))
        mult.append(M)
    k = (ell + 1) // 2
    if k % 2 == 0:
        A = pari.Pol([pari.Mod(c, ell) for c in reversed(pderiv(ell, g2, g3, (k - 2) // 2))], "x")
    else:
        B = pderiv(ell, g2, g3, (k - 3) // 2)
        A = pari.Pol([pari.Mod(i * c, ell) for i, c in reversed(list(enumerate(B)))][:-1], "x")   # ℘^(k−2) = ℘′ A(℘)
    sums = [(1, [0])]
    for M, (q, _) in zip(mult[1:], lines[1:]):
        sums = [(w * leg(v, q), pari.elladd(EF, R, M[v])) for w, R in sums for v in range(1, q)]
    q0 = lines[0][0]
    T = 0
    for u in range(1, (q0 - 1) // 2 + 1):                               # u and −u count alike, as (−1/n) = (−1)^k
        for w, R in sums:
            Q = pari.elladd(EF, mult[0][u], R)
            val = pari.subst(A, "x", Q[0])
            T += leg(u, q0) * w * (val * 2 * Q[1] if k % 2 else val)
    T2 = pari("e -> e.pol")(4 * T * T)
    assert T2 == 0 or int(pari.poldegree(T2)) == 0
    return int(pari.lift(pari.polcoef(T2, 0))) * pow(math.factorial(k - 1) % ell, -2, ell) % ell if T2 != 0 else 0


def job(args):
    ps, rs, gs, a = args
    try:
        import cypari2
        from hopkins_dp import theta
        from hopkins_signs import forms
        pari = cypari2.Pari()
        pari.allocatemem(10**9, silent=True)
        N = math.prod(ps)
        L = lval(ps, rs)
        unit = math.sqrt(2) * N ** 0.25 * eta2()
        fs = forms(-N)
        wt = {f: (1 / 3 if N == 3 else 1) for f in fs}
        o = Counter(cases=1, classes=len(fs))
        sums = {}
        for sg in (1, -1):
            b = next(x for x in range(0, 2 * N, 2) if (x * x + 8) % (4 * N) == 0
                     and all((x - sg * 2 * r) % p == 0 for p, r in zip(ps, rs)))
            tau = (-b + 1j * math.sqrt(8)) / (2 * N)
            th = {f: theta(f, tau, N) for f in fs}
            sums[sg] = (th, sum(wt[f] * t for f, t in th.items()))
        th, S = sums[1]
        o["(240)"] += abs(math.pi / math.sqrt(N) * S.conjugate() - L) < 1e-7 * max(1, abs(L))
        o["control 𝔑̄"] += abs(math.pi / math.sqrt(N) * sums[-1][1].conjugate() - L) < 1e-7 * max(1, abs(L))
        o["moduli"] += sum(abs(abs(t) / unit - 1) < 1e-7 for t in th.values())
        t0 = th[fs[0]]
        o["real"] += all(abs((t / t0).imag) < 1e-7 for t in th.values())
        Wf = abs(sum(th.values())) / unit
        W = round(Wf)
        o["W an integer"] += abs(Wf - W) < 1e-6
        o["W ≡ 0"] += W == 0
        if len(ps) == 1:
            o["W odd"] += W % 2
            sgn = round((sum(th.values()) / t0).real)
            o["≡ h mod 4"] += (sgn - len(fs)) % 4 == 0
        sym = math.prod(leg(r, p) for p, r in zip(ps, rs))                   # (√−2/𝔑)
        for i, ell in enumerate(ps):
            rest = [j for j in range(len(ps)) if j != i]
            nn = N // ell
            if ell <= 3 or (len(ps) == 1 and ell > a.cmax) or (len(ps) > 1 and ell > a.lmax):
                continue
            if (len(ps) == 2 and nn > a.qmax) or (len(ps) == 3 and nn > a.nmax3):
                continue
            rl, gl = rs[i], gs[i]
            if len(ps) == 1:
                e2 = ek(ell) ** 2 % ell
            else:
                lines = [(ps[j], (gl[0] + gl[1] * rs[j]) % ps[j]) for j in rest]
                if any(al in ((gl[0] - gl[1] * rs[j]) % ps[j], (gl[1] * rs[j] - gl[0]) % ps[j])
                       for (_, al), j in zip(lines, rest)):
                    o["skipped"] += 1
                    continue
                if math.lcm(*(ordpm(al, q) for q, al in lines)) > a.degmax:
                    o["over the degree"] += 1
                    continue
                e2 = esum(pari, ell, lines)
            pn, pnb = 1, 1
            for j in rest:
                pn = pn * (gs[j][0] + gs[j][1] * rl) % ell
                pnb = pnb * (gs[j][0] - gs[j][1] * rl) % ell
            X = W * W % ell
            o["congruences"] += 1
            o["zeros"] += X == 0
            o["zero rule"] += (X == 0) == (e2 == 0)
            if X == 0:
                continue
            e2 = e2 * pow(pn * pn, -1, ell) % ell if len(ps) > 1 else e2      # e_k(𝔫)², as ψ(𝔫)^(2k) ≡ ψ(𝔫)² mod 𝔩
            base = sym * e2 * pow(4 * rl, -1, ell) % ell
            ok = X == base * pn % ell
            o["(241)"] += ok
            o["(241) n"] += 1
            if len(ps) == 3 or (len(ps) == 1 and ell > FIT) or (len(ps) == 2 and (N >= FIT2 or ell > 400 or nn > 120)):
                o["held out n"] += 1
                o["held out"] += ok
            o["control sign"] += X == -base * pn % ell
            if len(ps) > 1:
                o["control ψ(𝔫̄)"] += X == base * pnb % ell
        return len(ps), o
    except Exception as ex:
        raise RuntimeError(f"{ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max1", type=int, default=20000)
    ap.add_argument("--max2", type=int, default=60000)
    ap.add_argument("--max3", type=int, default=200000)
    ap.add_argument("--cmax", type=int, default=12000)
    ap.add_argument("--lmax", type=int, default=1000)
    ap.add_argument("--qmax", type=int, default=300)
    ap.add_argument("--nmax3", type=int, default=1500)
    ap.add_argument("--degmax", type=int, default=700)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    import cypari2
    pari = cypari2.Pari()
    E = pari.ellinit([0, 4, 0, 2, 0])
    top = max(a.max1, a.max2 // 3, a.max3 // 15)
    primes = [p for p in range(3, top) if all(p % k for k in range(2, math.isqrt(p) + 1)) and p % 8 in (1, 3)]
    roots, gens = {}, {}
    for p in primes:
        r = next(r for r in range(p) if (r * r + 2) % p == 0)
        x = int(pari.ellap(E, p)) // 2
        y = math.isqrt((p - x * x) // 2)
        y = y if (x + y * r) % p == 0 else -y
        roots[p], gens[p] = r, (x, y)
    tasks = [((p,), [roots[p]], [gens[p]], a) for p in primes if p % 4 == 3 and p < a.max1]
    for n, mx in ((2, a.max2), (3, a.max3)):
        tasks += [(ps, [roots[x] for x in ps], [gens[x] for x in ps], a) for ps in products(primes, n, mx)
                  if math.prod(ps) % 4 == 3]
    tasks.sort(key=lambda t: -math.prod(t[0]))
    with multiprocessing.Pool(a.jobs) as pool:
        res = pool.map(job, tasks, chunksize=2)
    tot = {}
    for key, o in res:
        tot.setdefault(key, Counter()).update(o)
    print(f"# K = Q(√−2), N ≡ 3 mod 4 with one prime below {a.max1:,}, two below {a.max2:,}, three below {a.max3:,}; "
          f"(241) at ℓ ≤ {a.cmax:,} alone, and at ℓ ≤ {a.lmax:,} with n ≤ {a.qmax} or n = q₁q₂ ≤ {a.nmax3:,}, "
          f"the points in degree at most {a.degmax} over F_ℓ")
    for n in sorted(tot):
        o = tot[n]
        print(f"{n} prime{'s' if n > 1 else ''}: {o['cases']} cases, {o['classes']:,} classes; (240) at {o['(240)']}, "
              f"over 𝔑̄ (control) at {o['control 𝔑̄']}; |θ_Q| = √2 N^(1/4) |η(√−2)|² at {o['moduli']:,} classes; "
              f"ratios real at {o['real']}; W an integer at {o['W an integer']}, W = 0 at {o['W ≡ 0']}")
        if n == 1:
            print(f"  W odd at {o['W odd']}; the normalized sum ≡ h(−p) mod 4 at {o['≡ h mod 4']}")
        over = f", {o['over the degree']} over the degree" if o["over the degree"] else ""
        print(f"  (241): {o['congruences']} congruences, {o['skipped']} skipped{over}, {o['zeros']} with ℓ | W, "
              f"zero rule at {o['zero rule']}; (241) at {o['(241)']} of {o['(241) n']}, {o['held out']} of "
              f"{o['held out n']} held out; the opposite sign (control) at {o['control sign']}"
              + (f", ψ(𝔫̄) (control) at {o['control ψ(𝔫̄)']}" if n > 1 else ""))


if __name__ == "__main__":
    main()
