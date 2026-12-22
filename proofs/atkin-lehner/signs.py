"""Exact checks of the steps of proofs/atkin-lehner.md that are integer identities or symbol identities.

K = Q(√−d), d = 7, 11, 19, 43, 67, 163, z = (1 + √−d)/2, κ = (2/d), ψ(𝔭) the generator of 𝔭 that is a square mod
√−d. N is a product of split primes, L = N at N ≡ 3 mod 4 and L = dN at N ≡ 1 mod 4, τ = (−b + √−d)/(2L) the
Heegner point over 𝔑 with √−d ≡ b mod 𝔑, and τ′ the one over 𝔑_m = 𝔪̄𝔫, with root b′. For μ = ψ(𝔪) =
(u + v√−d)/2, s = (u + vb)/(2m), t = (b − b′)/(2n′), t′ = (b + b′)/(2m), n′ = L/m:

    Lemma H  M = [m(s − vt′), y; vL, ms] with y = st − vc has det m and Mτ = τ′; γ = W_m M⁻¹ is integral with
             det 1 and L | γ₂₁; δ = γ₂₂ = (u − vb)/2 + n′(vt − y) and vδ = 1 + m(vs − v²t′ − s² + svt′)
    Lemma S  (δ/L) = (v/m) ((u − vb)/2 / n′), and (v/m) = (−1/m) (μ̄/𝔪) (√−d/𝔪)
    Lemma P  (ψ(𝔭̄)/𝔭) = (u_p/p) is (√−d/𝔭) at p ≡ 1 mod 4 and κ at p ≡ 3 mod 4, at every split p below --pmax
    Product  (ψ(𝔪̄)/𝔪) = κ^t (√−d/𝔪)^(1 + t), t the number of primes ≡ 3 mod 4 in m
    (236)    ε = (m/n′) (δ/L) equals (ψ(𝔪)/𝔫) (−κ (√−d/𝔪))^[m ≡ 3 mod 4]
    (233)    at m = d: (d/N) χ_(−dN)(2Nc − b) = κ (√−d/𝔑)
    (220)    8 | h(−dp) exactly where (−d/p)₄ = 1 (Piccolo (3.2)), and (−d/p)₄ = (√−d/𝔭), at p ≡ 1 mod 4 below --hmax

At class number h ≥ 1, for fundamental D, N ≡ 3 mod 4 prime to the reduced first coefficients, and a prime m | N:

    (249)    τ_X′ a root of [a′N, b, c]; the form of W_m τ_X′ has N | A, B ≡ −b mod 2m, B ≡ b mod 2n′, and the class
             [A/N, B, NC] = X′[𝔪]
    (250)    at X² [𝔑] = 1 and D = −q: λ₀ = (u + v√D)/2 generating conj(𝔞²𝔑), k = (u − vb)/(2aN),
             B = −(vc + kb)/a, γ = [v, −k; Nk, −B] has det 1 and γτ = 1/(N τ̄); λ = χ_(−N)(−B) λ₀ has
             (2λ/√D) = (b/N), as (u/q) = (u/N)

Controls: the unflipped root b′ = b in Lemma H; μ̄ for μ in (236); Lemma P with the two lines swapped; (233) with κ
alone; (249) with X′[𝔪]⁻¹; (250) with λ₀ for λ.

usage: uv run --with cypari2 python proofs/atkin-lehner/signs.py [--max2 20000] [--max3 100000] [--pmax 20000]
"""

import argparse
import itertools
import math
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))

from common import isprime, jacobi  # noqa: E402

FIELDS = (7, 11, 19, 43, 67, 163)
PARI = []


def pari():
    if not PARI:
        import cypari2
        PARI.append(cypari2.Pari())
        PARI[0].allocatemem(200 * 10**6, silent=True)
    return PARI[0]


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def split_primes(d, top):
    """p → (r, (u, v)) with z ≡ r mod 𝔭 and ψ(𝔭) = (u + v√−d)/2"""
    c0 = (d + 1) // 4
    out = {}
    for p in range(3, top):
        if p == d or not isprime(p) or leg(-d, p) != 1:
            continue
        r = min(int(x) for x in pari().polrootsmod(pari()(f"x^2 - x + {c0}"), p))
        x, y = (int(t) for t in pari().qfbsolve(pari().Qfb(1, 1, c0), p))
        if (x + y * r) % p:
            x, y = x + y, -y
        u, v = 2 * x + y, y
        if leg(u, d) != leg(2, d):                                     # μ ≡ u/2 mod √−d is a square
            u, v = -u, -v
        out[p] = (r, (u, v))
    return out


def crt(res):
    x, mod = 0, 1
    for r, m in res:
        x = int(pari().lift(pari().chinese(pari().Mod(x, mod), pari().Mod(r % m, m))))
        mod *= m
    return x, mod


def root(d, L, ps, P, flip, dn):
    res = [((1 - 2 * P[p][0]) if p in flip else (2 * P[p][0] - 1), p) for p in ps]
    if dn:
        res.append((0, d))
    x, mod = crt(res)
    return next(b for b in (x + e * mod for e in range(8)) if b % 2 and (b * b + d) % (4 * L) == 0)


def gmul(x, y, d):
    """(u + v√−d)/2 · (u′ + v′√−d)/2 in the same coordinates"""
    return ((x[0] * y[0] - d * x[1] * y[1]) // 2, (x[0] * y[1] + x[1] * y[0]) // 2)


def products(primes, k, top, start=0, acc=1):
    if k == 0:
        yield ()
        return
    for i in range(start, len(primes)):
        if acc * primes[i] ** k >= top:
            break
        for rest in products(primes, k - 1, top, i + 1, acc * primes[i]):
            yield (primes[i],) + rest


def lemma_h(d, L, m, b, b2, mu, o, key):
    u, v = mu
    n1 = L // m
    c = (b * b + d) // (4 * L)
    if (u + v * b) % (2 * m) or (b - b2) % (2 * n1) or (b + b2) % (2 * m):
        o[key + " not in the coset"] += 1
        return None
    s, t, t2 = (u + v * b) // (2 * m), (b - b2) // (2 * n1), (b + b2) // (2 * m)
    y = s * t - v * c
    M = ((m * (s - v * t2), y), (v * L, m * s))
    detM = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    al = pow(m, -1, n1) if n1 > 1 else 1
    be = (m * al - 1) // n1
    W = ((m * al, be), (L, m))
    adj = ((M[1][1], -M[0][1]), (-M[1][0], M[0][0]))
    G = [[sum(W[i][k] * adj[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    ok = detM == m and all(g % m == 0 for row in G for g in row)
    if ok:
        G = [[g // m for g in row] for row in G]
        delta = G[1][1]
        ok = (G[0][0] * G[1][1] - G[0][1] * G[1][0] == 1 and G[1][0] % L == 0
              and delta == (u - v * b) // 2 + n1 * (v * t - y)
              and v * delta == 1 + m * (v * s - v * v * t2 - s * s + s * v * t2)
              and abs(complex_check(d, L, b, b2, M)) < 1e-9)
    o[key] += ok
    return G[1][1] if ok else None


def complex_check(d, L, b, b2, M):
    tau = complex(-b, math.sqrt(d)) / (2 * L)
    tau2 = complex(-b2, math.sqrt(d)) / (2 * L)
    return (M[0][0] * tau + M[0][1]) / (M[1][0] * tau + M[1][1]) - tau2


def check_236(args, o):
    d, ps, P = args
    kap = leg(2, d)
    N = math.prod(ps)
    dn = N % 4 == 1
    L = d * N if dn else N
    b = root(d, L, ps, P, (), dn)
    o["cases"] += 1
    for size in range(1, len(ps) + 1):
        for ms in itertools.combinations(ps, size):
            m = math.prod(ms)
            n1 = L // m
            rest = [p for p in ps if p not in ms]
            b2 = root(d, L, ps, P, ms, dn)
            mu = (2, 0)
            for p in ms:
                mu = gmul(mu, P[p][1], d)
            u, v = mu
            o["pairs"] += 1
            delta = lemma_h(d, L, m, b, b2, mu, o, "Lemma H")
            lemma_h(d, L, m, b, b, mu, o, "control Lemma H with b′ = b")
            if delta is None:
                continue
            ubar = (u - v * b) // 2
            o["Lemma S"] += jacobi(delta, L) == jacobi(v, m) * jacobi(ubar, n1)
            o["Lemma S, (v/m)"] += jacobi(v, m) == jacobi(-1, m) * jacobi(ubar, m) * jacobi(b, m)
            t = sum(p % 4 == 3 for p in ms)
            o["Product"] += jacobi(ubar, m) == kap ** t * jacobi(b, m) ** (1 + t)
            eps = jacobi(m, n1) * jacobi(delta, L)
            sym = math.prod(leg((u + v * b) // 2, p) for p in rest)
            rule = sym * ((-kap * jacobi(b, m)) if m % 4 == 3 else 1)
            o["(236)"] += eps == rule
            symbar = math.prod(leg((u - v * b) // 2, p) for p in rest)
            o["control μ̄ in (236)"] += eps == symbar * ((-kap * jacobi(b, m)) if m % 4 == 3 else 1)
    if dn:
        c = (b * b + d) // (4 * L)
        val = jacobi(d, N) * jacobi(2 * N * c - b, L)
        o["(233)"] += val == kap * jacobi(b, N)
        o["control (233) κ alone"] += val == kap
        o["dn cases"] += 1


def lemma_p(d, P, o):
    kap = leg(2, d)
    for p, (r, (u, v)) in P.items():
        sym = leg(u, p)
        s = leg(2 * r - 1, p)
        o["Lemma P"] += sym == (s if p % 4 == 1 else kap)
        o["control Lemma P swapped"] += sym == (kap if p % 4 == 1 else s)
        o["primes"] += 1


def check_220(d, P, hmax, o):
    for p, (r, _) in P.items():
        if p % 4 != 1 or p > hmax:
            continue
        h = int(pari().qfbclassno(-d * p))
        q4 = pow(-d % p, (p - 1) // 4, p)
        q4 = 1 if q4 == 1 else -1
        o["(220) primes"] += 1
        o["(220) Piccolo"] += (h % 8 == 0) == (q4 == 1)
        o["(220) quartic"] += q4 == leg(2 * r - 1, p)


def red(f):
    g = pari().qfbred(pari().Qfb(*f))
    return (int(g[0]), int(g[1]), int(g[2]))


def comp(f, g):
    return red(tuple(int(x) for x in pari().qfbcomp(pari().Qfb(*f), pari().Qfb(*g))))


def reduced_forms(D):
    out = []
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a) == 0:
                c = (b * b - D) // (4 * a)
                if c >= a and not (c == a and b < 0) and math.gcd(math.gcd(a, b), c) == 1:
                    out.append((a, b, c))
        a += 1
    return out


def fundamental(D):
    if D % 4 == 1:
        m = -D
    elif D % 4 == 0 and (D // 4) % 4 in (2, 3):
        m = -D // 4
    else:
        return False
    return all(m % (q * q) for q in range(2, math.isqrt(m) + 1))


def heegner_b(D, f, N, ps, bs):
    a0, bX, _ = f
    x = sum(b * (N // p) * pow(N // p, -1, p) for p, b in zip(ps, bs)) % N
    return next(y for y in range(x, 4 * a0 * N + N, N) if (y * y - D) % (4 * a0 * N) == 0 and (y - bX) % (2 * a0) == 0)


def check_249(D, top, o):
    cl = reduced_forms(D)
    a_all = math.prod(f[0] for f in cl)
    primes = [p for p in range(3, top) if isprime(p) and D % p and jacobi(D % p, p) == 1 and a_all % p]
    for ps in itertools.combinations(primes, 2):
        N = ps[0] * ps[1]
        if N % 4 != 3 or N >= top:
            continue
        bs = []
        for p in ps:
            x = next(x for x in range(p) if (x * x - D) % p == 0)
            bs.append(x if (x - D) % 2 == 0 else x + p)
        for m in ps:
            n1 = N // m
            al = pow(m, -1, n1)
            be = (m * al - 1) // n1
            bm = bs[ps.index(m)] % m
            Mcls = red((m, bm if (bm - D) % 2 == 0 else bm + m, 0)[:2] + ((((bm if (bm - D) % 2 == 0 else bm + m) ** 2
                                                                            - D) // (4 * m)),))
            for f in cl:
                a1 = f[0]
                b = heegner_b(D, f, N, ps, bs)
                c = (b * b - D) // (4 * a1 * N)
                A, B, C = a1 * N, b, c
                # g(x, y) = f(m x − β y, −N x + m α y)/m
                X = (m, -be)
                Y = (-N, m * al)
                A2 = A * X[0] ** 2 + B * X[0] * Y[0] + C * Y[0] ** 2
                C2 = A * X[1] ** 2 + B * X[1] * Y[1] + C * Y[1] ** 2
                B2 = 2 * A * X[0] * X[1] + B * (X[0] * Y[1] + X[1] * Y[0]) + 2 * C * Y[0] * Y[1]
                ok = A2 % m == 0 and B2 % m == 0 and C2 % m == 0
                A2, B2, C2 = A2 // m, B2 // m, C2 // m
                ok = ok and B2 * B2 - 4 * A2 * C2 == D and A2 % N == 0
                ok = ok and (B2 + b) % (2 * m) == 0 and (B2 - b) % (2 * n1) == 0
                o["(249) points"] += 1
                if not ok:
                    continue
                cls = red((A2 // N, B2, N * C2))
                Xp = red((a1, b, N * c))
                o["(249)"] += cls == comp(Xp, Mcls)
                o["control (249) X′[𝔪]⁻¹"] += cls == comp(Xp, (Mcls[0], -Mcls[1], Mcls[2]))


def check_250(q, top, o):
    D = -q
    cl = reduced_forms(D)
    a_all = math.prod(f[0] for f in cl)
    nf = pari().bnfinit(pari()(f"y^2 + {q}"), 1)
    w = pari()(f"Mod(y, y^2 + {q})")
    primes = [p for p in range(3, top) if isprime(p) and D % p and jacobi(D % p, p) == 1 and a_all % p]
    Ns = [(p,) for p in primes if p % 4 == 3] + [ps for ps in itertools.combinations(primes, 2)
                                                  if (ps[0] * ps[1]) % 4 == 3 and ps[0] * ps[1] < 4 * top]
    for ps in Ns:
        N = math.prod(ps)
        bs = []
        for p in ps:
            x = next(x for x in range(p) if (x * x - D) % p == 0)
            bs.append(x if (x - D) % 2 == 0 else x + p)
        frm = (N, None)
        x = sum(b * (N // p) * pow(N // p, -1, p) for p, b in zip(ps, bs)) % N
        bn = x if (x - D) % 2 == 0 else x + N
        frm = red((N, bn, (bn * bn - D) // (4 * N)))
        for f in cl:
            if comp(comp(f, f), frm) != (1, 1, (1 + q) // 4):
                continue
            a1 = f[0]
            b = heegner_b(D, f, N, ps, bs)
            c = (b * b - D) // (4 * a1 * N)
            ideal = pari().idealhnf(nf, 1)
            for aa, bb in [(a1, f[1]), (a1, f[1])] + list(zip(ps, bs)):
                ideal = pari().idealmul(nf, ideal, pari().idealhnf(nf, aa, (-bb + w) / 2))
            gen = pari().bnfisprincipal(nf, ideal, 1)
            if any(int(x) for x in gen[0]):
                o["(250) not principal"] += 1
                continue
            g = pari().nfbasistoalg(nf, gen[1])
            g = pari().lift(g)
            g0, g1 = pari().polcoef(g, 0), pari().polcoef(g, 1)                 # λ̄₀ = g0 + g1 √D
            u, v = int(2 * g0), int(-2 * g1)                                      # λ₀ = (u + v√D)/2
            if 2 * g0 != u or -2 * g1 != v:
                o["(250) bad generator"] += 1
                continue
            o["(250) classes"] += 1
            if (u - v * b) % (2 * a1 * N):
                continue
            k = (u - v * b) // (2 * a1 * N)
            if (v * c + k * b) % a1:
                continue
            B = -(v * c + k * b) // a1
            G = ((v, -k), (N * k, -B))
            tau = complex(-b, math.sqrt(q)) / (2 * a1 * N)
            wpt = 1 / (N * tau.conjugate())
            ok = G[0][0] * G[1][1] - G[0][1] * G[1][0] == 1
            ok = ok and abs((G[0][0] * tau + G[0][1]) / (G[1][0] * tau + G[1][1]) - wpt) < 1e-9
            o["(250) γ"] += ok
            chi = jacobi(-B, N)
            o["(250)"] += leg(chi * u, q) == jacobi(b, N)
            o["(250) (u/q) = (u/N)"] += leg(u, q) == jacobi(u, N)
            o["control (250) λ₀"] += leg(u, q) == jacobi(b, N)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max2", type=int, default=20000)
    ap.add_argument("--max3", type=int, default=100000)
    ap.add_argument("--pmax", type=int, default=20000)
    ap.add_argument("--hmax", type=int, default=3000)
    args = ap.parse_args()
    print(f"# (236): N with two primes below {args.max2:,} and three below {args.max3:,}, every m | N; "
          f"Lemma P at the split primes below {args.pmax:,}; (220) below {args.hmax:,}")
    for d in FIELDS:
        P = split_primes(d, max(args.pmax, args.max2 // 3 + 1))
        o = Counter()
        lemma_p(d, P, o)
        check_220(d, P, args.hmax, o)
        primes = sorted(P)
        for k, top in ((1, args.max2), (2, args.max2), (3, args.max3)):
            for ps in products(primes, k, top):
                check_236((d, ps, P), o)
        print(f"d = {d}: {o['cases']} N, {o['pairs']} pairs (N, m); Lemma H at {o['Lemma H']}, Lemma S at "
              f"{o['Lemma S']} and {o['Lemma S, (v/m)']}, Product at {o['Product']}, (236) at {o['(236)']}; "
              f"(233) at {o['(233)']} of {o['dn cases']}; Lemma P at {o['Lemma P']} of {o['primes']} primes; "
              f"(220): Piccolo at {o['(220) Piccolo']} and the quartic symbol at {o['(220) quartic']} "
              f"of {o['(220) primes']}")
        print(f"  controls: Lemma H with b′ = b at {o['control Lemma H with b′ = b']}, μ̄ in (236) at "
              f"{o['control μ̄ in (236)']}, Lemma P swapped at {o['control Lemma P swapped']}, (233) with "
              f"κ alone at {o['control (233) κ alone']}")
    o = Counter()
    Ds = [D for D in range(-7, -300, -1) if fundamental(D)]
    for D in Ds:
        check_249(D, 600, o)
    print(f"# (249): {len(Ds)} fundamental D above −300, N = pq ≡ 3 mod 4 below 600, both m")
    print(f"(249): the class X′[𝔪] at {o['(249)']} of {o['(249) points']} points; control X′[𝔪]⁻¹ at "
          f"{o['control (249) X′[𝔪]⁻¹']}")
    o = Counter()
    qs = [q for q in range(7, 500, 4) if isprime(q)]
    for q in qs:
        check_250(q, 400, o)
    print(f"# (250): {len(qs)} primes q ≡ 3 mod 4 below 500, N of one prime below 400 or two below 1,600")
    print(f"(250): γ at {o['(250) γ']} of {o['(250) classes']} classes X = Y, (2λ/√D) = (b/N) at {o['(250)']}, "
          f"(u/q) = (u/N) at {o['(250) (u/q) = (u/N)']}; control λ₀ at {o['control (250) λ₀']}")


if __name__ == "__main__":
    main()
