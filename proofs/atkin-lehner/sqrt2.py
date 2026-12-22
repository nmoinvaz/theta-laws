"""Checks of the (242) section of proofs/atkin-lehner.md: law (236) over K = Q(√−2).

E: y² = x³ + 4x² + 2x, ψ its Grössencharakter, ψ(𝔭) = x + y√−2 with x = a_p/2, 𝔭 = (p, √−2 − r) with x + yr ≡ 0
mod p, σ_p = (√−2/𝔭) = (r/p), e_p = [p ≡ 3 mod 4]. In the coordinates of signs.py, μ = (u + v√−8)/2 with u = 2x,
v = y. N ≡ 3 mod 4 is a product of split primes and τ = (−b + √−8)/(2N) with b = 2β, β ≡ r_p mod p.

    HLY      ψ(𝔭) = ε(ψ(𝔭)) ψ(𝔭), ε of Hashimoto, Long and Yang, Lemma 3: χ_−8(x)(−1)^(y/2) at y even, −χ_−8(x) at y odd
    Lemma P  (ψ(𝔭̄)/𝔭) = (2x/p) is σ_p at p ≡ 1 mod 8 and 1 at p ≡ 3 mod 8, at both primes over p
    (232′)   (ψ(𝔭)/𝔮)(ψ(𝔮)/𝔭) = (−1)^(e_p e_q) σ_p^e_q σ_q^e_p at every pair of primes over distinct p, q; Step 1 by
             PARI's Hilbert symbols at √−2; the ratio D of the two sides at every pair of classes of the ψ(𝔭) in
             V = O_2^×/squares, from its Hilbert symbols; the ψ(𝔭) meet every class of H mod squares
    Lemma H  as in signs.py, at d = 8
    Product  (ψ(𝔪̄)/𝔪) = (√−2/𝔪)^(1 + t), t the number of p | m with p ≡ 3 mod 4
    (242)    (m/m′)(δ/N) equals (ψ(𝔪)/𝔫)(√−2/𝔪)^[m ≡ 3 mod 4]
    θ        θ_Q(τ′) = (m/m′)(δ/N) μ/√m* χ_m(Q) θ_{QA_m}(τ) numerically, at N below --tmax

Controls: −ψ(𝔭) in HLY; Lemma P with its lines swapped; (232′) without the σ; D on all of V × V; the product
without the diagonal, (√−2/𝔪)^t; (242) with μ̄ in the symbol and with (√−8/𝔪); θ with μ̄.

usage: uv run --with numpy --with cypari2 python proofs/atkin-lehner/sqrt2.py [--max2 20000] [--max3 100000]
"""

import argparse
import cmath
import itertools
import math
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))

import signs  # noqa: E402
import theta  # noqa: E402
from common import isprime, jacobi  # noqa: E402

leg = signs.leg
pari = signs.pari


def chi_m8(x):
    return 1 if x % 8 in (1, 3) else -1


def hly(x, y):
    return chi_m8(x) * (-1) ** (y // 2) if y % 2 == 0 else -chi_m8(x)


def split_primes(top):
    """p → (r, (u, v)) with ψ(𝔭) = (u + v√−8)/2 = x + y√−2 and x + yr ≡ 0 mod p"""
    E = pari().ellinit([0, 4, 0, 2, 0])
    out = {}
    for p in range(3, top):
        if p % 8 not in (1, 3) or not isprime(p):
            continue
        x = int(pari().ellap(E, p)) // 2
        y = math.isqrt((p - x * x) // 2)
        assert x * x + 2 * y * y == p
        r = -x * pow(y, -1, p) % p
        out[p] = (r, (2 * x, y))
    return out


def unit_class(x, y):
    """the class of x + y√−2 in V, as its least representative mod 4√−2 times the squares {1, −1 + 2√−2}"""
    a = (x % 8, y % 4)
    b = ((-x - 4 * y) % 8, (2 * x - y) % 4)
    return min(a, b)


def check_hly(P, o):
    for p, (r, (u, v)) in P.items():
        x, y = u // 2, v
        for s in (1, -1):
            o["HLY"] += hly(x, s * y) == 1
            o["control HLY −ψ"] += hly(-x, -s * y) == 1
            o["HLY primes"] += 1


def check_lemma_p(P, o):
    for p, (r, (u, v)) in P.items():
        x = u // 2
        for rr in (r, -r % p):
            sym = leg(2 * x, p)
            sig = leg(rr, p)
            o["Lemma P"] += sym == (sig if p % 8 == 1 else 1)
            o["control Lemma P swapped"] += sym == (1 if p % 8 == 1 else sig)
            o["Lemma P primes"] += 1


def check_232(P, top, o):
    K = pari().nfinit("x^2 + 2")
    pr2 = pari().idealprimedec(K, 2)[0]
    w = pari()("Mod(x, x^2 + 2)")
    gens = []
    for p in sorted(P):
        if p >= top:
            break
        r, (u, v) = P[p]
        x, y = u // 2, v
        gens += [(p, r, x, y), (p, -r % p, x, -y)]
    for p, r, x, y in gens:
        o.setdefault("class set", set()).add(unit_class(x, y))
        al = x + y * w
        o["Step 1, S"] += int(pari().nfhilbert(K, w, al, pr2)) == leg(r, p)
        o["Step 1, S primes"] += 1
    for (p, rp, xp, yp), (q, rq, xq, yq) in itertools.permutations(gens, 2):
        if p == q:
            continue
        lhs = leg(xp + yp * rq, q) * leg(xq + yq * rp, p)
        ep, eq = p % 4 == 3, q % 4 == 3
        sp, sq = leg(rp, p), leg(rq, q)
        rhs = (-1) ** (ep * eq) * sp ** eq * sq ** ep
        o["(232′) pairs"] += 1
        o["(232′)"] += lhs == rhs
        o["control (232′) without σ"] += lhs == (-1) ** (ep * eq)
        o.setdefault("class pairs", set()).add((unit_class(xp, yp), unit_class(xq, yq)))
        if (p + q) % 7 == 0:
            o["Step 1, H checked"] += 1
            o["Step 1, H"] += int(pari().nfhilbert(K, xp + yp * w, xq + yq * w, pr2)) == lhs


def local_form(o):
    """D(α, β) on V × V from the Hilbert symbols at √−2; H = the classes of the ψ(𝔭)"""
    K = pari().nfinit("x^2 + 2")
    pr2 = pari().idealprimedec(K, 2)[0]
    w = pari()("Mod(x, x^2 + 2)")
    reps = sorted({unit_class(x, y) for x in range(1, 8, 2) for y in range(4)})
    assert len(reps) == 8

    def nm(c):
        return c[0] ** 2 + 2 * c[1] ** 2

    def form(a, b):
        A, B = a[0] + a[1] * w, b[0] + b[1] * w
        h = int(pari().nfhilbert(K, A, B, pr2))
        s_a, s_b = int(pari().nfhilbert(K, w, A, pr2)), int(pari().nfhilbert(K, w, B, pr2))
        ea, eb = nm(a) % 4 == 3, nm(b) % 4 == 3
        return h * int(pari().hilbert(nm(a), nm(b), 2)) * s_a ** eb * s_b ** ea

    H = sorted({unit_class(x, y) for x in range(1, 8, 2) for y in range(4) if hly(x, y) == 1})
    o["H from ε"] = H
    o["D = 1 on H × H"] = sum(form(a, b) == 1 for a in H for b in H)
    o["H × H"] = len(H) ** 2
    o["control D = 1 on V × V"] = sum(form(a, b) == 1 for a in reps for b in reps)
    o["V × V"] = len(reps) ** 2


def root8(L, ps, P, flip):
    res = [((-P[p][0]) if p in flip else P[p][0], p) for p in ps]
    beta, mod = signs.crt(res)
    b = 2 * beta
    assert (b * b + 8) % (4 * L) == 0
    return b


def check_242(ps, P, o):
    N = math.prod(ps)
    b = root8(N, ps, P, ())
    o["cases"] += 1
    for size in range(1, len(ps) + 1):
        for ms in itertools.combinations(ps, size):
            m = math.prod(ms)
            n1 = N // m
            rest = [p for p in ps if p not in ms]
            b2 = root8(N, ps, P, ms)
            mu = (2, 0)
            for p in ms:
                mu = signs.gmul(mu, P[p][1], 8)
            u, v = mu
            o["pairs"] += 1
            delta = signs.lemma_h(8, N, m, b, b2, mu, o, "Lemma H")
            signs.lemma_h(8, N, m, b, b, mu, o, "control Lemma H with b′ = b")
            if delta is None:
                continue
            ubar = (u - v * b) // 2
            o["Lemma S"] += jacobi(delta, N) == jacobi(v, m) * jacobi(ubar, n1)
            o["Lemma S, (v/m)"] += jacobi(v, m) == jacobi(-1, m) * jacobi(ubar, m) * jacobi(b, m)
            t = sum(p % 4 == 3 for p in ms)
            sig = jacobi(b // 2, m)
            o["Product"] += jacobi(ubar, m) == sig ** (1 + t)
            o["control Product without the diagonal"] += jacobi(ubar, m) == sig ** t
            eps = jacobi(m, n1) * jacobi(delta, N)
            sym = math.prod(leg((u + v * b) // 2, p) for p in rest)
            symbar = math.prod(leg((u - v * b) // 2, p) for p in rest)
            o["(242)"] += eps == sym * (sig if m % 4 == 3 else 1)
            o["control μ̄ in (242)"] += eps == symbar * (sig if m % 4 == 3 else 1)
            o["control (√−8/𝔪) in (242)"] += eps == sym * (jacobi(b, m) if m % 4 == 3 else 1)


def check_theta(P, tmax, o):
    primes = sorted(P)
    for k in (1, 2):
        for ps in signs.products(primes, k, tmax):
            N = math.prod(ps)
            if N % 4 != 3:
                continue
            b = root8(N, ps, P, ())
            fs = signs.reduced_forms(-N)
            tau = complex(-b, math.sqrt(8)) / (2 * N)
            th = {f: theta.theta(f, tau) for f in fs}
            scale = max(abs(z) for z in th.values())
            for size in range(1, k + 1):
                for ms in itertools.combinations(ps, size):
                    m = math.prod(ms)
                    n1 = N // m
                    b2 = root8(N, ps, P, ms)
                    mu = (2, 0)
                    for p in ms:
                        mu = signs.gmul(mu, P[p][1], 8)
                    delta = signs.lemma_h(8, N, m, b, b2, mu, Counter(), "x")
                    tau2 = complex(-b2, math.sqrt(8)) / (2 * N)
                    th2 = {f: theta.theta(f, tau2) for f in fs}
                    rt = cmath.sqrt(m if m % 4 == 1 else -m)
                    g = complex(mu[0], mu[1] * math.sqrt(8)) / 2
                    F = jacobi(m, n1) * jacobi(delta, N) * g / rt
                    Fb = jacobi(m, n1) * jacobi(delta, N) * g.conjugate() / rt
                    Am = (m, m, (m + n1) // 4)
                    ok = okb = True
                    for f in fs:
                        h = signs.comp(f, Am)
                        h = h if h in th else (h[0], -h[1], h[2])
                        ok &= abs(th2[f] - F * theta.chi(f, m) * th[h]) < 1e-8 * scale
                        okb &= abs(th2[f] - Fb * theta.chi(f, m) * th[h]) < 1e-8 * scale
                    o["θ pairs"] += 1
                    o["θ classes"] += len(fs)
                    o["θ"] += ok
                    o["control θ with μ̄"] += okb


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max2", type=int, default=20000)
    ap.add_argument("--max3", type=int, default=100000)
    ap.add_argument("--qmax", type=int, default=400)
    ap.add_argument("--tmax", type=int, default=3000)
    args = ap.parse_args()
    P = split_primes(args.max2 // 3 + 1)
    o = Counter()
    check_hly(P, o)
    check_lemma_p(P, o)
    print(f"# split primes of Q(√−2) below {args.max2 // 3 + 1:,}: {len(P)}")
    print(f"HLY: ε(ψ(𝔭)) = 1 at {o['HLY']} of {o['HLY primes']} primes 𝔭; control −ψ(𝔭) at {o['control HLY −ψ']}")
    print(f"Lemma P at {o['Lemma P']} of {o['Lemma P primes']}; control swapped at {o['control Lemma P swapped']}")
    o = Counter()
    check_232(P, args.qmax, o)
    local_form(o)
    print(f"# (232′): primes below {args.qmax}, both primes over each")
    print(f"(232′) at {o['(232′)']} of {o['(232′) pairs']} ordered pairs; control without σ at "
          f"{o['control (232′) without σ']}")
    print(f"Step 1: S(ψ(𝔭)) = σ_p at {o['Step 1, S']} of {o['Step 1, S primes']}; "
          f"H = (α/𝔮)(β/𝔭) at {o['Step 1, H']} of {o['Step 1, H checked']} pairs")
    print(f"classes of the ψ(𝔭) in V: {len(o['class set'])}, {sorted(o['class set'])}; those of ker ε: "
          f"{o['H from ε']}; class pairs met: {len(o['class pairs'])}")
    print(f"D = 1 at {o['D = 1 on H × H']} of the {o['H × H']} pairs of H mod squares; control: at "
          f"{o['control D = 1 on V × V']} of the {o['V × V']} pairs of V")
    o = Counter()
    primes = sorted(P)
    for k, top in ((1, args.max2), (2, args.max2), (3, args.max3)):
        for ps in signs.products(primes, k, top):
            if math.prod(ps) % 4 == 3:
                check_242(ps, P, o)
    print(f"# (242): N ≡ 3 mod 4 with one or two primes below {args.max2:,} and three below {args.max3:,}, "
          f"every m | N")
    print(f"{o['cases']} N, {o['pairs']} pairs (N, m); Lemma H at {o['Lemma H']}, Lemma S at {o['Lemma S']} "
          f"and {o['Lemma S, (v/m)']}, Product at {o['Product']}, (242) at {o['(242)']}")
    print(f"  controls: Lemma H with b′ = b at {o['control Lemma H with b′ = b']}, the product without the diagonal at "
          f"{o['control Product without the diagonal']}, μ̄ in (242) at {o['control μ̄ in (242)']}, (√−8/𝔪) in (242) at "
          f"{o['control (√−8/𝔪) in (242)']}")
    o = Counter()
    check_theta(P, args.tmax, o)
    print(f"# θ: N ≡ 3 mod 4 with one or two primes below {args.tmax:,}")
    print(f"θ_Q(τ′) at {o['θ']} of {o['θ pairs']} pairs (N, m), {o['θ classes']} classes; control μ̄ at "
          f"{o['control θ with μ̄']}")


if __name__ == "__main__":
    main()
