"""
(63) at the split primes where an Euler factor of Theorem C vanishes, the case that Theorem V of congruences-5.md adds.

For χ even of order n ≥ 3 mod 𝔭 = (π) with (p − 1)/n even, Tr π = a, and ε = χ_E, the factor for χ^e is
1 − χ_E(π) a^(s−1) mod p with s = e(p − 1)/n, as in trivial.py. The script lists the (d, p, n) with p below --max
where it vanishes for some e, and checks (63) at each: Ñ = μ(π)(π̄/√p)^(φ(n)/2) Π_e V_e is an integer and
Ñ ≡ R mod 𝔭, with R as in laws/heegner10.py, and the control −R where R ≢ 0.

Most Ñ there are beyond double precision, so the script computes L(φ_e, 1) = c_E Y_e/g by Lemma E of
congruences-4.md, with E₁ by PARI at the precision |Ñ| needs, and checks it against laws/heegner10.py's
double-precision L(φ_e, 1). Where that one resolves Ñ, it also runs laws/heegner10.py's own test.

usage: uv run --with numpy --with sympy --with cypari2 python proofs/congruences/vanish63.py [--max 3000]
"""
import argparse
import math
import sys
from pathlib import Path

import cypari2
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import heegner5                                                         # noqa: E402
from common import isprime, legendre                                    # noqa: E402
from heegner3 import eta2, gen, roots                                   # noqa: E402
from heegner4 import primroot                                           # noqa: E402
from heegner7 import phi                                                # noqa: E402
from heegner9 import mu                                                 # noqa: E402
from heegner10 import job, lval                                         # noqa: E402
from trivial import chi_e, trace                                        # noqa: E402

MODELS = {7: [1, -1, 0, -2, -1], 11: [0, -1, 1, -7, 10], 19: [0, 0, 1, -38, 90], 43: [0, 0, 1, -860, 9707],
          67: [0, 0, 1, -7370, 243528], 163: [0, 0, 1, -2174420, 1234136692]}


def cases(d, top):
    out = []
    for p in range(5, top):
        if p == d or not isprime(p) or legendre(-d, p) != 1:
            continue
        a = trace(d, p)
        for n in range(3, 49):
            if (p - 1) % n or n >= p - 1 or ((p - 1) // n) % 2:
                continue
            es = [e for e in range(1, n) if math.gcd(e, n) == 1]
            zero = [e for e in es if (1 - chi_e(a, d) * pow(a, e * (p - 1) // n - 1, p)) % p == 0]
            if zero:
                out.append((p, n, zero))
    return out


def lattice(pari, d, bits):
    """the curve, its periods, c_E with Λ_E = c_E O, z_d, π, and s₂ and the area of E₁ = ζ − s₂ z − π z̄/area"""
    E = pari.ellinit(MODELS[d], precision=bits)
    w = E.omega()
    c = min((a * w[0] + b * w[1] for a in range(-6, 7) for b in range(-6, 7) if a or b), key=lambda v: abs(v))
    area = abs(pari.imag(pari.conj(w[0]) * w[1]))
    pi = pari.Pi(precision=bits)
    z0 = (pari(123) / 1000 + pari(456) / 10000 * pari("I")) * c
    s2 = (pari.ellzeta(w, z0 + w[0], precision=bits) - pari.ellzeta(w, z0, precision=bits)
          - pi * pari.conj(w[0]) / area) / w[0]
    return w, c, (1 + pari.sqrt(-d, precision=bits)) / 2, pi, s2, area


def check(pari, d, p, n, extra):
    es = [e for e in range(1, n) if math.gcd(e, n) == 1]
    f = len(es)
    gr = primroot(p)
    ind = np.zeros(p, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i
        x = x * gr % p
    r = (-roots(d, p)[0]) % p                                           # z_d ≡ r mod 𝔭
    A, B = gen(d, p, r)
    Ld = [lval(d, p, r, ind, e, n)[0] for e in es]                      # double precision, as the law's script
    est = sum(math.log10(max((d * p) ** 0.25 * abs(L) / (math.pi * eta2(d)), 1e-300)) for L in Ld)
    bits = int(3.33 * max(40, est + extra)) + 64                       # cypari2 takes precision per call, in bits
    w, c, z, pi, s2, area = lattice(pari, d, bits)
    g = pari.sqrt(-d, precision=bits) * pari.conj(A + B * z)
    P = c / g
    ts = [t for t in range(1, (d * p + 1) // 2) if t % d and t % p]     # ξ(−t) E₁(−tP) = ξ(t) E₁(tP)
    E1 = {t: pari.ellzeta(w, t * P, precision=bits) - s2 * t * P - pi * pari.conj(t * P) / area for t in ts}
    eta = abs(pari.eta(z, 1, precision=bits)) ** 2
    G = [pari(0)] * n                                                   # Σ χ_E(t) E₁(tP) over ind(t) ≡ j mod n
    for t in ts:
        j = int(ind[t % p]) % n
        G[j] = G[j] + legendre(t, d) * E1[t]
    zeta = [pari.exp(2 * pi * pari("I") * j / n, precision=bits) for j in range(n)]
    prod, worst = pari(1), 0.0
    for e, L0 in zip(es, Ld):
        Y = sum(zeta[e * j % n] * G[j] for j in range(n))
        L = c * Y / g
        worst = max(worst, abs(complex(L) - L0) / max(abs(L0), 1e-3))
        prod *= pari.sqrtn(d * p, 4, precision=bits) * L / (pi * eta)
    m = f // 2
    u = mu(d, p, A, B) if m % 2 else 1
    Nt = u * prod * (pari.conj(A + B * z) / pari.sqrt(p, precision=bits)) ** m
    try:
        N = int(pari.round(pari.real(Nt)))
    except cypari2.PariError:                                           # beyond the working precision
        return None
    off = float(abs(Nt - N))
    if off > 1e-6:
        return None
    s = (2 * r - 1) % p                                                 # √−d mod 𝔭
    R = 1
    for k in (1 + e * (p - 1) // n for e in es):
        R = R * heegner5.esum(d, p, s, k) * pow(s, -(k + 1) // 2, p) % p
    return N, off, worst, R


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    args = ap.parse_args()
    heegner5.init({d: heegner5.torsion(d) for d in MODELS})
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    tot = {"cases": 0, "integer": 0, "+R": 0, "−R": 0, "law": 0, "law +R": 0}
    wL, wN = 0.0, 0.0
    for d in MODELS:
        for p, n, zero in cases(d, args.max):
            out, extra = None, 30
            while out is None and extra < 2000:
                out = check(pari, d, p, n, extra)
                extra *= 2
            N, off, worst, R = out
            _, _, o = job((d, p, n))
            tot["cases"] += 1
            tot["integer"] += off < 1e-6
            tot["+R"] += N % p == R
            tot["−R"] += N % p == -R % p and R % p != 0
            tot["law"] += o["res"]
            tot["law +R"] += o["+R"]
            wL, wN = max(wL, worst), max(wN, off)
            print(f"d = {d:>3}, p = {p:>4}, n = {n:>2}, φ(n) = {phi(n):>2}, factor 0 at e = {zero}: Ñ = {N}, "
                  f"≡ R: {'yes' if N % p == R else 'no'}" + (", and by heegner10.py" if o["res"] else ""))
    print(f"L(φ_e, 1) by Lemma E against heegner10.py to {wL:.1e}; Ñ within {wN:.1e} of an integer")
    print(f"(63) at vanishing factors, p < {args.max}: {tot['cases']} (d, p, n); Ñ an integer at {tot['integer']}, "
          f"≡ +R at {tot['+R']}, control −R at {tot['−R']}; heegner10.py resolves {tot['law']}, ≡ +R at "
          f"{tot['law +R']}")
    ok = tot["integer"] == tot["+R"] == tot["cases"] and tot["−R"] == 0 and tot["law +R"] == tot["law"]
    ok &= wL < 1e-8 and wN < 1e-6
    print("all checks hold" if ok else "FAILURE")


if __name__ == "__main__":
    main()
