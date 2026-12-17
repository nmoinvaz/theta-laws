"""
L(φ, 1) as a sum over torsion points, for φ((β)) = (β/𝔭) β with 𝔭 = (π) split and p ≡ 3 mod 4.

Let ζ*(z) = ζ(z) − G₂* z − π z̄/A on Λ_E, A the covolume, with G₂* of kappa.py. The Kronecker limit gives

    L(φ, 1) = (c̄_E / 2π̄) Σ_{t mod 𝔭} (t/𝔭) ζ*(t c̄_E/π̄),

and ζ*(P) = −(1/N) [A(P, P) + Σ_{2 ≤ i ≤ N−2} A(iP, P)] for P of order N, with A(u, v) = ζ(u + v) − ζ(u) − ζ(v)
= (℘'(u) − ℘'(v))/(2(℘(u) − ℘(v))) and A(P, P) = ℘''(P)/(2℘'(P)). The script checks, numerically:

- ζ* is Λ_E-periodic, which fixes G₂* independently of kappa.py;
- the torsion sum against the L-value of laws/heegner.py, from the approximate functional equation;
- the formula for ζ*(P) by addition, against ζ* itself.
"""
import math
import sys
from pathlib import Path

import cypari2

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))
from heegner import lval                                                 # noqa: E402

CURVES = {
    7: [1, -1, 0, -2, -1],
    11: [0, -1, 1, -7, 10],
    19: [0, 0, 1, -38, 90],
    43: [0, 0, 1, -860, 9707],
}
G2S = {7: "1/4", 11: "-2/3", 19: "-2", 43: "-12"}                       # from kappa.py
PRIMES = {7: [11, 23, 43, 67], 11: [23, 31, 47, 59], 19: [7, 11, 23, 43], 43: [11, 13, 31, 47]}


def main():
    pari = cypari2.Pari()
    pari.set_real_precision(60)
    worst = {"period": 0.0, "L": 0.0, "add": 0.0}
    n = 0
    for d, model in CURVES.items():
        E = pari.ellinit(model)
        w = E.omega()
        w1, w2 = w[0], w[1]
        c = min((a * w1 + b * w2 for a in range(-6, 7) for b in range(-6, 7) if a or b), key=lambda v: abs(v))
        om = (1 + pari.sqrt(-d)) / 2
        for v in (w1 / c, w2 / c):                                       # Λ_E = c O: both lie in Z + Z ω
            y = pari.imag(v) / pari.imag(om)
            assert abs(y - pari.round(y)) < 1e-30 and abs(pari.real(v - pari.round(y) * om)
                                                          - pari.round(pari.real(v - pari.round(y) * om))) < 1e-30
        area = abs(pari.imag(pari.conj(w1) * w2))
        g2s = pari(G2S[d])

        def zs(z):
            return pari.ellzeta(w, z) - g2s * z - pari.Pi() * pari.conj(z) / area

        z0 = pari("0.123 + 0.0456*I") * c
        worst["period"] = max(worst["period"], float(abs(zs(z0 + w1) - zs(z0))), float(abs(zs(z0 + w2) - zs(z0))))
        for p in PRIMES[d]:
            if p % 4 != 3 or pow(-d % p, (p - 1) // 2, p) != 1:
                continue
            r = next(x for x in range(p) if (x * x - x + (d + 1) // 4) % p == 0)  # ω ≡ r mod 𝔭
            cc = (d + 1) // 4
            A, B = next((a, b) for b in range(1, math.isqrt(4 * p // d) + 2) for a in range(-2 * p, 2 * p)
                        if a * a + a * b + cc * b * b == p and (a + b * r) % p == 0)
            pi = A + B * (1 + pari.sqrt(-d)) / 2                                 # generates 𝔭 = (p, ω − r)
            tot = 0
            for t in range(1, p):
                tot += (1 if pow(t, (p - 1) // 2, p) == 1 else -1) * zs(t * pari.conj(c) / pari.conj(pi))
            Lt = pari.conj(c) / (2 * pari.conj(pi)) * tot
            Ln, err = lval(d, p, r)
            worst["L"] = max(worst["L"], float(abs(complex(Lt) - Ln)))
            P = pari.conj(c) / pari.conj(pi)                                     # a point of order p
            v = [None] + [pari.ellwp(w, i * P, 1) for i in range(1, p)]          # [℘, ℘'] at iP
            wp = [None] + [x[0] for x in v[1:]]
            wd = [None] + [x[1] for x in v[1:]]
            wdd = 6 * wp[1] ** 2 - E[9] / 24                                     # ℘'' = 6℘² − g₂/2, g₂ = c₄/12
            s = wdd / (2 * wd[1]) + sum((wd[i] - wd[1]) / (2 * (wp[i] - wp[1])) for i in range(2, p - 1))
            worst["add"] = max(worst["add"], float(abs(-s / p - zs(P))))
            n += 1
            print(f"d = {d}, p = {p}: |torsion sum − L(φ, 1)| = {float(abs(complex(Lt) - Ln)):.1e}"
                  f" (L = {complex(Ln):.10f}, cut error {err:.1e})")
    print(f"{n} cases; ζ* periodic to {worst['period']:.1e}, torsion sum = L(φ, 1) to {worst['L']:.1e},"
          f" addition formula to {worst['add']:.1e}")
    ok = worst["period"] < 1e-30 and worst["L"] < 1e-12 and worst["add"] < 1e-30
    print("all checks hold" if ok else "FAILURE")


if __name__ == "__main__":
    main()
