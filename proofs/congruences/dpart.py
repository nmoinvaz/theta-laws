"""
Lemma L of congruences-5.md: the torsion sum of (63) split into its √−d- and p-parts, and its d-adic size.

In (63), P = c_E/(√−d π̄_𝔭) has order dp. With P_d and P_p its parts of order d and p, Lemma L says

    Y_e = ½ Σ_{t_d ∈ F_d^×, t_p ∈ F_p^×} χ_E(t_d) χ^e(t_p) A(t_d P_d, t_p P_p),   A(u, v) = ζ(u + v) − ζ(u) − ζ(v),

and that v_d(Σ_{t_d} χ_E(t_d) λ(t_d P_d, Q)) ≥ 1/2 for every point Q of order prime to d, with λ the chord slope in
the minimal model. The script checks

- the first formula against Y_e = g L(φ_e, 1)/c_E, with L(φ_e, 1) from laws/heegner10.py, at the (63) cases of
  integral.py;
- the bound at Q of order 2 and 3, where Π_Q S(Q)² over the nonzero Q of that order is rational: its d-adic
  valuation against the bound, the number of Q, and the same product without the character χ_E.

PARI at 1100 bits; the rational number is recognized by bestappr and checked at 250 digits.

usage: uv run --with numpy --with sympy --with cypari2 python proofs/congruences/dpart.py
"""
import cmath
import math
import sys
from pathlib import Path

import cypari2
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))
from common import legendre                                             # noqa: E402
from heegner3 import gen, roots                                         # noqa: E402
from heegner4 import primroot                                           # noqa: E402
from heegner10 import lval                                              # noqa: E402

MODELS = {7: [1, -1, 0, -2, -1], 11: [0, -1, 1, -7, 10], 19: [0, 0, 1, -38, 90], 43: [0, 0, 1, -860, 9707],
          67: [0, 0, 1, -7370, 243528], 163: [0, 0, 1, -2174420, 1234136692]}
CASES = [(7, 11, 5), (11, 23, 11), (19, 7, 3), (43, 11, 5)]


BITS = 1100                                                            # cypari2 takes precision per call, in bits


def setup(pari, d):
    E = pari.ellinit(MODELS[d], precision=BITS)
    assert abs(int(E[11])) == d ** 3                                    # |Δ| = d³
    w = E.omega()
    c = min((a * w[0] + b * w[1] for a in range(-6, 7) for b in range(-6, 7) if a or b), key=lambda v: abs(v))
    z = (1 + pari.sqrt(-d, precision=BITS)) / 2
    return E, w, c, z


def slope(pari, E, w, u, v):
    """chord slope through the points u ≠ ±v of C/Λ, in the model of E"""
    a, b = pari.ellwp(w, u, 1, precision=BITS), pari.ellwp(w, v, 1, precision=BITS)
    return (a[1] - b[1]) / (2 * (a[0] - b[0])) - E[0] / 2


def addition(pari, E, w, u, v):
    """A(u, v) = ζ(u + v) − ζ(u) − ζ(v)"""
    return sum(s * pari.ellzeta(w, x, precision=BITS) for s, x in ((1, u + v), (-1, u), (-1, v)))


def formula(pari):
    worst = 0.0
    for d, p, n in CASES:
        E, w, c, z = setup(pari, d)
        r = (-roots(d, p)[0]) % p
        A, B = gen(d, p, r)
        g = pari.sqrt(-d, precision=BITS) * pari.conj(A + B * z)
        P = c / g
        u = pow(p, -1, d) * p                                           # u ≡ 1 mod d, ≡ 0 mod p
        Pd, Pp = u * P, (1 - u) * P
        gr = primroot(p)
        ind = np.zeros(p, dtype=np.int64)
        x = 1
        for i in range(p - 1):
            ind[x] = i
            x = x * gr % p
        Aval = {(td, tp): complex(addition(pari, E, w, td * Pd, tp * Pp)) for td in range(1, d) for tp in range(1, p)}
        for e in (e for e in range(1, n) if math.gcd(e, n) == 1):
            Y = 0.5 * sum(legendre(td, d) * cmath.exp(2j * math.pi * e * ind[tp] / n) * a
                          for (td, tp), a in Aval.items())
            L, _ = lval(d, p, r, ind, e, n)
            worst = max(worst, abs(complex(g) * L / complex(c) - Y) / max(abs(Y), 1))
    print(f"Y_e from the split sum against g L(φ_e, 1)/c_E at {len(CASES)} cases of (63): to {worst:.1e}")
    return worst < 1e-9


def show(v):
    return "∞" if v is None else v                                   # the product is 0


def vd(pari, x, d):
    q = pari.bestappr(x, pari("10^120"))
    assert abs(x - q) < pari("10^-250") * max(1, abs(q)), "not rational"
    return int(pari.valuation(q, d)) if q != 0 else None, q


def bound(pari):
    ok = True
    for d in MODELS:
        E, w, c, z = setup(pari, d)
        Pd = c / pari.sqrt(-d, precision=BITS)
        for m in (2, 3):
            Qs = [(a * c + b * c * z) / m for a in range(m) for b in range(m) if a or b]
            prod, ctrl = pari(1), pari(1)
            for Q in Qs:
                lam = [slope(pari, E, w, t * Pd, Q) for t in range(1, d)]
                S = sum(legendre(t, d) * lam[t - 1] for t in range(1, d))
                prod *= S * S
                ctrl *= sum(lam) ** 2
            v, _ = vd(pari, pari.real(prod), d)
            v0, _ = vd(pari, pari.real(ctrl), d)
            need = len(Qs)                                              # v_d(S²) ≥ 1 for each Q
            naive = len(Qs) * (1 / 2 - 1 / (d - 1))                     # v_d(S²) ≥ 2(1/4 − 1/(2(d − 1))) per Q
            ok &= v is None or v >= need
            print(f"d = {d:>3}, Q of order {m}: v_d(Π S²) = {show(v)}, Lemma L bound {need}, slope-by-slope bound "
                  f"{naive:.2f}; without χ_E, v_d = {show(v0)}")
    return ok


def main():
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    ok = formula(pari)
    ok &= bound(pari)
    print("all checks hold" if ok else "FAILURE")


if __name__ == "__main__":
    main()
