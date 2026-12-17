"""
Lemma E and the constant of Theorem I in congruences-4.md, against the L-values of the laws' scripts.

For φ_e = ξ_e β of conductor 𝔣, with g a generator of 𝔣̄ and P = c_E/g, Lemma E says

    Y_e = g L(φ_e, 1)/c_E = ½ Σ_{t ∈ (O/𝔣̄)^×} ξ_e(t̄) E₁(tP),   E₁(Q) = −(1/N) Σ_{i=1}^{N−2} A(iQ, Q),

with E₁ = ζ − s₂ z − π z̄/area on Λ_E = c_E O, and Theorem I that

    Π_e V_e = 2^f (d/κ)^(−f/4) ζ_E^f q^(f/4) g^(−f) Π_e Y_e,

κ = 1 in (61), (62) and d in (63). The script takes the first cases of (61) at split and inert p, (62) and (63) in five
fields, computes L(φ_e, 1) as laws/heegner4.py, heegner6.py and heegner10.py do, and E₁ by PARI at 50 digits. It
checks both formulas, the addition formula at t = 1, and that Ñ of the law, from the V_e, is an integer and equals
the law's prefactor times the right side.

usage: uv run --with numpy --with sympy --with cypari2 python proofs/congruences/integral.py
"""
import cmath
import math
import sys
from pathlib import Path

import cypari2
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "laws"))
from common import isprime, legendre                                    # noqa: E402
from heegner3 import eta2, field, gen, roots                             # noqa: E402
from heegner4 import lval as lval_split, primroot                       # noqa: E402
from heegner6 import logtable, lval as lval_inert                       # noqa: E402
from heegner7 import phi                                                 # noqa: E402
from heegner9 import mu                                                  # noqa: E402
from heegner10 import lval as lval_even                                  # noqa: E402

MODELS = {2: [0, 1, 0, -3, 1], 7: [1, -1, 0, -2, -1], 11: [0, -1, 1, -7, 10], 19: [0, 0, 1, -38, 90],
          43: [0, 0, 1, -860, 9707]}


def lattice(pari, d):
    """PARI's curve and periods, c_E with Λ_E = c_E O, s₂ and the covolume"""
    E = pari.ellinit(MODELS[d])
    w = E.omega()
    w1, w2 = w[0], w[1]
    c = min((a * w1 + b * w2 for a in range(-6, 7) for b in range(-6, 7) if a or b), key=lambda v: abs(v))
    z = pari.sqrt(-2) if d == 2 else (1 + pari.sqrt(-d)) / 2
    for v in (w1 / c, w2 / c):                                           # both lie in Z + Z z_d
        y = pari.imag(v) / pari.imag(z)
        x = pari.real(v - pari.round(y) * z)
        assert abs(y - pari.round(y)) < 1e-30 and abs(x - pari.round(x)) < 1e-30
    area = abs(pari.imag(pari.conj(w1) * w2))
    z0 = pari("0.123 + 0.0456*I") * c
    eta1 = pari.ellzeta(w, z0 + w1) - pari.ellzeta(w, z0)
    s2 = (eta1 - pari.Pi() * pari.conj(w1) / area) / w1
    return E, w, c, s2, area, z


def e1(pari, w, s2, area, z):
    return pari.ellzeta(w, z) - s2 * z - pari.Pi() * pari.conj(z) / area


def cases():
    """(kind, d, p, n): the first of each kind per field, with n < q − 1 and q − 1 > n"""
    out = []
    for d in MODELS:
        want = {"61s", "62", "61i"} | ({"63"} if d != 2 else set())
        for p in range(3, 400):
            if not want or not isprime(p) or (2 * d) % p == 0:
                continue
            split = legendre(-d % p, p) == 1 if d != 2 else legendre(-2 % p, p) == 1
            q = p if split else p * p
            if not split and p > 13:
                continue
            for n in range(3, 25):
                if (q - 1) % n or (q - 1) // n == 1:
                    continue
                odd = ((q - 1) // n) % 2 == 1
                kind = ("61s" if phi(n) % 4 == 0 else "62") if split and odd else \
                    ("63" if split and d != 2 else None) if split else ("61i" if odd and phi(n) % 4 == 0 else None)
                if kind in want:
                    want.discard(kind)
                    out.append((kind, d, p, n))
    return out


def main():
    pari = cypari2.Pari()
    pari.set_real_precision(50)
    worst = {"L": 0.0, "add": 0.0, "N": 0.0, "int": 0.0}
    for kind, d, p, n in cases():
        E, w, c, s2, area, zp = lattice(pari, d)
        zc, b1, cc, D = field(d)
        es = [e for e in range(1, n) if math.gcd(e, n) == 1]
        f = len(es)
        kappa = d if kind == "63" else 1
        if kind == "61i":
            T = logtable(d, p, n)
            g = pari(p)
            ts = [(a, b) for a in range(p) for b in range(p) if a or b]
            pts = {t: (t[0] + t[1] * zp) * c / g for t in ts}
            chi = {t: int(T[(t[0] + t[1] * b1) % p, (-t[1]) % p]) for t in ts}      # ind of t̄
            Ls = [lval_inert(d, p, T, e, n)[0] for e in es]
            q, pib = p * p, complex(p)
        else:
            gr = primroot(p)
            ind = np.zeros(p, dtype=np.int64)
            x = 1
            for i in range(p - 1):
                ind[x] = i
                x = x * gr % p
            r = (-roots(d, p)[0]) % p
            A, B = gen(d, p, r)
            pib = complex(A + B * zc).conjugate()
            if kind == "63":
                g = pari.sqrt(-d) * pari.conj(A + B * zp)
                ts = [t for t in range(1, d * p) if t % d and t % p]
                chi = {t: int(ind[t % p]) for t in ts}
                Ls = [lval_even(d, p, r, ind, e, n)[0] for e in es]
            else:
                g = pari.conj(A + B * zp)
                ts = list(range(1, p))
                chi = {t: int(ind[t]) for t in ts}
                Ls = [lval_split(d, p, r, ind, e, n)[0] for e in es]
            pts = {t: t * c / g for t in ts}
            q = p
        vals = {t: complex(e1(pari, w, s2, area, pts[t])) for t in ts}
        Ys, errL = [], 0.0
        for e, L in zip(es, Ls):
            Y = 0.5 * sum(cmath.exp(2j * math.pi * e * chi[t] / n) * (legendre(t, d) if kind == "63" else 1) * vals[t]
                          for t in ts)
            Ys.append(Y)
            errL = max(errL, abs(complex(g) * L / complex(c) - Y) / max(abs(Y), 1))    # relative, or absolute near 0
        worst["L"] = max(worst["L"], errL)
        Q = pts[ts[0]]                                                    # the addition formula at one point
        N = d * p if kind == "63" else p
        wp = [pari.ellwp(w, i * Q, 1) for i in range(1, N - 1)]
        s = (6 * wp[0][0] ** 2 - E[9] / 24) / (2 * wp[0][1])
        s += sum((v[1] - wp[0][1]) / (2 * (v[0] - wp[0][0])) for v in wp[1:])
        worst["add"] = max(worst["add"], float(abs(-s / N - e1(pari, w, s2, area, Q))))
        s2r = math.sqrt(2) if d == 2 else 1
        V = [(kappa * q) ** 0.25 * L / (math.pi * eta2(d)) * s2r for L in Ls]
        PV, PY = np.prod(V), np.prod(Ys)
        zE = complex(c) / abs(complex(c))
        rhs = 2 ** f * (d / kappa) ** (-f / 4) * zE ** f * q ** (f / 4) * complex(g) ** (-f) * PY
        worst["N"] = max(worst["N"], abs(PV - rhs) / max(abs(PV), 1))
        if kind == "61s" or kind == "61i":
            pre = (-1) ** (f // 4) * (pib / pib.conjugate()) ** (f // 4)
        else:
            A, B = gen(d, p, (-roots(d, p)[0]) % p)
            u = mu(d, p, A, B) if (f // 2) % 2 else 1
            pre = u * ((1j if kind == "62" else 1) * pib / math.sqrt(p)) ** (f // 2)
        Nt = pre * PV
        worst["int"] = max(worst["int"], abs(Nt - round(Nt.real)))
        print(f"{kind:>3} d = {d:>2}, p = {p:>3}, n = {n:>2}: Ñ = {round(Nt.real)}, Lemma E to {errL:.1e}")
    print(f"Lemma E to {worst['L']:.1e}, addition formula to {worst['add']:.1e}, constant of Theorem I to"
          f" {worst['N']:.1e}, Ñ within {worst['int']:.1e} of an integer")
    ok = worst["L"] < 1e-9 and worst["add"] < 1e-30 and worst["N"] < 1e-9 and worst["int"] < 1e-6
    print("all checks hold" if ok else "FAILURE")


if __name__ == "__main__":
    main()
