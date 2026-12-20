"""(191): the Heegner points of the CM curve of conductor d², d = 11, 19, 43, 67, 163, are 2 g₊(m) times a generator.

E is the optimal curve of conductor d² with complex multiplication by Q(√−d), of rank 1, and φ: X0(d²) → E its
modular parametrization, φ(τ) = Σ a_n/n e^{2πinτ} in C/Λ. For m ≡ 0, 3 mod 4 with d ∤ m and (−m/d) = 1, take β with
β² ≡ −m mod 4d², and let

    y_{−m} = Σ_Q φ(τ_Q) / u_Q,   τ_Q = (−B + √−m) / (2A),

over the Γ0(d²)-classes of forms Q = [A, B, C] of discriminant −m, primitive or not, with d² | A and B ≡ β mod 2d²;
u_Q is 3 or 2 for a multiple of x² + xy + y² or x² + y², else 1. With g₊ the forms of (190), from inert_weighted.py,
it checks that y_{−m} = 2 g₊(m) P for one of the two generators P of E(Q): at d = 11, y_{−m} = (S₊(7m)/2)·(4, 5).
That is, the trace lies in Z·P with no torsion, and is 0 exactly where L(E^(−m), 1) = 0. It also checks that the
other root −β gives the same point. Controls: x for μ in the counts at d = 11 and 19; y_{−m} without the forms that
are not primitive.

usage: uv run --with cypari2 --with numpy python laws/inert_heegner.py [d ...]
"""

import os
import sys
from fractions import Fraction

import cypari2

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inert_weighted import CURVES, EXPLICIT, GENUS, combine, genus_forms, legendre  # noqa: E402

TOP = {11: 1000, 19: 600, 43: 600, 67: 600, 163: 600}


def setup(pari, d):
    pari(f"E = ellinit({CURVES[d]}); an = ellan(E, 2000000); P = ellsaturation(E, [ellheegner(E)], 100)[1]; "
         "zP = ellpointtoz(E, P); om = E.omega")
    pari("phi(tau) = my(q = exp(2*Pi*I*tau), s = 0., qn = 1.); for(n = 1, #an, qn *= q; "
         "if(an[n], s += an[n] / n * qn); if(abs(qn) < 1e-62, return(s))); error(\"too few coefficients\")")
    pari("coords(z) = matsolve([real(om[1]), real(om[2]); imag(om[1]), imag(om[2])], [real(z); imag(z)])")


def heegner_forms(pari, N, D, beta):
    """one primitive form [A, B, C] per class of discriminant D with N | A and B ≡ β mod 2N"""
    h = int(pari.qfbclassno(D))
    found = {}
    a = 0
    while len(found) < h:
        a += 1
        A = N * a
        for j in range(2 * a):
            B = beta + 2 * N * (j - a)
            if (B * B - D) % (4 * A):
                continue
            C = (B * B - D) // (4 * A)
            if pari.gcd(pari.gcd(A, B), C) == 1:
                found.setdefault(str(pari.qfbred(pari.Qfb(A, B, C))), (A, B, C))
    return list(found.values())


def multiple(pari, z):
    """n with z ≡ n zP mod Λ"""
    for n in range(-1000, 1001):
        x = pari("coords")(z - n * pari("zP"))
        if max(abs(float(x[i, 0] - pari.round(x[i, 0]))) for i in range(2)) < 1e-30:
            return n
    raise ValueError("not a multiple of P")


def trace(pari, d, D, beta, primitive_only=False):
    """y_D as a rational multiple of P, summed over the conductors f with f² | D"""
    N = d * d
    total = Fraction(0)
    for f in range(1, int((-D) ** 0.5) + 1):
        if (-D) % (f * f) or (D // (f * f)) % 4 not in (0, 1) or (primitive_only and f > 1):
            continue
        D0 = D // (f * f)
        b0 = (beta * pow(f, -1, N)) % N
        if (b0 - D0) % 2:
            b0 += N
        z = sum((pari(f"phi(({-B} + sqrt({D0})) / (2 * {A}))") for A, B, C in heegner_forms(pari, N, D0, b0)),
                pari(0))
        total += Fraction(multiple(pari, z), {-3: 3, -4: 2}.get(D0, 1))
    return total


def forms(pari, d, top):
    """g₊ to m = top, and at d = 11, 19 also g₊ with x for μ"""
    if d in EXPLICIT:
        data = EXPLICIT[d]
        g = combine(pari, d, data, data["q"], top)[1]
        gx = combine(pari, d, data, data["q"], top, mu_of=lambda G: (1, 0, 0))[1]
        return g, gx
    _, _, g, _ = genus_forms(pari, d, GENUS[d]["q"], max(top, GENUS[d]["top"]))
    return g[1], None


def run(pari, d):
    top = TOP[d]
    N = d * d
    g, gx = forms(pari, d, top)
    setup(pari, d)
    rows = []
    for m in range(3, top + 1):
        if m % d == 0 or m % 4 in (1, 2) or legendre(-m, d) != 1:
            continue
        beta = next(b for b in range(2 * N) if (b * b + m) % (4 * N) == 0)
        y = trace(pari, d, -m, beta)
        rows.append((m, bool(pari.isfundamental(-m)), y, Fraction(g[m]), beta))
    ratios = sorted({str(y / gm) for m, _, y, gm, _ in rows if gm})
    zeros = all((y == 0) == (gm == 0) for _, _, y, gm, _ in rows)
    nonf = sum(1 for r in rows if not r[1])
    print(f"d = {d}, P = {pari('P')}: y_(−m)/g₊(m) = {', '.join(ratios)} at all {len(rows)} m ≤ {top} "
          f"({nonf} not fundamental); y = 0 exactly where g₊ = 0: {zeros}; "
          f"zero at {sum(1 for r in rows if r[2] == 0)}", flush=True)
    sample = [r for r in rows if r[0] <= 3 * top // 10]
    same = all(trace(pari, d, -m, (-b) % (2 * N)) == y for m, _, y, _, b in sample)
    print(f"  the other root −β gives the same y_(−m) at all {len(sample)} m ≤ {3 * top // 10}: {same}")
    if gx is not None:
        cx = sum(1 for m, _, y, _, _ in rows if gx[m] and y / Fraction(gx[m]) == Fraction(ratios[0]))
        print(f"  control, x for μ: y_(−m) = {ratios[0]}·g(m) P at {cx} of {len(rows)}")
    nonfund = [r for r in rows if not r[1]]
    cp = sum(1 for m, _, y, gm, _ in nonfund if trace(pari, d, -m, next(
        b for b in range(2 * N) if (b * b + m) % (4 * N) == 0), primitive_only=True) == y)
    print(f"  control, primitive forms only: the same y_(−m) at {cp} of the {len(nonfund)} m not fundamental")
    print("  y_(−m)/P:", [(m, str(y)) for m, _, y, _, _ in rows[:16]])


def main():
    pari = cypari2.Pari()
    pari.allocatemem(8 * 10**9)
    pari.set_real_precision(60)
    for d in [int(a) for a in sys.argv[1:]] or [11, 19, 43, 67, 163]:
        run(pari, d)


if __name__ == "__main__":
    main()
