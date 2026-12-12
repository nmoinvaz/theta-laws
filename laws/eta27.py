"""Law 47: RVZ's second and third branches are the Taylor coefficients of η³ at τ₁ = (−1 + 3√−3)/2.

τ₁ has discriminant −27. There x₁ = θ₂⁴/θ₃⁴ and e₁ = E₂*/θ₃⁴ lie in Q(ω, ∛2):

    3 x₁ = −125 − 253ω + 200∛2 + 100∛2 ω − 80∛4 + 80∛4 ω
    3 e₁ = −80 − 160ω + 128∛2 + 64∛2 ω − 50∛4 + 50∛4 ω

With T_n the Taylor coefficient of η³ (weight 3/2) at τ₁, and b_n, c_n RVZ's polynomials of their Theorem 3,
b₀ = 1, b₁ = 9t², c₀ = t, c₁ = 1 + t³, both with x_{n+1} = (1 − 8t³) x_n′ + (16n + 9) t² x_n − 4n(2n + 1) t x_{n−1},

    (47) (−16/e₁)^n T_n = b_n(0), −2 c_n(0), 0   at n ≡ 0, 1, 2 mod 3.

The script checks (47) exactly over Q(ω, ∛2) at every n ≤ --top, and x₁, e₁ against mpmath to 60 digits.

Controls: η³ at z₃, where b appears and c does not; η (weight 1/2) at τ₁; +16/e₁ for −16/e₁.

usage: uv run --with numpy --with mpmath python laws/eta27.py [--top 240]
"""

import argparse
from fractions import Fraction

import mpmath as mp

from rvz7d import Quad
from taylor import exact


class K:
    """Σ c[i][j] ∛2^i ω^j over i < 3, j < 2, with ω² = −1 − ω and ∛2³ = 2"""

    def __init__(self, c=None):
        self.c = c or [[Fraction(0)] * 2 for _ in range(3)]

    @staticmethod
    def of(x):
        k = K()
        k.c[0][0] = Fraction(x)
        return k

    def __add__(self, o):
        o = o if isinstance(o, K) else K.of(o)
        return K([[self.c[i][j] + o.c[i][j] for j in range(2)] for i in range(3)])

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, K) else K.of(o)
        out = [[Fraction(0)] * 2 for _ in range(3)]
        for i1 in range(3):
            for j1 in range(2):
                a = self.c[i1][j1]
                if not a:
                    continue
                for i2 in range(3):
                    for j2 in range(2):
                        b = o.c[i2][j2]
                        if not b:
                            continue
                        i, v = i1 + i2, a * b
                        if i >= 3:
                            i, v = i - 3, 2 * v
                        if j1 + j2 < 2:
                            out[i][j1 + j2] += v
                        else:
                            out[i][0] -= v
                            out[i][1] -= v
        return K(out)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = o if isinstance(o, K) else K.of(o)
        return self.c == o.c

    def num(self):
        cr, w = mp.cbrt(2), mp.mpc(-0.5, mp.sqrt(3) / 2)
        return sum(self.c[i][j] * cr ** i * w ** j for i in range(3) for j in range(2))


def element(coeffs, den):
    """Σ coeffs[2i + j] ∛2^i ω^j / den"""
    k = K()
    for i in range(3):
        for j in range(2):
            k.c[i][j] = Fraction(coeffs[2 * i + j], den)
    return k


X1 = element([-125, -253, 200, 100, -80, 80], 3)
E1 = element([-80, -160, 128, 64, -50, 50], 3)


def inverse(x):
    """x⁻¹ in Q(ω, ∛2), by solving x y = 1 over the basis"""
    basis = [element([1 if t == s else 0 for t in range(6)], 1) for s in range(6)]
    cols = [x * b for b in basis]
    M = [[cols[s].c[t // 2][t % 2] for s in range(6)] + [Fraction(1 if t == 0 else 0)] for t in range(6)]
    for col in range(6):
        piv = next(r for r in range(col, 6) if M[r][col])
        M[col], M[piv] = M[piv], M[col]
        M[col] = [v / M[col][col] for v in M[col]]
        for r in range(6):
            if r != col and M[r][col]:
                M[r] = [a - M[r][col] * b for a, b in zip(M[r], M[col])]
    return element([M[t][6] for t in range(6)], 1)


def branches(top):
    """b_n(0) and c_n(0) for n ≤ top from RVZ's recursion"""
    def mul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out

    def add(*ps):
        n = max(len(p) for p in ps)
        return [sum(p[i] if i < len(p) else 0 for p in ps) for i in range(n)]

    def der(a):
        return [i * a[i] for i in range(1, len(a))] or [0]

    out = []
    for seq in ([[1], [0, 0, 9]], [[0, 1], [1, 0, 0, 1]]):
        for n in range(1, top):
            seq.append(add(mul([1, 0, 0, -8], der(seq[n])), mul([0, 0, 16 * n + 9], seq[n]),
                           mul([0, -4 * n * (2 * n + 1)], seq[n - 1])))
        out.append([p[0] for p in seq])
    return out


def predicted(b, c, n):
    return (b[n], -2 * c[n], 0)[n % 3]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--top", type=int, default=240)
    args = ap.parse_args()
    mp.mp.dps = 70
    s3 = mp.sqrt(3)
    tau = (-1 + 3j * s3) / 2
    q = mp.exp(mp.pi * 1j * tau)
    t2, t3 = mp.jtheta(2, 0, q), mp.jtheta(3, 0, q)
    e2 = 1 - 24 * mp.nsum(lambda n: n * q ** (2 * n) / (1 - q ** (2 * n)), [1, mp.inf])
    dx = abs(X1.num() - t2 ** 4 / t3 ** 4)
    de = abs(E1.num() - (e2 - 3 / (mp.pi * mp.im(tau))) / t3 ** 4)
    b, c = branches(args.top + 1)
    top = args.top
    rho = inverse(E1) * -16
    T = exact(top, X1, 1 + X1 * -1, E1, (0, 0), Fraction(3, 2))
    Tw = exact(top, X1, 1 + X1 * -1, E1, (0, 0), Fraction(1, 2))
    ok = {0: 0, 1: 0, 2: 0}
    n_of = {0: 0, 1: 0, 2: 0}
    ctrl_sign = ctrl_eta = 0
    scale = K.of(1)
    for n in range(top + 1):
        v = T[n] * scale
        n_of[n % 3] += 1
        ok[n % 3] += v == predicted(b, c, n)
        ctrl_eta += (Tw[n] * scale) == predicted(b, c, n)
        ctrl_sign += (v * (-1) ** n) == predicted(b, c, n)
        scale = scale * rho
    # η³ at z₃ = (1 + √−3)/2: geometric in b at n ≡ 0 mod 3, zero elsewhere, so no c
    H = Fraction(1, 2)
    Tz = exact(top, Quad(-3, H, H), Quad(-3, H, -H), Quad(-3, 0), (0, 0), Fraction(3, 2))
    zc = sum(1 for n in range(top + 1) if n % 3 == 1 and (Tz[n].a or Tz[n].b))
    print(f"(47) at τ₁ = (−1 + 3√−3)/2, exactly, n ≤ {top}")
    print(f"  x₁, e₁ against mpmath: {mp.nstr(dx, 3)}, {mp.nstr(de, 3)}")
    for r, label in ((0, "b_n(0), n ≡ 0"), (1, "−2 c_n(0), n ≡ 1"), (2, "0, n ≡ 2")):
        print(f"  {label:18s} mod 3: {ok[r]}/{n_of[r]}")
    print(f"  b₃ₙ(0): {[b[3 * n] for n in range(5)]}; c₃ₙ₊₁(0): {[c[3 * n + 1] for n in range(5)]}")
    print(f"controls: +16/e₁ for −16/e₁: {ctrl_sign}/{top + 1} (n even and the zeros); η for η³: {ctrl_eta}/{top + 1}; "
          f"η³ at z₃ nonzero at n ≡ 1 mod 3: {zc}")


if __name__ == "__main__":
    main()
