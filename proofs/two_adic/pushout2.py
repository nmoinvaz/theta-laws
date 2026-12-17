"""(82): the hypotheses under which L_A/L_B is a pushout function of T on C₂, in Fisher, arXiv:1509.03234, §7 and §10.

K = Q(ν), ν = √−2, E_D: y² = x(x² + 4Dx + 2D²), T = (0, 0), and in P³ with coordinates (l, m, s, t)

    C₂:  Q_A = D W(l, m) − ξ s² = 0,  Q_B = V(l, m) − ξ t² = 0,
    V = (1 − ν)(l² − m²) − 2lm,  W = (1 + ν)(l² − m²) − 2lm,

as in two-adic-2.md. The script checks, symbolically in D, ξ and β:

1. the binary quartic det(u A + w B) of the pencil is ξ² u w R(u, w), with four distinct roots for D, ξ ≠ 0, so C₂ is
   a non-singular quadric intersection and Q_A, Q_B are two of its four cones; the Jacobian of y² = u w R(u, w),
   from the invariants I and J, has j = 8000, as E_D does;
2. R has discriminant 32D², not a square in K, so the other two cones are conjugate over K(√2), and x² + 4Dx + 2D²
   has no root in K: T is the one point of order 2 in E_D(K);
3. the cone points of the table in two-adic-2.md lie on their cones, for β = b₀ + b₁σ in L = K(σ), σ² = ν, and
   β' = b₀ + b₁σ' in L' = K(σ'), σ'² = −ν, at x = ±1, with u' = σ'³ + σ'² − 1 of norm −1;
4. the planes of fisher2.py at those points are the tangent planes there: half the gradient of the cone.

usage: uv run -q --with sympy python proofs/two_adic/pushout2.py
"""
import sympy as sp

NU = sp.sqrt(2) * sp.I
l, m, s, t, u, w, D, xi, b0, b1 = sp.symbols("l m s t u w D xi b0 b1")         # noqa: E741


def zero(e):
    return sp.expand(e) == 0


def V(a, b):
    return (1 - NU) * (a**2 - b**2) - 2 * a * b


def W(a, b):
    return (1 + NU) * (a**2 - b**2) - 2 * a * b


def mul(x, y, c):
    """(x₀ + x₁σ)(y₀ + y₁σ) with σ² = c"""
    return (sp.expand(x[0] * y[0] + c * x[1] * y[1]), sp.expand(x[0] * y[1] + x[1] * y[0]))


def norm(x, c):
    return sp.expand(x[0] ** 2 - c * x[1] ** 2)


def gradient(q, point, coords):
    """half the gradient of the quadratic form q at the point: the tangent plane's coefficients"""
    return [sp.expand(sp.diff(q, v).subs(dict(zip(coords, point))) / 2) for v in coords]


def proportional(a, b):
    return all(zero(a[i] * b[j] - a[j] * b[i]) for i in range(len(a)) for j in range(len(a)))


def pencil():
    X = [l, m, s, t]
    QA, QB = D * W(l, m) - xi * s**2, V(l, m) - xi * t**2
    A = sp.hessian(QA, X) / 2
    B = sp.hessian(QB, X) / 2
    F = sp.expand((u * A + w * B).det())
    R = sp.expand(sp.cancel(F / (xi**2 * u * w)))
    assert sp.Poly(R, u, w).is_homogeneous and sp.Poly(R, u, w).total_degree() == 2
    a, b, c = (R.coeff(u, 2).coeff(w, 0), R.coeff(u, 1).coeff(w, 1), R.coeff(u, 0).coeff(w, 2))
    disc = sp.expand(b**2 - 4 * a * c)
    assert zero(a + 2 * NU * D**2) and zero(b + 8 * D) and zero(c - 2 * NU) and zero(disc - 32 * D**2)
    print("det(uA + wB) = ξ² u w R(u, w), R = −2νD² u² − 8D uw + 2ν w², disc R = 32D²")
    print("  for D, ξ ≠ 0 the four roots are distinct: C₂ is non-singular, and Q_A, Q_B are the cones at w = 0, u = 0")
    g = sp.Poly(sp.expand(u * w * R), u, w)
    qa, qb, qc, qd, qe = (g.coeff_monomial(u ** (4 - i) * w**i) for i in range(5))
    inv_i = sp.expand(12 * qa * qe - 3 * qb * qd + qc**2)
    inv_j = sp.expand(72 * qa * qc * qe + 9 * qb * qc * qd - 27 * qa * qd**2 - 27 * qe * qb**2 - 2 * qc**3)
    j = sp.simplify(1728 * 4 * inv_i**3 / (4 * inv_i**3 - inv_j**2))
    assert zero(inv_i - 40 * D**2) and zero(inv_j - 448 * D**3) and j == 8000
    print("  u w R has invariants I = 40D², J = 448D³: its Jacobian has j = 8000, as E_D does")
    x = sp.symbols("x")
    split = sp.factor_list(x**2 - 2, extension=NU)[1]
    assert len(split) == 1                                              # √2 ∉ K
    assert len(sp.factor_list(x**2 - 2, extension=sp.sqrt(2))[1]) == 2  # control: it splits over Q(√2)
    tors = sp.factor_list(x**2 + 4 * x + 2, extension=NU)[1]
    assert len(tors) == 1
    print("x² − 2 and x² + 4x + 2 are irreducible over K: the other two cones are conjugate over K(√2), and "
          "E_D(K)[2] = {O, T} (scale x by D)")


def cones():
    lam1 = norm((b0, b1), NU)                                           # λ = N(β), row (I)
    z = mul((b0, b1), (1, -1), NU)                                      # β(1 − σ)
    for x in (1, -1):
        Dx = x * lam1
        PA = (1, x, NU)
        PB = (NU * z[0] - z[1], -(1 - NU) * z[1], NU * (1 - NU))
        QA, QB = Dx * W(l, m) - lam1 * s**2, V(l, m) - lam1 * t**2
        assert zero(QA.subs({l: PA[0], m: PA[1], s: PA[2]}))
        assert zero(QB.subs({l: PB[0], m: PB[1], t: PB[2]}))
        cA = (1 + NU - x, -((1 + NU) * x + 1), -x * NU)                 # fisher2.py, CA1
        cB = ((1 - NU) * PB[0] - PB[1], -((1 - NU) * PB[1] + PB[0]), -lam1 * PB[2])
        assert proportional(cA, gradient(QA, PA, (l, m, s)))
        assert proportional(cB, gradient(QB, PB, (l, m, t)))
    print("row (I), ξ = λ = N(β), x = ±1: both points lie on their cones, and fisher2.py's planes are tangent there")
    lam2 = norm((b0, b1), -NU)                                          # λ = N(β'), row (II)
    up = (-1 - NU, -NU)                                                 # u' = σ'³ + σ'² − 1
    assert zero(norm(up, -NU) + 1)
    for x in (1, -1):
        Dx = x * lam2
        z = mul((b0, b1), (1, 1), -NU)                                  # β'(1 + σ')
        if x == -1:
            z = mul(z, up, -NU)
        PA = (NU * z[0] - z[1], -(1 + NU) * z[1], NU * lam2 * (1 + NU))
        PB = (1, 1, NU)
        QA, QB = Dx * W(l, m) - s**2, V(l, m) - t**2
        assert zero(QA.subs({l: PA[0], m: PA[1], s: PA[2]}))
        assert zero(QB.subs({l: PB[0], m: PB[1], t: PB[2]}))
        cA = (Dx * ((1 + NU) * PA[0] - PA[1]), -Dx * ((1 + NU) * PA[1] + PA[0]), -PA[2])     # fisher2.py, cA
        cB = (-NU, NU - 2, -NU)                                         # fisher2.py, CB2
        assert proportional(cA, gradient(QA, PA, (l, m, s)))
        assert proportional(cB, gradient(QB, PB, (l, m, t)))
    print("row (II), ξ = 1, λ = N(β'), x = ±1: both points lie on their cones, and fisher2.py's planes are tangent "
          "there; N(u') = −1")


def main():
    pencil()
    cones()
    print("all checks hold")


if __name__ == "__main__":
    main()
