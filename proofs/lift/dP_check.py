"""d(theta^j F / F)/dP at P = x2, as a rational number, for the forms and CM points of kz_dcheck (j = 1..5).
A wrong value of P is invisible at j where this vanishes."""

from fractions import Fraction as Fr
import mpmath as mp
import sympy as sp
import kz_pcheck as K
import kz_dcheck as DC

mp.mp.dps = 120
J = 5
P, e4, e6 = sp.symbols("P e4 e6")
U = sp.symbols("u0:%d" % (J + 2))


def polys_for(w0):
    def th(F):
        d = sp.diff
        r = d(F, P) * (P**2 - e4) / 12 + d(F, e4) * (-e6 / 3 + P * e4 / 3) + d(F, e6) * (-(e4**2) / 2 + P * e6 / 2)
        for i in range(J + 1):
            r += d(F, U[i]) * (U[i + 1] + sp.Rational(w0 + 2 * i, 12) * P * U[i])
        return sp.expand(r)

    F = U[0]
    out = [F]
    for _ in range(J):
        F = th(F)
        out.append(F)
    return out


for name, f in (("D-16q", "u"), ("D-16q", "g"), ("D-16q", "t2"), ("D-16q", "t4"), ("D-16", "u")):
    D, tau, jj = K.CM[name]
    a, b = K.model_ab(jj)
    N = 220
    E4, E6 = K.qser(tau, 4), K.qser(tau, 6)
    c2 = a * E6 / (b * E4)
    E2c = [Fr(1)] + [Fr(-24 * K.sigma(n, 1)) for n in range(1, N)]
    s, w0 = DC.form_series(f, N)
    us = [[Fr(x) for x in s]]
    for i in range(J):
        us.append(DC.Dq(us[-1], w0 + 2 * i, E2c))
    q = DC.qs(tau)
    v = [DC.evalq(c, q) for c in us]
    rho = [v[i] / v[0] / c2**i for i in range(J + 1)]
    rr = [Fr(str(mp.nstr(mp.re(r), 90))).limit_denominator(10**20) for r in rho]
    x2 = Fr(str(mp.nstr(mp.re(K.E2star(tau) / c2), 90))).limit_denominator(10**12)
    polys = polys_for(w0)
    sub = {
        P: sp.Rational(x2.numerator, x2.denominator),
        e4: sp.Rational(a.numerator, a.denominator),
        e6: sp.Rational(b.numerator, b.denominator),
    }
    sub.update({U[i]: sp.Rational(rr[i].numerator, rr[i].denominator) for i in range(J + 1)})
    vals = [sp.diff(polys[j], P).subs(sub) for j in range(1, J + 1)]
    print(
        name,
        f,
        "x2 =",
        x2,
        " dP_j (j=1..5):",
        [str(x) for x in vals],
        " factors:",
        [sp.factorint(abs(x.p)) if x != 0 else 0 for x in vals],
    )
