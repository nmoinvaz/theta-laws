"""(192): the CM points of the non-split Cartan curve X_ns⁺(11), where 11 is inert, are g₋(m) times a generator.

X_ns⁺(11) is the curve 121b1, Y² + 11Y = X³ + 11X² + 33X, with E(Q) = Z·(0, 0). With Halberstadt's isomorphism, which
puts the five cusps at the zeros of Y − 11/X and so sums them to 5·∞, the j-map is j = h(X, Y)/(XY − 11)¹¹ as given by
Schoof and Tzanakis. For a discriminant −n with 11 inert, the point of X_ns⁺(11) above j(O_{−n}) that is rational over
Q(j(O_{−n})) is a CM point; T_{−n} is the sum of its conjugates, a point of E(Q). For m ≡ 0, 3 mod 4 with
(−m/11) = −1, let

    y_{−m} = Σ_{f² | m} T_{−m/f²} / u_{−m/f²},   u = 3, 2 at −3, −4, else 1.

The script checks y_{−m} = g₋(m)·(0, 0) for every such m ≤ 400, with g₋ = S₋(7m)/2 the weighted count of (190). It
also checks the table of Kohen and Sirolli for the curve of conductor 17²: their multiples m(D) are −g₋(|D|), with g₋
the form of Kohnen's plus space of level 4·17² supported on (D/17) = −1. Controls: x for μ in the counts; y_{−m}
from the primitive orders only.

usage: uv run --with cypari2 --with numpy python laws/inert_cartan.py
"""

import math
import os
import sys
from fractions import Fraction
from multiprocessing import Pool

import cypari2

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inert_weighted import EXPLICIT, combine, legendre  # noqa: E402

TOP = 400

GP = [
    "X; Y; J; t;",
    "g(X, Y) = (6750*X^8 + 337590*X^7 + 5159935*X^6 + 36807958*X^5 + 145636931*X^4 + 341425458*X^3 + 474292533*X^2"
    " + 362189058*X + 117523307)*Y + 51975*X^9 + 1746052*X^8 + 24440064*X^7 + 188870352*X^6 + 892661770*X^5"
    " + 2692703508*X^4 + 5217583888*X^3 + 6299026712*X^2 + 4320837279*X + 1288408000",
    "h(X, Y) = (X^2 + 11*X + 22)^3 * ((11*X^2 + 88*X + 121)*Y + 2*X^4 + 55*X^3 + 451*X^2 + 1452*X + 1452)^3"
    " * g(X, Y)",
    "Ecurve = Y^2 + 11*Y - (X^3 + 11*X^2 + 33*X)",
    "NUM = h(X, Y) - J*(X*Y - 11)^11",
    "R = polresultant(NUM, Ecurve, Y)",
    "E = ellinit([0, 11, 11, 33, 0])",
    "zG = ellpointtoz(E, [0, 0])",
    "om = E.omega",
    "coords(z) = matsolve([real(om[1]), real(om[2]); imag(om[1]), imag(om[2])], [real(z); imag(z)])",
    "mult(z) = { for (n = -2000, 2000, my(c = coords(z - n*zG)); if (normlp(c - round(c)) < 1e-60, return(n)));"
    " error(\"not a multiple of (0, 0)\") }",
    "special(D) = { my(P = polclass(D, 0, 't), nf = nfinit(P), RX = subst(R, J, Mod(t, P)), F, lin, x0, FY,"
    " y0 = 0, cnt = 0, z = 0, xs, ys);"
    " F = nffactor(nf, RX)[, 1];"
    " lin = [f | f <- F, poldegree(f, X) == 1];"
    " if (#lin == 0 && poldegree(lift(RX), X) < poldegree(R, X), return(0));"
    " if (#lin != 1, error(Str(#lin, \" rational X at D = \", D)));"
    " x0 = -polcoef(lin[1], 0, X) / polcoef(lin[1], 1, X);"
    " FY = nffactor(nf, subst(Ecurve, X, x0))[, 1];"
    " for (k = 1, #FY, if (poldegree(FY[k], Y) == 1, my(yy = -polcoef(FY[k], 0, Y) / polcoef(FY[k], 1, Y));"
    " if (lift(subst(subst(subst(NUM, J, Mod(t, P)), X, x0), Y, yy)) == 0, y0 = yy; cnt++)));"
    " if (cnt != 1, error(Str(cnt, \" rational Y at D = \", D)));"
    " xs = conjvec(Mod(lift(x0), P)); ys = conjvec(Mod(lift(y0), P));"
    " for (k = 1, #xs, z += ellpointtoz(E, [xs[k], ys[k]]));"
    " mult(z) }",
]

KOHEN_SIROLLI = {3: 1, 7: -1, 11: 3, 12: 0, 20: 2, 23: 1, 24: 2, 27: 0, 28: 2, 31: 1, 39: 4, 40: 2, 44: 0, 48: -2,
                 56: 0, 63: -1, 71: -3, 75: 3, 79: -1, 80: -2, 88: 2, 91: -2, 92: -2, 95: -4, 96: -2, 99: -3,
                 107: -3, 108: 0, 112: 0, 116: -2, 124: -2, 131: 3, 139: 1, 143: -2, 147: -5, 148: 2, 156: -8,
                 159: 2, 160: -2, 163: 7, 164: -4, 167: 1, 175: -3, 176: -6, 180: -2, 184: 8, 192: 2, 199: -1}


def orders(m):
    """(f, m/f², u) for the orders of discriminant −m/f²"""
    return [(f, m // (f * f), {3: 3, 4: 2}.get(m // (f * f), 1)) for f in range(1, math.isqrt(m) + 1)
            if m % (f * f) == 0 and (m // (f * f)) % 4 in (0, 3)]


def trace_job(n):
    try:
        pari = cypari2.Pari()
        pari.allocatemem(4 * 10**9)
        pari.set_real_precision(400)
        for stmt in GP:
            pari(stmt)
        return n, int(pari(f"special({-n})"))
    except Exception as e:  # a PariError does not pickle, and would hang the pool
        raise RuntimeError(f"{-n}: {e}") from None


def kohen_sirolli(pari):
    E = pari.ellinit([1, -1, 1, -199, 510])
    mf = pari.mfinit([4 * 289, pari("3/2")], 1)
    K = pari.matid(pari.mfdim(mf))
    for p in (3, 5, 7, 11, 13):
        K = K * pari.matker((pari.mfheckemat(mf, p * p) - pari.ellap(E, p)) * K)
    top = max(KOHEN_SIROLLI)
    V = pari.mfcoefs(mf, top) * K
    off = [m for m in range(1, top + 1) if not (m % 4 in (0, 3) and m % 17 and legendre(-m, 17) == -1)]
    ker = pari.matker(pari.matrix(len(off), len(K), [V[m, j] for m in off for j in range(len(K))]))
    assert len(ker) == 1
    g = [sum(int(V[m, j]) * ker[0][j] for j in range(len(K))) for m in range(top + 1)]
    c = math.gcd(*[int(x) for x in g])
    g = [int(x) // c for x in g]
    ratios = {Fraction(v, g[m]) if g[m] else ("0" if v == 0 else "≠") for m, v in KOHEN_SIROLLI.items()}
    return len(K), ratios


def main():
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9)
    data = EXPLICIT[11]
    gm = combine(pari, 11, data, data["q"], TOP)[-1]
    gx = combine(pari, 11, data, data["q"], TOP, mu_of=lambda G: (1, 0, 0))[-1]
    ms = [m for m in range(3, TOP + 1) if m % 4 in (0, 3) and m % 11 and legendre(-m, 11) == -1]
    need = sorted({n for m in ms for _, n, _ in orders(m)})
    with Pool(int(os.environ.get("NPROC", os.cpu_count() or 4))) as pool:
        T = dict(pool.map(trace_job, need, chunksize=1))
    y = {m: sum(Fraction(T[n], u) for _, n, u in orders(m)) for m in ms}
    prim = {m: Fraction(T[m], orders(m)[0][2]) for m in ms}
    ok = sum(y[m] == gm[m] for m in ms)
    nonf = [m for m in ms if not pari.isfundamental(-m)]
    print(f"X_ns⁺(11): y_(−m) = g₋(m)·(0, 0) at {ok} of the {len(ms)} m ≤ {TOP} with (−m/11) = −1, "
          f"{len(nonf)} of them not fundamental; zero at {sum(y[m] == 0 for m in ms)}")
    print(f"  T_(−n) for the {len(need)} orders: " + ", ".join(f"{-n}: {T[n]}" for n in need[:14]))
    print(f"  control, x for μ: y_(−m) = g(m)·(0, 0) at {sum(y[m] == gx[m] for m in ms)} of {len(ms)}")
    print(f"  control, primitive orders only: y_(−m) = g₋(m)·(0, 0) at {sum(prim[m] == gm[m] for m in nonf)} "
          f"of the {len(nonf)} m not fundamental")
    dim, ratios = kohen_sirolli(pari)
    print(f"conductor 17², Kohen and Sirolli's table: m(D)/g₋(|D|) over its {len(KOHEN_SIROLLI)} D: "
          f"{sorted(map(str, ratios))}, g₋ from the {dim}-dimensional part of level 1156 with the eigenvalues of E")


if __name__ == "__main__":
    main()
