"""(130) at 2 and √−3: the finite check of Proposition S over K = Q(√−3).

O = Z[ω], ω² = ω − 1, s = √−3 = 2ω − 1, elements as pairs (x₀, x₁) = x₀ + x₁ω. For D = u X with u = ω^k 2^a s^b and X a
product of primary primes, Φ_D = Φ₀ (D, ·) at 2 and at s, with Φ₀ the character of y² = x³ + 1 (Lemma E) and (·, ·)
the sextic Hilbert symbol. Its quadratic part comes from PARI; its cubic part is tame at 2 and is found at s by the
product formula. The symbols are bimultiplicative and trivial on 1 + 8O at 2 and on 1 + 9O at s, so tables on units
mod 8 and mod 9 suffice. With

    A(u, X) = i e₂³ e_s³ conj(ω^k i^b) (u, X)₂ (u, X)_s (−1)^(v₃(c₂) + v₃(c_s) + v_s(u_s)),

the script checks A(u, 1) = 1, and A(u, X x^e) λ(x) H(X, x) = A(u, X) at odd e and A(u, X x^e) = A(u, X) at even e,
for every u, every X in the group G of classes mod 72 of products of primary primes, every primary class x mod 72 of a
split or inert prime and every e from 1 to 5. Here λ is the factor of Lemma S at x and H the quadratic symbol at 2.
Gauss sums are exact in Q(ζ₂₄) at 2 and Q(ζ₄₈₆) at s, and all phases are then exponents of ζ₁₉₄₄.
"""

import cmath
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))

from chi0 import closed_form  # noqa: E402

NN = 1944
TAME3 = """(x, z, pr) -> my(a = nfeltval(nf, x, pr), b = nfeltval(nf, z, pr), t = (-1)^(a * b) * z^a / x^b,
  mp = nfmodprinit(nf, pr), w = nfmodpr(nf, t, mp)^((pr.p^pr.f - 1) / 3), im = nfmodpr(nf, y, mp), e = -1);
  for (j = 0, 2, if (im^(2 * j) == w, e = j)); if (e < 0, error("no root")); e"""
CUBS = """(x, z) -> my(F = idealfactor(nf, 2 * x * z), s = 0);
  for (k = 1, #F~, my(pr = F[k, 1]); if (pr.p == 3, next); s += tame3(x, z, pr)); (-s) % 3"""
S = (-1, 2)
OM = (0, 1)


def mul(x, y, m=None):
    z = (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])
    return (z[0] % m, z[1] % m) if m else z


def pw(x, e, m=None):
    r = (1, 0)
    for _ in range(e):
        r = mul(r, x, m)
    return r


def norm(x):
    return x[0] * x[0] + x[0] * x[1] + x[1] * x[1]


def tr(x):
    return 2 * x[0] + x[1]


def bar(x):
    return x[0] + x[1], -x[1]


def val(x, q, step):
    """the valuation at 2 (q = 4, step 1) or at s (q = 3), from the norm"""
    n, v = norm(x), 0
    if n == 0:
        return 99
    while n % q == 0:
        n //= q
        v += step
    return v


def F(b):
    return closed_form((b[0] % 6, b[1] % 6))


def chi0_2(b):
    return F((3 * b[0] - 2, 3 * b[1]))                                     # ≡ b mod 2, ≡ 1 mod 3


def chi0_s(b):
    return F((3 - 2 * b[0], -2 * b[1]))                                    # ≡ b mod 3, ≡ 1 mod 2


def primary(x):
    return (x[0] - 2) % 3 == 0 and x[1] % 3 == 0


def lam_split(x):
    """λ = −(−π̄/π)₂ ι_p at a primary split prime ≡ x mod 8, as an exponent of ζ_NN"""
    p8, a8 = norm(x) % 8, tr(x) % 8
    if p8 % 4 == 3:
        return NN // 4
    if a8 % 2:
        sym = (-1) ** ((a8 - 1) // 2)
    else:
        sym = -(1 if p8 == 1 else -1) * (-1) ** (((a8 // 2) - 1) // 2)
    return 0 if sym == -1 else NN // 2


def lam_inert(q):
    return 0 if (-1) ** ((q + 1) // 2) == -1 else NN // 2


def main():
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari("nf = nfinit(y^2 - y + 1)")
    pari("p2 = idealprimedec(nf, 2)[1]")
    pari("p3 = idealprimedec(nf, 3)[1]")
    pari("tame3 = " + TAME3.replace("\n", " "))
    tame3 = pari("tame3")
    cubs = pari(CUBS.replace("\n", " "))
    hq = pari("(x, z, pr) -> nfhilbert(nf, x, z, pr)")
    p2, p3 = pari("p2"), pari("p3")

    def g(x):
        return pari(f"Mod({x[0]} + ({x[1]})*y, y^2 - y + 1)")

    def sym6(x, z, v):
        """(x, z)_v as an exponent of ω"""
        h2 = 0 if int(hq(g(x), g(z), p2 if v == 2 else p3)) == 1 else 1
        j = int(tame3(g(x), g(z), p2)) if v == 2 else int(cubs(g(x), g(z)))
        return next(h for h in range(6) if h % 2 == h2 and h % 3 == j)

    U2 = [(a, b) for a in range(8) for b in range(8) if norm((a, b)) % 2]
    U3 = [(a, b) for a in range(9) for b in range(9) if norm((a, b)) % 3]
    T2 = {(x, z): sym6(x, z, 2) for x in U2 + [(2, 0)] for z in U2 + [(2, 0)]}
    T3 = {(x, z): sym6(x, z, 3) for x in U3 + [S] for z in U3 + [S]}
    print(f"# sextic symbols: {len(T2)} at 2 and {len(T3)} at √−3")

    def s2(x, z):
        x = x if x == (2, 0) else (x[0] % 8, x[1] % 8)
        z = z if z == (2, 0) else (z[0] % 8, z[1] % 8)
        return T2[x, z]

    def s3(x, z):
        x = x if x == S else (x[0] % 9, x[1] % 9)
        z = z if z == S else (z[0] % 9, z[1] % 9)
        return T3[x, z]

    C2 = pari("polcyclo(24, t)")
    C3 = pari("polcyclo(486, t)")

    def cyc(acc, P):
        return pari("Mod")(pari("Pol")(list(reversed(acc)), "t"), P)

    def root_exp(x, M, P):
        """the j with x = ζ_M^j, checked exactly"""
        z = complex(pari.subst(pari.lift(x), "t", cmath.exp(2j * math.pi / M)))
        j = round(cmath.phase(z) / (2 * math.pi / M)) % M
        assert abs(abs(z) - 1) < 1e-9 and x == pari("Mod")(pari(f"t^{j}"), P), z
        return j

    # e₂³ and the Tamagawa numbers at 2 for D = 2^a w, w a unit mod 8
    E2, C2T = {}, {}
    phi0_2 = {y: -chi0_2(y) % 6 for y in U2}
    for a2 in range(6):
        for w in U2:
            xi = {y: (phi0_2[y] + a2 * s2((2, 0), y) + s2(w, y)) % 6 for y in U2}
            a = 0
            while any(xi[y] for y in U2 if val((y[0] - 1, y[1]), 4, 1) >= a):
                a += 1
            assert a <= 3
            unif = (chi0_s((2, 0)) + a2 * s2((2, 0), (2, 0)) + s2(w, (2, 0))) % 6        # ω-exponent of Φ^u(2)
            if a == 0:
                tau3 = pari("Mod")(1, C2)
            else:
                acc = [0] * 24
                for y in U2:
                    acc[(-xi[y] * 4 - tr(y) * (24 // 2 ** a)) % 24] += 1
                mult = len(U2) // (3 * 4 ** (a - 1))
                assert all(c % mult == 0 for c in acc)
                tau = cyc([c // mult for c in acc], C2)
                assert tau * pari.subst(pari.lift(tau), "t", pari("t^23")) % C2 == 4 ** a
                tau3 = tau ** 3 / 8 ** a
            j = root_exp(tau3, 24, C2)
            E2[a2, w] = (j * (NN // 24) + 3 * a * unif * (NN // 6)) % NN
            D = pari(f"Mod(2^{a2} * ({w[0]} + ({w[1]})*y), y^2 - y + 1)")
            f, kod, urst, c = pari.elllocalred(pari.ellinit([0, 0, 0, 0, D], pari("nf")), p2)
            c, v3c = int(c), 0
            while c % 3 == 0:
                c, v3c = c // 3, v3c + 1
            C2T[a2, w] = v3c
    print(f"# e₂³ at {len(E2)} classes of D at 2")

    # e_s³, the Tamagawa numbers and v_s(u) at s for D = s^b w, w a unit mod 9
    E3, C3T = {}, {}
    phi0_s = {y: -chi0_s(y) % 6 for y in U3}
    sq = pari("Mod(2*t^81 - 1, polcyclo(486, t))")                         # s = 2ω − 1, ω = ζ₄₈₆^81
    for b in range(6):
        for w in U3:
            xi = {y: (phi0_s[y] + b * s3(S, y) + s3(w, y)) % 6 for y in U3}
            a = 0
            while any(xi[y] for y in U3 if val((y[0] - 1, y[1]), 3, 1) >= a):
                a += 1
            assert a <= 4
            h = (chi0_2(S) + b * s3(S, S) + s3(w, S)) % 6                  # Φ^u(s) = i ω^h
            if a == 0:
                rho = pari("Mod")(1, C3)
            else:
                cc = bar(pw(S, a + 1))
                acc = [0] * 486
                for y in U3:
                    acc[(-xi[y] * 81 - tr(mul(y, cc)) * (486 // 3 ** (a + 1))) % 486] += 1
                mult = len(U3) // (2 * 3 ** (a - 1))
                assert all(c % mult == 0 for c in acc)
                tau = cyc([c // mult for c in acc], C3)
                assert tau * pari.subst(pari.lift(tau), "t", pari("t^485")) % C3 == 3 ** a
                rho = tau ** 3 / sq ** (3 * a)
            j = root_exp(rho, 486, C3)
            # e_s³ = i^(6a + 3) ω^(3h(a + 1)) ρ with ρ = τ³/s^(3a) = ζ₄₈₆^j
            E3[b, w] = ((6 * a + 3) * (NN // 4) + 3 * h * (a + 1) * (NN // 6) + j * (NN // 486)) % NN
            D = pari(f"Mod((2*y - 1)^{b} * ({w[0]} + ({w[1]})*y), y^2 - y + 1)")
            f, kod, urst, c = pari.elllocalred(pari.ellinit([0, 0, 0, 0, D], pari("nf")), p3)
            v3c = 0
            c = int(c)
            while c % 3 == 0:
                c //= 3
                v3c += 1
            C3T[b, w] = v3c + int(pari.nfeltval(pari("nf"), urst[0], p3))
    print(f"# e_s³ at {len(E3)} classes of D at √−3")

    G8 = [(a, b) for a in range(72) for b in range(72) if norm((a, b)) % 2 and norm((a, b)) % 3]
    prim = [x for x in G8 if primary(x)]
    G = {(1, 0)}
    todo = [(1, 0)]
    while todo:
        x = todo.pop()
        for p in prim:
            z = mul(x, p, 72)
            if z not in G:
                G.add(z)
                todo.append(z)
    G = sorted(G)
    idx = {x: i for i, x in enumerate(G)}
    inert = [(q, 0) for q in range(5, 72, 6)]
    trans = [(x, lam_split(x)) for x in prim] + [(x, lam_inert(x[0])) for x in inert]
    print(f"# G has {len(G)} classes mod 72; {len(prim)} split and {len(inert)} inert classes of primary primes")

    KAB = [(k, a, b) for k in range(6) for a in range(6) for b in range(6)]
    A = np.zeros((len(KAB), len(G)), dtype=np.int64)
    for i, (k, a, b) in enumerate(KAB):
        for X in G:
            w2 = mul(mul(pw(OM, k), pw(S, b)), X, 8)
            w3 = mul(mul(pw(OM, k), pw((2, 0), a)), X, 9)
            q2 = 3 * (k * s2(OM, X) + a * s2((2, 0), X) + b * s2(S, X)) % 6       # (u, X)₂ as an ω-exponent
            q3 = 3 * (k * s3(OM, X) + a * s3((2, 0), X) + b * s3(S, X)) % 6
            ex = (NN // 4 + E2[a, w2] + E3[b, w3] - k * (NN // 6) - b * (NN // 4) + (q2 + q3) * (NN // 6)
                  + (C2T[a, w2] + C3T[b, w3]) * (NN // 2))
            A[i, idx[X]] = ex % NN
    base = sum(A[i, idx[(1, 0)]] == 0 for i in range(len(KAB)))
    notam = sum((A[i, idx[(1, 0)]] - (C2T[a, mul(mul(pw(OM, k), pw(S, b)), (1, 0), 8)]
                 + C3T[b, mul(mul(pw(OM, k), pw((2, 0), a)), (1, 0), 9)]) * (NN // 2)) % NN == 0
                for i, (k, a, b) in enumerate(KAB))
    print(f"A(u, 1) = 1 at {base} of {len(KAB)} units u; control, without v₃(c₂) + v₃(c_s) + v_s(u_s): {notam}")

    H = np.array([[3 * s2(X, x) % 6 * (NN // 6) for x, _ in trans] for X in G], dtype=np.int64)
    lam = np.array([lv for _, lv in trans], dtype=np.int64)
    xe = [[pw(x, e, 72) for e in range(1, 6)] for x, _ in trans]
    nxt = np.array([[[idx[mul(X, z, 72)] for z in row] for row in xe] for X in G])
    oddm = np.array([1, 0, 1, 0, 1], dtype=np.int64)
    bad = noh = nolam = 0
    for i in range(len(KAB)):
        lhs = A[i][nxt] + oddm[None, None, :] * (lam[None, :, None] + H[:, :, None])
        bad += int(((lhs - A[i][:, None, None]) % NN != 0).sum())
        noh += int(((lhs - oddm[None, None, :] * H[:, :, None] - A[i][:, None, None]) % NN == 0).sum())
        nolam += int(((lhs - oddm[None, None, :] * lam[None, :, None] - A[i][:, None, None]) % NN == 0).sum())
    total = len(KAB) * len(G) * len(trans) * 5
    print(f"transitions: the identity holds at {total - bad} of {total} (u, X, x, e); controls, without H "
          f"{noh}, without λ {nolam}")
    assert base == len(KAB) and bad == 0


if __name__ == "__main__":
    main()
