"""(127) at 1 + i: the finite check of Proposition Q over K = Q(i).

For D = u P with u = i^m (1 + i)^n and P ≡ 1 mod (2 + 2i), Φ_D = Φ₀ (−D, ·) at 𝔮 = (1 + i), with Φ₀ the character of
y² = x³ − x and (·, ·) the quartic Hilbert symbol at 𝔮. The symbol is bimultiplicative and trivial on 1 + 32O, so the
script finds it on generators of (O/32)* and at 1 + i by the product formula, from the tame symbols at odd primes.
It computes the local constant e_𝔮(Φ_D) exactly in Q(ζ₅₁₂) and checks

    e_𝔮(Φ_D)² = i^m ζ₈^n (u, P)₂ (−1)^(log₂ c + k)

at every m, n and every P mod 32, with (u, P)₂ the quadratic symbol at 𝔮 and c, k from Tate's algorithm. It also
checks that quadratic symbols of primary units at 𝔮 are 1, and that Φ_D at 𝔮 is the character of qtwist.py
at D = u π^e for seven primary primes π.
"""

import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "laws"))

import qtwist as Q  # noqa: E402

M = 512                                                                    # Q(ζ_M), Φ_M = x^256 + 1
H = M // 2
HILB4 = """(x, z) -> my(F = idealfactor(nf, x * z), s = 0);
  for (k = 1, #F~,
    my(pr = F[k, 1]);
    if (pr.p == 2, next);
    my(a = nfeltval(nf, x, pr), b = nfeltval(nf, z, pr), t = (-1)^(a * b) * z^a / x^b,
       mp = nfmodprinit(nf, pr), w = nfmodpr(nf, t, mp)^((pr.p^pr.f - 1) / 4), im = nfmodpr(nf, y, mp), e = -1);
    for (j = 0, 3, if (im^j == w, e = j));
    if (e < 0, error("no root"));
    s += e);
  (-s) % 4"""


def g(a, b):
    return f"Mod({a} + ({b})*y, y^2 + 1)"


def mono(k):
    """ζ_M^k as a vector mod x^H + 1"""
    v = np.zeros(H, dtype=np.int64)
    k %= M
    v[k % H] = 1 if k < H else -1
    return v


def mul(x, y):
    full = np.convolve(x, y)
    out = full[:H].copy()
    out[: len(full) - H] -= full[H:]
    return out


def conj(x):
    out = np.zeros(H, dtype=np.int64)
    out[0] = x[0]
    out[1:] = -x[:0:-1]                                                    # ζ^k ↦ ζ^(M−k) = −ζ^(H−k)
    return out


def odd(z):
    return (z[0] + z[1]) % 2 == 1


def zeta4(z):
    """the k with z ≡ i^k mod (2 + 2i), z odd"""
    return int(Q.UEXP[z[0] % 8, z[1] % 8])


def red(z):
    return z[0] % 32, z[1] % 32


def basis(units):
    """generators of (O/32)* and an exponent vector for every unit"""
    gens, vec = [], {(1, 0): ()}
    for cand in units:
        if cand in vec:
            continue
        gens.append(cand)
        new = {}
        for z, e in vec.items():
            x, k = z, 0
            while x not in new:
                new[x] = e + (k,)
                x, k = red(Q.gmul(x, cand)), k + 1
        vec = {z: e + (0,) * (len(gens) - len(e)) for z, e in new.items()}
    assert len(vec) == len(units)
    return gens, vec


def main():
    import cypari2
    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pari("nf = nfinit(y^2 + 1)")
    pari("q2 = idealprimedec(nf, 2)[1]")
    h4 = pari(HILB4.replace("\n", " "))                                     # (x, z) at 𝔮 as an exponent of i
    h2 = pari("(x, z) -> nfhilbert(nf, x, z, q2)")
    units = [(a, b) for a in range(32) for b in range(32) if odd((a, b))]
    prim = [z for z in units if zeta4(z) == 0]
    vs1 = {z: min(Q.split2((z[0] - 1, z[1]))[0], 10) if z != (1, 0) else 10 for z in units}

    p8 = [(a, b) for a in range(8) for b in range(8) if odd((a, b)) and zeta4((a, b)) == 0]
    bad = sum(int(h2(pari(g(*x)), pari(g(*z)))) != 1 for x in p8 for z in p8)
    print(f"quadratic symbol at 1 + i of primary units mod 8: 1 at {len(p8) ** 2 - bad} of {len(p8) ** 2} pairs")
    assert bad == 0

    gens, vec = basis(units)
    ext = gens + [(-1, 0), (0, 1), (1, 1)]
    S = [[int(h4(pari(g(*x)), pari(g(*z)))) for z in gens + [(1, 1)]] for x in ext]
    print(f"# (O/32)* has generators {gens}; {len(ext) * (len(gens) + 1)} quartic symbols by the product formula")

    def sym(x, z):
        """(x, z) as an exponent of i; x a unit mod 32, or 0, 1, 2 for −1, i, 1 + i; z a unit mod 32 or 1 + i"""
        xs = list(enumerate(vec[x])) if isinstance(x, tuple) else [(len(gens) + x, 1)]
        zs = list(enumerate(vec[z])) if z != "1+i" else [(len(gens), 1)]
        return sum(S[i][j] * a * b for i, a in xs for j, b in zs) % 4

    checked = agree = 0
    for P in prim:
        for m in range(4):
            for n in range(4):
                def s(z):
                    return (sym(0, z) + m * sym(1, z) + n * sym(2, z) + sym(P, z)) % 4    # (−D, z)
                xi = {z: (zeta4(z) + s(z)) % 4 for z in units}                # Φ₀(z) = i^k for z ≡ i^k
                a = 0
                while any(xi[z] for z in units if vs1[z] >= a):
                    a += 1
                assert a <= 7, (P, m, n, a)
                if a:
                    c = Q.gpow((1, 1), a + 2)
                    acc = np.zeros(M, dtype=np.int64)
                    for z in units:
                        w = Q.gmul(z, (c[0], -c[1]))                           # Tr(z/c) = Tr(z c̄)/2^(a+2)
                        acc[(-xi[z] * (M // 4) - 2 * w[0] * (M // 2 ** (a + 2))) % M] += 1
                    tau = acc[:H] - acc[H:]
                    mult = 2 ** (10 - a)
                    assert not (tau % mult).any()
                    tau //= mult
                else:
                    tau = mono(0)
                assert np.array_equal(mul(tau, conj(tau)), 2 ** a * mono(0))
                unif = (M // 8) + s("1+i") * (M // 4)                          # Φ^u(1 + i) = ζ₈ (−D, 1 + i)
                lhs = mul(mul(tau, tau), mono(2 * (a + 2) * unif))
                u = Q.gmul(Q.gpow((0, 1), m), Q.gpow((1, 1), n))
                lc2, k = Q.local2(Q.gmul(u, P))
                s2 = int(h2(pari(g(*u)), pari(g(*P))))
                target = m * (M // 4) + n * (M // 8) + (0 if s2 * (-1) ** (lc2 + k) == 1 else M // 2)
                agree += np.array_equal(lhs, 2 ** a * mono(target))
                checked += 1
    print(f"e(Φ_D)² = i^m ζ₈^n (u, P)₂ (−1)^(log₂ c + k) at {agree} of {checked} (m, n, P mod 32)")
    assert agree == checked

    zs = np.array([z[0] for z in units]), np.array([z[1] for z in units])
    xcheck = xbad = 0
    for pi in [(-3, 0), (-7, 0)] + [Q.primary(*z) for z in [(1, 2), (1, -2), (2, 5), (5, 2), (3, 8)]]:
        for e in (1, 2, 3):
            P = red(Q.gpow(pi, e))
            for m in range(4):
                for n in range(4):
                    x, _ = Q.chi2(zs[0], zs[1], m, n, [pi[0] ** 2 + pi[1] ** 2], [e])
                    for z, xx in zip(units, x):
                        sz = (sym(0, z) + m * sym(1, z) + n * sym(2, z) + sym(P, z)) % 4
                        xcheck += 1
                        xbad += (zeta4(z) + sz + int(xx)) % 4 != 0
    print(f"Φ_D at 1 + i is i^(−x(β)) of qtwist.py at {xcheck - xbad} of {xcheck} (D, β)")
    assert xbad == 0


if __name__ == "__main__":
    main()
