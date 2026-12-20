"""(190): every imaginary twist of the curve of conductor 121 as the square of a weighted ternary count.

E = 121b1, y² + y = x³ − x² − 7x + 10, with complex multiplication by Q(√−11), rank 1 and L(E, 1) = 0; Ω is its
real period. Let

    Q₊ = 4x² + 33y² + 45z² − 4xz − 22yz,     Q₋ = 13x² + 21y² + 24z² − 6xy − 4xz − 16yz,

both of discriminant 2⁴·11³ and level 484. Each is a square times a unit mod 11, Q₊ ≡ (2x − z)² and
Q₋ ≡ 7 (x + 4y − z)², and the vectors v₊ = (1, 3, 0), v₋ = (0, 1, 0) are isotropic mod 7. For n with 7 | n let

    S_±(n) = Σ_{Q_±(x) = n} (μ_±(x)/11) ω_±(x),

with μ₊ = 2x − z, μ₋ = x + 4y − z, and ω_±(x) = (⟨v_±, x⟩/7) when 7 ∤ ⟨v_±, x⟩, else (k/7) where x ≡ k v_± mod 7
(⟨v₊, x⟩ ≡ x + 2y, k = x; ⟨v₋, x⟩ ≡ x + 5z, k = y). These are the generalized theta series of Mao, Rodriguez
Villegas and Tornaría, with the weight of the first kind at 7 and of the second kind at 11. For every fundamental
−m < 0 with 11 ∤ m it checks

    √(11m) L(E^(−m), 1) / Ω = S₊(7m)²/4  if (−m/11) = 1,     S₋(7m)²/2  if (−m/11) = −1,

and that S₊(7m) = 0 at (−m/11) = −1, S₋(7m) = 0 at (−m/11) = 1, and both vanish at m ≡ 1, 2 mod 4. It checks
S₊(7m) = −4 g₊(m) and S₋(7m) = 2 g₋(m) for the Kohnen plus-space forms g± of inert_waldspurger.py, and the same
counts with the auxiliary prime 43 for 7, which agree up to sign. Controls: the formula of the other class;
x for μ_±, a linear form whose square is not Q_± mod 11; v = (1, 0, 0), which is not isotropic mod 7; the auxiliary
prime 19, at which L(E^(−19), 1) = 0 and the counts vanish.

usage: uv run --with cypari2 --with numpy python laws/inert_weighted.py
"""

import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inert_waldspurger import kohnen_forms  # noqa: E402

MAX = 2500
FORMS = {
    1: ([[8, 0, -4], [0, 66, -22], [-4, -22, 90]], (2, 0, -1), (1, 3, 0)),
    -1: ([[26, -6, -4], [-6, 42, -16], [-4, -16, 48]], (1, 4, -1), (0, 1, 0)),
}



def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def points(pari, G, bound):
    """all x ≠ 0 with Q(x) = x·Gx/2 ≤ bound, both signs"""
    res = pari.qfminim(pari.matrix(3, 3, [c for r in G for c in r]), 2 * bound, 10**8, 2)
    V = res[2]
    n = int(pari.matsize(V)[1])
    X = np.array([[int(V[i, j]) for i in range(3)] for j in range(n)], dtype=np.int64).reshape(-1, 3)
    return np.vstack([X, -X])


def isotropic(G, q):
    """a vector v ≢ 0 mod q with Q(v) ≡ 0 mod q"""
    Ga = np.array(G, dtype=np.int64)
    for v in ([1, 0, 0], [0, 1, 0], [0, 0, 1]) + tuple([1, b, c] for b in range(q) for c in range(q)) + \
            tuple([0, 1, c] for c in range(q)):
        v = np.array(v, dtype=np.int64)
        if (v @ Ga @ v // 2) % q == 0:
            return v
    raise ValueError


def unit_form(G):
    """μ with Q ≡ c μ² mod 11, for a form that is rank 1 mod 11"""
    Ga = np.array(G, dtype=np.int64)
    u = next(e for e in np.eye(3, dtype=np.int64) if (e @ Ga @ e // 2) % 11)
    return tuple(int(t) for t in (Ga @ u) % 11)


def counts(X, G, mu, q, v, top):
    """S(q n) for n ≤ top: the weight of the second kind at 11 times that of the first kind at q"""
    Ga = np.array(G, dtype=np.int64)
    Q = np.einsum("ni,ij,nj->n", X, Ga, X) // 2
    keep = (Q % q == 0) & (Q <= q * top)
    X, Q = X[keep], Q[keep]
    w11 = np.array([legendre(int(t), 11) for t in X @ np.array(mu)])
    ip = (X @ Ga @ v) % q
    w = np.zeros(len(X), dtype=np.int64)
    w[ip != 0] = [legendre(int(t), q) for t in ip[ip != 0]]
    k = next(i for i in range(3) if v[i] % q)
    on = np.flatnonzero(ip == 0)
    w[on] = [legendre(int(X[i, k]) * pow(int(v[k]), -1, q), q) for i in on]
    S = np.zeros(top + 1, dtype=np.int64)
    np.add.at(S, Q // q, w * w11)
    return S


def main():
    pari = cypari2.Pari()
    pari.allocatemem(4 * 10**9)
    E = pari.ellinit([0, -1, 1, -7, 10])
    omega = pari.real(E.omega()[0])
    S, S43, S19, Smu, Sv = {}, {}, {}, {}, {}
    for cls, (G, mu, v7) in FORMS.items():
        u = unit_form(G)
        assert all((u[i] * mu[0] - u[0] * mu[i]) % 11 == 0 for i in range(3))
        X = points(pari, G, 43 * MAX)
        S[cls] = counts(X, G, mu, 7, np.array(v7), MAX)
        S43[cls] = counts(X, G, mu, 43, isotropic(G, 43), MAX)
        S19[cls] = counts(X, G, mu, 19, isotropic(G, 19), MAX)
        Smu[cls] = counts(X, G, (1, 0, 0), 7, np.array(v7), MAX)
        Sv[cls] = counts(X, G, mu, 7, np.array([1, 0, 0]), MAX)
    ok = {1: 0, -1: 0}
    n = {1: 0, -1: 0}
    zero = {1: 0, -1: 0}
    ctl = cmu = cv = 0
    nz = 0
    for m in range(3, MAX + 1):
        if m % 11 == 0 or not pari.isfundamental(-m):
            continue
        cls = int(pari.kronecker(-m, 11))
        Et = pari.ellinit(pari.elltwist(E, -m))
        lhs = float(pari.ellL1(Et) * pari.sqrt(11 * m) / omega) if pari.ellrootno(Et) == 1 else 0.0
        want = {1: S[1][m] ** 2 / 4, -1: S[-1][m] ** 2 / 2}
        n[cls] += 1
        ok[cls] += abs(lhs - want[cls]) < 1e-9 * max(1, lhs)
        zero[cls] += S[cls][m] == 0
        if lhs > 1e-9:
            nz += 1
            other = {1: S[-1][m] ** 2 / 2, -1: S[1][m] ** 2 / 4}[cls]
            ctl += abs(lhs - other) < 1e-9 * lhs
            c = {1: 4, -1: 2}[cls]
            cmu += abs(lhs - Smu[cls][m] ** 2 / c) < 1e-9 * lhs
            cv += abs(lhs - Sv[cls][m] ** 2 / c) < 1e-9 * lhs
    off = sum(int(S[c][m] != 0) for c in (1, -1) for m in range(1, MAX + 1)
              if m % 11 == 0 or m % 4 in (1, 2) or int(pari.kronecker(-m, 11)) == -c)
    g = kohnen_forms(pari, MAX)
    kohnen = all(S[1][m] == -4 * g[1][m] and S[-1][m] == 2 * g[-1][m] for m in range(1, MAX + 1))
    agree43 = all((np.abs(S43[c]) == np.abs(S[c])).all() for c in (1, -1))
    for cls in (1, -1):
        print(f"(−m/11) = {cls:+d}: {ok[cls]}/{n[cls]} fundamental −m ≥ −{MAX} with 11 ∤ m, "
              f"S = 0 at {zero[cls]}, where E^(−m) has analytic rank ≥ 2")
    print(f"S₊ and S₋ nonzero off their class, at 11 | m or at m ≡ 1, 2 mod 4: {off}")
    print(f"S₊(7m) = −4 g₊(m) and S₋(7m) = 2 g₋(m) at every m ≤ {MAX}: {kohnen}")
    print(f"auxiliary prime 43 for 7: |S| the same at every m ≤ {MAX}: {agree43}")
    print(f"control, the formula of the other class: {ctl} of the {nz} nonzero")
    print(f"control, x for μ: {cmu} of the {nz} nonzero; v = (1, 0, 0), not isotropic mod 7: {cv}")
    z19 = sum(int((S19[c] != 0).sum()) for c in (1, -1))
    print(f"control, auxiliary prime 19, L(E^(−19), 1) = 0: S nonzero at {z19} m")
    print("S₊(7m):", [(m, int(S[1][m])) for m in range(1, 90) if S[1][m]])
    print("S₋(7m):", [(m, int(S[-1][m])) for m in range(1, 90) if S[-1][m]])


if __name__ == "__main__":
    main()
