"""Finite check for weights-2-adic.md: Theorem 1 at every pair of weights, on the values of heegner49.py at d = 7.

Theorem 1 says, at every 𝔫, unit u, parity and 0 ≤ j < j', with b = v₂(j' − j) + 1 and u' = (−1)^(j'−j) u,

    δ_j(u) ≥ 0,   min(δ_j'(u'), b) = min(δ_j(u) + [j = 0] m, b),

with δ_j and m of (137). (137) states it at j' ≤ 4; the proof gives it at every pair. This checks it at every
j < j' ≤ J, the top weight computed, and counts the pairs where it holds with b + 1, the control, and those where it
holds with v₂(j' − j) + 2, the bound of the base case of Lemma 2.

It also checks Proposition 2: with Z̃_j(u) = E_j(u) X_j(u) / 2^(F_j + [j = 0] g), E_j of heegner50.py,

    Z̃_j+n(u) ≡ ±Z̃_j(u) mod 2^(v₂(n) + 1)   at every even n,

and counts where it holds with one bit more, the control.

The script reads the values of heegner49.py, computed or from its --dump, so --max, --max2, --maxhi, --top and
--load are as there.

usage: uv run -q --with numpy --with cypari2 --with mpmath python proofs/weights-2-adic/pairs.py [--load PREFIX]
"""

import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
import heegner49  # noqa: E402
import heegner50  # noqa: E402
import twist  # noqa: E402
from heegner38 import ramified2  # noqa: E402
from heegner41 import F_U, neg, v2  # noqa: E402
from twist import leg  # noqa: E402

GEN = [(0, 1), (1, -1)]                               # z₇, z̄₇ as A + B z₇
INF = 10 ** 6


def sign(T, e, ps, rs, g):
    """v = ±1 with φ_u(𝔮) = v π at 𝔮 = (π), π = A + B z₇, as in heegner50.euler"""
    A, B = g
    v = int(T[A % 8, B % 8]) * (int(heegner49.F.legd[(A + 4 * B) % 7]) if e else 1)
    for q, rq in zip(ps, rs):
        v *= leg(A + B * rq, q)
    return v


def main():
    args = heegner49.options().parse_args()
    d = 7
    work, rows, errs = heegner49.values(d, args)
    print(f"# d = {d}: {len({r[:2] for r in rows})} 𝔫, {len(rows)} values of each weight; {errs}")
    P = {q: v for q, v in twist.Field(d).primes(max(args.max, args.max2 // 5, 3000) + 1).items() if q > 3}
    F = heegner49.F
    good = {u: [i for i, r in enumerate(ramified2(F, F.chars[F.unit_char(x, P)])) if r == 0]
            for u, x in heegner49.U.items()}
    by = defaultdict(dict)
    for ps, rs, u, k3, X in rows:
        by[ps, rs, k3][u] = X
    c = Counter()
    for (ps, rs, k3), D in by.items():
        k = len(ps)
        delta, m = {}, {}
        for u, X in D.items():
            T, _, e = heegner49.FAMS[u, k3]
            m[u] = sum(sign(T, e, ps, rs, GEN[i]) == -1 for i in good[u])
            ee = int((("√−7" in u) + k3) % 2 == 0)
            out = []
            for j, x in enumerate(X):
                F_j = k + F_U[u][k3] if j == 0 else k + j + 1 + ee
                out.append(INF if x == 0 else v2(abs(int(x))) - F_j)
            delta[u] = out
            zt = []
            for j, x in enumerate(X):
                F_j = k + F_U[u][k3] if j == 0 else k + j + 1 + ee
                E = heegner50.euler(T, e, ps, rs, j, good[u]) >> (len(good[u]) if j == 0 else 0)
                zt.append(None if x == 0 or v2(abs(int(x))) < F_j else E * (int(x) >> F_j) % 2 ** 40)
            for j in range(len(zt)):
                for j2 in range(j + 2, len(zt), 2):
                    if zt[j] is None or zt[j2] is None:
                        continue
                    b = v2(j2 - j) + 1
                    c["prop2", "n"] += 1
                    c["prop2"] += (zt[j2] - zt[j]) % 2 ** b == 0 or (zt[j2] + zt[j]) % 2 ** b == 0
                    c["prop2", "+1"] += (zt[j2] - zt[j]) % 2 ** (b + 1) == 0 or (zt[j2] + zt[j]) % 2 ** (b + 1) == 0
            for j, dl in enumerate(out):
                c["floor", "n"] += 1
                c["floor"] += dl >= 0
        for u in D:
            J = len(delta[u])
            for j in range(J):
                for j2 in range(j + 1, J):
                    b = v2(j2 - j) + 1
                    u2 = u if (j2 - j) % 2 == 0 else neg(u)
                    lhs = delta[u2][j2]
                    rhs = delta[u][j] + (m[u] if j == 0 else 0)
                    key = "short" if j2 <= 4 else "long"
                    c[key, "n"] += 1
                    c[key] += min(lhs, b) == min(rhs, b)
                    c[key, "+1"] += min(lhs, b + 1) == min(rhs, b + 1)
                    c[key, "+2"] += min(lhs, b + 2) == min(rhs, b + 2)
    print(f"floors δ_j ≥ 0: {c['floor']} of {c['floor', 'n']}")
    print(f"Proposition 2 at every j < j' with j' − j even: {c['prop2']} of {c['prop2', 'n']} pairs; "
          f"with b + 1: {c['prop2', '+1']}")
    for key, name in (("short", "j' ≤ 4"), ("long", "j' ≥ 5")):
        print(f"Theorem 1 at {name}: {c[key]} of {c[key, 'n']} pairs; with b + 1: {c[key, '+1']}; "
              f"with b + 2: {c[key, '+2']}")


if __name__ == "__main__":
    main()
