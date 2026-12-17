"""Law 152: the 2-adic Kummer congruences of every order at d = 7.

Notation as in heegner43.py: K = Q(√−7), 𝔫 = 𝔭₁⋯𝔭_k, u one of the 16 units, X_j(u) at weight 2j + 2, F_0 = k + f_u,
F_j = k + j + 1 + e for j ≥ 1. Let 𝔮 run over the primes z₇, z̄₇ over 2 where ε_u is unramified, g of them, with
𝔮 = (π) and φ_u(𝔮) = v π, v = ±1, read in K_𝔮 = Q₂, where π has valuation 1, and

    E_j(u) = ∏_𝔮 (1 − v π^j / π̄^(j+1)),

the 𝔮-Euler factors of L(φ_u^(j), s) at s = j + 1, as at odd p in heegner49.py. With u_j = (−1)^j u, let

    Z_j = ε_j E_j(u_j) X_j(u_j) / 2^(F_j + [j = 0] g),   ε_j = ±1 with ε_j Z_j ≡ 1 mod 4.

Where Z_0 is odd, every Z_j is odd, and at every ℓ and every start j

    (152)  v₂(∇^ℓ Z) ≥ 2⌈ℓ/2⌉,   (∇Z)_j = Z_(j+1) − Z_j,

attained at every ℓ. As v₂(E_0) = g + m, Z_0 is odd exactly where X_0 is at the floor of (137) and m = 0. Through
Z_(j+n) − Z_j = Σ C(n, ℓ) ∇^ℓ Z_j it gives Z_(j+n) ≡ Z_j mod 2^(v₂(n)+1) at n ≤ 4, the shape of (137), with the Euler
factors at every weight. At ℓ = 1 and 2 the bound follows from ε_j; from ℓ = 3 on it does not. With u for u_j the
bound holds at even ℓ and fails at odd ℓ ≥ 3. At odd p, (148) is v_p(∇^ℓ Z) ≥ ℓ in steps of p − 1, here 1.

The script reads the values of heegner49.py, computed or from its --dump, so --max, --max2, --maxhi, --top and
--load are as there.

Controls: without E_j, with u for u_j, and the bound plus one.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/heegner50.py [--max 200] [--max2 600]
       [--maxhi 600] [--top J] [--jobs 4] [--load PREFIX]
"""

import math
from collections import Counter, defaultdict

import heegner49
import twist
from heegner38 import ramified2
from heegner41 import F_U, neg, v2
from twist import leg

GEN = [((0, 1), 0), ((1, -1), 1)]                     # z₇, z̄₇ as A + B z₇, with the root r of x² − x + 2, A + B r ≡ 0
K = 48                                                # bits of Z kept


def euler(T, e, ps, rs, j, good):
    """E_j(u) mod 2^K at the good 𝔮"""
    MM = 2 ** (K + j + 2)
    out = 1
    for i in good:
        (A, B), r = GEN[i]
        for _ in range(K + j + 2):
            r = (r - (r * r - r + 2) * pow(2 * r - 1, -1, MM)) % MM                # Hensel
        v = int(T[A % 8, B % 8]) * (int(heegner49.F.legd[(A + 4 * B) % 7]) if e else 1)
        for q, rq in zip(ps, rs):
            v *= leg(A + B * rq, q)
        pi, pib = (A + B * r) % MM, (A + B * (1 - r)) % MM
        assert pi % 2 == 0 and pib % 2 == 1
        out = out * (1 - v * pow(pi, j, MM) * pow(pib, -(j + 1), MM)) % MM
    return out % 2 ** K


def runs(rows, good, alt=True, with_e=True, labeled=False):
    """the sequences Z_0, Z_1, ... at each 𝔫, parity and unit where Z_0 is odd, and the count cut short; labeled,
    each with its primes"""
    by = defaultdict(dict)
    for ps, rs, u, k3, X in rows:
        by[ps, rs, k3][u] = X
    out, cut, even = [], 0, 0
    for (ps, rs, k3), D in by.items():
        k = len(ps)
        for u in D:
            Z = []
            for j in range(len(D[u])):
                uj = neg(u) if j % 2 and alt else u
                T, _, e = heegner49.FAMS[uj, k3]
                f = int(("√−7" in uj) + k3) % 2 == 0
                F = k + F_U[uj][k3] + len(good[uj]) if j == 0 else k + j + 1 + f
                x = D[uj][j] * (euler(T, e, ps, rs, j, good[uj]) if with_e else 1) % 2 ** (K + F + 8)
                if x == 0 or v2(x) != F:
                    break
                z = (x >> F) % 2 ** K
                Z.append(z if z % 4 == 1 else -z % 2 ** K)
            if not Z:
                even += 1
            elif len(Z) < len(D[u]):
                cut += 1
            out.append((ps, Z) if labeled else Z)
    if labeled:
        return [x for x in out if x[1]], cut, even
    return [Z for Z in out if Z], cut, even


def diffs(Z, n):
    return [sum((-1) ** (n - i) * math.comb(n, i) * Z[s + i] for i in range(n + 1)) % 2 ** K
            for s in range(len(Z) - n)]


def main():
    args = heegner49.options().parse_args()
    d = 7
    work, rows, errs = heegner49.values(d, args)
    print(f"# d = {d}: {len({r[:2] for r in rows})} 𝔫, {len(rows)} values of each weight; {errs}")
    P = {q: v for q, v in twist.Field(d).primes(max(args.max, args.max2 // 5, 3000) + 1).items() if q > 3}
    F = heegner49.F
    good = {u: [i for i, r in enumerate(ramified2(F, F.chars[F.unit_char(x, P)])) if r == 0]
            for u, x in heegner49.U.items()}
    main_runs, cut, even = runs(rows, good)
    no_e = runs(rows, good, with_e=False)[0]
    no_alt = runs(rows, good, alt=False)[0]
    print(f"# (152) {len(main_runs)} runs with Z_0 odd, {even} with Z_0 even, {cut} cut short; good primes per unit "
          + ", ".join(f"{u} {len(g)}" for u, g in sorted(good.items())))
    J = max(len(Z) for Z in main_runs)
    for n in range(1, J):
        b = 2 * ((n + 1) // 2)
        c = Counter()
        for name, R in (("ok", main_runs), ("no E", no_e), ("no alt", no_alt)):
            for Z in R:
                for w in diffs(Z, n):
                    c[name, "n"] += 1
                    c[name] += v2(w) >= b if w else 1
                    if name == "ok":
                        c["+1"] += v2(w) >= b + 1 if w else 1
                        c["at"] += w != 0 and v2(w) == b
        print(f"(152) ℓ = {n}, bound {b}: {c['ok']} of {c['ok', 'n']}, attained at {c['at']}; controls, bound + 1 "
              f"{c['+1']}, without E_j {c['no E']} of {c['no E', 'n']}, u for u_j {c['no alt']} of {c['no alt', 'n']}")


if __name__ == "__main__":
    main()
