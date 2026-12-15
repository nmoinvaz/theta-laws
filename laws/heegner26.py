"""Laws 111–115: twists of y² = x³ + 1 over K = Q(√−3) by S-units and products of split primes, by Rédei matrices over
F₄ = O/2.

Notation as in eisenstein.py. For distinct split p_i > 3, 𝔭_i = (p_i, ω − r_i) = (λ_i) with λ_i primary, 𝔫 = 𝔭₁⋯𝔭_k,
and k₃ the number of p_i ≡ 7 mod 12, (−1/𝔫) = (−1)^k₃. For an S-unit u ∈ ⟨−1, √−3, 2⟩, ε_u is the quadratic character
of (O/24)* with ε_u(λ) = (u/𝔭) at every primary λ and ε_u(−1) = (−1)^k₃, and φ_u((β)) = χ₀(β) ε_u(β) (β/𝔫) β is the
character of the twist of y² = x³ + 1 over K by u π_𝔫. With V_u as in eisenstein.py,

    Y_u(𝔫) = 2^(2/3) V_u(𝔫)²

is an integer. Let m_i = [p_i ≡ 7 mod 12], ℓ_i = [(√−3/𝔭_i) = −1] = [A_i ≡ 3 mod 4] for λ_i = A_i + B_i ω,
ℓ'_i = [(2/p_i) = −1], ℓ''_i = [(−2/p_i) = −1] = m_i + ℓ'_i, and c_ij = [(λ_j/𝔭_i) = −1]. For a bit s let M be the
k × k matrix over F₄ = {0, 1, ω, ω²} with

    M_ij = c_ij  (i ≠ j),    M_ii = Σ_(j≠i) c_ij + s_i + ω m_i,

and for bits x, y and e ∈ F₄ let M̂ be M bordered by a column x and a row y for the prime 2, with x_i added to M_ii and
corner e + Σ_i y_i. Then v₂(Y_u) ≥ g, with equality ⟺ det M ≠ 0, or det M̂ ≠ 0 where there is a border:

    law    u        k₃     g                    s    border (x, y, e)
    (111)  ±1       even   2k + 1 + [u = −1]    ℓ    —
    (112)  ±1       odd    2k − 1 + [u = −1]    0    —
    (113)  ±√−3     odd    2k + 2               ℓ    —
    (114)  2        odd    2k + 2               0    (ℓ'', ℓ'', 0)
           −2       odd    2k + 2               0    (ℓ', ℓ', 0)
           2        even   2k + 4               ℓ    (ℓ'', ℓ'', 0)
           −2       even   2k + 4               ℓ    (ℓ'', ℓ', 1)
    (115)  2√−3     odd    2k + 4               ℓ    (ℓ'', ℓ + m + ℓ', ω²)
           −2√−3    odd    2k + 4               ℓ    (ℓ'', ℓ + ℓ', ω)
           2√−3     even   2k + 2               0    (ℓ', ℓ + m + ℓ', ω)
           −2√−3    even   2k + 2               0    (ℓ', ℓ + ℓ', ω)

with the empty determinant 1. So L(φ_u, 1) ≠ 0 wherever the determinant is not 0.

The script computes V_u by the approximate functional equation with the root number from two cuts, at one prime over
each p < --max and over two, three and four primes with all choices of conjugates but the first, below --max2, --max3
and --max4. It checks ε_u against (u/𝔭) at the split p < 3000, ℓ_i against A_i mod 4, and reciprocity, c_ij + c_ji =
m_j ℓ_i + m_i ℓ_j + m_i m_j.

Controls: the ω m_i dropped, so M is over F₂; s toggled between 0 and ℓ; and where there is a border, M for M̂.

usage: uv run --with numpy --with cypari2 python laws/heegner26.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import eisenstein
import twist
from twist import leg, v2

UNITS = {"1": (1, 0), "−1": (-1, 0), "√−3": (-1, 2), "−√−3": (1, -2), "2": (2, 0), "−2": (-2, 0),
         "2√−3": (-2, 4), "−2√−3": (2, -4)}
W, W2 = 2, 3                                                                  # ω and ω² = 1 + ω in F₄; sum is xor
LAWS = [                                                                      # (law, u, k₃ odd, g − 2k, s, border)
    (111, "1", False, 1, "l", None), (111, "−1", False, 2, "l", None),
    (112, "1", True, -1, "zero", None), (112, "−1", True, 0, "zero", None),
    (113, "√−3", True, 2, "l", None), (113, "−√−3", True, 2, "l", None),
    (114, "2", True, 2, "zero", ("l2m", "l2m", 0)), (114, "−2", True, 2, "zero", ("l2", "l2", 0)),
    (114, "2", False, 4, "l", ("l2m", "l2m", 0)), (114, "−2", False, 4, "l", ("l2m", "l2", 1)),
    (115, "2√−3", True, 4, "l", ("l2m", "lml2", W2)), (115, "−2√−3", True, 4, "l", ("l2m", "ll2", W)),
    (115, "2√−3", False, 2, "zero", ("l2", "lml2", W)), (115, "−2√−3", False, 2, "zero", ("l2", "ll2", W)),
]
MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
INV = [0, 1, 3, 2]

E = None
FAMS = None


def rank4(M):
    M = [list(r) for r in M]
    n, rk = len(M), 0
    for c in range(n):
        piv = next((i for i in range(rk, n) if M[i][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = INV[M[rk][c]]
        M[rk] = [MUL[inv][x] for x in M[rk]]
        for i in range(n):
            if i != rk and M[i][c]:
                f = M[i][c]
                M[i] = [x ^ MUL[f][y] for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


def matrix(c, s, w, border=None):
    """M, or M̂ for border (x, y, e), with diagonal s + ω w"""
    k = len(c)
    x, y, e = border if border else ([0] * k, None, 0)
    M = [[(sum(c[i]) % 2) ^ x[i] ^ s[i] ^ MUL[W][w[i]] if i == j else c[i][j] for j in range(k)] for i in range(k)]
    if border is None:
        return M
    corner = e
    for v in y:
        corner ^= v
    return [row + [x[i]] for i, row in enumerate(M)] + [list(y) + [corner]]


def init(P):
    global E, FAMS
    E = eisenstein.Eisen()
    FAMS = {}
    for u, x in UNITS.items():
        for sgn, fam in E.family(x, P).items():
            FAMS[u, sgn == -1] = fam


def conj(p, r, A, B):
    return (1 - r) % p, A + B, -B


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 12 == 7 for p in ps) % 2 == 1
    keys = sorted(key for key in FAMS if key[1] == k3)
    xs = eisenstein.values(E, list(ps), list(rs), [FAMS[key] for key in keys])
    ys = [x * x * 2 ** (2 / 3) for x in xs]
    return ps, rs, gens, {key: round(y) for key, y in zip(keys, ys)}, \
        max(abs(y - round(y)) / max(1, abs(y)) ** 0.5 for y in ys)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 7, args.max3 // 91, args.max4 // 1729, 3000) + 1
    P = eisenstein.Eisen().primes(top)
    init(P)
    for p, (r, A, B) in P.items():
        assert abs(E.chi0[A % 24, B % 24] - 1) < 1e-9
        assert abs(E.chi0[(A + B) % 24, -B % 24] - 1) < 1e-9                  # the conjugate is primary too
        assert (leg((2 * r - 1) % p, p) == -1) == (A % 4 == 3)                 # 2r − 1 ≡ √−3 mod 𝔭
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = pool.map(job, work, chunksize=8)
    print(f"# K = Q(√−3): {len(rows)} 𝔫, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, all conjugates but the first; values within "
          f"{max(r[4] for r in rows):.1e} of an integer, relative to their square root; ε_u checked against (u/𝔭) "
          f"at the p < 3000")
    c = Counter()
    for ps, rs, gens, vals, _ in rows:
        k = len(ps)
        k3 = sum(p % 12 == 7 for p in ps) % 2 == 1
        cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
              for i in range(k)]
        m = [int(p % 12 == 7) for p in ps]
        ell = [int(A % 4 == 3) for A, B in gens]
        l2 = [int(leg(2, p) == -1) for p in ps]
        bits = {"m": m, "l": ell, "zero": [0] * k, "l2": l2, "l2m": [a ^ b for a, b in zip(m, l2)],
                "ll2": [a ^ b for a, b in zip(ell, l2)], "lml2": [a ^ b ^ d for a, b, d in zip(ell, m, l2)]}
        c["pairs"] += k * (k - 1)
        c["recip"] += sum(cm[i][j] ^ cm[j][i] == (m[j] & ell[i]) ^ (m[i] & ell[j]) ^ (m[i] & m[j])
                          for i in range(k) for j in range(k) if i != j)
        for law, u, odd, g0, s, b in LAWS:
            if odd != k3:
                continue
            q = 0 if b is None else 1
            bd = None if b is None else (bits[b[0]], bits[b[1]], b[2])
            full = rank4(matrix(cm, bits[s], m, bd)) == k + q
            ctl = {"ω m dropped": rank4(matrix(cm, bits[s], bits["zero"], bd)) == k + q,
                   "s toggled": rank4(matrix(cm, bits["zero" if s == "l" else "l"], m, bd)) == k + q}
            if b is not None:
                ctl["no border"] = rank4(matrix(cm, bits[s], m)) == k
            V = vals[u, odd]
            g = 2 * k + g0

            def good(x):
                return (V != 0 and v2(V) >= g and (v2(V) == g) == x) or (V == 0 and not x)
            key = (law, u, odd)
            c[key, k, "n"] += 1
            c[key, k, "ok"] += good(full)
            c[key, k, "eq"] += V != 0 and v2(V) == g
            c[key, k, "zero"] += V == 0
            for name, x in ctl.items():
                c[key, name] += good(x)
            c[key, "N"] += 1
    print(f"# reciprocity c_ij + c_ji = m_j ℓ_i + m_i ℓ_j + m_i m_j at {c['recip']} of {c['pairs']} ordered pairs")
    for law, u, odd, g0, s, b in LAWS:
        key = (law, u, odd)
        ks = sorted({x[1] for x in c if len(x) == 3 and x[0] == key and x[2] == "n"})
        line = "; ".join(f"{k}: {c[key, k, 'ok']} of {c[key, k, 'n']}, at the floor {c[key, k, 'eq']}, "
                         f"zeros {c[key, k, 'zero']}" for k in ks)
        names = ["ω m dropped", "s toggled"] + (["no border"] if b else [])
        ctl = ", ".join(f"{name} {c[key, name]}" for name in names)
        print(f"({law}) u = {u}, k₃ {'odd' if odd else 'even'}, v₂(Y) ≥ 2k {'+' if g0 >= 0 else '−'} {abs(g0)}: "
              f"{line}; controls, {ctl} of {c[key, 'N']}")


if __name__ == "__main__":
    main()
