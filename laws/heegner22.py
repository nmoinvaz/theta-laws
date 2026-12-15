"""Laws 93–102: twists over K = Q(√−7) by S-units and products of split primes, decided by bordered Rédei matrices.

O = Z[z₇], z₇ = (1 + √−7)/2, z₇ z̄₇ = 2. For distinct split p_i, 𝔭_i = (p_i, z₇ − r_i) = (λ_i) with (λ_i/√−7) = 1,
𝔫 = 𝔭₁⋯𝔭_k and k₃ the number of p_i ≡ 3 mod 4. For an S-unit u ∈ ⟨−1, z₇, z̄₇, √−7⟩, ε_u is the even quadratic
character with ε_u(λ) = (u/𝔭) at every split 𝔭 = (λ). With ε = ε_u where k₃ is odd and ε = (·/√−7) ε_u where k₃ is
even, φ_u((β)) = ε(β) (β/𝔫) β is a Hecke character, of conductor 𝔣 𝔫, and

    V_u(𝔫) = (N𝔣 N𝔫)^(1/4) |L(φ_u, 1)| / (π |η(z₇)|²)

is an integer. V_1 is U(𝔫) at k₃ odd and W(𝔫) at k₃ even, of (83) and (84).

Per prime: m_i = [p_i ≡ 3 mod 4]; a_i = [λ_i ≡ −1 mod z₇²] and b_i = [λ_i ≡ ±3 mod z₇³], read in K_(z₇) = Q₂;
a'_i and b'_i the same at z̄₇; ℓ_i = [(z₇/𝔭_i) = −1] and ℓ'_i = [(z̄₇/𝔭_i) = −1]. c_ij = [(λ_j/𝔭_i) = −1].

For bits t, s and borders (col, row), R(t; s; borders) is the matrix over F₂ on the 𝔭_i and one index per border:
R_ij = c_ij ⊕ m_i t_j for i ≠ j, that is [(μ_j/𝔭_i) = −1] with μ_j = (−1)^(t_j) λ_j; R_(i, k+b) = col_i, R_(k+b, i) =
row_i; R_(k+b, k+b') = 1 between borders; each diagonal entry is the sum of the rest of its row, plus s_i on the 𝔭_i.
With q borders and δ = 0 or 1, each law reads

    v₂(V_u(𝔫)) ≥ k + f,  with equality  ⟺  rank R = k + q − δ

    law    u          k₃     f   t    s   borders                δ
    (93)   √−7        even   0   a    0   (m, b)                 1
    (94)   −z̄₇        odd    0   a    b'  —                      0
    (95)   −z₇√−7     even   0   a    ℓ   —                      0
    (96)   −2         odd    1   a    ℓ   (b', ℓ')               0
    (97)   −z₇√−7     odd    1   a'   a   (b, ℓ)                 0
    (98)   √−7        odd    1   a    0   (a', a), (m, b)        1
    (99)   z₇         odd    1   a    m   (0, b'), (ℓ, ℓ)        0
    (100)  2          odd    1   0    m   (b, b), (b', b')       0
    (101)  −z̄₇        even   1   a    0   (a', a), (b', b')      1
    (102)  −2√−7      even   1   a    0   (b, b), (b', ℓ')       1

and each holds for ū with z₇ and z̄₇ swapped in the bits. At (93) and (98) the conjugate is −√−7, at (94) and (101) −z₇,
at (95) and (97) z̄₇√−7, at (99) z̄₇, at (102) 2√−7; −2 and 2 are their own conjugates. With rank R = k + q − δ the
value is nonzero.

The script computes V_u by the approximate functional equation with the root number from two cuts, at one prime
over each p < --max and over two, three and four primes with all choices of conjugates but the first, below --max2,
--max3 and --max4. It checks ε_u against (u/𝔭) at the split p < 3000.

Controls: the plain Laplacian, R(t; 0; —); t toggled between 0 and a; and the last border dropped, or s = 0 where
there is no border.

usage: uv run --with numpy --with cypari2 python laws/heegner22.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import twist
from twist import leg, rank2, redei, v2

D = 7
UNITS = {"√−7": (-1, 2), "−√−7": (1, -2), "−z̄₇": (-1, 1), "−z₇": (0, -1), "−z₇√−7": (4, -1), "z̄₇√−7": (3, 1),
         "−2": (-2, 0), "2": (2, 0), "z₇": (0, 1), "z̄₇": (1, -1), "−2√−7": (2, -4), "2√−7": (-2, 4)}
LAWS = [                                                                  # (law, u, ū, k₃ odd, f, t, s, borders, δ)
    (93, "√−7", "−√−7", False, 0, "a0", "zero", (("m", "b0"),), 1),
    (94, "−z̄₇", "−z₇", True, 0, "a0", "b1", (), 0),
    (95, "−z₇√−7", "z̄₇√−7", False, 0, "a0", "lz", (), 0),
    (96, "−2", "−2", True, 1, "a0", "lz", (("b1", "lzb"),), 0),
    (97, "−z₇√−7", "z̄₇√−7", True, 1, "a1", "a0", (("b0", "lz"),), 0),
    (98, "√−7", "−√−7", True, 1, "a0", "zero", (("a1", "a0"), ("m", "b0")), 1),
    (99, "z₇", "z̄₇", True, 1, "a0", "m", (("zero", "b1"), ("lz", "lz")), 0),
    (100, "2", "2", True, 1, "zero", "m", (("b0", "b0"), ("b1", "b1")), 0),
    (101, "−z̄₇", "−z₇", False, 1, "a0", "zero", (("a1", "a0"), ("b1", "b1")), 1),
    (102, "−2√−7", "2√−7", False, 1, "a0", "zero", (("b0", "b0"), ("b1", "lzb")), 1),
]
SWAP = {"a0": "a1", "a1": "a0", "b0": "b1", "b1": "b0", "lz": "lzb", "lzb": "lz", "m": "m", "zero": "zero"}

F = None
FAMS = None


def init(P):
    global F, FAMS
    F = twist.Field(D)
    FAMS = {}
    for law in LAWS:
        for u, k3 in ((law[1], law[3]), (law[2], law[3])):
            FAMS[u, k3] = F.family(UNITS[u], P, k3)


def conj(p, r, A, B):
    return (1 - r) % p, A + B, -B


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    keys = sorted(key for key in FAMS if key[1] == k3)
    xs = twist.values(F, list(ps), list(rs), [FAMS[key] for key in keys])
    return ps, rs, gens, {key: round(x) for key, x in zip(keys, xs)}, max(abs(x - round(x)) for x in xs)


def info(F, p, r, A, B):
    r0, r1 = F.rho
    x0, x1 = (A + B * r0) % 8, (A + B * r1) % 8
    return {"m": int(p % 4 == 3), "a0": int(x0 % 4 == 3), "b0": int(x0 in (3, 5)), "a1": int(x1 % 4 == 3),
            "b1": int(x1 in (3, 5)), "lz": int(leg(r, p) == -1), "lzb": int(leg(1 - r, p) == -1)}


def check(V, k, f, R, q, delta):
    full = rank2(R) == k + q - delta
    return (V != 0 and v2(V) >= k + f and (v2(V) == k + f) == full) or (V == 0 and not full)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 11, args.max3 // 253, args.max4 // 7337, 3000) + 1
    P = twist.Field(D).primes(top)
    init(P)
    for u, (a, b) in UNITS.items():
        i = F.unit_char((a, b), P)
        assert all(F.chars[i][A % 8, B % 8] == leg(a + b * r, p) for p, (r, A, B) in P.items() if p < 3000)
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = pool.map(job, work, chunksize=8)
    print(f"# d = 7: {len(rows)} 𝔫, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, all conjugates but the first; values within "
          f"{max(r[4] for r in rows):.1e} of an integer; ε_u checked against (u/𝔭) at the split p < 3000")
    c = Counter()
    for ps, rs, gens, vals, _ in rows:
        k = len(ps)
        bits = [info(F, p, r, A, B) for p, r, (A, B) in zip(ps, rs, gens)]
        cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
              for i in range(k)]
        for law, u, ub, k3, f, t, s, borders, delta in LAWS:
            if (u, k3) not in vals:
                continue
            for side, uu, tr in (("u", u, lambda x: x), ("ū", ub, lambda x: SWAP[x])):
                V = vals[uu, k3]
                bd = tuple((tr(x), tr(y)) for x, y in borders)
                R = redei(bits, cm, tr(t), tr(s), bd, 1)
                c[law, side, k, "n"] += 1
                c[law, side, k, "ok"] += check(V, k, f, R, len(bd), delta)
                c[law, side, k, "eq"] += V != 0 and v2(V) == k + f
                c[law, side, k, "zero"] += V == 0
                t2 = "a0" if t == "zero" else "zero"
                c[law, side, "plain"] += check(V, k, f, redei(bits, cm, tr(t), "zero"), 0, 0)
                c[law, side, "t"] += check(V, k, f, redei(bits, cm, tr(t2), tr(s), bd, 1), len(bd), delta)
                R2 = redei(bits, cm, tr(t), tr(s), bd[:-1], 1) if bd else redei(bits, cm, tr(t), "zero")
                c[law, side, "border"] += check(V, k, f, R2, max(len(bd) - 1, 0), delta)
                c[law, side, "N"] += 1
    for law, u, ub, k3, f, t, s, borders, delta in LAWS:
        for side, uu in (("u", u), ("ū", ub)):
            ks = sorted({key[2] for key in c if key[:2] == (law, side) and len(key) == 4})
            line = "; ".join(f"{k}: {c[law, side, k, 'ok']} of {c[law, side, k, 'n']}, at the floor "
                             f"{c[law, side, k, 'eq']}, zeros {c[law, side, k, 'zero']}" for k in ks)
            print(f"({law}) u = {uu}, k₃ {'odd' if k3 else 'even'}, v₂ ≥ k + {f}: {line}; controls, plain Laplacian "
                  f"{c[law, side, 'plain']}, t toggled {c[law, side, 't']}, "
                  f"{'last border dropped' if borders else 's = 0'} {c[law, side, 'border']} of {c[law, side, 'N']}")


if __name__ == "__main__":
    main()
