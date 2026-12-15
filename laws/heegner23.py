"""Laws 103–107: (72) and (73) for the twists by S-units at the inert fields d = 11, 19, 43, 67, 163.

With 𝔫 = 𝔭₁⋯𝔭_k, π_𝔫 = λ₁⋯λ_k and k₃ as in (72), (λ_i/√−d) = 1, and n the number of p_i at which
x³ − 27c₄x − 54c₆ has three roots, let u = ±2^a (√−d)^b be an S-unit and V_u(𝔫) as in (93): ε = ε_u where k₃ is odd
and ε = (·/√−d) ε_u where k₃ is even, φ_u((β)) = ε(β) (β/𝔫) β, V_u = (N𝔣 N𝔫)^(1/4) |L(φ_u, 1)| / (π |η(ω)|²).
V_1 is U(𝔫) at k₃ odd and W(𝔫) at k₃ even. π_𝔫³ ≡ ±(√−d)^(k₃) mod 4 always; write σ for that sign. Then

    v₂(V_u(𝔫)) ≥ c + n,   v₂(V_u(𝔫)) = c  ⟺  n = 0 and the rule holds

    law    u        d                   k₃ ≢ b: c, rule     k₃ ≡ b: c, rule
    (72-3) 1        11, 19, 67          1, always           2, σ = −1
    (103)  −1       11, 19, 67          1, always           2, σ = +1
    (104)  ±√−d     11, 19, 67          1, always           2, σ = ∓1
    (105)  ±2       11, 43, 67, 163     2, always           3, σ = ∓1
    (106)  ±2√−d    19, 43, 163         2, always           3, σ = ∓1 at 43, 163; ±1 at 19
    (107)  ±2√−d    11, 67              —                   3, always

with k₃ taken mod 2. So σ = −sign u at the parity k₃ ≡ b, but for 2√−d at d = 19, and V_u ≠ 0 where the rule holds at
n = 0. The other cases fail the bound: ±2√−d at 11 and 67 where k₃ is even, ±2 at 19, and ±1, ±√−d at 43 and 163,
where (74) holds for u = 1.

The script computes V_u as heegner22.py does, at one prime over each p < --max and over two and three primes with
all choices of conjugates but the first below --max2 and --max3, at each d in turn. It checks ε_u against (u/𝔭) at
the split p < 3000.

Controls: the other rule, σ flipped where there is one and σ = +1 for "always"; and the rule without n = 0.

usage: uv run --with numpy --with cypari2 python laws/heegner23.py [--max 20000] [--max2 20000] [--max3 100000]
       [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import cypari2

import twist
from heegner import CURVES
from twist import leg, v2

UNITS = {"1": (1, 0), "−1": (-1, 0), "√−d": (-1, 2), "−√−d": (1, -2), "2": (2, 0), "−2": (-2, 0),
         "2√−d": (-2, 4), "−2√−d": (2, -4)}
LAWS = [                                     # (law, u, fields, b, c at k₃ ≢ b, c at k₃ ≡ b, σ per d (None: always))
    ("(72-3)", "1", (11, 19, 67), 0, 1, 2, {11: -1, 19: -1, 67: -1}),
    ("(103)", "−1", (11, 19, 67), 0, 1, 2, {11: 1, 19: 1, 67: 1}),
    ("(104)", "√−d", (11, 19, 67), 1, 1, 2, {11: -1, 19: -1, 67: -1}),
    ("(104)", "−√−d", (11, 19, 67), 1, 1, 2, {11: 1, 19: 1, 67: 1}),
    ("(105)", "2", (11, 43, 67, 163), 0, 2, 3, {11: -1, 43: -1, 67: -1, 163: -1}),
    ("(105)", "−2", (11, 43, 67, 163), 0, 2, 3, {11: 1, 43: 1, 67: 1, 163: 1}),
    ("(106)", "2√−d", (19, 43, 163), 1, 2, 3, {19: 1, 43: -1, 163: -1}),
    ("(106)", "−2√−d", (19, 43, 163), 1, 2, 3, {19: -1, 43: 1, 163: 1}),
    ("(107)", "2√−d", (11, 67), 1, None, 3, {11: None, 67: None}),
    ("(107)", "−2√−d", (11, 67), 1, None, 3, {11: None, 67: None}),
]

F = None
FAMS = None


def init(d, P):
    global F, FAMS
    F = twist.Field(d)
    FAMS = {}
    for law, u, fields, b, c0, c1, sig in LAWS:
        if d in fields:
            for k3 in (False, True):
                FAMS[u, k3] = F.family(UNITS[u], P, k3)


def conj(p, r, A, B):
    return (1 - r) % p, A + B, -B


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    keys = sorted(key for key in FAMS if key[1] == k3)
    xs = twist.values(F, list(ps), list(rs), [FAMS[key] for key in keys])
    return ps, rs, gens, {key: round(x) for key, x in zip(keys, xs)}, max(abs(x - round(x)) for x in xs)


def mul4(c, x, y):
    return (x[0] * y[0] - c * x[1] * y[1]) % 4, (x[0] * y[1] + x[1] * y[0] + x[1] * y[1]) % 4


def run(d, args, c):
    pari = cypari2.Pari()
    _, c4, c6 = CURVES[d]
    top = max(args.max, args.max2 // 5, args.max3 // 35, 3000) + 1
    P = twist.Field(d).primes(top)
    P = {p: v for p, v in P.items() if p > 3}
    init(d, P)
    for u, (a, b) in UNITS.items():
        if any(d in law[2] and law[1] == u for law in LAWS):
            i = F.unit_char((a, b), P)
            assert all(F.chars[i][A % 8, B % 8] == leg(a + b * r, p) for p, (r, A, B) in P.items() if p < 3000)
    three = {p: len(pari.polrootsmod(pari(f"x^3 - 27*{c4}*x - 54*{c6}"), p)) == 3 for p in P}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P)) as pool:
        rows = pool.map(job, work, chunksize=8)
    c["rows", d] = len(rows)
    c["err", d] = max(r[4] for r in rows)
    sd = (3, 2)                                                            # √−d = 2ω − 1 mod 4
    for ps, rs, gens, vals, _ in rows:
        k3 = sum(p % 4 == 3 for p in ps) % 2
        n = sum(three[p] for p in ps)
        x = (1, 0)
        for A, B in gens:
            x = mul4(F.c, x, (A % 4, B % 4))
        cube = mul4(F.c, mul4(F.c, x, x), x)
        ref = sd if k3 else (1, 0)
        sigma = 1 if cube == ref else (-1 if cube == ((-ref[0]) % 4, (-ref[1]) % 4) else 0)
        c["σ undefined", d] += sigma == 0
        for law, u, fields, b, c0, c1, sig in LAWS:
            if d not in fields or (u, bool(k3)) not in vals:
                continue
            rule_par = k3 == b
            cc = c1 if rule_par else c0
            if cc is None:
                continue
            s = sig[d] if rule_par else None
            V = vals[u, bool(k3)]
            rule = n == 0 and (s is None or sigma == s)
            ctl = n == 0 and (sigma == (-s if s is not None else 1))
            key = (law, u, d, rule_par)
            c[key, "n"] += 1
            c[key, "ok"] += (V != 0 and v2(V) >= cc + n and (v2(V) == cc) == rule) or (V == 0 and not rule)
            c[key, "eq"] += V != 0 and v2(V) == cc
            c[key, "ctl"] += (V != 0 and (v2(V) == cc) == ctl) or (V == 0 and not ctl)
            free = s is None or sigma == s
            c[key, "n0"] += (V != 0 and (v2(V) == cc) == free) or (V == 0 and not free)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--max2", type=int, default=20000)
    ap.add_argument("--max3", type=int, default=100000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    c = Counter()
    fields = sorted({d for law in LAWS for d in law[2]})
    for d in fields:
        run(d, args, c)
    print(f"# one prime below {args.max:,}, two and three below {args.max2:,}, {args.max3:,}, all conjugates but the "
          f"first: " + "; ".join(f"d = {d}, {c['rows', d]} 𝔫, values within {c['err', d]:.1e}" for d in fields)
          + f"; σ undefined at {sum(c['σ undefined', d] for d in fields)}")
    for law, u, flds, b, c0, c1, sig in LAWS:
        for rule_par in (False, True):
            cc = c1 if rule_par else c0
            if cc is None:
                continue
            parts = []
            for d in flds:
                key = (law, u, d, rule_par)
                parts.append(f"d = {d}: {c[key, 'ok']} of {c[key, 'n']}, at the floor {c[key, 'eq']}, control "
                             f"{c[key, 'ctl']}, without n = 0 {c[key, 'n0']}")
            par = "odd" if (b == 1) == rule_par else "even"
            rule = "always" if not rule_par or sig[flds[0]] is None else "σ = " + ", ".join(
                f"{sig[d]:+d}" for d in flds)
            print(f"{law} u = {u}, k₃ {par}, c = {cc}, {rule}: " + "; ".join(parts))


if __name__ == "__main__":
    main()
