"""Law 132: the root numbers of the twists over K = Q(√−2) by S-units.

Notation as in heegner18.py: 𝔫 = 𝔭₁⋯𝔭_k over split p_i ≡ 1, 3 mod 8, u ∈ {1, −1, √−2, −√−2}, φ_u the Hecke character
of the twist, of conductor (√−2)^t 𝔫, and W its root number. Let λ_i = ψ_E(𝔭_i), the generator of 𝔭_i with
ε_E(λ_i) = 1, E: y² = x³ + x² − 3x + 1, and D = u √−2^[k₃ odd] λ₁⋯λ_k. Then

    (132)  W D̄/|D| = c (√−2/𝔫),    c = −(−1)^([t > 0] v_√−2(D)),    (√−2/𝔫) = Π (√−2/𝔭_i).

t = 0 only at u = 1, k₃ odd, the one character unramified at √−2. So

    k₃ even:  c = −1 at u = ±1,  +1 at u = ±√−2
    k₃ odd:   c = −1 at u = 1 and u = ±√−2,  +1 at u = −1

W comes from the functional equation with two cuts, at L(φ_u, 1) = 0 too.

Controls: without (√−2/𝔫); with −(−1)^(v_√−2(D)), without [t > 0]; and with D in place of D̄.

usage: uv run --with numpy --with cypari2 python laws/heegner39.py [--max 100000] [--max2 100000] [--max3 300000]
       [--max4 2000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter

import cypari2

import heegner18 as H

UNIT = {"1": (1, 0), "-1": (-1, 0), "sqrt-2": (0, 1), "-sqrt-2": (0, -1)}
EPS_E = H.character(H.EPS_E)
EPS_S = H.character(H.EVEN["sqrt-2"])                                     # λ ↦ (√−2/𝔭)


def mul(x, y):
    return x[0] * y[0] - 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def table(u, odd):
    """c = −(−1)^([t > 0] v_√−2(D)), with t = 0 only at u = 1, k₃ odd"""
    if odd:
        return 1 if u == "-1" else -1
    return 1 if u in ("sqrt-2", "-sqrt-2") else -1


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 8 == 3 for p in ps) % 2 == 1
    S = H.series(not k3)
    pi, leg = (1, 0), 1
    for a, b in gens:
        e = EPS_E[(a % 8, b % 4)]
        lam = (a * e, b * e)                                             # ε_E(λ) = 1
        leg *= EPS_S[(lam[0] % 8, lam[1] % 4)]
        pi = mul(pi, lam)
    c = Counter()
    for u in H.U:
        t, cond = S[u]
        L, W = H.lval(ps, rs, t, cond, phase=True)
        D = mul(UNIT[u], mul((0, 1), pi)) if k3 else mul(UNIT[u], pi)
        z = complex(D[0], D[1] * math.sqrt(2))
        R = W * z.conjugate() / abs(z)
        cu = table(u, k3)
        v = (u in ("sqrt-2", "-sqrt-2")) + k3
        key = u, k3
        c[key, "n"] += 1
        c[key, "z"] += abs(L) < 1e-6
        c[key, "ok"] += abs(R - cu * leg) < 1e-6
        c[key, "no leg"] += abs(R - cu) < 1e-6
        c[key, "no c=0"] += abs(R + (-1) ** v * leg) < 1e-6
        c[key, "D"] += abs(W * z / abs(z) - cu * leg) < 1e-6
        c["err"] = max(c["err"], abs(abs(W) - 1))
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100000)
    ap.add_argument("--max2", type=int, default=100000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=2000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    pari = cypari2.Pari()
    P = H.split(pari, max(args.max, args.max2 // 11, args.max3 // 200, args.max4 // 4000) + 1)
    work = [((p,), (r,), ((a, b),)) for p, (r, a, b) in P.items() if p < args.max]
    for k, top in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(H.products(P, k, top))
    work.sort(key=lambda w: -math.prod(w[0]))
    total = Counter()
    with multiprocessing.Pool(args.jobs, initializer=H.init) as pool:
        for r in pool.imap_unordered(job, work, chunksize=8):
            for k, v in r.items():
                total[k] = max(total[k], v) if k == "err" else total[k] + v
    print(f"# {len(work)} 𝔫, |W| within {total['err']:.1e} of 1")
    for k3, u in itertools.product((False, True), H.U):
        key = u, k3
        print(f"(132) u = {u}, k₃ {'odd' if k3 else 'even'}, c = {table(u, k3):+d}: {total[key, 'ok']} of "
              f"{total[key, 'n']}, zeros {total[key, 'z']}; controls, no (√−2/𝔫) {total[key, 'no leg']}, "
              f"−(−1)^v throughout {total[key, 'no c=0']}, D for D̄ {total[key, 'D']}")
    keys = [(u, k3) for k3 in (False, True) for u in H.U]
    print(f"# all: {sum(total[k, 'ok'] for k in keys)} of {sum(total[k, 'n'] for k in keys)}, zeros "
          f"{sum(total[k, 'z'] for k in keys)}; controls, no (√−2/𝔫) {sum(total[k, 'no leg'] for k in keys)}, "
          f"−(−1)^v throughout {sum(total[k, 'no c=0'] for k in keys)}, D for D̄ {sum(total[k, 'D'] for k in keys)}")


if __name__ == "__main__":
    main()
