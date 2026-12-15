"""Law 136: the root numbers of the twists by S-units at d = 7 and the inert fields at weights 4 and 6.

Notation as in heegner38.py and heegner41.py: D = u w π_𝔫, s, and φ_u^(j)((β)) = ε(β) (β/𝔫) β^(2j+1). Let W_j be the
root number of φ_u^(j). Then

    (136)  W_j (D̄/|D|)^(2j+1) = (−1)^j (−d/2) (−1)^[d ∣ N(D)] (z₇/z̄₇)^((2j+1)s),

which is (131) at j = 0. The script checks j = 1 and 2, at L(φ_u^(j), j + 1) = 0 too.

Controls: without (−1)^j; with (z₇/z̄₇)^s for (z₇/z̄₇)^((2j+1)s); and with D in place of D̄.

usage: uv run --with numpy --with cypari2 python laws/heegner42.py [--max 10000] [--max2 10000] [--max3 50000]
       [--jobs 4]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import heegner23
import heegner33
import heegner38 as H
import twist

FIELDS = (7, 11, 19, 43, 67, 163)


def job(w):
    ps, rs, gens = w
    d = H.F.d
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    keys = sorted(key for key in H.FAMS if key[1] == k3)
    wpi = H.twist_elt([tuple(g) for g in gens], k3)
    kron = 1 if (-d) % 8 == 1 else -1
    theta = cmath.exp(2j * math.atan(math.sqrt(d))) if d == 7 else 1                # z₇/z̄₇
    c = Counter()
    for j in (1, 2):
        xs = twist.values(H.F, list(ps), list(rs), [H.FAMS[key] for key in keys], j=j, phase=True)
        for (name, _), (x, W) in zip(keys, xs):
            D = H.kmul(H.C, H.U[name], wpi)
            N = D[0] * D[0] + D[0] * D[1] + H.C * D[1] * D[1]
            z = complex(D[0] + D[1] / 2, D[1] * math.sqrt(d) / 2)
            unit = z / abs(z)
            sign = kron * (-1 if N % d == 0 else 1)
            s = H.S[name]
            R = W * unit.conjugate() ** (2 * j + 1)
            c[j, "n"] += 1
            c[j, "z"] += abs(x) < 1e-6
            c[j, "ok"] += abs(R - (-1) ** j * sign * theta ** ((2 * j + 1) * s)) < 1e-6
            c[j, "no j"] += abs(R - sign * theta ** ((2 * j + 1) * s)) < 1e-6
            c[j, "s"] += abs(R - (-1) ** j * sign * theta ** s) < 1e-6
            c[j, "D"] += abs(W * unit ** (2 * j + 1) - (-1) ** j * sign * theta ** ((2 * j + 1) * s)) < 1e-6
            c["err"] = max(c["err"], abs(abs(W) - 1))
    return c


def run(d, args, total):
    top = max(args.max, args.max2 // 5, args.max3 // 35, 3000) + 1
    P = {p: v for p, v in twist.Field(d).primes(top).items() if p > 3}
    conj = heegner33.conj if d == 7 else heegner23.conj
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    c = Counter()
    with multiprocessing.Pool(args.jobs, initializer=H.init, initargs=(d, P)) as pool:
        for r in pool.imap_unordered(job, work, chunksize=8):
            for k, v in r.items():
                c[k] = max(c[k], v) if k == "err" else c[k] + v
    print(f"# d = {d}: {len(work)} 𝔫, |W| within {c['err']:.1e} of 1")
    for j in (1, 2):
        print(f"(136) d = {d}, weight {2 * j + 2}: {c[j, 'ok']} of {c[j, 'n']}, zeros {c[j, 'z']}; controls, without "
              f"(−1)^j {c[j, 'no j']}, (z₇/z̄₇)^s {c[j, 's']}, D for D̄ {c[j, 'D']}")
        for t in ("n", "ok", "z", "no j", "s", "D"):
            total[j, t] += c[j, t]
    total["rows"] += len(work)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=10000)
    ap.add_argument("--max2", type=int, default=10000)
    ap.add_argument("--max3", type=int, default=50000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    total = Counter()
    for d in FIELDS:
        run(d, args, total)
    for j in (1, 2):
        print(f"# weight {2 * j + 2}: {total[j, 'ok']} of {total[j, 'n']}, zeros {total[j, 'z']}; controls, without "
              f"(−1)^j {total[j, 'no j']}, (z₇/z̄₇)^s {total[j, 's']}, D for D̄ {total[j, 'D']}")
    print(f"# all: {total['rows']} 𝔫")


if __name__ == "__main__":
    main()
