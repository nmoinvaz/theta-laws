"""Law 142: the next Kummer level at p = 3, mod 9 between weights 2j + 2 and 2j + 14.

Notation as in heegner44.py at d = 2 and 11, where 3 = 𝔮𝔮̄ splits. For each 𝔮 ∣ 3 let α_𝔮 = φ_u(𝔮), read in K_𝔮 = Q₃,
where it has valuation 1, and

    E_j = ∏_𝔮 (1 − φ_u^(j)(𝔮) / 3^(j+1)) = ∏_𝔮 (1 − α_𝔮^j / ᾱ_𝔮^(j+1))

the 𝔮-Euler factors of L(φ_u^(j), s) at s = j + 1, each read in its own K_𝔮. Then at every unit and parity

    (142)  X_(j+6)(u) ≡ ±E_j X_j(u)  mod 9

checked at j = 0 and 1. As (p − 1)p = 6, this is the second level of the Kummer congruences of Katz's 3-adic
L-function, β^(2j+13) ≡ β^(2j+1) mod 9 for β prime to 𝔮, with the Euler factors removed. E_0 ≡ ±N_𝔮 N_𝔮̄ and
E_j ≡ 1 mod 3 for j ≥ 1, so (142) gives (138) at p = 3.

The script computes X_j as heegner44.py does, at one prime below --max and at products of two below --max2, with all
choices of conjugates but the first.

Controls: mod 27; the E_j of (138) for E_j; + for ±; and E_j⁻¹ for E_j.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/heegner46.py [--max 1000] [--max2 2500]
       [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import cypari2
import mpmath

import heegner18 as H
import heegner23
import heegner44 as H44
import twist

FIELDS = (2, 11)
JS = (0, 1, 6, 7)
M = 3 ** 4


def embed(d, A, B):
    """(π, π̄) mod 3⁴ in the 𝔮-adic embedding, 𝔮 = (π), π = A + B√−2 or A + Bω"""
    if d == 2:
        f, conj = (lambda x: x * x + 2), (lambda x: -x)
    else:
        f, conj = (lambda x: x * x - x + (d + 1) // 4), (lambda x: 1 - x)
    r, = [x for x in range(M) if f(x) % M == 0 and (A + B * x) % 3 == 0]
    return (A + B * r) % M, (A + B * conj(r)) % M


def euler(d, N, j):
    """E_j mod 3⁴ from N_𝔮 = 4 − s·trace at each generator"""
    e = 1
    for ((A, B), tr), n in zip(H44.GENS[3, d], N):
        s = (4 - n) // tr                                                  # φ_u(𝔮) = s π
        pi, pib = embed(d, A, B)
        e = e * (1 - s * pow(pi, j, M) * pow(pib, -(j + 1), M)) % M
    return e


def init(d, P):
    H44.JS[d] = JS
    H44.init(d, P, 10 ** 9)


def pm(x, e, y, m):
    return (x - e * y) % m == 0 or (x + e * y) % m == 0


def job(w):
    ps, rs = w
    d = H44.D
    c = Counter()
    for u, k3, X, S in (H44.rows2 if d == 2 else H44.rows)(ps, rs):
        n = {}
        for j, x in X.items():
            n[j] = int(mpmath.nint(x))
            c["err", j] = max(c["err", j], float(abs(x - n[j])))
            c["big", j] = max(c["big", j], float(x))
        N = S[3]
        for j in (0, 1):
            x, y = n[j + 6], n[j]
            e = euler(d, N, j)
            old = N[0] * N[1] if j == 0 else 1
            c[j, "n"] += 1
            c[j, "ok"] += pm(x, e, y, 9)
            c[j, "unit"] += (e * y) % 3 != 0
            c[j, "27"] += pm(x, e, y, 27)
            c[j, "old"] += pm(x, old, y, 9)
            c[j, "+"] += (x - e * y) % 9 == 0
            c[j, "inv"] += e % 3 == 0 or pm(x, pow(e, -1, 9), y, 9)
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=1000)
    ap.add_argument("--max2", type=int, default=2500)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, 3000) + 1
    for d in FIELDS:
        if d == 2:
            P = H.split(cypari2.Pari(), top)
            H.init()
            work = [((p,), (P[p][0],)) for p in P if p < args.max]
            work += [(ps, rs) for ps, rs, gens in H.products(P, 2, args.max2)]
        else:
            P = {p: v for p, v in twist.Field(d).primes(top).items() if p > 7}
            work = [((p,), (r,)) for p, (r, A, B) in P.items() if p < args.max]
            work += [(ps, rs) for ps, rs, gens in twist.products(P, 2, args.max2, heegner23.conj)]
        work.sort(key=lambda w: -math.prod(w[0]))
        c = Counter()
        with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P)) as pool:
            for r in pool.imap_unordered(job, work, chunksize=1):
                for key, v in r.items():
                    c[key] = max(c[key], v) if key[0] in ("err", "big") else c[key] + v
        errs = ", ".join(f"X_{j} within {c['err', j]:.1e} up to {c['big', j]:.1e}" for j in JS)
        print(f"# d = {d}: {len(work)} 𝔫; {errs}")
        for j in (0, 1):
            print(f"# (142) d = {d}, weights {2 * j + 2} and {2 * j + 14}: {c[j, 'ok']} of {c[j, 'n']}, E_j X_j prime "
                  f"to 3 at {c[j, 'unit']}; controls, mod 27 {c[j, '27']}, E_j of (138) {c[j, 'old']}, + for ± "
                  f"{c[j, '+']}, E_j⁻¹ {c[j, 'inv']}")


if __name__ == "__main__":
    main()
