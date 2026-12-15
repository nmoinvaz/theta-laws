"""Law 131: the root numbers of the twists by S-units at d = 7 and at the inert fields d = 11, 19, 43, 67, 163.

Notation as in heegner33.py at d = 7 and heegner35.py at the inert fields: u runs over the 16 or 8 classes of units
outside 2 and √−d, k₃ over both parities, D = u w π_𝔫, and φ_u is the character of E_D over K. Let W be the root
number of φ_u at 𝔫. At d = 7 let s = [ε_u is unramified at z̄₇] − [ε_u is unramified at z₇], with ε_u the 2-part of
φ_u, and s = 0 at the inert fields. Then

    (131)  W D̄/|D| = (−d/2) (−1)^[√−d ∣ D] (z₇/z̄₇)^s,  so  L(φ_u, 1)² D̄/|D| = W |L(φ_u, 1)|² D̄/|D|

with (−d/2) the Kronecker symbol, +1 at d = 7 where 2 splits and −1 at the inert fields. s is ±1 at six of the 16
units at d = 7: +1 at −z₇, −z₇√−7 and √−7, −1 at their conjugates −z̄₇, z̄₇√−7 and −√−7.

W comes from the functional equation with two cuts, at L(φ_u, 1) = 0 too.

Controls: without (z₇/z̄₇)^s; without (−1)^[√−d ∣ D]; and with D in place of D̄.

usage: uv run --with numpy --with cypari2 python laws/heegner38.py [--max 20000] [--max2 20000] [--max3 100000]
       [--jobs 4]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import heegner23
import heegner33
import twist
from heegner35 import kmul

FIELDS = (7, 11, 19, 43, 67, 163)


def units(d):
    return heegner33.units16() if d == 7 else dict(heegner23.UNITS)


def ramified2(F, t):
    """the conductor exponents of the quadratic character t at the two primes over 2, z first"""
    out = []
    for r, ro in (F.rho, F.rho[::-1]):
        loc = {(a + b * r) % 8: v for (a, b), v in t.items() if (a + b * ro) % 8 == 1}
        out.append(0 if all(v == 1 for v in loc.values()) else 1)
    return out


def init(d, P):
    global F, FAMS, S, U, C
    F = twist.Field(d)
    U = units(d)
    C = (d + 1) // 4
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in U.items() for k3 in (False, True)}
    S = {}
    for u, x in U.items():
        if d == 7:
            rz, rzb = ramified2(F, F.chars[F.unit_char(x, P)])
            S[u] = (1 - rzb) - (1 - rz)
        else:
            S[u] = 0


def twist_elt(gens, k3odd):
    """w π_𝔫, w = ±1 or ±√−d with w π_𝔫³ ≡ 1 mod 4 (at the place z₇ at d = 7)"""
    if F.d == 7:
        return heegner33.twist_unit(gens, k3odd)[1]
    pi = (1, 0)
    for g in gens:
        pi = kmul(C, pi, g)
    cube = kmul(C, kmul(C, pi, pi), pi)
    for w in ([(-1, 2), (1, -2)] if k3odd else [(1, 0), (-1, 0)]):
        t = kmul(C, w, cube)
        if t[0] % 4 == 1 and t[1] % 4 == 0:
            return kmul(C, w, pi)
    raise AssertionError(gens)


def job(w):
    ps, rs, gens = w
    d = F.d
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    keys = sorted(key for key in FAMS if key[1] == k3)
    xs = twist.values(F, list(ps), list(rs), [FAMS[key] for key in keys], phase=True)
    wpi = twist_elt([tuple(g) for g in gens], k3)
    kron = 1 if (-d) % 8 == 1 else -1
    theta = cmath.exp(2j * math.atan(math.sqrt(d))) if d == 7 else 1                # z₇/z̄₇
    c = Counter()
    for (name, _), (x, W) in zip(keys, xs):
        D = kmul(C, U[name], wpi)
        N = D[0] * D[0] + D[0] * D[1] + C * D[1] * D[1]
        z = complex(D[0] + D[1] / 2, D[1] * math.sqrt(d) / 2)
        unit = z / abs(z)
        sign = kron * (-1 if N % d == 0 else 1)
        s = S[name]
        key = name, k3
        c[key, "n"] += 1
        c[key, "z"] += abs(x) < 1e-6
        c[key, "ok"] += abs(W * unit.conjugate() - sign * theta ** s) < 1e-6
        c[key, "no s"] += abs(W * unit.conjugate() - sign) < 1e-6
        c[key, "no d"] += abs(W * unit.conjugate() - kron * theta ** s) < 1e-6
        c[key, "D"] += abs(W * unit - sign * theta ** s) < 1e-6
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
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P)) as pool:
        for r in pool.imap_unordered(job, work, chunksize=8):
            for k, v in r.items():
                c[k] = max(c[k], v) if k == "err" else c[k] + v
    init(d, P)
    print(f"# d = {d}: {len(work)} 𝔫, |W| within {c['err']:.1e} of 1")
    for name in U:
        for k3 in (False, True):
            key = name, k3
            print(f"(131) d = {d}, u = {name}, k₃ {'odd' if k3 else 'even'}, s = {S[name]:+d}: {c[key, 'ok']} of "
                  f"{c[key, 'n']}, zeros {c[key, 'z']}; controls, no (z₇/z̄₇)^s {c[key, 'no s']}, no (−1)^[√−d ∣ D] "
                  f"{c[key, 'no d']}, D for D̄ {c[key, 'D']}")
            for t in ("n", "ok", "z", "no s", "no d", "D"):
                total[t] += c[key, t]
    total["rows"] += len(work)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--max2", type=int, default=20000)
    ap.add_argument("--max3", type=int, default=100000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    total = Counter()
    for d in FIELDS:
        run(d, args, total)
    print(f"# all: {total['rows']} 𝔫; {total['ok']} of {total['n']}, zeros {total['z']}; controls, no (z₇/z̄₇)^s "
          f"{total['no s']}, no (−1)^[√−d ∣ D] {total['no d']}, D for D̄ {total['D']}")


if __name__ == "__main__":
    main()
