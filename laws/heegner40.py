"""Law 133: the root numbers of the twists by S-units over K = Q(i) and Q(√−3).

Notation as in heegner24.py over Q(i) and heegner26.py over Q(√−3): λ_i primary, π_𝔫 = λ₁⋯λ_k, u an S-unit, φ_u the
character of the twist by D = u π_𝔫, and W its root number. Then

    (133)  Q(i):     W D̄/|D| = c_u ((1 + i)/𝔫)^[u = 1]
           Q(√−3):   W D̄/|D| = c_u (−√−3/𝔫) (2/𝔫)^[u = 1]

with (x/𝔫) = Π (x/𝔭_i), and c_u a root of unity that depends only on u and on (i/𝔫) or k₃:

    Q(i), (i/𝔫) = 1:    c = 1 at u = 1, 1 ± i;   −i at u = i
    Q(i), (i/𝔫) = −1:   c = −i at u = 1;   1 at u = 1 ± i;   i at u = i
    Q(√−3), k₃ even:    c = 1 at u = 1, ±2√−3;   −1 at u = −1, ±2;   ω² at u = −√−3;   ω̄² at u = √−3
    Q(√−3), k₃ odd:     c = i at every u but ±√−3;   −iω̄ at u = −√−3;   −iω at u = √−3

with ω = e^(iπ/3). W comes from the functional equation with two cuts, at L(φ_u, 1) = 0 too.

Controls: without the symbol at u = 1; over Q(√−3) without (−√−3/𝔫); and with D in place of D̄.

usage: uv run --with numpy --with cypari2 python laws/heegner40.py [--max 20000] [--max2 100000] [--max3 1000000]
       [--jobs 4]
"""

import argparse
import cmath
import math
import multiprocessing
from collections import Counter

import eisenstein
import gaussian
import heegner24
import heegner26
import twist
from gaussian import leg

OMEGA = cmath.exp(1j * math.pi / 3)
C1 = {(1, "1"): 1, (1, "1+i"): 1, (1, "1−i"): 1, (1, "i"): -1j,
      (-1, "1"): -1j, (-1, "1+i"): 1, (-1, "1−i"): 1, (-1, "i"): 1j}
C3 = {(False, u): 1 if u in ("1", "2√−3", "−2√−3") else -1 for u in heegner26.UNITS}
C3.update({(True, u): 1j for u in heegner26.UNITS})
C3.update({(False, "−√−3"): OMEGA ** 2, (False, "√−3"): OMEGA ** -2, (True, "−√−3"): -1j / OMEGA,
           (True, "√−3"): -1j * OMEGA})
FIELDS = {"Q(i)": 1, "Q(√−3)": 3}
F = FAMS = UNITS = None


def mul(d, x, y):
    if d == 1:
        return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1]               # ω² = ω − 1


def cx(d, z):
    return complex(z[0], z[1]) if d == 1 else complex(z[0] + z[1] / 2, z[1] * math.sqrt(3) / 2)


def init(d, P):
    global F, FAMS, UNITS
    F = gaussian.Gauss() if d == 1 else eisenstein.Eisen()
    UNITS = heegner24.UNITS if d == 1 else heegner26.UNITS
    FAMS = {}
    for u, x in UNITS.items():
        for sgn, fam in F.family(x, P).items():
            FAMS[u, sgn] = fam


def job(arg):
    d, (ps, rs, gens) = arg
    if d == 1:
        par = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1                    # (i/𝔫)
        two = math.prod(leg((1 + r) % p, p) for p, r in zip(ps, rs))          # ((1 + i)/𝔫), i ≡ r mod 𝔭
        three = 1
        xs = gaussian.values(F, list(ps), list(rs), [FAMS[u, par] for u in UNITS], phase=True)
    else:
        par = sum(p % 12 == 7 for p in ps) % 2 == 1                           # k₃ odd
        two = math.prod(leg(2, p) for p in ps)
        three = math.prod(leg(-(2 * r - 1) % p, p) for p, r in zip(ps, rs))  # √−3 ≡ 2r − 1 mod 𝔭
        xs = eisenstein.values(F, list(ps), list(rs), [FAMS[u, -1 if par else 1] for u in UNITS], phase=True)
    pi = (1, 0)
    for g in gens:
        pi = mul(d, pi, tuple(g))
    c = Counter()
    for u, (x, W) in zip(UNITS, xs):
        z = cx(d, mul(d, UNITS[u], pi))
        R = W * z.conjugate() / abs(z)
        cu = C1[par, u] if d == 1 else C3[par, u]
        sym = two if u == "1" else 1
        key = u, par
        c[key, "n"] += 1
        c[key, "z"] += abs(x) < 1e-6
        c[key, "ok"] += abs(R - cu * three * sym) < 1e-6
        c[key, "no 2"] += abs(R - cu * three) < 1e-6
        c[key, "no 3"] += abs(R - cu * sym) < 1e-6
        c[key, "D"] += abs(W * z / abs(z) - cu * three * sym) < 1e-6
        c["err"] = max(c["err"], abs(abs(W) - 1))
    return c


def run(name, d, args):
    if d == 1:
        P = gaussian.Gauss().primes(max(args.max, args.max2 // 5, args.max3 // 65, 3000) + 1)
        conj = heegner24.conj
    else:
        P = eisenstein.Eisen().primes(max(args.max, args.max2 // 7, args.max3 // 91, 3000) + 1)
        conj = heegner26.conj
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    total = Counter()
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P)) as pool:
        for r in pool.imap_unordered(job, [(d, w) for w in work], chunksize=8):
            for k, v in r.items():
                total[k] = max(total[k], v) if k == "err" else total[k] + v
    print(f"# {name}: {len(work)} 𝔫, |W| within {total['err']:.1e} of 1")
    keys = sorted({k[0] for k in total if isinstance(k, tuple) and k[1] == "n"}, key=str)
    for key in keys:
        u, par = key
        cu = C1[par, u] if d == 1 else C3[par, u]
        side = f"(i/𝔫) = {par:+d}" if d == 1 else f"k₃ {'odd' if par else 'even'}"
        print(f"(133) {name}, u = {u}, {side}, c = {cu.real:+.3f}{cu.imag:+.3f}i: {total[key, 'ok']} of "
              f"{total[key, 'n']}, zeros {total[key, 'z']}; controls, no symbol at u = 1 {total[key, 'no 2']}, "
              + (f"no (−√−3/𝔫) {total[key, 'no 3']}, " if d == 3 else "") + f"D for D̄ {total[key, 'D']}")
    out = {t: sum(total[k, t] for k in keys) for t in ("n", "ok", "z", "no 2", "D")}
    out["no 3"], out["n3"] = (sum(total[k, "no 3"] for k in keys), out["n"]) if d == 3 else (0, 0)
    return out, len(work)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--max2", type=int, default=100000)
    ap.add_argument("--max3", type=int, default=1000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    s, rows = Counter(), 0
    for name, d in FIELDS.items():
        t, n = run(name, d, args)
        s.update(t)
        rows += n
    print(f"# all: {rows} 𝔫; {s['ok']} of {s['n']}, zeros {s['z']}; controls, no symbol at u = 1 {s['no 2']}, "
          f"no (−√−3/𝔫) {s['no 3']} of {s['n3']}, D for D̄ {s['D']}")


if __name__ == "__main__":
    main()
