"""Laws 138–139: congruences between weights at odd primes p = 𝔮𝔮̄ that split in K.

Notation as in heegner24.py over Q(i), d = 1, heegner18.py at d = 2 and heegner23.py at d = 11, 19: 𝔫 = 𝔭₁⋯𝔭_k, u one
of the 4 or 8 units, the parity, and φ_u^(j) the character of weight 2j + 2 of (134), ε(β) (β/𝔫) β^(2j+1), with
(χ₀ ε)^(2j+1) for ε over Q(i). Let

    X_j(u) = j! (N𝔣 N𝔫)^((2j+1)/4) |L(φ_u^(j), j + 1)| / (π^(j+1) Ω^(2j+1)),

Ω = |η(i)|², |η(√−2)|² √2 at d = 2 and |η(ω)|² at d = 11, 19, so X₀ = V_u. X_j is an integer at every 𝔫 computed,
over Q(i) after the least factor 2^(s(2j+1)/4), s the same at every weight. For each prime 𝔮 over p let

    N_𝔮 = N(1 − φ_u(𝔮)) = p + 1 − a_𝔮,   a_𝔮 = φ_u(𝔮) + conj(φ_u(𝔮)),

which is #Ẽ_D(F_𝔮) where φ_u is the character of E_D, and a the number of 𝔮 with p ∣ N_𝔮. At (p, d) = (5, 1), (3, 2),
(3, 11), (5, 19) and (7, 19), and at every unit and parity,

    (138)  X_(j+p−1)(u) ≡ ±E_j X_j(u)  mod p,   E_0 = N_𝔮 N_𝔮̄,  E_j = a_𝔮² for j ≥ 1
    (139)  v_p(X_(p−1)(u)) ≥ a

checked at j = 0 and, for p = 3 and 5, at j = 1, where a_𝔮² ≡ ±1 and the script takes E_1 = 1. So p ∣ X_(p−1)
where a > 0, and p ∣ X₀ ⟺ p ∣ X_(p−1) where a = 0. (138) has the shape of Kummer congruences for Katz's p-adic
L-function, β^(2j+2p−1) ≡ β^(2j+1) mod 𝔮, with the Euler factors at p at weight 2 only. (139) is beyond (138) at
a = 2, where p² divides X_(p−1).

The script computes X_j by the approximate functional equation, in double precision for j ≤ 2 and by fixedpoint.py
above, at one prime below --max and at products of two below --max2, with all choices of conjugates but the first,
and X₅ over Q(i) and X₅, X₆ at d = 19 where N𝔫 < --maxhi. Where p ∣ N𝔫 the twist is ramified over p, and
those 𝔫 are left out.

Controls: (138) without E_0, and mod p²; (139) with a + 1, and at weight 4, v_p(X₁) ≥ a.

usage: uv run --with numpy --with cypari2 --with mpmath --with gmpy2 python laws/heegner44.py [--max 2500] [--max2 6000]
       [--maxhi 1500] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import cypari2
import mpmath

import fixedpoint
import gaussian
import heegner18 as H
import heegner23
import heegner24
import twist
from twist import leg, legtab

CASES = [(5, 1), (3, 2), (3, 11), (5, 19), (7, 19)]
JS = {1: (0, 1, 4, 5), 2: (0, 1, 2, 3), 11: (0, 1, 2, 3), 19: (0, 1, 4, 5, 6)}
GENS = {(5, 1): [((2, 1), None), ((2, -1), None)],                       # 2 ± i, φ(𝔮) a unit times these
        (3, 2): [((1, 1), 2), ((1, -1), 2)],                             # 1 ± √−2, trace 2
        (3, 11): [((0, 1), 1), ((1, -1), 1)],                            # ω, 1 − ω
        (5, 19): [((0, 1), 1), ((1, -1), 1)],
        (7, 19): [((1, 1), 3), ((2, -1), 3)]}                            # 1 + ω, 2 − ω
F = FAMS = D = MAXHI = None


def vp(n, p):
    if n == 0:
        return 99
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def init(d, P, maxhi):
    global F, FAMS, D, MAXHI
    D, MAXHI = d, maxhi
    if d == 2:
        H.init()
        return
    if d == 1:
        F = gaussian.Gauss()
        FAMS = {(u, par): fam for u, x in heegner24.UNITS.items() for par, fam in F.family(x, P).items()}
        return
    F = twist.Field(d)
    FAMS = {(u, k3): F.family(x, P, k3) for u, x in heegner23.UNITS.items() for k3 in (False, True)}


def integral(vals, i):
    """over Q(i): the values at family i times 2^(s(2j+1)/4), with the least s ≥ 0 that makes them all integers"""
    for s in range(4):
        out = {j: v[i] * mpmath.mpf(2) ** (mpmath.mpf(s * (2 * j + 1)) / 4) for j, v in vals.items()}
        if all(abs(x - mpmath.nint(x)) < 1e-8 for x in out.values()):
            return out
    raise AssertionError("no power of 2^(1/4) makes the values integers")


def rows1(ps, rs):
    """(u, parity, {j: X_j}, {5: [N_𝔮, N_𝔮̄]}) over Q(i), 𝔮 = (2 + i)"""
    par = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1
    names = list(heegner24.UNITS)
    fams = [FAMS[u, par] for u in names]
    vals = {j: [abs(x) for x, _ in fixedpoint.gauss_values(F, list(ps), list(rs), fams, j, legtab)]
            for j in JS[1] if j < 5 or math.prod(ps) < MAXHI}
    out = []
    for i, u in enumerate(names):
        t, c = fams[i]
        N = []
        for (a, b), _ in GENS[5, 1]:
            z = complex(t[a % 8, b % 8]) * complex(a, b)
            for p, r in zip(ps, rs):
                z *= leg(a + b * r, p)
            N.append(round(abs(1 - z) ** 2))
        out.append((u, int(par == -1), integral(vals, i), {5: N}))
    return out


def rows2(ps, rs):
    """(u, {j: X_j}, character value at each generator over 3) at d = 2"""
    k3 = sum(p % 8 == 3 for p in ps)
    S = H.series(k3 % 2 == 0)
    fams = [S[u] for u in H.U]
    X = {}
    for j in JS[2]:
        if j <= 2:
            X[j] = [math.factorial(j) * (2 ** c * math.prod(ps)) ** ((2 * j + 1) / 4) * abs(H.lval(ps, rs, t, c, j=j))
                    / (math.pi ** (j + 1) * (H.ETA2 * math.sqrt(2)) ** (2 * j + 1)) for t, c in fams]
        else:
            X[j] = [abs(x) for x, _ in fixedpoint.sqrt2_values(list(ps), list(rs), fams, j, legtab)]
    out = []
    for i, u in enumerate(H.U):
        t, c = fams[i]
        s = []
        for (a, b), _ in GENS[3, 2]:
            v = t[(a % 8, b % 4)]
            for p, r in zip(ps, rs):
                v *= leg(a + b * r, p)
            s.append(4 - 2 * v)
        out.append((u, k3 % 2, {j: X[j][i] for j in X}, {3: s}))
    return out


def rows(ps, rs):
    """the same at d = 11, 19"""
    d = D
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    names = sorted(heegner23.UNITS)
    fams = [FAMS[u, k3] for u in names]
    X = {}
    for j in JS[d]:
        if j >= 5 and math.prod(ps) >= MAXHI:
            continue
        if j <= 2:
            X[j] = twist.values(F, list(ps), list(rs), fams, j=j)
        else:
            X[j] = [abs(x) for x, _ in fixedpoint.twist_values(F, list(ps), list(rs), fams, j, legtab)]
    out = []
    for i, u in enumerate(names):
        T, ex, e = fams[i]
        s = {}
        for (p0, d0), gens in GENS.items():
            if d0 != d:
                continue
            s[p0] = []
            for (a, b), tr in gens:
                v = T[a % 8, b % 8] * (F.legd[(a + b * (d + 1) // 2) % d] if e else 1)
                for p, r in zip(ps, rs):
                    v *= leg(a + b * r, p)
                s[p0].append(p0 + 1 - int(v) * tr)
        out.append((u, int(k3), {j: X[j][i] for j in X}, s))
    return out


def job(w):
    ps, rs = w
    c = Counter()
    for u, k3, X, S in {1: rows1, 2: rows2}.get(D, rows)(ps, rs):
        n = {}
        for j, x in X.items():
            n[j] = int(mpmath.nint(x))
            c["err", j] = max(c["err", j], float(abs(x - n[j])))
            c["big", j] = max(c["big", j], float(x))
        for p, N in S.items():
            a = sum(x % p == 0 for x in N)
            key = p, u, k3
            c[key, "a", a] += 1
            top = p - 1
            for j in (0, 1):
                if j + top not in n:
                    continue
                E = N[0] * N[1] if j == 0 else 1
                x0, x1 = n[j], n[j + top]
                c[key, j, "n"] += 1
                c[key, j, "ok"] += (x1 - E * x0) % p == 0 or (x1 + E * x0) % p == 0
                c[key, j, "no E"] += (x1 - x0) % p == 0 or (x1 + x0) % p == 0
                c[key, j, "p2"] += (x1 - E * x0) % p ** 2 == 0 or (x1 + E * x0) % p ** 2 == 0
                c[key, j, "z"] += x1 == 0
            if top not in n:
                continue
            x = n[top]
            c[key, "139"] += vp(x, p) >= a
            c[key, "139 a+1"] += vp(x, p) >= a + 1
            c[key, "139 X1"] += vp(n[1], p) >= a
            c[key, "a = 2, p²"] += a == 2 and vp(x, p) == 2
    return c


def controls(c, key, j):
    """without E_0 at j = 0, and mod p²"""
    no_e = f"{c[(*key, j, 'no E')]} without E, " if j == 0 else ""
    return f"{no_e}{c[(*key, j, 'p2')]} mod p²"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=2500)
    ap.add_argument("--max2", type=int, default=6000)
    ap.add_argument("--maxhi", type=int, default=1500)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, 3000) + 1
    t = Counter()
    for d in sorted({d for p, d in CASES}):
        if d == 1:
            P = {p: v for p, v in gaussian.Gauss().primes(top).items() if p > 5}
            work = [((p,), (P[p][0],)) for p in P if p < args.max]
            work += [(ps, rs) for ps, rs, gens in twist.products(P, 2, args.max2, heegner24.conj)]
        elif d == 2:
            P = H.split(cypari2.Pari(), top)
            work = [((p,), (P[p][0],)) for p in P if p < args.max]
            work += [(ps, rs) for ps, rs, gens in H.products(P, 2, args.max2)]
        else:
            P = {p: v for p, v in twist.Field(d).primes(top).items() if p > 7}
            work = [((p,), (r,)) for p, (r, A, B) in P.items() if p < args.max]
            work += [(ps, rs) for ps, rs, gens in twist.products(P, 2, args.max2, heegner23.conj)]
        work.sort(key=lambda w: -math.prod(w[0]))
        c = Counter()
        with multiprocessing.Pool(args.jobs, initializer=init, initargs=(d, P, args.maxhi)) as pool:
            for r in pool.imap_unordered(job, work, chunksize=1):
                for key, v in r.items():
                    c[key] = max(c[key], v) if key[0] in ("err", "big") else c[key] + v
        errs = ", ".join(f"X_{j} within {c['err', j]:.1e} up to {c['big', j]:.1e}" for j in JS[d] if c['big', j])
        print(f"# d = {d}: {len(work)} 𝔫; {errs}")
        units = {1: list(heegner24.UNITS), 2: H.U}.get(d, sorted(heegner23.UNITS))
        for p, d0 in CASES:
            if d0 != d:
                continue
            for u in units:
                for k3 in (0, 1):
                    key = p, u, k3
                    ays = ", ".join(f"a = {a}: {c[key, 'a', a]}" for a in (0, 1, 2))
                    js = "; ".join(f"j = {j}: (138) {c[key, j, 'ok']} of {c[key, j, 'n']}, zeros {c[key, j, 'z']}, "
                                   f"controls {controls(c, key, j)}" for j in (0, 1) if c[key, j, "n"])
                    print(f"p = {p}, d = {d}, u = {u}, k₃ {'odd' if k3 else 'even'}, {ays}: {js}; (139) "
                          f"{c[key, '139']}, v_p = 2 at a = 2 {c[key, 'a = 2, p²']}; controls, a + 1 "
                          f"{c[key, '139 a+1']}, X₁ {c[key, '139 X1']}")
                    for j in (0, 1):
                        for name in ("n", "ok", "no E", "p2", "z"):
                            t[p, d, j, name] += c[key, j, name]
                    for name in ("139", "139 a+1", "139 X1", "a = 2, p²"):
                        t[p, d, name] += c[key, name]
                    for a in (0, 1, 2):
                        t[p, d, "a", a] += c[key, "a", a]
    for p, d in CASES:
        ays = ", ".join(str(t[p, d, "a", a]) for a in (0, 1, 2))
        js = "; ".join(f"j = {j}: {t[p, d, j, 'ok']} of {t[p, d, j, 'n']}, controls {controls(t, (p, d), j)}"
                       for j in (0, 1) if t[p, d, j, "n"])
        print(f"# p = {p}, d = {d}, a = 0, 1, 2 at {ays}: (138) {js}; (139) {t[p, d, '139']}, v_p = 2 at a = 2 "
              f"{t[p, d, 'a = 2, p²']}; controls, a + 1 {t[p, d, '139 a+1']}, X₁ {t[p, d, '139 X1']}")


if __name__ == "__main__":
    main()
