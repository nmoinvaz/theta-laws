"""Law (184): laws (22) and (23) at squarefree n, the sextic twists y² = x³ ∓ 432D with D built from several primes.

Let n be squarefree with every prime ≡ 1 mod 18, π_p = −(a + bω) primary of norm p, π̄₁ = ∏ π̄_p and w₁ ≡ ω mod
π₁ = ∏ π_p. Take b′ of law (183), moved by a multiple of 6n² to b′ ≡ 9 mod 36, and θ_r, ϑ_r and θ_0 at τ_R as in
(20) with n for p. Let φ = ∏ φ_p^(a_p) with a_p ∈ {1, 5} and φ_p = (·/π_p)₆ as in sextic.py, so φ is sextic at each
prime, and φ is odd exactly when an odd number of primes are ≡ 19 mod 36. Let U_φ = Σ_k φ(k)·θ_r(k)/θ_0 and c = 9
at even φ, U_φ = Σ_k φ(k)·ϑ_r(k)/θ_0 and c = 4 at odd φ, and φ̄ = ∏ φ_p^(6 − a_p). Then

    (184) S_φ = |U_φ|²/(c·∏ p^(a_p/6)) is a square, the analytic order of Ш of y² = x³ ∓ 432·∏ p^(6 − a_p),
          − at even φ and + at odd φ
          U_φ⁶ = ε·c³·S_φ³·∏ π̄_p^(a_p),  ε = ∏_(p ≡ 1 mod 36) ε_p · ∏_(p ≡ 19 mod 36) σ_p
          T_φ = U_φ·U_φ̄/(c·π̄₁) is an integer, T_φ² = S_φ·S_φ̄

with ε_p ≡ (−3)^((p−1)/4) mod p of (22) and σ_p the sign of (23). At n = p it is (22) and (23).

Checks: every n < 30,000 with two primes and three n with three, at every φ; Ш by PARI below 10,000.

Controls, counted where they predict a different value: Ш of the other curve, y² = x³ ∓ 432·∏ p^(a_p); π_p for π̄_p
and −ε for ε in the sixth power; b′ moved by 6n² at odd φ; π₁ for π̄₁ in T.

Beyond the law, at a_p = 2, 3 or 4 at some prime of four n, where φ is cubic or quadratic there: the sixth power
keeps its form up to sign, and c₀·S_φ = Ш·∏ c_ℓ/|E_tors|² with the Tamagawa numbers c_ℓ, c₀ = 3 at even φ and c₀ = 1
at odd φ, so S_φ is Ш exactly where ∏ c_ℓ/|E_tors|² = c₀, as at every φ of the law.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/sexticcomposite.py
"""

import itertools
import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import fermatcomposite as FC  # noqa: E402
from common import isprime, sym_int  # noqa: E402
from hexagon import W, primary, sign4  # noqa: E402

Z6 = -W * W
PR = [p for p in range(19, 2000, 18) if isprime(p)]
TOP = 30000
TRIPLES = ([19, 37, 73], [19, 37, 109], [19, 73, 109])
PARI_TOP = 10000
OUTSIDE = ([19, 37], [19, 73], [19, 127], [37, 73])


def theta(n, r, b, odd):
    """θ_r or ϑ_r of (20) with n for p, the phases reduced in exact integers"""
    ks = range(-(r // n) - 12, -(r // n) + 13)
    if odd:
        ms = [2 * n * k + 2 * r + n for k in ks]
        ph = np.array([float((-3 * b * m * m) % (16 * n * n)) for m in ms]) / (8 * n * n)
        g = np.array([float(m * m) for m in ms]) * 3 * math.sqrt(3) / (8 * n * n)
    else:
        ms = [6 * n * k + 6 * r - n for k in ks]
        ph = np.array([float((-b * m * m) % (144 * n * n)) for m in ms]) / (72 * n * n)
        g = np.array([float(m * m) for m in ms]) * math.sqrt(3) / (72 * n * n)
    sg = np.array([(-1.0) ** k for k in ks])
    return np.sum(sg * np.exp(1j * np.pi * ph - np.pi * g))


def thetas(n, b):
    """θ_r(k)/θ_0 and ϑ_r(k)/θ_0 for k mod n"""
    th = np.array([theta(n, next(x for x in range(k, 7 * n, n) if x % 6 == 1), b, False) for k in range(n)])
    va = np.array([theta(n, next(x for x in range(k, 3 * n, n) if x % 2), b, True) for k in range(n)])
    t0 = theta(n, 0, b, False)
    return th / t0, va / t0


def local_sign(p):
    if p % 36 == 1:
        return sym_int(pow(-3, (p - 1) // 4, p), p)
    a, b = primary(p)
    return -sign4((-a, -b))


def square(x):
    return abs(x - round(x)) < 1e-6 and round(x) >= 0 and math.isqrt(round(x)) ** 2 == round(x)


def sha(pari, k):
    """the analytic order of Ш of y² = x³ + k, and ∏ c_ℓ/|E_tors|²"""
    E = pari.ellinit([0, 0, 0, 0, k])
    return float(pari.lfun(E, 1)) / float(pari.ellbsd(E)), int(pari.ellglobalred(E)[2]) / int(pari.elltors(E)[0]) ** 2


def run(job):
    ps, exps, with_pari = job
    pari = None
    if with_pari:
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10 ** 9)
        pari.set_real_precision(30)
    n, b, w1 = FC.point(ps)
    b = next(x for x in range(b, b + 36 * n * n, 6 * n * n) if x % 36 == 9)
    th, va = thetas(n, b)
    vm = thetas(n, b + 6 * n * n)[1]
    pib, pi1, js = [], [], []
    for p in ps:
        a, b_ = primary(p)
        pib.append(-(a + b_ * W.conjugate()))
        pi1.append(-(a + b_ * W))
        pw = [pow((-w1 * w1) % p, j, p) for j in range(6)]
        js.append(np.array([pw.index(pow(k, (p - 1) // 6, p)) if k % p else 0 for k in range(n)]))
    eps = math.prod(local_sign(p) for p in ps)
    unit = np.array([math.gcd(k, n) == 1 for k in range(n)])
    c = dict(n=0, odd=0, sq=0, nz=0, six=0, six_ctl=0, six_pi=0, six_pi_n=0, six_eps=0, mv=0, mv_n=0, t=0, t_ctl=0,
             t_n=0, sha=0, sha_n=0, sha_ctl=0, sha_cn=0, tam=0, six_any=0, six_any_n=0)
    U, sv = {}, {}
    for ex in exps:
        ch = np.where(unit, Z6 ** (sum(e * j for e, j in zip(ex, js)) % 6), 0)
        odd = ch[n - 1].real < 0
        cc = 4 if odd else 9
        v = np.sum(ch * (va if odd else th))
        S = abs(v) ** 2 / (cc * math.prod(p ** (e / 6) for p, e in zip(ps, ex)))
        U[ex], sv[ex] = (v, cc, odd), S
        c["n"] += 1
        c["odd"] += odd
        c["sq"] += square(S)
        if pari is not None:
            sg = 432 if odd else -432
            h, tam = sha(pari, sg * math.prod(p ** (6 - e) for p, e in zip(ps, ex)))
            other = sha(pari, sg * math.prod(p ** e for p, e in zip(ps, ex)))[0]
            c["sha_n"] += 1
            c["sha"] += abs(S - h) < 1e-6
            c["tam"] += abs((1 if odd else 3) * S - h * tam) < 1e-6
            if abs(h - other) > 1e-6:
                c["sha_cn"] += 1
                c["sha_ctl"] += abs(S - other) < 1e-6
        if S > 0.5:
            r = v ** 6 / (cc ** 3 * round(S) ** 3 * math.prod(q ** e for q, e in zip(pib, ex)))
            c["six_any_n"] += 1
            c["six_any"] += abs(abs(r.real) - 1) < 1e-6 and abs(r.imag) < 1e-6
        if S < 0.5 or not all(e in (1, 5) for e in ex):
            continue
        S = round(S)
        c["nz"] += 1
        six = cc ** 3 * S ** 3 * math.prod(q ** e for q, e in zip(pib, ex))
        sixc = cc ** 3 * S ** 3 * math.prod(q ** e for q, e in zip(pi1, ex))
        c["six"] += abs(v ** 6 - eps * six) < 1e-6 * abs(v) ** 6
        c["six_eps"] += abs(v ** 6 + eps * six) < 1e-6 * abs(v) ** 6
        if abs(sixc - six) > 1e-6 * abs(six):
            c["six_pi_n"] += 1
            c["six_pi"] += abs(v ** 6 - eps * sixc) < 1e-6 * abs(v) ** 6
        if odd:
            m = np.sum(ch * vm)
            c["mv_n"] += 1
            c["mv"] += abs(m ** 6 - eps * six) < 1e-6 * abs(m) ** 6
    for ex in U:
        if not all(e in (1, 5) for e in ex):
            continue
        bar = tuple(6 - e for e in ex)
        v, cc, _ = U[ex]
        t = v * U[bar][0] / (cc * math.prod(pib))
        tc = v * U[bar][0] / (cc * math.prod(pi1))
        c["t_n"] += 1
        c["t"] += abs(t.imag) < 1e-6 and abs(t.real - round(t.real)) < 1e-6 and \
            round(t.real) ** 2 == round(sv[ex]) * round(sv[bar])
        if sv[ex] * sv[bar] > 0.5:
            c["t_ctl"] += abs(tc.imag) < 1e-6 and abs(tc.real - round(tc.real)) < 1e-6
    return n, ps, c


def main():
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP]
    jobs = [(ps, list(itertools.product((1, 5), repeat=len(ps))), math.prod(ps) < PARI_TOP)
            for ps in pairs + [list(t) for t in TRIPLES]]
    jobs += [(ps, [ex for ex in itertools.product(range(1, 6), repeat=2) if not all(e in (1, 5) for e in ex)], True)
             for ps in OUTSIDE]
    tot = {}
    out = {}
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for i, (n, ps, c) in enumerate(pool.imap(run, jobs)):
            key = "outside" if i >= len(jobs) - len(OUTSIDE) else "law"
            out.setdefault(key, []).append((n, ps, c))
            for k, v in c.items():
                tot.setdefault(key, {}).setdefault(k, 0)
                tot[key][k] += v
    t = tot["law"]
    ns = [n for n, _, _ in out["law"]]
    print(f"{len(ns)} n: {len(pairs)} with two primes below {TOP:,} and {len(TRIPLES)} with three, up to {max(ns):,}; "
          f"{t['n']} φ, {t['odd']} odd")
    print(f"S_φ a square at {t['sq']} of {t['n']}; the analytic order of Ш by PARI at {t['sha']} of the {t['sha_n']} "
          f"below {PARI_TOP:,}, the other curve (control) at {t['sha_ctl']} of {t['sha_cn']}")
    print(f"U_φ⁶ = ε·c³·S³·∏π̄_p^(a_p) at {t['six']} of the {t['nz']} with S_φ ≠ 0; −ε (control) at {t['six_eps']}, "
          f"π_p for π̄_p (control) at {t['six_pi']} of {t['six_pi_n']}, b′ moved by 6n² (control) at {t['mv']} of "
          f"{t['mv_n']} odd φ")
    print(f"T_φ an integer with T² = S_φ·S_φ̄ at {t['t']} of {t['t_n']}; with π₁ (control) an integer at {t['t_ctl']}")
    o = tot["outside"]
    print(f"c₀·S_φ = Ш·∏c_ℓ/|E_tors|² at {t['tam']} of the {t['sha_n']} below {PARI_TOP:,}")
    print(f"beyond the law, a_p = 2, 3 or 4 at some prime of n = 703, 1387, 2413 and 2701, {o['n']} φ: c₀·S_φ = "
          f"Ш·∏c_ℓ/|E_tors|² at {o['tam']}, S_φ = Ш at {o['sha']} and a square at {o['sq']}; the sixth power "
          f"±c³·S³·∏π̄_p^(a_p) at {o['six_any']} of the {o['six_any_n']} with S_φ ≠ 0", flush=True)
    for n, ps, c in out["law"][:6]:
        print(f"  n = {n} = {ps}: S_φ squares at {c['sq']} of {c['n']}, Ш at {c['sha']} of {c['sha_n']}, sixth powers "
              f"at {c['six']} of {c['nz']}, T at {c['t']} of {c['t_n']}")


if __name__ == "__main__":
    main()
