"""Law (184): laws (22) and (23) at squarefree n and every character of order dividing 6 at each prime, the twists
y² = x³ ∓ 432D with D sixth-power free and built from primes ≡ 1 mod 6.

Let n be squarefree with every prime ≡ 1 mod 6, π_p = −(a + bω) primary of norm p, π̄₁ = ∏ π̄_p and w₁ ≡ ω mod
π₁ = ∏ π_p. Take b′ of law (183), moved by a multiple of 6n² to b′ ≡ 9 mod 36, and θ_r, ϑ_r and θ_0 at τ_R as in
(20) with n for p. Let φ = ∏ φ_p^(a_p) with 1 ≤ a_p ≤ 5 and φ_p = (·/π_p)₆ as in sextic.py; φ is odd exactly when
the a_p at the primes ≡ 3 mod 4 have an odd sum. By (183), L(1) = 0 when φ(w₁) = ω², or φ is even and φ(w₁) = ω.
Let U_φ = Σ_k φ(k)·θ_r(k)/θ_0 and c = 9 at even φ,
U_φ = Σ_k φ(k)·ϑ_r(k)/θ_0 and c = 4 at odd φ, and φ̄ = ∏ φ_p^(6 − a_p). Let n₁ be the product of the primes with a_p
odd, so that φ³ = (·/n₁), and n₂ = n/n₁. Then

    (184) S_φ = |U_φ|²/(c·∏ p^(a_p/6)) = Ш·∏_(p | n) c_p for E: y² = x³ ∓ 432·∏ p^(6 − a_p), − at even φ and + at
          odd φ; S_φ is a square and Ш when every a_p is 1 or 5
          U_φ⁶ = ε_φ·c³·S_φ³·∏ π̄_p^(a_p),  ε_φ = (−1)^ω(n₂)·(n₂/n₁)·∏_(p | n₁) λ_p
          T_φ = U_φ·U_φ̄/(c·π̄₁) is an integer, T_φ² = S_φ·S_φ̄

with c_p the Tamagawa numbers of E, ω(n₂) the number of primes of n₂, (n₂/n₁) the Jacobi symbol, and λ_p the sign ε_p ≡
(−3)^((p−1)/4) mod p of (22) at p ≡ 1 mod 4 and σ_p of (23) at p ≡ 3 mod 4. At n = p ≡ 1 mod 18 and a_p = 1 or 5
it is (22) and (23).

Checks: every prime below 2000, every n < 30,000 with two primes and six n with three, at every φ; Ш by PARI below
10,000. U_φ = 0 where (183) gives L(1) = 0.

Controls, counted where they predict a different value: −ε_φ for ε_φ, and (n₁/n₂) for (n₂/n₁), in the sixth power;
π_p for π̄_p; b′ moved by 6n² at odd φ; π₁ for π̄₁ in T; Ш and the Tamagawa numbers of the other curve,
y² = x³ ∓ 432·∏ p^(a_p).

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
PR = [p for p in range(7, 2000, 6) if isprime(p)]
TOP = 30000
TRIPLES = ([7, 13, 19], [7, 13, 31], [7, 19, 37], [19, 37, 73], [19, 37, 109], [19, 73, 109])
PARI_TOP = 10000
KINDS = ("sextic", "mixed")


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
    """λ_p: ε_p of (22) at p ≡ 1 mod 4, σ_p of (23) at p ≡ 3 mod 4"""
    if p % 4 == 1:
        return sym_int(pow(-3, (p - 1) // 4, p), p)
    a, b = primary(p)
    return -sign4((-a, -b))


def jacobi(a, ps):
    return math.prod(1 if pow(a, (p - 1) // 2, p) == 1 else -1 for p in ps)


def signs(ps, ex):
    """ε_φ, and the control with (n₁/n₂) for (n₂/n₁)"""
    n1 = [p for p, e in zip(ps, ex) if e % 2]
    n2 = [p for p, e in zip(ps, ex) if e % 2 == 0]
    rest = (-1) ** len(n2) * math.prod(local_sign(p) for p in n1)
    return rest * jacobi(math.prod(n2), n1), rest * jacobi(math.prod(n1), n2)


def square(x):
    return abs(x - round(x)) < 1e-6 and round(x) >= 0 and math.isqrt(round(x)) ** 2 == round(x)


def sha(pari, k, ps):
    """the analytic order of Ш of y² = x³ + k, and the product of its Tamagawa numbers at ps"""
    E = pari.ellinit([0, 0, 0, 0, k])
    return float(pari.lfun(E, 1)) / float(pari.ellbsd(E)), math.prod(int(pari.elllocalred(E, p)[3]) for p in ps)


def close(x, y):
    return abs(x - y) < 1e-6 * abs(y)


def run(job):
    ps, with_pari = job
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
    unit = np.array([math.gcd(k, n) == 1 for k in range(n)])
    keys = ("zero", "zero_n", "n", "odd", "int", "sq", "nz", "six", "six_eps", "six_flip", "six_flip_n", "six_pi",
            "six_pi_n", "mv", "mv_n", "t", "t_ctl", "t_n", "sha", "sha_n", "tam", "tam_ctl", "tam_cn")
    c = {kind: dict.fromkeys(keys, 0) for kind in KINDS}
    U, sv = {}, {}
    for ex in itertools.product(range(1, 6), repeat=len(ps)):
        d = c["sextic" if all(e in (1, 5) for e in ex) else "mixed"]
        ch = np.where(unit, Z6 ** (sum(e * j for e, j in zip(ex, js)) % 6), 0)
        odd = ch[n - 1].real < 0
        cc = 4 if odd else 9
        v = np.sum(ch * (va if odd else th))
        S = abs(v) ** 2 / (cc * math.prod(p ** (e / 6) for p, e in zip(ps, ex)))
        U[ex], sv[ex] = (v, cc), S
        wv = ch[w1 % n]
        if abs(wv - W * W) < 1e-9 or (not odd and abs(wv - W) < 1e-9):
            d["zero_n"] += 1
            d["zero"] += S < 1e-6
            continue
        d["n"] += 1
        d["odd"] += odd
        d["int"] += abs(S - round(S)) < 1e-6
        d["sq"] += square(S)
        if pari is not None:
            sg = 432 if odd else -432
            h, tam = sha(pari, sg * math.prod(p ** (6 - e) for p, e in zip(ps, ex)), ps)
            h2, tam2 = sha(pari, sg * math.prod(p ** e for p, e in zip(ps, ex)), ps)
            d["sha_n"] += 1
            d["sha"] += abs(S - h) < 1e-6
            d["tam"] += abs(S - h * tam) < 1e-6
            if abs(h * tam - h2 * tam2) > 1e-6:
                d["tam_cn"] += 1
                d["tam_ctl"] += abs(S - h2 * tam2) < 1e-6
        if S < 0.5:
            continue
        S = round(S)
        d["nz"] += 1
        eps, flip = signs(ps, ex)
        six = cc ** 3 * S ** 3 * math.prod(q ** e for q, e in zip(pib, ex))
        sixc = cc ** 3 * S ** 3 * math.prod(q ** e for q, e in zip(pi1, ex))
        d["six"] += close(v ** 6, eps * six)
        d["six_eps"] += close(v ** 6, -eps * six)
        if flip != eps:
            d["six_flip_n"] += 1
            d["six_flip"] += close(v ** 6, flip * six)
        if not close(sixc, six):
            d["six_pi_n"] += 1
            d["six_pi"] += close(v ** 6, eps * sixc)
        if odd:
            m = np.sum(ch * vm)
            d["mv_n"] += 1
            d["mv"] += close(m ** 6, eps * six)
    for ex in U:
        d = c["sextic" if all(e in (1, 5) for e in ex) else "mixed"]
        bar = tuple(6 - e for e in ex)
        v, cc = U[ex]
        t = v * U[bar][0] / (cc * math.prod(pib))
        tc = v * U[bar][0] / (cc * math.prod(pi1))
        d["t_n"] += 1
        d["t"] += abs(t.imag) < 1e-6 and abs(t.real - round(t.real)) < 1e-6 and \
            round(t.real) ** 2 == round(sv[ex]) * round(sv[bar])
        if sv[ex] * sv[bar] > 0.5:
            d["t_ctl"] += abs(tc.imag) < 1e-6 and abs(tc.real - round(tc.real)) < 1e-6
    return n, ps, c


def main():
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP]
    jobs = [(ps, math.prod(ps) < PARI_TOP) for ps in [[p] for p in PR] + pairs + [list(t) for t in TRIPLES]]
    tot = {kind: {} for kind in KINDS}
    out = []
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, ps, c in pool.imap(run, jobs):
            out.append((n, ps, c))
            for kind in KINDS:
                for k, v in c[kind].items():
                    tot[kind][k] = tot[kind].get(k, 0) + v
    ns = [n for n, _, _ in out]
    print(f"{len(ns)} n: {len(PR)} primes below 2000, {len(pairs)} n with two primes below {TOP:,} and {len(TRIPLES)} "
          f"with three, up to {max(ns):,}")
    for kind in KINDS:
        t = tot[kind]
        print(f"\n{kind} φ ({'every a_p = 1 or 5' if kind == 'sextic' else 'a_p = 2, 3 or 4 at some prime'}): "
              f"{t['n']}, {t['odd']} odd")
        print(f"  U_φ = 0 at {t['zero']} of the {t['zero_n']} where (183) gives L(1) = 0; of the rest, S_φ an integer "
              f"at {t['int']} of {t['n']}, a square at {t['sq']}")
        print(f"  by PARI below {PARI_TOP:,}: S_φ = Ш·∏_(p | n) c_p at {t['tam']} of {t['sha_n']}, the other curve "
              f"(control) at {t['tam_ctl']} of {t['tam_cn']}; S_φ = Ш at {t['sha']}")
        print(f"  U_φ⁶ = ε_φ·c³·S³·∏π̄_p^(a_p) at {t['six']} of the {t['nz']} with S_φ ≠ 0; −ε_φ (control) at "
              f"{t['six_eps']}, (n₁/n₂) for (n₂/n₁) (control) at {t['six_flip']} of {t['six_flip_n']}, π_p for π̄_p "
              f"(control) at {t['six_pi']} of {t['six_pi_n']}, b′ moved by 6n² (control) at {t['mv']} of {t['mv_n']} "
              f"odd φ")
        print(f"  T_φ an integer with T² = S_φ·S_φ̄ at {t['t']} of {t['t_n']}; with π₁ (control) an integer at "
              f"{t['t_ctl']}", flush=True)
    print()
    for n, ps, c in out[len(PR):len(PR) + 6] + out[-len(TRIPLES):]:
        s, m = c["sextic"], c["mixed"]
        print(f"  n = {n} = {ps}: S_φ squares at {s['sq']} of {s['n']} sextic φ, sixth powers at {s['six'] + m['six']} "
              f"of {s['nz'] + m['nz']}, T at {s['t'] + m['t']} of {s['t_n'] + m['t_n']}")


if __name__ == "__main__":
    main()
