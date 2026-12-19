"""Law (185): laws (24) and (25) at squarefree n and every even character of order dividing 4 at each prime, the
twists y² = x³ ∓ Dx with D fourth-power free and built from primes ≡ 1 mod 4.

Let n be squarefree with ω(n) primes, every one ≡ 1 mod 4, b even with b² ≡ −1 mod n², π_p = x + yi primary with
π_p | b − i, τ_n = (b + i)/(2n²), and φ = ∏ φ_p^(a_p) with 1 ≤ a_p ≤ 3 and φ_p = (·/π_p)₄ as in quartic.py, even:
the a_p at the primes ≡ 5 mod 8 have an even sum, as ϑ_φ = 0 at odd φ. Let
ϑ_φ(τ) = Σ_(k ∈ Z) φ(k)·e^(2πik²τ), φ̄ = ∏ φ_p^(4 − a_p), n₁ the product of the primes with a_p odd, where φ is
quartic, and n₂ = n/n₁, where φ is quadratic. Then

    (185) S = |ϑ_φ(τ_n)|²/(2^(ω+2)·θ₃(i)²·∏ p^((4 − a_p)/4)) is an integer, 2^(ω−1)·S = Ш·∏ c_ℓ/|E_tors|² for
          E: y² = x³ − ∏ p^(a_p)·x; S is a square and Ш when every a_p is 1 or 3
          ϑ_φ(τ_n)⁴ = (−1)^ω(n₁)·(n₂/n₁)·2^(2ω+4)·θ₃(i)⁴·S²·∏ π_p^(4 − a_p)
          U = ϑ_φ(τ_n)·ϑ_φ̄(τ_n)/(2^(ω+2)·θ₃(i)²·∏ π_p) is an integer, U² = S·S̄
          and the same at τ_n + 1/2 with 2^ω·θ₄(i)² for 2^(ω+2)·θ₃(i)², 2^(2ω)·θ₄(i)⁴ in the fourth power,
          2^(ω−2)·S for 2^(ω−1)·S, and y² = x³ + ∏ p^(a_p)·x

with c_ℓ the Tamagawa numbers and (n₂/n₁) the Jacobi symbol. At n = p and a_p = 1 or 3 it is (24) and (25).

Checks: every prime below 2000, every n < 30,000 with two primes and six n with three, at every even φ and both
points; Ш by PARI below 10,000.

Controls, counted where they predict a different value: Ш and the Tamagawa numbers of the other curve,
y² = x³ ∓ ∏ p^(4 − a_p)·x; π̄_p for π_p, −1 for the sign, and (−1)^ω, the sign at every a_p odd, in the fourth power;
π̄_p for π_p in U.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/quarticcomposite.py
"""

import itertools
import math
import multiprocessing as mp_
import os
import sys

import cypari2
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import ringcomposite as R  # noqa: E402
from common import isprime  # noqa: E402
from quartic import point  # noqa: E402
from square import TH3, TH4  # noqa: E402

PR = [p for p in range(5, 2000, 4) if isprime(p)]
TOP = 30000
TRIPLES = ([5, 13, 17], [5, 13, 29], [5, 17, 29], [17, 41, 73], [17, 41, 97], [17, 73, 89])
PARI_TOP = 10000
KINDS = ("quartic", "mixed")


def square(x):
    return abs(x - round(x)) < 1e-6 and round(x) >= 0 and math.isqrt(round(x)) ** 2 == round(x)


def sha(pari, a):
    """the analytic order of Ш of y² = x³ + ax, and ∏ c_ℓ/|E_tors|²"""
    E = pari.ellinit([0, 0, 0, a, 0])
    return float(pari.lfun(E, 1)) / float(pari.ellbsd(E)), int(pari.ellglobalred(E)[2]) / int(pari.elltors(E)[0]) ** 2


def sign(ps, ex):
    """(−1)^ω(n₁)·(n₂/n₁)"""
    n1 = [p for p, e in zip(ps, ex) if e % 2]
    n2 = math.prod(p for p, e in zip(ps, ex) if e % 2 == 0)
    return (-1) ** len(n1) * math.prod(1 if pow(n2, (p - 1) // 2, p) == 1 else -1 for p in n1)


def close(x, y):
    return abs(x - y) < 1e-6 * abs(y)


def run(job):
    ps, with_pari = job
    pari = None
    if with_pari:
        pari = cypari2.Pari()
        pari.allocatemem(2 * 10 ** 9)
        pari.set_real_precision(30)
    n, w = math.prod(ps), len(ps)
    bs, pis = zip(*(point(p) for p in ps))
    pi = [complex(*z) for z in pis]
    b = R.crt(list(bs), [p * p for p in ps])
    b = b if b % 2 == 0 else b + n * n
    m2 = 2 * n * n
    ks = range(1, 5 * n + 1)
    gauss = np.exp(-np.pi * np.arange(1, 5 * n + 1, dtype=float) ** 2 / (n * n))
    js = []
    for p in ps:
        r = b % p
        pw = {pow(r, j, p): j for j in range(4)}
        js.append(np.array([pw[pow(x, (p - 1) // 4, p)] if x else -1 for x in range(p)]))
    k = np.arange(1, 5 * n + 1)
    unit = np.all([j[k % p] >= 0 for j, p in zip(js, ps)], axis=0)
    keys = ("n", "int", "sq", "nz", "four", "four_pi", "four_pi_n", "four_neg", "four_w", "four_w_n", "u", "u_ctl",
            "u_n", "sha", "sha_n", "tam", "tam_ctl", "tam_cn")
    c = {kind: dict.fromkeys(keys, 0) for kind in KINDS}
    for half in (False, True):
        bb = b + (n * n if half else 0)
        base = np.exp(2j * np.pi * np.array([float(x * x * bb % m2) for x in ks]) / m2) * gauss
        cs = 2 ** w * TH4 ** 2 if half else 2 ** (w + 2) * TH3 ** 2
        cf = 2 ** (2 * w) * TH4 ** 4 if half else 2 ** (2 * w + 4) * TH3 ** 4
        c0 = 2.0 ** (w - 2 if half else w - 1)
        vals, svals = {}, {}
        for ex in itertools.product((1, 2, 3), repeat=w):
            if sum(e for p, e in zip(ps, ex) if p % 8 == 5) % 2:
                continue
            d = c["quartic" if all(e % 2 for e in ex) else "mixed"]
            jj = sum(e * j[k % p] for e, j, p in zip(ex, js, ps)) % 4
            v = 2 * np.sum(np.where(unit, 1j ** jj, 0) * base)
            S = abs(v) ** 2 / (cs * math.prod(p ** ((4 - e) / 4) for p, e in zip(ps, ex)))
            vals[ex], svals[ex] = v, S
            d["n"] += 1
            d["int"] += abs(S - round(S)) < 1e-6
            d["sq"] += square(S)
            if pari is not None:
                sg = 1 if half else -1
                h, tam = sha(pari, sg * math.prod(p ** e for p, e in zip(ps, ex)))
                h2, tam2 = sha(pari, sg * math.prod(p ** (4 - e) for p, e in zip(ps, ex)))
                d["sha_n"] += 1
                d["sha"] += abs(S - h) < 1e-6
                d["tam"] += abs(c0 * S - h * tam) < 1e-6
                if abs(h * tam - h2 * tam2) > 1e-6:
                    d["tam_cn"] += 1
                    d["tam_ctl"] += abs(c0 * S - h2 * tam2) < 1e-6
            if S < 0.5:
                continue
            S = round(S)
            d["nz"] += 1
            sgn = sign(ps, ex)
            good = sgn * cf * S ** 2 * math.prod(q ** (4 - e) for q, e in zip(pi, ex))
            conj = sgn * cf * S ** 2 * math.prod(q.conjugate() ** (4 - e) for q, e in zip(pi, ex))
            d["four"] += close(v ** 4, good)
            d["four_neg"] += close(v ** 4, -good)
            if not close(conj, good):
                d["four_pi_n"] += 1
                d["four_pi"] += close(v ** 4, conj)
            if (-1) ** w != sgn:
                d["four_w_n"] += 1
                d["four_w"] += close(v ** 4, -good)
        for ex in vals:
            d = c["quartic" if all(e % 2 for e in ex) else "mixed"]
            bar = tuple(4 - e for e in ex)
            u = vals[ex] * vals[bar] / (cs * math.prod(pi))
            uc = vals[ex] * vals[bar] / (cs * math.prod(q.conjugate() for q in pi))
            d["u_n"] += 1
            d["u"] += abs(u.imag) < 1e-6 and abs(u.real - round(u.real)) < 1e-6 and \
                round(u.real) ** 2 == round(svals[ex]) * round(svals[bar])
            if svals[ex] * svals[bar] > 0.5:
                d["u_ctl"] += abs(uc.imag) < 1e-6 and abs(uc.real - round(uc.real)) < 1e-6
    return n, ps, c


def main():
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP]
    jobs = [(ps, math.prod(ps) < PARI_TOP) for ps in [[p] for p in PR] + pairs + [list(t) for t in TRIPLES]]
    tot = {kind: {} for kind in KINDS}
    ns = []
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, ps, c in pool.imap(run, jobs):
            ns.append(n)
            for kind in KINDS:
                for key, v in c[kind].items():
                    tot[kind][key] = tot[kind].get(key, 0) + v
    print(f"{len(ns)} n: {len(PR)} primes below 2000, {len(pairs)} n with two primes below {TOP:,} and {len(TRIPLES)} "
          f"with three, up to {max(ns):,}; both points")
    for kind in KINDS:
        t = tot[kind]
        print(f"\n{kind} φ ({'every a_p = 1 or 3' if kind == 'quartic' else 'a_p = 2 at some prime'}): {t['n']} values")
        print(f"  S an integer at {t['int']} of {t['n']}, a square at {t['sq']}")
        print(f"  by PARI below {PARI_TOP:,}: 2^(ω−1)·S at τ_n and 2^(ω−2)·S at τ_n + 1/2 = Ш·∏c_ℓ/|E_tors|² at "
              f"{t['tam']} of {t['sha_n']}, the other curve (control) at {t['tam_ctl']} of {t['tam_cn']}; S = Ш at "
              f"{t['sha']}")
        print(f"  the fourth power at {t['four']} of the {t['nz']} with S ≠ 0; −1 for the sign (control) at "
              f"{t['four_neg']}, (−1)^ω for the sign (control) at {t['four_w']} of {t['four_w_n']}, π̄_p for π_p "
              f"(control) at {t['four_pi']} of {t['four_pi_n']}")
        print(f"  U an integer with U² = S·S̄ at {t['u']} of {t['u_n']}; with π̄_p (control) an integer at "
              f"{t['u_ctl']}", flush=True)


if __name__ == "__main__":
    main()
