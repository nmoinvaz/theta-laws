"""Law (188): the fourth power of the S_φ(w) of law (178), with its sign, at every character of order dividing 4 at
each prime, odd φ included, on the two lines of (178) at w = (b + i)/(16n²) that carry a nonzero L-value.

Let n be squarefree with ω primes, every one ≡ 1 mod 4, b with b² ≡ −1 mod n², π_p = x + yi primary with π_p | b − i,
w = (b + i)/(16n²), φ = ∏ φ_p^(a_p) with 1 ≤ a_p ≤ 3 and φ_p = (·/π_p)₄ as in quartic.py, D = ∏ p^(a_p),
ε_φ = (−1)^ω(n₁)·(n₂/n₁) as in (185), and S_φ(w) = ½·Σ_(k odd) φ(k)·e^(2πik²w) at even φ and
½·Σ_k (−4/k)·φ(k)·e^(2πik²w) at odd φ. Then at every φ

    (188) b odd:  B = |S_φ(w)|²/(2√2·θ₃(i)²·∏ p^((4 − a_p)/4)) is an integer, Ш·∏ c_ℓ/|E_tors|² of y² = x³ − Dx, and
                  S_φ(w)⁴ = 8·i^b·ε_φ·θ₃(i)⁴·B²·∏ π_p^(4 − a_p)
          b even: B = 2^(1/4)·|S_φ(w)|²/(θ₃(i)²·∏ p^((4 − a_p)/4)) is an integer, Ш·∏ c_ℓ/|E_tors|² of y² = x³ + 2Dx,
                  and √2·S_φ(w)⁴ = (−1)^(b/2)·(2/n)·ε_φ·θ₃(i)⁴·B²·∏ π_p^(4 − a_p)

with c_ℓ the Tamagawa numbers. At odd φ and b odd, at most one of φ and φ̄ = ∏ φ_p^(4 − a_p) has B ≠ 0.

Checks: every prime below 2000, every n < 30,000 with two primes and the n with three of (185), at every φ and both
parities of b; Ш by PARI below 10,000.

Controls, counted where they predict a different value: Ш and the Tamagawa numbers of the curve of φ̄; π̄_p for π_p,
−1 for the sign, (−1)^ω, the sign of (185) at every a_p odd, for ε_φ, and 1 for (−1)^(b/2)·(2/n).

usage: uv run --with numpy --with mpmath --with cypari2 python laws/quarticlines.py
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
from common import isprime, jacobi  # noqa: E402
from quartic import point  # noqa: E402
from quarticcomposite import TRIPLES, sign  # noqa: E402
from square import TH3  # noqa: E402

PR = [p for p in range(5, 2000, 4) if isprime(p)]
TOP = 30000
PARI_TOP = 10000
KINDS = ("even", "odd")
LINES = ("b odd", "b even")


def bsd(pari, a):
    """Ш·∏ c_ℓ/|E_tors|² of y² = x³ + ax, from L(E, 1)"""
    E = pari.ellinit([0, 0, 0, a, 0])
    L = float(pari.lfun(E, 1))
    sha = L / float(pari.ellbsd(E)) if abs(L) > 1e-12 else 0.0
    return sha * int(pari.ellglobalred(E)[2]) / int(pari.elltors(E)[0]) ** 2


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
    b0 = R.crt(list(bs), [p * p for p in ps])
    m = 16 * n * n
    k = np.arange(-10 * n, 10 * n + 1, dtype=np.int64)
    chi4 = np.where(k % 2 == 0, 0, np.where(k % 4 == 1, 1, -1))
    gauss = np.exp(-2 * np.pi * k.astype(float) ** 2 / m)
    keys = ("n", "int", "nz", "bsd", "bsd_n", "bsd_ctl", "bsd_cn", "four", "four_neg", "four_pi", "four_pi_n",
            "four_w", "four_w_n", "four_b", "four_b_n", "pair", "pair_n")
    c = {(line, kind): dict.fromkeys(keys, 0) for line in LINES for kind in KINDS}
    for b in (b0 if b0 % 2 else b0 + n * n, b0 if b0 % 2 == 0 else b0 + n * n):
        line = LINES[b % 2 == 0]
        base = np.exp(2j * np.pi * np.array([x * x * b % m for x in k.tolist()], dtype=float) / m) * gauss
        js = []
        for p in ps:
            pw = {pow(b % p, j, p): j for j in range(4)}
            js.append(np.array([pw[pow(x, (p - 1) // 4, p)] if x else -1 for x in range(p)]))
        unit = np.all([j[k % p] >= 0 for j, p in zip(js, ps)], axis=0)
        if b % 2:
            cs, cf, unit_b, sg = 2 * math.sqrt(2), 8 * 1j ** (b % 4), 1, -1
        else:
            cs, cf, unit_b = 2 ** -0.25, 2 ** -0.5, (-1) ** (b // 2) * jacobi(2, n)
            cf *= unit_b
            sg = 2
        Bs = {}
        for ex in itertools.product((1, 2, 3), repeat=w):
            odd = sum(e for p, e in zip(ps, ex) if p % 8 == 5) % 2
            d = c[(line, KINDS[odd])]
            jj = sum(e * j[k % p] for e, j, p in zip(ex, js, ps)) % 4
            v = 0.5 * np.sum(np.where(unit, 1j ** jj, 0) * (chi4 if odd else np.abs(chi4)) * base)
            B = abs(v) ** 2 / (cs * TH3 ** 2 * math.prod(p ** ((4 - e) / 4) for p, e in zip(ps, ex)))
            Bs[ex] = B
            d["n"] += 1
            d["int"] += abs(B - round(B)) < 1e-6
            if pari is not None:
                h = bsd(pari, sg * math.prod(p ** e for p, e in zip(ps, ex)))
                h2 = bsd(pari, sg * math.prod(p ** (4 - e) for p, e in zip(ps, ex)))
                d["bsd_n"] += 1
                d["bsd"] += abs(B - h) < 1e-6
                if abs(h - h2) > 1e-6:
                    d["bsd_cn"] += 1
                    d["bsd_ctl"] += abs(B - h2) < 1e-6
            if B < 0.5:
                continue
            B = round(B)
            d["nz"] += 1
            eps = sign(ps, ex)
            good = cf * eps * TH3 ** 4 * B ** 2 * math.prod(q ** (4 - e) for q, e in zip(pi, ex))
            conj = cf * eps * TH3 ** 4 * B ** 2 * math.prod(q.conjugate() ** (4 - e) for q, e in zip(pi, ex))
            v4 = v ** 4
            d["four"] += close(v4, good)
            d["four_neg"] += close(v4, -good)
            if not close(conj, good):
                d["four_pi_n"] += 1
                d["four_pi"] += close(v4, conj)
            if (-1) ** w != eps:
                d["four_w_n"] += 1
                d["four_w"] += close(v4, -good)
            if unit_b != 1:
                d["four_b_n"] += 1
                d["four_b"] += close(v4, -good)
        if b % 2:
            for ex, B in Bs.items():
                if sum(e for p, e in zip(ps, ex) if p % 8 == 5) % 2:
                    d = c[(line, "odd")]
                    d["pair_n"] += 1
                    d["pair"] += min(B, Bs[tuple(4 - e for e in ex)]) < 0.5
    return n, c


def main():
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP]
    jobs = [(ps, math.prod(ps) < PARI_TOP) for ps in [[p] for p in PR] + pairs + [list(t) for t in TRIPLES]]
    tot = {}
    ns = []
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, c in pool.imap(run, jobs):
            ns.append(n)
            for key, d in c.items():
                t = tot.setdefault(key, {})
                for name, v in d.items():
                    t[name] = t.get(name, 0) + v
    print(f"{len(ns)} n: {len(PR)} primes below 2000, {len(pairs)} n with two primes below {TOP:,} and {len(TRIPLES)} "
          f"with three, up to {max(ns):,}")
    for line in LINES:
        curve = "y² = x³ − Dx" if line == "b odd" else "y² = x³ + 2Dx"
        for kind in KINDS:
            t = tot[(line, kind)]
            print(f"\n{line}, {kind} φ: {t['n']} values")
            print(f"  B an integer at {t['int']} of {t['n']}")
            print(f"  by PARI below {PARI_TOP:,}: B = Ш·∏c_ℓ/|E_tors|² of {curve} at {t['bsd']} of {t['bsd_n']}; the "
                  f"curve of φ̄ (control) at {t['bsd_ctl']} of {t['bsd_cn']}")
            print(f"  the fourth power at {t['four']} of the {t['nz']} with B ≠ 0; −1 for the sign (control) at "
                  f"{t['four_neg']}, π̄_p for π_p (control) at {t['four_pi']} of {t['four_pi_n']}, (−1)^ω for ε_φ "
                  f"(control) at {t['four_w']} of {t['four_w_n']}")
            if line == "b even":
                print(f"  1 for (−1)^(b/2)·(2/n) (control) at {t['four_b']} of {t['four_b_n']}")
            if line == "b odd" and kind == "odd":
                print(f"  B = 0 at φ or at φ̄: {t['pair']} of {t['pair_n']}")


if __name__ == "__main__":
    main()
