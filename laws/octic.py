"""Law (193): at characters of order 8, the product of the S_ψ(w) of law (178) at ψ and ψ⁵ has a fourth power with
its sign, on both lines of (188).

Let n be squarefree with ω primes, every one ≡ 1 mod 4, b with b² ≡ −1 mod n², π_p = x + yi primary with π_p | b − i,
w = (b + i)/(16n²), and φ_p = (·/π_p)₄ as in quartic.py. At p ≡ 1 mod 8 let χ_p be a character of order 8 with
χ_p² = φ_p; at p ≡ 5 mod 8 let χ_p^a mean φ_p^(a/2), a even. Let ψ = ∏ χ_p^(a_p) with some a_p odd, ψ⁵ = ∏ χ_p^(5a_p),
n_o the product of the primes with a_p odd, where ψ has order 8, n_q = n/n_o, and

    e_p = (16 − a_p − (5a_p mod 8))/2,   ε_ψ = (−1)^ω(n_o)·(n_q/n_o),

so e_p is 5 or 3 at a_p ≡ 1 or 3 mod 4 and 2(4 − a_p/2) at a_p even, as in (185). With S_ψ(w) = ½·Σ_(k odd) ψ(k)·
e^(2πik²w) at even ψ and ½·Σ_k (−4/k)·ψ(k)·e^(2πik²w) at odd ψ:

    (193) b even:  (S_ψ(w)·S_ψ⁵(w))⁴ = ε_ψ·2^(2ω−1)·B²·θ₃(i)⁸·∏ π_p^(e_p)
          b odd:   (S_ψ(w)·S_ψ⁵(w))⁴ = −ε_ψ·2^(2ω+6)·B²·θ₃(i)⁸·∏ π_p^(e_p)

with B an integer, a square when every a_p is odd. At p ≡ 1 mod 16 and even ψ the thetas of (185) give the same
at τ_p = (b + i)/(2p²): (ϑ_ψ(τ_p)·ϑ_ψ⁵(τ_p))⁴ = −2¹⁴·T⁴·θ₃(i)⁸·π^e and at τ_p + 1/2 the same with −2⁶ and θ₄(i), and
U = ϑ_ψ(τ_p)·ϑ_ψ̄(τ_p)/(θ₃(i)²·π) is x + y√2 with x, y integers, x − y√2 at ψ³.

Checks: every prime ≡ 1 mod 8 below 10,000, every n < 30,000 with two primes, one of them ≡ 1 mod 8, and four n with
three, at every ψ and both parities of b; the thetas at every prime ≡ 1 mod 16 below 10,000.

Controls, counted where they predict a different value: π̄_p for π_p; −1 for the sign; (−1)^ω for ε_ψ; the exponent
8 − a_p of the prime of Q(ζ₈) at the octic primes for e_p.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/octic.py
"""

import itertools
import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from common import isprime, jacobi  # noqa: E402
from hexcomposite import crt  # noqa: E402
from quartic import point  # noqa: E402
from square import TH3, TH4  # noqa: E402

Z8 = np.exp(2j * np.pi * np.arange(8) / 8)
SINGLE = [p for p in range(17, 10000, 8) if isprime(p)]
PR = [p for p in range(5, 2000, 4) if isprime(p)]
TOP = 30000
TRIPLES = ([5, 13, 17], [17, 41, 73], [17, 41, 97], [5, 17, 29])


def table(p, r):
    """j with χ_p(t) = ζ₈^j(t) at p ≡ 1 mod 8, and φ_p(t) = i^j(t) at p ≡ 5 mod 8, where r ≡ i mod π_p"""
    if p % 8 == 5:
        pw = {pow(r, j, p): j for j in range(4)}
        return np.array([pw[pow(t, (p - 1) // 4, p)] if t else -1 for t in range(p)])
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                           if (p - 1) % q == 0 and isprime(q)))
    s = pow(g, (p - 1) // 8, p)
    s = s if s * s % p == r else s * r % p
    pw = {pow(s, j, p): j for j in range(8)}
    return np.array([pw[pow(t, (p - 1) // 8, p)] if t else -1 for t in range(p)])


def e_of(a):
    return (16 - a - (5 * a) % 8) // 2


def fourth(t):
    """the integer B with t = 2^k·B² for the least k ≥ 0 of the parity given, or None"""
    b = round(math.sqrt(t))
    return b if b > 0 and abs(t - b * b) < 1e-6 * t else None


def lines(ps):
    n, w = math.prod(ps), len(ps)
    bs, pis = zip(*(point(p) for p in ps))
    pi = [complex(*z) for z in pis]
    b0 = crt(list(bs), [p * p for p in ps])
    m = 16 * n * n
    k = np.arange(-10 * n, 10 * n + 1, dtype=np.int64)
    chi4 = np.where(k % 2 == 0, 0, np.where(k % 4 == 1, 1, -1))
    gauss = np.exp(-2 * np.pi * k.astype(float) ** 2 / m)
    js = [table(p, b0 % p)[k % p] for p in ps]
    unit = np.all([j >= 0 for j in js], axis=0)
    choices = [range(1, 8) if p % 8 == 1 else (2, 4, 6) for p in ps]
    c = Counter()
    for b in (b0 if b0 % 2 else b0 + n * n, b0 if b0 % 2 == 0 else b0 + n * n):
        line = "b odd" if b % 2 else "b even"
        base = np.exp(2j * np.pi * np.array([x * x * b % m for x in k.tolist()], dtype=float) / m) * gauss
        cache = {}

        def S(ex):
            if ex not in cache:
                jj = sum(e * j for e, j in zip(ex, js)) % 8
                odd = sum(e * ((p - 1) // 8) if p % 8 == 1 else e // 2 * ((p - 1) // 4) for e, p in zip(ex, ps)) % 2
                cache[ex] = 0.5 * np.sum(np.where(unit, Z8[np.where(unit, jj, 0)], 0) *
                                         (chi4 if odd else np.abs(chi4)) * base)
            return cache[ex]

        for ex in itertools.product(*choices):
            ex5 = tuple(5 * e % 8 for e in ex)
            if not any(e % 2 for e in ex) or ex5 < ex:
                continue
            c[(line, "n")] += 1
            P = (S(ex) * S(ex5)) ** 4 / TH3 ** 8
            if abs(S(ex)) < 1e-9 or abs(S(ex5)) < 1e-9:
                c[(line, "zero")] += 1
                continue
            c[(line, "nz")] += 1
            no = math.prod(p for p, e in zip(ps, ex) if e % 2)
            nq = n // no
            eps = (-1) ** sum(e % 2 for e in ex) * jacobi(nq, no)
            sg, kk = (-eps, 2 * w + 6) if b % 2 else (eps, 2 * w - 1)
            R = P / math.prod(q ** e_of(e) for q, e in zip(pi, ex))
            B = fourth(abs(R) / 2 ** kk)
            ok = abs(R.imag) < 1e-7 * abs(R) and B is not None and abs(R.real - sg * 2 ** kk * B * B) < 1e-6 * abs(R)
            c[(line, "law")] += ok
            if all(e % 2 for e in ex):
                c[(line, "all odd")] += 1
                c[(line, "square")] += ok and math.isqrt(B) ** 2 == B
            c[(line, "neg")] += abs(R.real + sg * 2 ** kk * B * B) < 1e-6 * abs(R) if B else 0
            Rc = P / math.prod(q.conjugate() ** e_of(e) for q, e in zip(pi, ex))
            c[(line, "conj")] += abs(Rc.imag) < 1e-7 * abs(Rc)
            ew = (-1) ** w * jacobi(nq, no)
            if ew != eps:
                c[(line, "w_n")] += 1
                alt = (-ew if b % 2 else ew) * 2 ** kk * B * B if B else 0
                c[(line, "w")] += B is not None and abs(R.real - alt) < 1e-6 * abs(R)
            if jacobi(nq, no) == -1:
                c[(line, "jac_n")] += 1
                c[(line, "jac")] += B is not None and abs(R.real + sg * 2 ** kk * B * B) < 1e-6 * abs(R)
            Re = P / math.prod(q ** (8 - e if e % 2 else e_of(e)) for q, e in zip(pi, ex))
            c[(line, "exp")] += abs(Re.imag) < 1e-7 * abs(Re)
    return n, c


def thetas(p):
    """the thetas of (185) at ψ and ψ⁵ at τ_p and τ_p + 1/2, p ≡ 1 mod 16"""
    b, (x, y) = point(p)
    pi = complex(x, y)
    J = table(p, b % p)
    k = np.arange(1, 9 * p + 1, dtype=np.int64)
    jk = J[k % p]
    gauss = np.exp(-np.pi * k.astype(float) ** 2 / (p * p))
    c = Counter()
    for half in (False, True):
        bb = (b + (p * p if half else 0)) % (2 * p * p)
        base = np.exp(2j * np.pi * ((k * k % (2 * p * p)) * bb % (2 * p * p)) / (2 * p * p)) * gauss
        V = {a: 2 * np.sum(np.where(jk >= 0, Z8[(a * np.where(jk >= 0, jk, 0)) % 8], 0) * base) for a in range(1, 8)}
        th, kk = (TH4, 6) if half else (TH3, 14)
        pt = "τ_p + 1/2" if half else "τ_p"
        U = {}
        for a in (1, 3):
            U[a] = V[a] * V[8 - a] / (th ** 2 * pi)
            if abs(V[a]) < 1e-9 or abs(V[5 * a % 8]) < 1e-9:
                c[(pt, "zero", p % 32)] += 1
                continue
            R = (V[a] * V[5 * a % 8]) ** 4 / (th ** 8 * pi ** e_of(a))
            t = -R.real / 2 ** kk
            T = round(abs(t) ** 0.25)
            c[(pt, "nz")] += 1
            c[(pt, "law")] += abs(R.imag) < 1e-7 * abs(R) and t > 0 and abs(t - T ** 4) < 1e-6 * T ** 4
            Rc = (V[a] * V[5 * a % 8]) ** 4 / (th ** 8 * pi.conjugate() ** e_of(a))
            c[(pt, "conj")] += abs(Rc.imag) < 1e-7 * abs(Rc)
        if half:
            continue
        xx, yy = (U[1].real + U[3].real) / 2, (U[1].real - U[3].real) / (2 * math.sqrt(2))
        c[(pt, "U")] += max(abs(U[1].imag), abs(U[3].imag)) < 1e-6 and abs(xx - round(xx)) < 1e-6 and \
            abs(yy - round(yy)) < 1e-6
    return p, c


def main():
    pairs = [list(q) for q in itertools.combinations(PR, 2) if math.prod(q) < TOP and any(p % 8 == 1 for p in q)]
    jobs = [[p] for p in SINGLE] + pairs + [list(t) for t in TRIPLES]
    tot = Counter()
    ns = []
    with mp_.get_context("spawn").Pool(min(8, os.cpu_count() or 1)) as pool:
        for n, c in pool.imap_unordered(lines, jobs):
            ns.append(n)
            tot.update(c)
        th = Counter()
        for p, c in pool.imap_unordered(thetas, [p for p in SINGLE if p % 16 == 1]):
            th.update(c)
    print(f"{len(ns)} n: {len(SINGLE)} primes ≡ 1 mod 8 below 10,000, {len(pairs)} n with two primes below {TOP:,} "
          f"and {len(TRIPLES)} with three, up to {max(ns):,}")
    for line in ("b even", "b odd"):
        t = tot
        print(f"\n{line}: {t[(line, 'n')]} pairs ψ, ψ⁵, {t[(line, 'nz')]} with both S ≠ 0")
        print(f"  (193) at {t[(line, 'law')]} of {t[(line, 'nz')]}; B a square at {t[(line, 'square')]} of the "
              f"{t[(line, 'all odd')]} with every a_p odd")
        print(f"  controls: −1 for the sign at {t[(line, 'neg')]}; (−1)^ω for ε_ψ at {t[(line, 'w')]} of "
              f"{t[(line, 'w_n')]}; no Jacobi symbol at {t[(line, 'jac')]} of {t[(line, 'jac_n')]}; π̄_p for π_p "
              f"real at {t[(line, 'conj')]}; 8 − a_p for e_p real at {t[(line, 'exp')]}")
    for pt in ("τ_p", "τ_p + 1/2"):
        zs = {key[2]: v for key, v in th.items() if key[0] == pt and key[1] == "zero"}
        print(f"\nthetas at {pt}, every prime ≡ 1 mod 16 below 10,000: the fourth power at {th[(pt, 'law')]} of "
              f"{th[(pt, 'nz')]} nonzero; π̄ for π real at {th[(pt, 'conj')]}; zero by p mod 32: "
              f"{dict(sorted(zs.items()))}")
    print(f"  U = x + y√2 at ψ, x − y√2 at ψ³, x and y integers: {th[('τ_p', 'U')]} of "
          f"{len([p for p in SINGLE if p % 16 == 1])} primes")


if __name__ == "__main__":
    main()
