"""Law (263): the sign of B in law (194), at characters of order 4 and 12 over Q(√−3).

Let n, π̄_p, b′, U_ψ, c and ψ = ∏ χ_p^(a_p) be as in (194), with some a_p odd, and B the integer with
(U_ψ·U_ψ⁷)³ = c³·B³·∏ π̄_p^(f_p), a real cube root, so B has a sign. The primes of n fall in three sets:

    n_o  the p with a_p odd, where ψ_p has order 4 or 12 and p ≡ 1 mod 12
    n_s  the p with a_p = 2, 6 or 10, where ψ_p has order 2 or 6
    n_e  the product of the p outside n_o, the p with a_p = 4 or 8 among them

Let w₁ ≡ ω mod π_p, i² ≡ −1 mod p, δ_p = ((w₁ + i)/p) the Legendre symbol, which is the same at either i, and λ_p the
sign of (184). For an integer m ≠ 0 let η(m) = ±1 be the class mod 4 of m/(−2)^v, v = v₂(m). Then

    (263) η(B) = (−1)^|n_o| · (n_e/n_o) · ∏_(p ∈ n_o) δ_p · ∏_(p ∈ n_s) λ_p

with (n_e/n_o) the Jacobi symbol. At a prime it reads B/(−2)^v ≡ −δ_p mod 4. In the checks B/(−3)^v₃ is also ≡ η mod 3,
and |B| has no prime ≡ 5, 7 mod 12 to an odd power, so B = η·N(γ) for a γ in Z[√3], which has class number 1.
With s of order 12 mod p and s⁴ ≡ w₁, δ_p = (−1)^((p−1)/12)·((1 + s)/p), as i + ω = ζ³(1 + ζ) at ζ = s.

Proved from (194): U_ψ·U_ψ⁷ and U_ψ⁵·U_ψ¹¹ have the product (U_ψ·U_ψ¹¹)(U_ψ⁵·U_ψ⁷) = c²·Π̄²·T_ψ·T_ψ⁵, and the
exponents f of ψ and ψ⁵ add to 6 at every p, so

    B(ψ)·B(ψ⁵) = N(T_ψ) = x² − 3y²,   T_ψ = x + y√3

as integers. Every x² − 3y² ≠ 0 has η = 1, since mod 8 an odd value of x² − 3y² is 1 mod 4 and an even value with x and
y odd is 6 mod 8, and a common factor 2 of x and y gives 4. So η(B(ψ)) = η(B(ψ⁵)): the sign is one bit for {ψ, ψ⁵}.

Checks, at every ψ with U_ψ·U_ψ⁷ ≠ 0 and an integral B: every prime ≡ 1 mod 12 in a range, and every n with two or
three primes ≡ 1 mod 6, one of them ≡ 1 mod 12, in a range. At a prime the law was fit below 12,000 and holds up to
50,000. The form at n was read off the n below 40,000 with two primes ≡ 1 mod 12, and holds at the n with a prime ≡ 7
mod 12 and at the n with three primes up to 45,000. At the prime ψ³ has order 4, and η(B(ψ)) = η(B(ψ³)): the order 12
bit is the order 4 bit, where (212) gives β_ψ = B(ψ³).

The search mode reads the bits of a prime against the sign of B and against η(B): the 12th power residue symbols
modulo P of 24 elements of Z[ζ₁₂] (ζ ↦ s), the coordinates of π_p mod 2, 3, 4, 8 and 9, the signs and residues of x
and y, and p mod 8, 16, 24, 48, 72 and 144, fit below FIT and held out up to TOP.

Controls, counted where they predict a different value from (263), and over all cases: w₁² for w₁ in δ_p, which is π_p
for π̄_p; each factor of (263) left out; the raw sign of B for η(B); the η of the next n in the list; ψ̄ for ψ⁷ in the
cube of (194); π_p for π̄_p in that cube.

usage: uv run --with numpy --with sympy --with cypari2 python laws/duodecic_sign.py {primes|pairs|triples} LO HI
       uv run --with numpy --with sympy --with cypari2 python laws/duodecic_sign.py search FIT TOP
"""

import functools
import itertools
import math
import multiprocessing as mp_
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import duodecic as D  # noqa: E402
import fermatcomposite as FC  # noqa: E402
import sexticcomposite as SC  # noqa: E402
from common import isprime  # noqa: E402
from hexagon import W, primary  # noqa: E402


def legendre(a, p):
    a %= p
    return 0 if a == 0 else 1 if pow(a, (p - 1) // 2, p) == 1 else -1


@functools.cache
def sqrt_m1(p):
    c = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
    return pow(c, (p - 1) // 4, p)


def eta(m):
    v = 0
    while m % (2 ** (v + 1)) == 0:
        v += 1
    return 1 if (m // (-2) ** v) % 4 == 1 else -1


def eta3(m):
    v = 0
    while m % (3 ** (v + 1)) == 0:
        v += 1
    return 1 if (m // (-3) ** v) % 3 == 1 else -1


def delta(p, w1):
    return legendre(w1 + sqrt_m1(p), p)


def factors(ps, ex, w1):
    """the factors of (263), in the order: (−1)^|n_o|, (n_e/n_o), ∏ δ_p, ∏ λ_p"""
    no = [p for p, a in zip(ps, ex) if a % 2]
    ne = math.prod(p for p, a in zip(ps, ex) if a % 2 == 0)
    return ((-1) ** len(no), math.prod(legendre(ne, p) for p in no), math.prod(delta(p, w1 % p) for p in no),
            math.prod(SC.local_sign(p) for p, a in zip(ps, ex) if a in (2, 6, 10)))


def odd_part_norm_shaped(m):
    for p in range(2, 10 ** 6):
        if p * p > m:
            break
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            if p not in (2, 3) and p % 12 in (5, 7) and e % 2:
                return False
    return not (m > 1 and m % 12 in (5, 7))


def run(ps):
    os.nice(10)
    c = Counter()
    n, b, w1 = FC.point(ps)
    b = next(x for x in range(b, b + 36 * n * n, 6 * n * n) if x % 36 == 9)
    th, va = SC.thetas(n, b)
    pib = []
    for p in ps:
        x, y = primary(p)
        pib.append(-(x + y * W.conjugate()))
    Pi = math.prod(pib)
    js = [D.table(p, n, w1) for p in ps]
    unit = np.all([j >= 0 for j in js], axis=0)
    choices = [range(1, 12) if p % 12 == 1 else (2, 4, 6, 8, 10) for p in ps]
    cache = {}

    def U(ex):
        if ex not in cache:
            jj = sum(e * np.where(j >= 0, j, 0) for e, j in zip(ex, js)) % 12
            ch = np.where(unit, D.Z12[jj], 0)
            odd = ch[n - 1].real < 0
            cache[ex] = (np.sum(ch * (va if odd else th)), 4 if odd else 9)
        return cache[ex]

    def cube(ex, other, conj=False):
        (u, cc), (v, _) = U(ex), U(other)
        f = [(e + 7 * e % 12) // 4 for e in ex]
        base = [q.conjugate() if conj else q for q in pib]
        return (u * v) ** 3 / math.prod(q ** k for q, k in zip(base, f)), cc

    def integral(R, cc):
        B = np.cbrt(R.real) / cc
        return int(round(B)) if abs(R.imag) < 1e-7 * abs(R) and abs(B - round(B)) < 1e-6 * max(1, abs(B)) else None

    def Bof(ex):
        ex7 = tuple(7 * e % 12 for e in ex)
        if abs(U(ex)[0]) < 1e-9 or abs(U(ex7)[0]) < 1e-9:
            return 0
        return integral(*cube(ex, ex7))

    exs = [ex for ex in itertools.product(*choices) if any(e % 2 for e in ex)]
    rows = []
    for p in ps:
        if p % 12 == 1:
            s12 = twelfth(p, w1 % p)[0]
            c["dp"] += 1
            c["dp_s"] += delta(p, w1 % p) == (-1) ** ((p - 1) // 12) * legendre(1 + s12, p)
    for ex in exs:
        ex7 = tuple(7 * e % 12 for e in ex)
        if ex7 < ex:
            continue
        c["pairs"] += 1
        B = Bof(ex)
        if B == 0:
            continue
        c["nz"] += 1
        if B is None:
            continue
        c["int"] += 1
        f0, f1, f2, f3 = factors(ps, ex, w1)
        pred = f0 * f1 * f2 * f3
        c["law"] += pred == eta(B)
        c["law3"] += pred == eta3(B)
        c["neg"] += B < 0
        c["pos"] += B > 0
        c["norm_shaped"] += odd_part_norm_shaped(abs(B))
        rows.append([B, pred, ex, w1, None])
        w1b = (w1 * w1)
        for key, alt in (("c_w2", f0 * f1 * math.prod(delta(p, w1b % p) for p, a in zip(ps, ex) if a % 2) * f3),
                         ("c_odd", f1 * f2 * f3), ("c_lam", f0 * f1 * f2), ("c_jac", f0 * f2 * f3)):
            c[key + "_all"] += alt == eta(B)
            if alt != pred:
                c[key + "_n"] += 1
                c[key] += alt == eta(B)
        if len(ps) == 1 and ex[0] % 2 and ex[0] % 3:
            B4 = Bof((3 * ex[0] % 12,))
            if B4:
                c["o4"] += 1
                c["o4_eta"] += eta(B4) == eta(B)
        raw = 1 if B > 0 else -1
        c["c_raw_all"] += raw == eta(B)
        if raw != pred:
            c["c_raw_n"] += 1
            c["c_raw"] += raw == eta(B)
        ex5 = tuple(5 * e % 12 for e in ex)
        exb = tuple(12 - e for e in ex)
        ex5b = tuple(12 - e for e in ex5)
        if abs(U(exb)[0]) > 1e-9 and exb != ex7:
            R, cc = cube(ex, exb)
            B2 = integral(R, cc)
            if B2 is not None and B2 != 0:
                c["c_bar"] += 1
                c["c_bar_law"] += eta(B2) == pred
            c["c_bar_n"] += 1
        Rc, _ = cube(ex, ex7, conj=True)
        c["c_pi"] += abs(Rc.imag) < 1e-7 * abs(Rc)
        vals = [U(ex), U(exb), U(ex5), U(ex5b)]
        if all(abs(v[0]) > 1e-9 for v in vals):
            T = vals[0][0] * vals[1][0] / (vals[0][1] * Pi)
            T5 = vals[2][0] * vals[3][0] / (vals[2][1] * Pi)
            x, y = (T + T5).real / 2, (T - T5).real / (2 * math.sqrt(3))
            if abs(x - round(x)) < 1e-6 and abs(y - round(y)) < 1e-6 and max(abs(T.imag), abs(T5.imag)) < 1e-6 * abs(T):
                rows[-1][4] = (round(x), round(y))
                B5 = Bof(ex5)
                if B5:
                    c["T"] += 1
                    c["TB"] += B * B5 == round(x) ** 2 - 3 * round(y) ** 2
                    c["TB_eta"] += eta(B) == eta(B5)
    c["rows"] = rows
    return n, c


def jobs(mode, lo, hi):
    if mode == "primes":
        return [[p] for p in range(lo - lo % 12 + 1, hi, 12) if p >= lo and isprime(p)]
    k = 2 if mode == "pairs" else 3
    PR = [p for p in range(7, hi // (7 if k == 2 else 91) + 1, 6) if isprime(p)]
    return [list(q) for q in itertools.combinations(PR, k) if lo <= math.prod(q) < hi and any(p % 12 == 1 for p in q)]


ELEMENTS = {"i": lambda z: z(3), "ω": lambda z: z(4), "ζ": lambda z: z(1), "1+i": lambda z: 1 + z(3),
            "√3": lambda z: z(1) + z(11), "2+√3": lambda z: 2 + z(1) + z(11), "1+√3": lambda z: 1 + z(1) + z(11),
            "1−ω": lambda z: 1 - z(4), "1+ω": lambda z: 1 + z(4), "1+ζ": lambda z: 1 + z(1), "1−ζ": lambda z: 1 - z(1),
            "i+ω": lambda z: z(3) + z(4), "1+2ω": lambda z: 1 + 2 * z(4), "2+i": lambda z: 2 + z(3),
            "1+2i": lambda z: 1 + 2 * z(3), "3+√3": lambda z: 3 + z(1) + z(11), "ζ−i": lambda z: z(1) - z(3),
            "2": lambda z: 2, "3": lambda z: 3, "5": lambda z: 5, "7": lambda z: 7, "11": lambda z: 11,
            "13": lambda z: 13, "−1": lambda z: -1}


def twelfth(p, w1):
    """s of order 12 mod p with s⁴ ≡ w₁: ζ₁₂ ↦ s, and the discrete log of the 12th roots of unity"""
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in range(2, p)
                                           if (p - 1) % q == 0 and isprime(q)))
    s = next(x for x in (pow(g, (p - 1) // 12 * j, p) for j in (1, 5, 7, 11)) if pow(x, 4, p) == w1 % p)
    return s, {pow(s, j, p): j for j in range(12)}


def case_features(p, a, w1, xy, mp_arr):
    s, dl = twelfth(p, w1)
    z = lambda k: pow(s, k % 12, p)  # noqa: E731
    F = {}
    for name, f in ELEMENTS.items():
        v = f(z) % p
        if v == 0:
            continue
        j = dl[pow(v, (p - 1) // 12, p)]
        F[f"({name})_12 mod 2"] = j & 1
        F[f"({name})_12 bit 2"] = (j % 4) >> 1
        F[f"({name})_12 j%4=1"] = int(j % 4 == 1)
        F[f"({name})_12 3|j"] = int(j % 3 == 0)
        F[f"({name})_12 j%3=1"] = int(j % 3 == 1)
    if xy:
        x, y = xy
        F.update({"x<0": int(x < 0), "y<0": int(y < 0), "x=0": int(x == 0), "y=0": int(y == 0)})
        for m in (2, 3, 4):
            F[f"x%{m}=0"] = int(x % m == 0)
            F[f"y%{m}=0"] = int(y % m == 0)
    A, Bc = mp_arr
    for m in (2, 3, 4, 8, 9):
        for nm, v in (("a", A), ("b", Bc), ("a+b", A + Bc), ("a−b", A - Bc)):
            F[f"π {nm}%{m}=0"] = int(v % m == 0)
            F[f"π {nm}%{m}=1"] = int(v % m == 1)
    for m in (8, 16, 24, 48, 72, 144):
        F[f"p%{m} upper half"] = int(p % m >= m // 2)
    F["p%9=1"] = int(p % 9 == 1)
    F["p%27=1"] = int(p % 27 == 1)
    F["p%36=1"] = int(p % 36 == 1)
    F["a=5"] = int(a == 5)
    return F


def gf2_solve(M, y):
    A = np.concatenate([M.astype(np.uint8), y.astype(np.uint8)[:, None]], 1)
    n, m = M.shape
    piv, r = [], 0
    for c in range(m):
        rows = np.nonzero(A[r:, c])[0]
        if len(rows) == 0:
            continue
        k = rows[0] + r
        A[[r, k]] = A[[k, r]]
        for i in range(n):
            if i != r and A[i, c]:
                A[i] ^= A[r]
        piv.append(c)
        r += 1
        if r == n:
            break
    if np.any(A[r:, m]):
        return None
    x = np.zeros(m, np.uint8)
    for i, c in enumerate(piv):
        x[c] = A[i, m]
    return x


def best_subsets(X, y, fit, hold, names):
    out = []
    pool = list(range(X.shape[1]))
    top = sorted(pool, key=lambda c: -abs(np.mean(X[fit, c] == y[fit]) - 0.5))[:60]
    for k, cols in ((1, pool), (2, pool), (3, top)):
        best = []
        for comb in itertools.combinations(cols, k):
            ag = np.mean(X[fit][:, comb].sum(1) % 2 == y[fit])
            best.append((max(ag, 1 - ag), comb, ag < 0.5))
        best.sort(key=lambda t: -t[0])
        for ag, comb, flip in best[:2]:
            vh = X[hold][:, comb].sum(1) % 2 == y[hold]
            out.append((k, [names[c] for c in comb], ag, np.mean(vh != flip)))
    return out


def search(fit_hi, top):
    """Bits against the sign of B and against η(B), at the primes below fit_hi, held out on fit_hi to top"""
    allrows = []
    with mp_.get_context("spawn").Pool(4) as pool:
        for [p], c in zip(jobs("primes", 13, top), pool.imap(run, jobs("primes", 13, top), chunksize=1)):
            for B, pred, ex, w1, xy in c[1].pop("rows"):
                if ex[0] in (1, 5):
                    allrows.append((p, ex[0], B, w1, xy))
    print(f"{len(allrows)} cases at the primes below {top:,}: fit below {fit_hi:,}, held out above")
    for a in (1, 5):
        cs = [r for r in allrows if r[1] == a]
        F = [case_features(p, a, w1, xy, primary(p)) for p, a, B, w1, xy in cs]
        names = sorted(set().union(*[f.keys() for f in F]))
        X = np.array([[f.get(n, 0) for n in names] for f in F], np.uint8)
        fit = [i for i, r in enumerate(cs) if r[0] < fit_hi]
        hold = [i for i, r in enumerate(cs) if r[0] >= fit_hi]
        for tname, y in (("the sign of B", np.array([int(r[2] < 0) for r in cs])),
                         ("η(B)", np.array([int(eta(r[2]) < 0) for r in cs]))):
            sol = gf2_solve(X[fit], y[fit])
            lin = "no solution" if sol is None else \
                f"solves the fit, right at {int(np.sum((X[hold] @ sol) % 2 == y[hold]))} of {len(hold)} held out"
            print(f"\na = {a}, {tname}: {len(fit)} fit, {len(hold)} held out, {len(names)} bits; "
                  f"all bits together: {lin}")
            for k, nm, ag, agh in best_subsets(X, y, fit, hold, names):
                print(f"  {k} bit{'s' * (k > 1)}: fit {ag:.3f}, held out {agh:.3f}: {', '.join(nm)}")


def main():
    mode, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if mode == "search":
        return search(lo, hi)
    jb = jobs(mode, lo, hi)
    tot = Counter()
    ns = []
    allrows = []
    with mp_.get_context("spawn").Pool(4) as pool:
        for n, c in pool.imap(run, jb, chunksize=1):
            ns.append(n)
            allrows += c.pop("rows")
            tot.update(c)
    t = tot
    for i, (B, pred, *_) in enumerate(allrows):
        nxt = allrows[(i + 1) % len(allrows)][1]
        t["c_next_all"] += nxt == eta(B)
        if nxt != pred:
            t["c_next_n"] += 1
            t["c_next"] += nxt == eta(B)
    print(f"{len(ns)} {mode}, up to {max(ns):,}: {t['pairs']} pairs ψ, ψ⁷, {t['nz']} with both U ≠ 0, "
          f"B an integer at {t['int']}")
    print(f"\n(263) η(B) = (−1)^|n_o|·(n_e/n_o)·∏ δ_p·∏ λ_p at {t['law']} of {t['int']}; "
          f"B > 0 at {t['pos']}, B < 0 at {t['neg']}")
    print(f"δ_p = (−1)^((p−1)/12)·((1 + s)/p), s of order 12 with s⁴ ≡ w₁: {t['dp_s']} of {t['dp']} primes")
    print(f"the same class of B/(−3)^v₃ mod 3: {t['law3']} of {t['int']}")
    print(f"B(ψ)·B(ψ⁵) = x² − 3y² at {t['TB']} of {t['T']}, with η(B(ψ)) = η(B(ψ⁵)) at {t['TB_eta']}")
    if t["o4"]:
        print(f"η(B(ψ)) = η(B(ψ³)), the integer of order 4: {t['o4_eta']} of {t['o4']}")
    print(f"|B| with no prime ≡ 5, 7 mod 12 to an odd power at {t['norm_shaped']} of {t['int']}")
    print("\ncontrols, right where they predict another value:")
    for key, name in (("c_w2", "w₁² for w₁ in δ_p"), ("c_odd", "without (−1)^|n_o|"), ("c_lam", "without ∏ λ_p"),
                      ("c_jac", "without (n_e/n_o)"), ("c_raw", "the raw sign of B"),
                      ("c_next", "the η of the next n")):
        print(f"  {name}: right at {t[key]} of the {t[key + '_n']} cases where it differs, and at {t[key + '_all']} "
              f"of {t['int']}")
    print(f"  ψ̄ for ψ⁷: an integer cube at {t['c_bar']} of {t['c_bar_n']}, with the law at {t['c_bar_law']}")
    print(f"  π_p for π̄_p: a real cube at {t['c_pi']} of {t['int']}")
    assert t["int"] == t["nz"] > 0
    assert t["law"] == t["int"] == t["law3"] and t["dp_s"] == t["dp"]
    assert t["TB"] == t["T"] and t["TB_eta"] == t["T"]
    assert t["norm_shaped"] == t["int"] and t["o4_eta"] == t["o4"]
    assert all(t[k] == 0 for k in ("c_w2", "c_odd", "c_lam", "c_jac", "c_raw", "c_next"))
    assert t["c_w2_n"] > 0 and t["c_raw_n"] > 0 and t["c_next_n"] > 0
    assert t["c_pi"] == 0


if __name__ == "__main__":
    main()
