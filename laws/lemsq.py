"""Law 43: the central values of ψ^(2k−1) and ψ^(2k−1) ⊗ (8/·) over Q(i), exactly, from Taylor coefficients at i.

ψ is the Hecke character of y² = x³ − x over Q(i), ψ((α)) = α for α ≡ 1 mod 2 + 2i, and Ω = 2.62205… the real period
of that curve. For χ = 1 and (8/·) let

    Y_χ(k) = (k − 1)! π^(k−1) L(ψ^(2k−1) ⊗ χ, k) / Ω^(2k−1).

With T_f(i) at index m as in taylor.py, d(n) = 128^n T_θ₃(i) and d'(n) = 128^n T_η³(i) at m = 2n (Romik's sequence and
its analog for η³ = θ₂θ₃θ₄/2 of weight 3/2), and e(m) = 16^m T_θ₄(i),

    (43) Y_1(4n + 1) = 4^(n−1) d(n)²,   Y_1(4n + 2) = 4^(n−1) d'(n)²,   Y_8(2m + 1) = e(m)² / (2√2)

The other k have root number −1, so L = 0 there: k ≡ 3, 0 mod 4 at χ = 1, and even k at χ = (8/·). ψ^(2k−1) has
level 32 and ψ^(2k−1) ⊗ (8/·) level 64.

The script computes the Taylor sides exactly and Y_χ(k) from PARI's lfun at every k ≤ --kmax with root number +1. It
checks that the functional equation holds with root number −1 at the other k, and each line of (43) to the digits
of PARI's value.

Controls: in the first two lines, the Taylor side of the other one at the same n; in the third, 16^m T_θ₃(i) for e(m)
and 2 for 2√2.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/lemsq.py [--kmax 161] [--jobs 4]
"""

import argparse
import multiprocessing
from collections import Counter
from fractions import Fraction

from taylor import LOG3, LOG4, exact

COND = {"1": 32, "8": 64}
H = Fraction(1, 2)


def nonzero(k, chi):
    return k % 4 in (1, 2) if chi == "1" else k % 2 == 1


def Y(job):
    """Y_χ(k) at the root number of (43) as a decimal string, its digits, and the functional equation check"""
    k, chi = job
    try:
        from hecke import central, pari
        digits = 60 + 4 * k
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        L, feq = central(4, k, chi, COND[chi], bits, root=1 if nonzero(k, chi) else -1)
        y = L * pari(f"my(om = real(ellinit([0,0,0,-1,0]).omega[1])); ({k}-1)!*Pi^{k - 1}/om^{2 * k - 1}")
        return k, chi, str(y), digits, int(feq)
    except Exception as e:                                              # PARI errors do not unpickle in the pool
        return k, chi, str(e), 0, 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=161)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = args.kmax // 2 + 1
    t3 = exact(top, H, H, 0, LOG3)
    t4 = exact(top, H, H, 0, LOG4)
    te = exact(top, H, H, 0, (0, 0), Fraction(3, 2))
    assert all(t == 0 for t in t3[1::2] + te[1::2])
    d = [t * 128 ** n for n, t in enumerate(t3[::2])]
    dp = [t * 128 ** n for n, t in enumerate(te[::2])]
    e = [t * 16 ** m for m, t in enumerate(t4)]
    c3 = [t * 16 ** m for m, t in enumerate(t3)]
    assert all(x.denominator == 1 for x in d + dp + e)
    jobs = [(k, chi) for k in range(1, args.kmax + 1) for chi in ("1", "8")]
    jobs.sort(key=lambda j: -j[0])
    with multiprocessing.Pool(args.jobs) as pool:
        res = list(pool.imap_unordered(Y, jobs))
    bad = [r for r in res if not r[3]]
    assert not bad, bad[:3]
    import mpmath as mp
    c = Counter()
    feq = max(r[4] for r in res)
    for k, chi, y, digits, _ in res:
        if not nonzero(k, chi):
            c[chi, "zero"] += 1
            continue
        mp.mp.dps = digits

        def close(x):
            return abs(mp.mpf(y) - x) <= abs(x) * mp.mpf(10) ** (20 - digits)

        if chi == "1":
            n = (k - 1) // 4
            line = "4n + 1" if k % 4 == 1 else "4n + 2"
            mine, other = (d[n], dp[n]) if k % 4 == 1 else (dp[n], d[n])
            want = mp.mpf(4) ** (n - 1) * mp.mpf(mine.numerator) ** 2
            c[line] += 1
            c[line, "ok"] += close(want)
            c[line, "other"] += close(mp.mpf(4) ** (n - 1) * mp.mpf(other.numerator) ** 2)
        else:
            m = (k - 1) // 2
            c["8"] += 1
            c["8", "ok"] += close(mp.mpf(e[m].numerator) ** 2 / (2 * mp.sqrt(2)))
            q = c3[m]
            c["8", "θ₃"] += close(mp.mpf(q.numerator) ** 2 / mp.mpf(q.denominator) ** 2 / (2 * mp.sqrt(2)))
            c["8", "2"] += close(mp.mpf(e[m].numerator) ** 2 / 2)
    print(f"(43) at k ≤ {args.kmax}; functional equations to 2^{feq}, with root number −1 at the "
          f"{c['1', 'zero']} + {c['8', 'zero']} k where L = 0")
    print(f"  d(n)  = {', '.join(str(x) for x in d[:7])}, …")
    print(f"  d'(n) = {', '.join(str(x) for x in dp[:7])}, …")
    print(f"  e(m)  = {', '.join(str(x) for x in e[:8])}, …")
    print("  line              matches  controls")
    for line in ("4n + 1", "4n + 2"):
        name = "d'(n) for d(n)" if line == "4n + 1" else "d(n) for d'(n)"
        print(f"  Y_1({line})       {c[line, 'ok']:3d}/{c[line]:<3d}   {name}: {c[line, 'other']}")
    print(f"  Y_8(2m + 1)       {c['8', 'ok']:3d}/{c['8']:<3d}   16^m T_θ₃(i) for e(m): {c['8', 'θ₃']}; "
          f"2 for 2√2: {c['8', '2']}")


if __name__ == "__main__":
    main()
