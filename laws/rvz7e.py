"""Law 44: RVZ's square roots for the twists of ψ by (−4/·) and (−8/·) over Q(√−7), from η³ at (3 + √−7)/4 and √−7.

ψ, Ω and the normalization are those of (41): with k = 2m + 2 and T_η³(z₀) at index m as in taylor.py, of weight 3/2,

    Z₄(m) = (8√−7)^m T_η³((3 + √−7)/4),   Z₈(m) = (128√7)^m T_η³(√−7),

integers: 1, −3, −55, … and 1, 27, 25, 14301, … Then

    (44) L(ψ^(2k−1) ⊗ (−4/·), k) = (2π/√7)^k Ω^(2k−1) / (k − 1)! · √7  · Z₄(m)² / (4 · 16^m)
         L(ψ^(2k−1) ⊗ (−8/·), k) = (2π/√7)^k Ω^(2k−1) / (k − 1)! · √14 · Z₈(m)² / (16 · 64^m)

At odd k both have root number −1. At √−7, θ₂⁴/θ₃⁴ = 1/2 − 3√7/16 and E₂*/θ₃⁴ = 27√7/112, as in (41); at (3 + √−7)/4
they are 1/2 + 3√−7/2 and 3√−7/7.

The script computes Z₄, Z₈ exactly and the L-values by PARI at every even k ≤ --kmax, and checks each line to
the digits of PARI's value. It checks that the functional equation holds with root number −1 at the odd k, and
for the twists by 1 and (8/·) of RVZ and (41) at the even k.

Controls: θ₃³ for η³ at the same point; the sequence of the other line.

usage: uv run --with numpy --with mpmath --with cypari2 python laws/rvz7e.py [--kmax 160] [--jobs 4]
"""

import argparse
import multiprocessing
from collections import Counter
from fractions import Fraction

from rvz7d import X7, E7, Quad
from taylor import exact

COND = {"-4": 784, "-8": 3136, "1": 49, "8": 3136}
X34 = (Fraction(1, 2), Fraction(3, 2))                                  # θ₂⁴/θ₃⁴ at (3 + √−7)/4, in Q(√−7)
E34 = (Fraction(0), Fraction(3, 7))
SQ = {"-4": 7, "-8": 14}


def scaled(top, d, x0, e0, lin, c):
    """c^m T_m for m ≤ top, at a point with values in Q(√d), for a form of weight 3/2"""
    xs = Quad(d, *x0)
    out = []
    for m, t in enumerate(exact(top, xs, 1 + xs * -1, Quad(d, *e0), lin, Fraction(3, 2))):
        for _ in range(m):
            t = t * c
        assert t.b == 0
        out.append(t.a)
    return out


def central(job):
    """L(ψ^(2k−1) ⊗ χ, k) over the factor of (44) and √7 or √14, as a decimal string, its digits, and the feq check"""
    k, chi = job
    try:
        from hecke import central as lval, pari
        digits = 60 + 3 * k
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        root = 1 if k % 2 == 0 and chi in SQ else -1
        L, feq = lval(7, k, chi, COND[chi], bits, root=root)
        if root == -1:
            return k, chi, "0", digits, int(feq)
        base = pari(f"(2*Pi/sqrt(7))^{k}*(gamma(1/7)*gamma(2/7)*gamma(4/7)/(4*Pi^2))^{2 * k - 1}/({k}-1)!"
                    f"*sqrt({SQ[chi]})")
        return k, chi, str(L / base), digits, int(feq)
    except Exception as e:                                              # PARI errors do not unpickle in the pool
        return k, chi, str(e), 0, 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=160)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = (args.kmax - 2) // 2
    w4 = scaled(top, -7, X34, E34, (0, 0), Quad(-7, 0, 8))
    w8 = scaled(top, 7, X7, E7, (0, 0), Quad(7, 0, 128))
    c4 = scaled(top, -7, X34, E34, (3, -3), Quad(-7, 0, 8))              # θ₃³, ϑ log θ₃³ = (3X − 3Y)/24
    c8 = scaled(top, 7, X7, E7, (3, -3), Quad(7, 0, 128))
    assert all(x.denominator == 1 for x in w4 + w8)
    side = {"-4": lambda m, w: w[m] ** 2 / (4 * 16 ** m), "-8": lambda m, w: w[m] ** 2 / (16 * 64 ** m)}
    seq = {"-4": (w4, c4, w8), "-8": (w8, c8, w4)}
    jobs = [(k, chi) for k in range(1, args.kmax + 1) for chi in SQ] + [(k, chi) for k in range(2, args.kmax + 1, 2)
                                                                       for chi in ("1", "8")]
    jobs.sort(key=lambda j: -j[0])
    with multiprocessing.Pool(args.jobs) as pool:
        res = list(pool.imap_unordered(central, jobs))
    bad = [r for r in res if not r[3]]
    assert not bad, bad[:3]
    import mpmath as mp
    c = Counter()
    feq = max(r[4] for r in res)
    worst = -float("inf")
    for k, chi, x, digits, _ in res:
        if chi not in SQ:
            c["even"] += 1
            continue
        if k % 2:
            c[chi, "zero"] += 1
            continue
        mp.mp.dps = digits
        x, m = mp.mpf(x), (k - 2) // 2
        mine, cube, other = seq[chi]

        def err(q):
            q = mp.mpf(q.numerator) / q.denominator
            return abs(x - q) / abs(q) if q else mp.inf

        c[chi] += 1
        e = err(side[chi](m, mine))
        worst = max(worst, float(mp.log10(e)) if e else -digits)
        c[chi, "ok"] += e < mp.mpf(10) ** (20 - digits)
        c[chi, "θ₃³"] += err(side[chi](m, cube)) < mp.mpf(10) ** (20 - digits)
        c[chi, "other"] += err(side[chi](m, other)) < mp.mpf(10) ** (20 - digits)
    print(f"(44) at k ≤ {args.kmax}; functional equations to 2^{feq}, with root number −1 at the {c['-4', 'zero']} "
          f"odd k, and for the twists by 1 and (8/·) at the {c['even'] // 2} even k; worst relative error "
          f"10^{worst:.0f}")
    print(f"  Z₄(m) = {', '.join(str(x) for x in w4[:7])}, …")
    print(f"  Z₈(m) = {', '.join(str(x) for x in w8[:7])}, …")
    print("  line                    even k   matches  controls: θ₃³ for η³  the other sequence")
    for chi, label in (("-4", "ψ^(2k−1) ⊗ (−4/·)"), ("-8", "ψ^(2k−1) ⊗ (−8/·)")):
        print(f"  {label:22s}  {c[chi]:6d}   {c[chi, 'ok']:3d}/{c[chi]:<3d}   {c[chi, 'θ₃³']:17d}  "
              f"{c[chi, 'other']:18d}")


if __name__ == "__main__":
    main()
