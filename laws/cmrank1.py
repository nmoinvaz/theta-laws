"""Law 50: at inert p where E^(p*) has rank 1, V(k + 1) from the p-adic logarithm of a rational point.

E, ψ, N, Ω⁺, Ω⁻, p, p* and k = (p + 1)/2 are those of (48), with p inert in the CM field and E^(p*) of root
number −1. Ω = Ω⁺ and Ω' = Ω⁻ at p ≡ 1 mod 4, Ω = Ω⁻ and Ω' = Ω⁺ at p ≡ 3 mod 4: Ω is the period of (48),
Ω' the other one. c4 and c6 are those of a minimal model of E, and E^(p*) is y² = x³ − 27 c4 p*² x − 54 c6 p*³.
P is a point of infinite order on E^(p*)(Q), ĥ(P) its canonical height, as PARI's ellheight gives it, and
log_p(P) the p-adic logarithm of dx/2y at P. E_(p+1)(c4, c6) is the Eisenstein series of weight
p + 1 written in E_4 and E_6, at E_4 = c4 and E_6 = c6. Then

    (50) V(k + 1) = k! π^k L(ψ^(p+2), k + 1) / Ω'^(p+2),
         B = √p L'(E^(p*), 1) / (Ω ĥ(P)),
         V(k + 1) ≡ −(−1/p)/16 · (Ω/Ω')² · E_(p+1)(c4, c6)² · B · log_p(P)²      (mod p)

All factors but log_p(P) are rational, and the right side does not depend on P. Where p | log_p(P), and where
E^(p*) has analytic rank 3 and L'(E^(p*), 1) = 0, the right side is 0 mod p, and so is V(k + 1). At every
case checked, E_(p−1)(c4, c6) ≡ 0 mod p, as E is supersingular at p.

The script takes the curves of (48), the inert p < --max at which E^(p*) has root number −1, a point from
PARI's ellheegner, L(ψ^(p+2), k + 1) from PARI's lfun, and log_p from ellpadiclog at a multiple of P in the
kernel of reduction.

Controls: without E_(p+1)², without (Ω/Ω')², and with +(−1/p)/16.

usage: uv run --with numpy --with cypari2 python laws/cmrank1.py [--max 60] [--twists 1,-4,8,-8,-3,5,-7]
       [--jobs 8]
"""
import argparse
import json
import math
import multiprocessing
from collections import Counter
from fractions import Fraction

from cmuniv import J, curves, rational
from cmweights import lval
from common import isprime, legendre


def bernoulli(n):
    B = [Fraction(1)] + [Fraction(0)] * n
    for m in range(1, n + 1):
        B[m] = -sum(math.comb(m + 1, i) * B[i] for i in range(m)) / (m + 1)
    return B


def eisenstein(w, c4, c6):
    """E_w written in E_4 and E_6, at E_4 = c4 and E_6 = c6"""
    B = bernoulli(max(w, 6))
    mons = [(i, j) for j in range(w // 6 + 1) for i in range(w // 4 + 1) if 4 * i + 6 * j == w]
    n = len(mons)

    def series(k):
        f = -Fraction(2 * k) / B[k]
        return [Fraction(1)] + [f * sum(d ** (k - 1) for d in range(1, m + 1) if m % d == 0) for m in range(1, n)]

    def mul(a, b):
        return [sum(a[i] * b[m - i] for i in range(m + 1)) for m in range(n)]

    e4, e6 = series(4), series(6)
    cols = []
    for i, j in mons:
        s = [Fraction(1)] + [Fraction(0)] * (n - 1)
        for _ in range(i):
            s = mul(s, e4)
        for _ in range(j):
            s = mul(s, e6)
        cols.append(s)
    A = [[cols[c][r] for c in range(n)] + [series(w)[r]] for r in range(n)]
    for c in range(n):                                                  # q^0 … q^(n−1) fix the n coefficients
        piv = next(r for r in range(c, n) if A[r][c])
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return sum(A[r][n] / A[r][r] * Fraction(c4) ** mons[r][0] * Fraction(c6) ** mons[r][1] for r in range(n))


def job(arg):
    D, d, ainv, N, p = arg
    try:
        import cypari2
        pari = cypari2.Pari(sizemax=8 * 10**9)
        pari.default("nbthreads", 1)                                    # the pool runs one process per job
        k = (p + 1) // 2
        kk, e = k + 1, p + 2
        if math.gcd(e, 6 if D in (-3, -12, -27) else 4 if D in (-4, -16) else 2) > 1:
            return None
        pstar = p if p % 4 == 1 else -p
        E = pari(f"ellinit({ainv})")
        c4, c6 = int(E[9]), int(E[10])
        sh = [0, 0, 0, -27 * c4 * pstar ** 2, -54 * c6 * pstar ** 3]
        Et = pari(f"ellinit({sh})")
        if int(pari.ellrootno(Et)) != -1:
            return None
        digits = 100 + 8 * kk
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        w = pari(f"my(E = ellinit({ainv})); [real(E.omega[1]), abs(imag(E.omega[2]))]")
        om, om2 = (w[0], w[1]) if p % 4 == 1 else (w[1], w[0])
        lv, feq = lval(pari, E, N, e, kk, p, False, bits)
        V = pari(math.factorial(kk - 1)) * pari("Pi") ** (kk - 1) * lv / om2 ** e
        qv = (0, 1) if lv == 0 else rational(pari, V, digits, 6 * N)
        r = pari.bestappr((om / om2) ** 2, 10 ** 12)                   # (Ω/Ω')², rational
        pari.set_real_precision(80)
        out = {"D": D, "d": d, "p": p, "feq": feq, "V": None if qv is None else [str(qv[0]), str(qv[1])],
               "r": [int(pari.numerator(r)), int(pari.denominator(r))]}
        v = pari(f"ellminimalmodel(ellinit({sh}), &v); v")
        try:
            P = pari.ellchangepointinv(pari.ellheegner(pari.ellinit(pari.ellminimalmodel(Et))), v)
        except Exception as ex:
            if "analytic rank > 1" not in str(ex):
                raise
            out["rank3"] = True                                         # L'(E^(p*), 1) = 0: the right side is 0
            return out
        B = (pari(f"sqrt({p})") * pari.ellL1(Et, 1, precision=300)
             / (om * pari.ellheight(Et, P, precision=300)))                 # cypari2 needs the precision here
        qb = pari.bestappr(B, 10 ** 15)
        qb = (int(pari.numerator(qb)), int(pari.denominator(qb))) if pari.abs(B - qb) < pari(10) ** -45 else None
        m = p
        while True:                                                     # a multiple of P in the kernel of reduction
            Q = pari.ellmul(Et, P, m)
            if len(Q) == 2 and int(pari.valuation(Q[0], p)) < 0:
                break
            m += p
        lg = pari.ellpadiclog(Et, p, 10, Q) / m
        vl = int(pari.valuation(lg, p))
        ep = {s: eisenstein(s, c4, c6) for s in (p - 1, p + 1)}
        out.update({"B": None if qb is None else [str(qb[0]), str(qb[1])],
                    "vlog": vl, "log": int(pari.truncate(lg / pari(p) ** vl)) % p,
                    "E+": [str(ep[p + 1].numerator), str(ep[p + 1].denominator)],
                    "E-": [str(ep[p - 1].numerator), str(ep[p - 1].denominator)]})
        return out
    except Exception as ex:                                             # PARI errors do not unpickle in the pool
        return {"D": D, "d": d, "p": p, "err": str(ex)[:200]}


def residue(x, p):
    n, d = int(x[0]), int(x[1])
    return None if d % p == 0 else n * pow(d, -1, p) % p


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=60)
    ap.add_argument("--twists", default="1,-4,8,-8,-3,5,-7")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--out")
    args = ap.parse_args()
    import cypari2
    pari = cypari2.Pari()
    cs = curves(pari, [int(x) for x in args.twists.split(",")])
    jobs = [(D, d, ainv, N, p) for D, d, ainv, N in cs for p in range(5, args.max)
            if isprime(p) and N % p and legendre(D, p) == -1]
    jobs.sort(key=lambda t: -t[4] * math.log(t[3]))
    res = []
    with multiprocessing.get_context("spawn").Pool(args.jobs) as pool:
        for r in pool.imap_unordered(job, jobs, 1):
            if r is not None:
                res.append(r)
    if args.out:
        with open(args.out, "w") as f:
            json.dump(res, f)
    err = [r for r in res if "err" in r]
    c = Counter()
    for r in res:
        if "err" in r:
            continue
        D, p = r["D"], r["p"]
        c[D] += 1
        c["feq"] = max(c["feq"], r["feq"]) if "feq" in c else r["feq"]
        c[D, "badfeq"] += r["feq"] > -32
        if r["V"] is None or (not r.get("rank3") and r["B"] is None):
            c[D, "unread"] += 1
            continue
        if r.get("rank3") or r["vlog"] > 0:                             # the right side is 0 mod p
            c[D, "zero"] += 1
            c[D, "zeroV"] += residue(r["V"], p) == 0
            continue
        V, B, Ep, Em = (residue(r[x], p) for x in ("V", "B", "E+", "E-"))
        rr = residue(r["r"], p)
        if None in (V, B, Ep, Em) or r["vlog"] < 0:
            c[D, "nonunit"] += 1
            continue
        c[D, "Em0"] += Em == 0
        base = B * r["log"] ** 2 % p
        s = -legendre(-1, p) * pow(16, -1, p)
        c[D, "ok"] += (V - s * rr * Ep * Ep * base) % p == 0
        c[D, "noE"] += (V - s * rr * base) % p == 0
        c[D, "noR"] += (V - s * Ep * Ep * base) % p == 0
        c[D, "sign"] += (V + s * rr * Ep * Ep * base) % p == 0
    print(f"(50) at inert 5 ≤ p < {args.max}, twists {args.twists}, E^(p*) of root number −1; functional equations "
          f"to 2^{c['feq']}; errors {len(err)}")
    print("  D      cases  (50)       p | V at right side 0   E_(p−1) ≡ 0   controls: no E_(p+1)²   no (Ω/Ω')²"
          "   +(−1/p)/16")
    for D in J:
        n = c[D]
        if n:
            m = n - c[D, "unread"] - c[D, "nonunit"] - c[D, "zero"]
            print(f"  {D:<5d} {n:5d}  {c[D, 'ok']:4d}/{m:<4d}  {c[D, 'zeroV']:4d}/{c[D, 'zero']:<4d}"
                  f"             {c[D, 'Em0']:4d}/{m:<4d}"
                  f"               {c[D, 'noE']:4d}        {c[D, 'noR']:4d}         {c[D, 'sign']:4d}"
                  f"   unread {c[D, 'unread']}, not units {c[D, 'nonunit']}, bad feq {c[D, 'badfeq']}")
    for r in err[:10]:
        print("  error", r)


if __name__ == "__main__":
    main()
