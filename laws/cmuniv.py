"""Law 48: for every CM elliptic curve E over Q, L(E^(p*), 1) mod p from the central value of ψ^p.

ψ is the Hecke character of E, Ω⁺ and Ω⁻ are the real and imaginary periods of E, p ∤ 6N is prime,
p* = (−1)^((p−1)/2) p and k = (p + 1)/2. With Ω = Ω⁺ at p ≡ 1 and Ω = Ω⁻ at p ≡ 3 mod 4,

    (48) V(k) = (k − 1)! π^(k−1) L(ψ^(2k−1), k) / Ω^(2k−1),   W = √p L(E^(p*), 1) / Ω,
         V(k) ≡ W                                       (mod p)
    (18) V(K) ≡ (−1/p) ρ^(p−1) W                       (mod p²), p split in the CM field
         V(K) ≡ 0                                       (mod p²), p inert,   K − 1 = p (k − 1)

with ρ the unit root of x² − a_p x + p. All sides are rational. ψ^e has weight e + 1 and the level N of E when
e is prime to the number of units; its coefficients at a good prime q are α^e + ᾱ^e, with α ᾱ = q and
α + ᾱ = a_q(E), at split and inert q alike, and 0 at q | N. A rational factor in Ω changes both sides by the
same factor mod p, by Fermat, so (48) does not depend on the model of E. At every inert p over Q(√−3),
3 | 2K − 1, and the conductor of ψ^(2K−1) drops; the script leaves those out of the lift.

The script takes the curves with CM by each of the 13 orders of class number 1, by their j-invariants, and
their twists by d in --twists, keeps the p at which E^(p*) has root number 1, and takes L(ψ^e, k) from PARI's
lfun: (48) at p < --max, and the lift at p < --lift for the twists in --lift-twists.

Controls: in (48), Ω⁺ at p ≡ 3 mod 4, 2π for π, and without (k − 1)!; in the lift, without ρ.

usage: uv run --with numpy --with cypari2 python laws/cmuniv.py [--max 100] [--twists 1,-4,8,-8,-3,5,-7]
       [--lift 24] [--lift-twists 1,-4,8,-8] [--jobs 8]
"""
import argparse
import json
import math
import multiprocessing
from collections import Counter

from common import isprime, legendre

J = {-3: 0, -4: 1728, -7: -3375, -8: 8000, -11: -32768, -12: 54000, -16: 287496, -19: -884736,
     -27: -12288000, -28: 16581375, -43: -884736000, -67: -147197952000, -163: -262537412640768000}


def curves(pari, twists):
    """(D, d, a-invariants) for the twist by d of the curve with CM by the order of discriminant D and the
    smallest conductor among its quadratic twists"""
    out = []
    for D, j in J.items():
        e0 = pari.ellinit(pari.ellfromj(j))
        base = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(e0, pari.ellminimaltwist(e0)))))
        for d in twists:
            e = base if d == 1 else pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(base, d))))
            out.append((D, d, [int(c) for c in e[:5]], int(pari.ellglobalred(e)[0])))
    return out


def psi_power(ap, top, e, N):
    """a_n of ψ^e for n ≤ top, from a_q of E at the primes q ≤ top"""
    a = [0] * (top + 1)
    a[1] = 1
    spf = list(range(top + 1))
    for q in range(2, math.isqrt(top) + 1):
        if spf[q] == q:
            for m in range(q * q, top + 1, q):
                if spf[m] == m:
                    spf[m] = q
    pw = {}
    for q in range(2, top + 1):
        if spf[q] != q:
            continue
        if N % q == 0:
            pw[q] = [1] + [0] * 60
            continue
        t0, t1 = 2, ap[q]                                           # α^n + ᾱ^n
        for _ in range(e - 1):
            t0, t1 = t1, ap[q] * t1 - q * t0
        A, B = t1, q ** e
        c = [1, A]
        while q ** len(c) <= top:
            c.append(A * c[-1] - B * c[-2])
        pw[q] = c
    for n in range(2, top + 1):
        q, m, j = spf[n], n, 0
        while m % q == 0:
            m //= q
            j += 1
        a[n] = a[m] * pw[q][j]
    return a


def rational(pari, z, digits, m):
    """(numerator, denominator) of z, known to digits significant digits, with a denominator built from the
    primes of m; None if there is none"""
    size = max(0, int(pari.log(pari.abs(z) + 1) / pari.log(10)))
    acc = digits - size                                                 # digits after the point
    if acc < 40:
        return None
    q = pari.bestappr(z, pari(10) ** ((acc - 20) // 2))
    if pari.abs(z - q) > pari(10) ** (-(acc - 15)):
        return None
    num, den = int(pari.numerator(q)), int(pari.denominator(q))
    r = 2
    while m > 1:
        if m % r == 0:
            while m % r == 0:
                m //= r
            while den % r == 0:
                den //= r
        r += 1
    return (num, int(pari.denominator(q))) if den == 1 else None


def job(arg):
    """(48) at weight p + 1, or its lift at weight 2K, for one curve and one prime"""
    D, d, ainv, N, p, lift = arg
    try:
        import cypari2
        pari = cypari2.Pari(sizemax=16 * 10**9)
        pari.default("nbthreads", 1)                                    # the pool runs one process per job
        k = (p + 1) // 2
        kk = p * (k - 1) + 1 if lift else k
        e = 2 * kk - 1
        mod = p * p if lift else p
        digits = 100 + 8 * kk
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        E = pari(f"ellinit({ainv})")
        w = pari(f"my(E = ellinit({ainv})); [real(E.omega[1]), abs(imag(E.omega[2]))]")
        om = w[0] if p % 4 == 1 else w[1]
        pstar = p if p % 4 == 1 else -p
        Et = pari(f"ellinit(elltwist(ellinit({ainv}), {pstar}))")
        if int(pari.ellrootno(Et)) == -1:
            return None
        out = {"D": D, "d": d, "N": N, "p": p, "lift": lift, "ap": int(pari.ellap(E, p))}
        if math.gcd(e, 6 if D in (-3, -12, -27) else 4 if D in (-4, -16) else 2) > 1:
            out["skip"] = True
            return out
        W = pari(f"sqrt({p})") * pari.lfun(Et, 1, precision=bits) / om
        top = 4000
        while True:
            ap = [0] * (top + 1)
            an = pari.ellan(E, top)
            for q in range(2, top + 1):
                ap[q] = int(an[q - 1])
            a = psi_power(ap, top, e, N)
            L = pari.lfuncreate([pari.vector(top, a[1:]), 0, [0, 1], e + 1, N, 1])
            need = int(pari.lfuncost(L, [kk, 0, 0], precision=bits)[0])
            if need <= top:
                break
            top = need + 200
        feq, root = int(pari.lfuncheckfeq(L, precision=bits)), 1
        if feq > -32:                                                   # root number −1: L(ψ^e, kk) = 0
            L = pari.lfuncreate([pari.vector(top, a[1:]), 0, [0, 1], e + 1, N, -1])
            feq, root = int(pari.lfuncheckfeq(L, precision=bits)), -1
        val = pari.lfun(L, kk, precision=bits) if root == 1 else pari(0)
        V = pari(math.factorial(kk - 1)) * pari("Pi") ** (kk - 1) * val / om ** e
        out.update(feq=feq, root=root)
        res = []
        for z in (V, W):
            q = (0, 1) if z == 0 else rational(pari, z, digits, 6 * N)
            res.append(None if q is None or q[1] % p == 0 else q[0] * pow(q[1], -1, mod) % mod)
        out["V"] = res
        c = pari.bestappr((w[1] / w[0]) ** 2, 10 ** 12)                  # (Ω⁻/Ω⁺)², rational
        out["c"] = [int(pari.numerator(c)), int(pari.denominator(c))]
        out["Wzero"] = bool(pari.abs(W) < pari(10) ** (-20))
        return out
    except Exception as ex:                                             # PARI errors do not unpickle in the pool
        return {"D": D, "d": d, "p": p, "lift": lift, "err": str(ex)[:200]}


def unit_root(ap, p):
    """the root of x² − a_p x + p mod p² that is a unit"""
    P2 = p * p
    r = next(x for x in range(1, p) if (x * x - ap * x + p) % p == 0)
    for _ in range(2):
        r = (r - (r * r - ap * r + p) * pow(2 * r - ap, -1, P2)) % P2
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100)
    ap.add_argument("--twists", default="1,-4,8,-8,-3,5,-7")
    ap.add_argument("--lift", type=int, default=24)
    ap.add_argument("--lift-twists", default="1,-4,8,-8")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--out")
    args = ap.parse_args()
    import cypari2
    pari = cypari2.Pari()
    cs = curves(pari, [int(x) for x in args.twists.split(",")])
    lt = {int(x) for x in args.lift_twists.split(",")}
    jobs = [(D, d, ainv, N, p, False) for D, d, ainv, N in cs for p in range(5, args.max) if isprime(p) and N % p]
    jobs += [(D, d, ainv, N, p, True) for D, d, ainv, N in cs if d in lt
             for p in range(5, args.lift) if isprime(p) and N % p]
    jobs.sort(key=lambda j: -(j[4] ** 2 if j[5] else j[4]) * math.log(j[3]))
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
        kind = "split" if legendre(D, p) == 1 else "inert"
        key = ("lift" if r["lift"] else "48", D, kind)
        c[key] += 1
        if r.get("skip"):
            c[key, "skip"] += 1
            continue
        c["feq"] = max(c["feq"], r["feq"]) if "feq" in c else r["feq"]
        c[key, "badfeq"] += r["feq"] > -32
        v, w = r["V"]
        c[key, "unread"] += v is None or w is None
        if v is None or w is None:
            continue
        c[key, "zero"] += r["Wzero"]
        if r["lift"]:
            P2 = p * p
            if kind == "split":
                t = legendre(-1, p) * pow(unit_root(r["ap"], p), p - 1, P2)
                c[key, "ok"] += (v - t * w) % P2 == 0
                c[key, "norho"] += (v - legendre(-1, p) * w) % P2 == 0
            else:
                c[key, "ok"] += v == 0
            continue
        k = (p + 1) // 2
        c[key, "3"] += p % 4 == 3
        c[key, "ok"] += v == w
        c[key, "zeroV"] += r["Wzero"] and v == 0
        if p % 4 == 3:
            c[key, "Vplus"] += v * legendre(r["c"][0] * r["c"][1], p) % p == w
        c[key, "V2pi"] += v * pow(2, k - 1, p) % p == w
        c[key, "Vnofact"] += v * pow(math.factorial(k - 1), -1, p) % p == w
    print(f"(48) at 5 ≤ p < {args.max}, twists {args.twists}, E^(p*) of root number 1; lift at p < {args.lift}, "
          f"twists {args.lift_twists}; functional equations to 2^{c['feq']}; errors {len(err)}")
    print("  D     p      cases  (48)        p | V at W = 0   controls: Ω⁺ at p ≡ 3 (4)    2π  no (k − 1)!")
    for D in J:
        for kind in ("split", "inert"):
            key = ("48", D, kind)
            n = c[key]
            if n:
                print(f"  {D:<5d} {kind:6s} {n:5d}  {c[key, 'ok']:4d}/{n:<4d}  "
                      f"{c[key, 'zeroV']:4d}/{c[key, 'zero']:<4d}        {c[key, 'Vplus']:4d}/{c[key, '3']:<4d}"
                      f"        {c[key, 'V2pi']:4d}  {c[key, 'Vnofact']:4d}"
                      f"   unread {c[key, 'unread']}, bad feq {c[key, 'badfeq']}")
    print("  lift mod p²: D  p      cases  holds      W = 0   control: no ρ   left out (3 | 2K − 1)")
    for D in J:
        for kind in ("split", "inert"):
            key = ("lift", D, kind)
            n = c[key] - c[key, "skip"]
            if c[key]:
                print(f"             {D:<5d} {kind:6s} {n:4d}  {c[key, 'ok']:4d}/{n:<4d}  {c[key, 'zero']:4d}"
                      f"      {c[key, 'norho'] if kind == 'split' else '':>4}            {c[key, 'skip']:4d}"
                      f"   unread {c[key, 'unread']}, bad feq {c[key, 'badfeq']}")
    for r in err[:10]:
        print("  error", r)


if __name__ == "__main__":
    main()
