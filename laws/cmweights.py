"""Law 49: (48) at every weight, at split p.

E, ψ, N, Ω⁺, Ω⁻, p and k = (p + 1)/2 are those of (48). For j ≥ 0 let Ω_j = Ω⁺ when j + (p − 1)/2 is even and
Ω_j = Ω⁻ when it is odd. With p split in the CM field,

    (49) V(k + j) = (k + j − 1)! π^(k+j−1) L(ψ^(p+2j), k + j) / Ω_j^(p+2j),
         W_j = j! π^j p^(j+1/2) L(ψ^(2j+1) ⊗ (·/p), j + 1) / Ω_j^(2j+1),
         V(k + j) ≡ (−1/p)^j a_p^(−2j) W_j                (mod p)

with a_p of E. Both sides are rational; j = 0 is (48). ψ^(2j+1) ⊗ (·/p) has weight 2j + 2 and level N p², and
(·/p) is the character of E^(p*). Both L-values are central.

The script takes the curves of (48) and the split p < --max, for j in --js, and takes both L-values from PARI's
lfun. It leaves out e = p + 2j or 2j + 1 that shares a factor with the number of units.

Controls, where p ∤ W_j: without (−1/p)^j, and with a_p^(2j) for a_p^(−2j).

usage: uv run --with numpy --with cypari2 python laws/cmweights.py [--max 60] [--js 1,2,3]
       [--twists 1,-4,8,-8,-3,5,-7] [--jobs 8]
"""
import argparse
import json
import math
import multiprocessing
from collections import Counter

from cmuniv import J, curves, psi_power, rational
from common import isprime, legendre


def lval(pari, E, N, e, s, p, twist, bits):
    """(L(ψ^e ⊗ (·/p)^twist, s) at the center, 0 when the root number is −1; feq)"""
    level = N * p * p if twist else N
    top = 4000
    while True:
        an = pari.ellan(E, top)
        ap = [0, 0] + [int(an[q - 1]) for q in range(2, top + 1)]
        a = psi_power(ap, top, e, N)
        if twist:
            a = [a[n] * legendre(n, p) for n in range(top + 1)]
        L = pari.lfuncreate([pari.vector(top, a[1:]), 0, [0, 1], e + 1, level, 1])
        need = int(pari.lfuncost(L, [s, 0, 0], precision=bits)[0])
        if need <= top:
            break
        top = need + 200
    feq = int(pari.lfuncheckfeq(L, precision=bits))
    if feq > -32:                                                       # root number −1
        L = pari.lfuncreate([pari.vector(top, a[1:]), 0, [0, 1], e + 1, level, -1])
        return pari(0), int(pari.lfuncheckfeq(L, precision=bits))
    return pari.lfun(L, s, precision=bits), feq


def job(arg):
    D, d, ainv, N, p, j = arg
    try:
        import cypari2
        pari = cypari2.Pari(sizemax=8 * 10**9)
        pari.default("nbthreads", 1)                                    # the pool runs one process per job
        units = 6 if D in (-3, -12, -27) else 4 if D in (-4, -16) else 2
        k = (p + 1) // 2
        kk, e = k + j, p + 2 * j
        if math.gcd(e, units) > 1 or math.gcd(2 * j + 1, units) > 1:
            return None
        digits = 100 + 8 * kk
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        E = pari(f"ellinit({ainv})")
        w = pari(f"my(E = ellinit({ainv})); [real(E.omega[1]), abs(imag(E.omega[2]))]")
        om = w[0] if ((p - 1) // 2 + j) % 2 == 0 else w[1]
        Pi = pari("Pi")
        lv, f1 = lval(pari, E, N, e, kk, p, False, bits)
        lw, f2 = lval(pari, E, N, 2 * j + 1, j + 1, p, True, bits)
        V = pari(math.factorial(kk - 1)) * Pi ** (kk - 1) * lv / om ** e
        W = pari(math.factorial(j)) * Pi ** j * pari(f"sqrt({p})") * p ** j * lw / om ** (2 * j + 1)
        res = []
        for z in (V, W):
            q = (0, 1) if z == 0 else rational(pari, z, digits, 6 * N)
            res.append(None if q is None or q[1] % p == 0 else q[0] * pow(q[1], -1, p) % p)
        return {"D": D, "d": d, "p": p, "j": j, "ap": int(pari.ellap(E, p)), "feq": max(f1, f2), "V": res,
                "Wzero": bool(lw == 0)}
    except Exception as ex:                                             # PARI errors do not unpickle in the pool
        return {"D": D, "d": d, "p": p, "j": j, "err": str(ex)[:200]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=60)
    ap.add_argument("--js", default="1,2,3")
    ap.add_argument("--twists", default="1,-4,8,-8,-3,5,-7")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--out")
    args = ap.parse_args()
    import cypari2
    pari = cypari2.Pari()
    js = [int(x) for x in args.js.split(",")]
    cs = curves(pari, [int(x) for x in args.twists.split(",")])
    jobs = [(D, d, ainv, N, p, j) for D, d, ainv, N in cs for p in range(5, args.max) for j in js
            if isprime(p) and N % p and legendre(D, p) == 1]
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
        D, p, j = r["D"], r["p"], r["j"]
        key = (j, D)
        c[key] += 1
        c["feq"] = max(c["feq"], r["feq"]) if "feq" in c else r["feq"]
        c[key, "badfeq"] += r["feq"] > -32
        v, w = r["V"]
        if v is None or w is None:
            c[key, "unread"] += 1
            continue
        c[key, "zero"] += r["Wzero"]
        c[key, "zeroV"] += r["Wzero"] and v == 0
        a = r["ap"] % p
        t = legendre(-1, p) ** j * pow(a, -2 * j, p)
        c[key, "ok"] += (v - t * w) % p == 0
        if w:
            c[key, "nz"] += 1
            c[key, "nosign"] += (v - pow(a, -2 * j, p) * w) % p == 0
            c[key, "apup"] += (v - legendre(-1, p) ** j * pow(a, 2 * j, p) * w) % p == 0
    print(f"(49) at split 5 ≤ p < {args.max}, j in {args.js}, twists {args.twists}; functional equations to "
          f"2^{c['feq']}; errors {len(err)}")
    print("  j  D      cases  (49)        p | V at W_j = 0   controls where p ∤ W_j: no (−1/p)^j   a_p^(2j)")
    for j in js:
        for D in J:
            key = (j, D)
            n = c[key]
            if n:
                m = n - c[key, "unread"]
                print(f"  {j}  {D:<5d} {n:5d}  {c[key, 'ok']:4d}/{m:<4d}   {c[key, 'zeroV']:4d}/{c[key, 'zero']:<4d}"
                      f"                   {c[key, 'nosign']:4d}/{c[key, 'nz']:<4d}"
                      f"     {c[key, 'apup']:4d}/{c[key, 'nz']:<4d}"
                      f"   unread {c[key, 'unread']}, bad feq {c[key, 'badfeq']}")
    for r in err[:10]:
        print("  error", r)


if __name__ == "__main__":
    main()
