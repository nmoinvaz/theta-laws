"""Law (187): the product of ℘'(P)² over the λ-division points of Gross's curve A(d), at d = 7, 11, 19, 43, 67, 163.

A(d) is the curve over Q with CM by O_K, K = Q(√−d), of conductor d² and minimal discriminant Δ = −d³, the minimal
twist of j(O_K). ℘ is the Weierstrass function of the period lattice of its minimal model, ℘ = x + b₂/12 and
℘' = 2y + a₁x + a₃, so ℘'² = 4℘³ − g₂℘ − g₃ and √Δ = d√−d. Its Grössencharakter is ψ((α)) = (2a/d) α for
α = (a + c√−d)/2. Let n be odd and squarefree with every prime split in K, λ = (a + c√−d)/2 primitive of norm n with
(2a/d) = 1, m = (n − 1)/2, and let the product run over the m classes of (E[λ] ∖ 0)/±, at the points Ωk/λ for the
lattice Ω O_K. Then

    (187) λ³ Π ℘'(P)² = s (d√−d)^m,   s = (d·ac/n)
          s = χ₋₄(x − y) at a = 2x, c = 2y;   s = −χ₋₄(a) at n ≡ 1, χ₋₄(c) at n ≡ 3 (mod 4) at a, c odd

The proof's inputs: a_p = a (2a/d) at the split p, which is ψ((λ)) = λ, and the closed form of (d·ac/n) at every
coprime (a, c) with n odd and (2a/d) = 1.

Controls: λ̄ for λ; s = 1; (d·ac/n) with (2a/d) = −1; a_p = −a (2a/d).

usage: uv run --with numpy --with cypari2 python laws/cm_division.py [--max 3000]
"""

import argparse
import math

import cypari2

from common import isprime

J = {7: -3375, 11: -32768, 19: -884736, 43: -884736000, 67: -147197952000, 163: -262537412640768000}


def chi4(t):
    return 0 if t % 2 == 0 else (1 if t % 4 == 1 else -1)


def squarefree(n):
    return all(n % (q * q) for q in range(3, math.isqrt(n) + 1, 2))


def closed(a, c, d):
    """the closed form of (d·ac/n)"""
    if a % 2 == 0:
        return chi4(a // 2 - c // 2)
    n = (a * a + d * c * c) // 4
    return -chi4(a) if n % 4 == 1 else chi4(c)


def moduli(top, d):
    """odd squarefree n < top with every prime split in Q(√−d), and whether n is prime"""
    for n in range(3, top, 2):
        if not squarefree(n):
            continue
        fs = [q for q in range(3, n + 1, 2) if n % q == 0 and isprime(q)]
        if all(q != d and pow(-d % q, (q - 1) // 2, q) == 1 for q in fs):
            yield n, len(fs) == 1


def lams(pari, n, d, sign=1):
    """the primitive (a + c√−d)/2 of norm n with (2a/d) = sign"""
    out = []
    for c in range(-2 * math.isqrt(n // d) - 2, 2 * math.isqrt(n // d) + 3):
        r = 4 * n - d * c * c
        if c == 0 or r < 0:
            continue
        a = math.isqrt(r)
        if a * a != r:
            continue
        for aa in {a, -a}:
            g = math.gcd(aa, c)
            if (g == 1 or (g == 2 and math.gcd(aa // 2, c // 2) == 1)) and int(pari.kronecker(2 * aa, d)) == sign:
                out.append((aa, c))
    return out


def setup(pari, d):
    """A(d), its discriminant, and Ω with lattice Ω O_K"""
    e0 = pari.ellinit(pari.ellfromj(J[d]))
    t = int(pari.ellminimaltwist(e0))
    e = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(e0, t)) if t != 1 else e0))
    pari(f"E = ellinit({[int(x) for x in e[:5]]}); r = sqrt(-{d}); th = (1 + r)/2")
    pari("w = E.omega; t = w[1]/w[2]; M = [1, 0; 0, 1]")
    pari("for(i = 1, 200, k = round(real(t)); t -= k; M = [1, -k; 0, 1]*M; "
         "if(abs(t) < 1 - 1e-30, t = -1/t; M = [0, -1; 1, 0]*M, break))")
    pari("Om = M[2,1]*w[1] + M[2,2]*w[2]; v1 = M[1,1]*w[1] + M[1,2]*w[2]")
    dev = min(abs(complex(pari("v1/Om - th"))), abs(complex(pari("v1/Om - th + 1"))))
    return e, int(pari("E.disc")), int(pari("ellglobalred(E)[1]")), dev


def ok(pari, lhs, rhs):
    return bool(pari(f"q = {rhs}; abs({lhs} - q) < 1e-40 * abs(q)"))


def inputs(pari, e, d, top_p, top_ac):
    """a_p = a (2a/d), and (d·ac/n) in closed form"""
    rows = good = neg = 0
    for p in range(3, top_p):
        if not isprime(p) or p == d or pow(-d % p, (p - 1) // 2, p) != 1:
            continue
        (a, _), = [(a, c) for a, c in lams(pari, p, d) if c > 0]
        ap = int(pari.ellap(e, p))
        rows += 1
        good += ap == a
        neg += ap == -a
    pairs = sym = ctl_n = ctl = 0
    for c in range(-top_ac, top_ac + 1):
        for a in range(-2 * top_ac, 2 * top_ac + 1):
            if c == 0 or (a - c) % 2 or (a * a + d * c * c) % 8 != 4:
                continue
            g = math.gcd(a, c)
            if not (g == 1 or (g == 2 and math.gcd(a // 2, c // 2) == 1)) or a % d == 0:
                continue
            n = (a * a + d * c * c) // 4
            j = int(pari.kronecker(d * a * c, n))
            if int(pari.kronecker(2 * a, d)) == 1:
                pairs += 1
                sym += j == closed(a, c, d)
            else:
                ctl_n += 1
                ctl += j == closed(a, c, d)
    return rows, good, neg, pairs, sym, ctl_n, ctl


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10**9, silent=True)
    pari.set_real_precision(80)
    for d in J:
        e, disc, cond, dev = setup(pari, d)
        t = {k: 0 for k in ("rows", "law", "closed", "conj", "one", "one_n")}
        nums = {True: 0, False: 0}
        for n, prime in moduli(args.max, d):
            nums[prime] += 1
            m = (n - 1) // 2
            for a, c in lams(pari, n, d):
                s = int(pari.kronecker(d * a * c, n))
                pari(f"l = ({a} + ({c})*r)/2; lb = conj(l); "
                     f"Y = prod(k = 1, {m}, P = ellztopoint(E, Om*k/l); (2*P[2] + E.a1*P[1] + E.a3)^2)")
                t["rows"] += 1
                t["law"] += ok(pari, "l^3*Y", f"({s})*({d}*r)^{m}")
                t["closed"] += s == closed(a, c, d)
                t["conj"] += ok(pari, "lb^3*Y", f"({s})*({d}*r)^{m}")
                if s == -1:
                    t["one_n"] += 1
                    t["one"] += ok(pari, "l^3*Y", f"({d}*r)^{m}")
        print(f"d = {d}: A(d) = {[int(x) for x in e[:5]]}, conductor {cond}, Δ = {disc}; lattice Ω O_K to {dev:.0e}")
        print(f"  {nums[True]} prime and {nums[False]} composite n below {args.max:,}, {t['rows']} (n, λ): "
              f"λ³ Π ℘'(P)² = (d·ac/n)(d√−d)^m at {t['law']}, the closed form at {t['closed']}; "
              f"controls λ̄ {t['conj']}, s = 1 {t['one']} of the {t['one_n']} where s = −1")
        rows, good, neg, pairs, sym, ctl_n, ctl = inputs(pari, e, d, 20000, 60)
        print(f"  a_p = a (2a/d) at {good} of {rows} split primes below 20,000, control −a {neg}; closed form of "
              f"(d·ac/n) at {sym} of {pairs} coprime (a, c), control (2a/d) = −1 {ctl} of {ctl_n}")


if __name__ == "__main__":
    main()
