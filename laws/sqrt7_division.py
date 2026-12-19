"""Law (186): products of the λ-division values of y² = x³ − 35x − 98 over Q(√−7), at its three 2-torsion points.

E is y² = x³ − 35x − 98 = (x − 7)(x² + 7x + 14), of conductor 49 with CM by O_K, K = Q(√−7), θ = (1 + √−7)/2. Its
period lattice is Ω O_K with Ω = ω₂θ/2, and its 2-torsion is (7, 0), (e, 0) and (ē, 0) with e = (−7 + √−7)/2 = √−7 θ.
Let n be odd and squarefree with every prime split in K, and λ = x + y√−7 primitive of norm n with (x/7) = 1, so that
λ ≡ □ mod √−7 as for the Grössencharakter of E. E[λ] = Ω λ⁻¹ O_K/Ω O_K is cyclic of order n. Let m = (n − 1)/2 and let
the products run over the m classes of (E[λ] ∖ 0)/±, at the points Ωk/λ, k = 1, …, m. Then

    (186) λ Π (x(P) − 7) = χ₋₄(x + y)·(4√−7)^m
          λ Π (x(P) − e) = χ₋₄(x + y)·(θ̄²√−7)^m
          λ Π (x(P) − ē) = χ₋₄(x + y)·(θ²√−7)^m

As 4 = θ²θ̄², the factor 4 at the rational point splits into θ̄² and θ² at the other two.

The proof's inputs: a_p = 2x at the primes p = x² + 7y² with (x/7) = 1, which is ψ((λ)) = λ, and the Jacobi
symbol (xy/n) = χ₋₄(x + y) at every coprime (x, y) with n odd and (x/7) = 1.

Controls: λ̄ for λ; no χ₋₄(x + y); θ² and θ̄² swapped; −2x for 2x; (x/7) = −1 in the symbol.

usage: uv run --with numpy --with cypari2 python laws/sqrt7_division.py [--max 5000]
"""

import argparse
import math

import cypari2

from common import isprime


def chi4(t):
    return 1 if t % 4 == 1 else -1


def squarefree(n):
    return all(n % (q * q) for q in range(3, math.isqrt(n) + 1, 2))


def moduli(top):
    """odd squarefree n < top with every prime split in Q(√−7), and whether n is prime"""
    for n in range(3, top, 2):
        if not squarefree(n):
            continue
        fs = [q for q in range(3, n + 1, 2) if n % q == 0 and isprime(q)]
        if all(q % 7 in (1, 2, 4) for q in fs):
            yield n, len(fs) == 1


def lams(n):
    """the primitive x + y√−7 of norm n with (x/7) = 1"""
    out = []
    for y in range(-math.isqrt(n // 7), math.isqrt(n // 7) + 1):
        r = n - 7 * y * y
        x = math.isqrt(r)
        if x * x == r:
            for xx in {x, -x}:
                if xx % 7 in (1, 2, 4) and math.gcd(xx, y) == 1:
                    out.append((xx, y))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=5000)
    args = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10**9, silent=True)
    pari.set_real_precision(60)
    pari("E = ellinit([0, 0, 0, -35, -98]); r7 = sqrt(-7); th = (1 + r7)/2; thb = conj(th); Om = E.omega[2]*th/2")
    pari("e = (-7 + r7)/2; eb = conj(e)")
    lat = pari("abs(E.omega[1]/Om - 1) + abs(E.omega[2]/Om - (1 - th))")

    def ok(lhs, rhs):
        """lhs = rhs to 40 digits"""
        return bool(pari(f"r = {rhs}; abs({lhs} - r) < 1e-40 * abs(r)"))

    keys = ["rows", "r0", "r1", "r2", "conj", "one", "one_n", "swap"]
    tot = {kind: dict.fromkeys(keys, 0) for kind in ("prime", "composite")}
    nums = {"prime": 0, "composite": 0}
    for n, prime in moduli(args.max):
        kind = "prime" if prime else "composite"
        nums[kind] += 1
        m = (n - 1) // 2
        for x, y in lams(n):
            s = chi4(x + y)
            pari(f"l = ({x}) + ({y})*r7; lb = conj(l); X = vector({m}, k, ellztopoint(E, Om*k/l)[1])")
            pari("R0 = prod(k = 1, #X, X[k] - 7); R1 = prod(k = 1, #X, X[k] - e); R2 = prod(k = 1, #X, X[k] - eb)")
            t = tot[kind]
            t["rows"] += 1
            t["r0"] += ok("l*R0", f"({s})*(4*r7)^{m}")
            t["r1"] += ok("l*R1", f"({s})*(thb^2*r7)^{m}")
            t["r2"] += ok("l*R2", f"({s})*(th^2*r7)^{m}")
            t["conj"] += ok("lb*R0", f"({s})*(4*r7)^{m}")
            if s == -1:
                t["one_n"] += 1
                t["one"] += ok("l*R0", f"(4*r7)^{m}")
            t["swap"] += ok("l*R1", f"({s})*(th^2*r7)^{m}")
    print(f"# E = y² = x³ − 35x − 98; period lattice Ω O_K, Ω = ω₂θ/2, to {abs(complex(lat)):.0e}")
    for kind in ("prime", "composite"):
        t = tot[kind]
        print(f"{nums[kind]} {kind} n below {args.max:,}, {t['rows']} (n, λ)")
        print(f"  λ Π (x(P) − 7) = χ₋₄(x + y)(4√−7)^m at {t['r0']} of {t['rows']}")
        print(f"  λ Π (x(P) − e) = χ₋₄(x + y)(θ̄²√−7)^m at {t['r1']} of {t['rows']}")
        print(f"  λ Π (x(P) − ē) = χ₋₄(x + y)(θ²√−7)^m at {t['r2']} of {t['rows']}")
        print(f"  controls: λ̄ for λ {t['conj']}, no χ₋₄(x + y) {t['one']} of the {t['one_n']} where it is −1, "
              f"θ² for θ̄² {t['swap']}")
    inputs(pari, 20000, 150)


def inputs(pari, top_p, top_xy):
    """a_p = 2x at (x/7) = 1, and (xy/n) = χ₋₄(x + y)"""
    E = pari("E")
    rows = good = neg = 0
    for p in range(3, top_p):
        if not isprime(p) or p % 7 not in (1, 2, 4):
            continue
        (x, _), = [(x, y) for x, y in lams(p) if y > 0]
        ap = int(pari.ellap(E, p))
        rows += 1
        good += ap == 2 * x
        neg += ap == -2 * x
    print(f"ψ((λ)) = λ: a_p = 2x at {good} of {rows} primes below {top_p:,}; control −2x {neg}")
    pairs = sym = sym_ctl = ctl = 0
    for x in range(-top_xy, top_xy + 1):
        for y in range(-top_xy, top_xy + 1):
            n = x * x + 7 * y * y
            if y == 0 or n % 2 == 0 or math.gcd(x, y) != 1:
                continue
            j = int(pari.kronecker(x * y, n))
            if x % 7 in (1, 2, 4):
                pairs += 1
                sym += j == chi4(x + y)
            elif x % 7:
                ctl += 1
                sym_ctl += j == chi4(x + y)
    print(f"(xy/n) = χ₋₄(x + y) at {sym} of {pairs} coprime (x, y), |x|, |y| ≤ {top_xy}; control (x/7) = −1 "
          f"{sym_ctl} of {ctl}")


if __name__ == "__main__":
    main()
