"""Law 41: RVZ's square roots for the twist of ψ by (8/·), from θ₃ at √−7; and the sign of (38).

ψ, Ω and (k − 1)! are as in (17), and T_m(θ₃) = ∂^m θ₃(√−7)/(θ₃(√−7)^(4m+1)), with ∂ the non-holomorphic derivative
on weight 1/2, as in taylor.py. At √−7, θ₂⁴/θ₃⁴ = 1/2 − 3√7/16 and E₂*/θ₃⁴ = 27√7/112. Let

    C(2m + 1) = (16√7)^m · T_m(θ₃),   so 8^m C(2m + 1) = 1, −5, 89, −573, 204785, 5902155, … are integers.

Then for every odd k = 2m + 1

    (41) L(ψ^(2k−1) ⊗ (8/·), k) = (2π/√7)^k · Ω^(2k−1) / (√2 · (k − 1)!) · C(k)²

and (38) holds with its sign: for p ≡ 1 mod 4 and m = (p − 1)/4,

         S(χ)(r) B₂(p) ≡ ε C(2m + 1)   (mod p),   ε = 1 at p ≡ 1, 5 mod 16,  ε = −1 at p ≡ 9, 13 mod 16

    (18) S(χ)(r̃) B₂(p) ≡ ε ρ₇^(−(p−1)/2) C(2pm + 1)   (mod p²),  (p/7) = 1

with r̃ and ρ₇ as in the lift of (17) in rvz7.py. At (p/7) = −1, p divides C(2pm + 1).

The script computes C(k) exactly and L(ψ^(2k−1) ⊗ (8/·), k) by PARI, as in rvz7c.py, at every odd k ≤ --kmax. It
checks the signed (38) with T_m(θ₃) mod p, from taylor_quad() over F_p[√7], at every prime p ≡ 1 mod 4 below --max,
at the first χ, with B₂(p) from (37), and its lift with T_pm(θ₃) mod p² at every such p below --lift.

Controls: in (41), θ₄ and θ₂ for θ₃, and the point z₇ = (1 + √−7)/2 of (17) for √−7; in (38), ε = 1 throughout,
and (−2)^m, the factor of (17), for ε; in the lift, the residue ±1 for ρ₇^((p−1)/2).

usage: uv run --with numpy --with mpmath --with cypari2 python laws/rvz7d.py [--kmax 161] [--max 20000] [--lift 600]
       [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter
from fractions import Fraction

from common import isprime, legendre
from hexrv import primary
from taylor import exact, taylor_quad

X7, E7 = (Fraction(1, 2), Fraction(-3, 16)), (Fraction(0), Fraction(27, 112))   # θ₂⁴/θ₃⁴, E₂*/θ₃⁴ at √−7
XZ, EZ = (Fraction(1, 32), Fraction(3, 32)), (Fraction(9, 32), Fraction(-3, 224))  # the same at z₇, in Q(√−7)
LIN = {"θ₃": (1, -1), "θ₄": (-2, -1), "θ₂": (1, 2)}                    # ϑ log θ = (aX + bY)/24


class Quad:
    """a + b√d with rational a and b"""

    def __init__(self, d, a, b=0):
        self.d, self.a, self.b = d, Fraction(a), Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, Quad) else Quad(self.d, o)
        return Quad(self.d, self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, Quad) else Quad(self.d, o)
        return Quad(self.d, self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__


def scaled(top, d, x0, e0, lin):
    """(128√d)^m T_m for m ≤ top, as a + b√d"""
    out = []
    xs = Quad(d, *x0)
    for m, t in enumerate(exact(top, xs, 1 + xs * -1, Quad(d, *e0), lin)):
        for _ in range(m):
            t = t * Quad(d, 0, 128)
        out.append(t)
    return out


def central(k):
    """c ≥ 0 with √2·(k−1)!·L(ψ^(2k−1) ⊗ (8/·), k)/((2π/√7)^k Ω^(2k−1)) = c²/8^(k−1), its error, and the feq check"""
    try:
        from hecke import central as lval, pari
        digits = 60 + 3 * k
        bits = int(digits * 3.33) + 64
        pari.set_real_precision(digits)
        L, feq = lval(7, k, "8", 3136, bits)
        base = pari(f"(2*Pi/sqrt(7))^{k}*(gamma(1/7)*gamma(2/7)*gamma(4/7)/(4*Pi^2))^{2 * k - 1}/({k}-1)!")
        y = L * pari(f"sqrt(2)*8^{k - 1}") / base
        c = int(pari.round(pari.sqrt(y)))
        return k, c, float(pari.abs(y - c * c) / pari.abs(y)), feq
    except Exception as e:                                              # PARI errors do not unpickle in the pool
        return k, None, str(e), 0


def signed(p):
    """whether S(χ)(r) B₂(p) ≡ ε C(2m + 1) mod p, with ε = 1, the rule, and (−2)^m; and whether B₂(p) = 0"""
    from rvz7c import theta
    m = (p - 1) // 4
    a, b = taylor_quad(m, p, 7, X7, E7, LIN["θ₃"])
    c = pow(16, m, p) * (pow(7, m // 2, p) * a if m % 2 == 0 else pow(7, (m + 1) // 2, p) * b) % p   # C(2m + 1)
    _, b2 = theta(p)
    x, y = primary(p)[0]
    r = -x * pow(y, -1, p) % p
    S = {1: 2, r: 1 - r, p - 1: 2 * r, p - r: 1 + r}[pow(7, m, p)] % p
    lhs = S * b2 % p
    eps = 1 if p % 16 in (1, 5) else -1
    return p, b2 == 0, c == 0, (lhs - eps * c) % p == 0, (lhs - c) % p == 0, (lhs - pow(-2, m, p) * c) % p == 0


def lifted(p):
    """the lift of (38) at p: (B₂(p) = 0, holds, holds with ±1 for ρ₇^((p−1)/2)) at (p/7) = 1, p | C(2pm + 1) at −1"""
    from rvz7c import theta
    mod, m = p * p, (p - 1) // 4
    k = p * m
    a, b = taylor_quad(k, mod, 7, X7, E7, LIN["θ₃"])
    c = pow(16, k, mod) * (pow(7, k // 2, mod) * a if k % 2 == 0 else pow(7, (k + 1) // 2, mod) * b) % mod
    if legendre(p, 7) == -1:
        return p, c % p == 0
    _, b2 = theta(p)
    x, y = primary(p)[0]
    r = -x * pow(y, -1, p) % p
    rt = (r - (r * r + 1) * pow(2 * r, -1, mod)) % mod                  # Hensel step from mod p to mod p²
    j = next(j for j in range(4) if pow(r, j, p) == pow(7, m, p))
    lhs = (2, 1 - rt, 2 * rt, 1 + rt)[j] * b2 % mod
    b7 = next(b for b in range(1, math.isqrt(4 * p // 7) + 1)
              if math.isqrt(4 * p - 7 * b * b) ** 2 == 4 * p - 7 * b * b)
    a7 = math.isqrt(4 * p - 7 * b7 * b7)
    s0 = next(t for t in range(p) if (t * t + 7) % p == 0)
    st = (s0 - (s0 * s0 + 7) * pow(2 * s0, -1, mod)) % mod
    rho = next(v for v in (legendre(a7, 7) * (a7 + e * b7 * st) * pow(2, -1, mod) % mod for e in (1, -1)) if v % p)
    g = pow(rho, (p - 1) // 2, mod)
    res = 1 if g % p == 1 else mod - 1
    eps = 1 if p % 16 in (1, 5) else -1
    return p, b2 == 0, (lhs * g - eps * c) % mod == 0, (lhs * res - eps * c) % mod == 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmax", type=int, default=161)
    ap.add_argument("--max", type=int, default=20000)
    ap.add_argument("--lift", type=int, default=600)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = (args.kmax - 1) // 2
    T = {name: scaled(top, 7, X7, E7, lin) for name, lin in LIN.items()}
    Tz = scaled(top, -7, XZ, EZ, LIN["θ₃"])
    ps = [p for p in range(5, args.max, 4) if isprime(p)]
    with multiprocessing.Pool(args.jobs) as pool:
        Ls = {k: v for k, *v in pool.imap_unordered(central, range(args.kmax - (args.kmax + 1) % 2, 0, -2))}
        sg = pool.map(signed, ps)
        lf = pool.map(lifted, sorted((p for p in ps if p < args.lift), reverse=True), 1)
    bad = [(k, v[1]) for k, v in Ls.items() if v[0] is None]
    assert not bad, bad
    c = Counter()
    for m in range(top + 1):
        k = 2 * m + 1
        ck = Ls[k][0]
        t = T["θ₃"][m]
        c["n"] += 1
        c["int"] += t.b == 0 and t.a.denominator == 1
        c["ok"] += t.b == 0 and abs(t.a) == ck
        for name in ("θ₄", "θ₂"):
            u = T[name][m]
            c[name] += u.b == 0 and abs(u.a) == ck
        c["z7"] += Tz[m].b == 0 and abs(Tz[m].a) == ck
    worst = max(v[1] for v in Ls.values())
    feq = max(v[2] for v in Ls.values())
    first = [int(T["θ₃"][m].a) for m in range(min(top + 1, 8))]
    print(f"(41) at the odd k ≤ {args.kmax}: 8^m C(2m + 1) = {', '.join(map(str, first))}, …")
    print(f"  8^m C(2m + 1) an integer: {c['int']}/{c['n']}; its square = PARI's c² at {c['ok']}/{c['n']} "
          f"(c² to relative error {worst:.1e}, functional equations to 2^{feq})")
    print(f"  controls: θ₄ for θ₃ at {c['θ₄']}, θ₂ at {c['θ₂']}, z₇ for √−7 at {c['z7']}")
    n = len(sg)
    zeros = sum(s[1] for s in sg)
    print(f"(38) with its sign, at the {n} primes p ≡ 1 mod 4 below {args.max}: B₂(p) = 0 at {zeros}, "
          f"p | C(2m + 1) exactly there at {sum(s[1] == s[2] for s in sg)}/{n}")
    print(f"  S(χ)(r) B₂(p) ≡ ε C(2m + 1): {sum(s[3] for s in sg)}/{n}; controls: ε = 1 at {sum(s[4] for s in sg)}, "
          f"(−2)^m for ε at {sum(s[5] for s in sg)}")
    sp, ip = [x for x in lf if len(x) == 4], [x for x in lf if len(x) == 2]
    nz, zs = [x for x in sp if not x[1]], [x for x in sp if x[1]]
    print(f"(18), lift of (38) mod p² at the {len(sp)} primes p ≡ 1 mod 4 below {args.lift} with (p/7) = 1, first χ: "
          f"{sum(x[2] for x in nz)}/{len(nz)} with B₂(p) ≠ 0; p² | C(2pm + 1) at {sum(x[2] for x in zs)}/{len(zs)} "
          f"with B₂(p) = 0")
    print(f"  control: the residue ±1 for ρ₇^((p−1)/2) at {sum(x[3] for x in nz)}/{len(nz)}; at (p/7) = −1, "
          f"p | C(2pm + 1) at {sum(x[1] for x in ip)}/{len(ip)}")


if __name__ == "__main__":
    main()
