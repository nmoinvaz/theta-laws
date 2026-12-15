"""Law 123: the floor of the twists over Q(√−7) by S-units, for every unit and parity, by the 2-Selmer group.

Notation as in heegner22.py. For each u among the 16 classes of ⟨−1, z₇, z̄₇, √−7⟩ mod squares and each parity of k₃,
V_u(𝔫) is the value of heegner22.py for the family of u. Let w = ±1 where k₃ is even and w = ±√−7 where k₃ is odd,
with the sign making w π_𝔫 ≡ 1 mod 4 in K_(z₇) = Q₂, π_𝔫 = Π λ_i, and D = u w π_𝔫. Then φ_u is the character of
the twist E_D: y² = x(x² + 21Dx + 112D²) of 49a1 = E_1 over K, as the script checks by the traces at the split
q < 2000. Let Sel₂ be the 2-Selmer group of E_D over K and ρ = (dim Sel₂ − 2)/2. Then

    (123)  v₂(V_u(𝔫)) ≥ k + f_u + ρ,  and  v₂(V_u(𝔫)) = k + f_u  ⟺  ρ = 0

for one integer f_u per unit and parity, which the script prints. So V_u(𝔫) ≠ 0 wherever Sel₂ is E_D[2].

Sel₂ is computed in coordinates on −1, z₇, z̄₇, √−7, λ_1, …, λ_k for each of x and x − De₂, e₂ = −10 − z₇ a root of
x² + 21x + 112, by the local conditions. At 𝔭_i the image is spanned by those of the 2-torsion, (7, −De₂) and
(De₂, −√−7 e₂). At z₇, z̄₇ and √−7 it is the image of E_D(K_v), found by a search for points for each class of D
in K_v*/K_v*², and checked to be a group of order 8, 8 and 4.

Controls: w = 1 in D; the image at z₇ and z̄₇ swapped; and the bound with 2ρ for ρ.

usage: uv run --with numpy --with cypari2 python laws/heegner33.py [--max 50000] [--max2 50000] [--max3 300000]
       [--max4 3000000] [--jobs 4]
"""

import argparse
import itertools
import math
import multiprocessing
from collections import Counter, defaultdict
from fractions import Fraction

import twist
from heegner22 import conj
from twist import leg, rank2, v2

D = 7
GEN = [(-1, 0), (0, 1), (1, -1), (-1, 2)]                               # −1, z₇, z̄₇, √−7 as a + b z₇
GNAME = ["−1", "z₇", "z̄₇", "√−7"]
E2 = (-10, -1)                                                          # roots −10 − z₇ and −11 + z₇
E3 = (-11, 1)
N2 = 80
M2 = 1 << N2


def km(x, y):
    a, b = x
    c, d = y
    return a * c - 2 * b * d, a * d + b * c + b * d                       # z₇² = z₇ − 2


def units16():
    out = {}
    for bits in itertools.product((0, 1), repeat=4):
        x = (1, 0)
        for bit, g in zip(bits, GEN):
            x = km(x, g) if bit else x
        out["·".join(n for bit, n in zip(bits, GNAME) if bit) or "1"] = x
    return out


def rho(even):
    r = 0 if even else 1
    for _ in range(10):
        r = (r - (r * r - r + 2) * pow(2 * r - 1, -1, M2)) % M2
    assert (r * r - r + 2) % M2 == 0
    return r


RHO = [rho(True), rho(False)]                                           # z₇ at the place z₇, and at z̄₇


def q2cls(n):
    v = (n & -n).bit_length() - 1
    return (v & 1) | ({1: 0, 3: 1, 5: 2, 7: 3}[(n >> v) % 8] << 1)


def at2(x, pl):
    return (x[0] + x[1] * RHO[pl]) % M2


def cls2(x, pl):
    return q2cls(at2(x, pl))


def image2(dc, pl, R=600, T=12):
    """the image of E_D(Q₂) at the place pl, for D of class dc, from x = r/2^t and the 2-torsion"""
    d = (1 << (dc & 1)) * [1, 3, 5, 7][dc >> 1]
    r2, r3 = d * at2(E2, pl) % M2, d * at2(E3, pl) % M2
    t1 = (q2cls(r2 * r3 % M2), q2cls(-r2 % M2))
    t2 = (q2cls(r2), q2cls(r2 * (r2 - r3) % M2))
    W = {(0, 0), t1, t2, (t1[0] ^ t2[0], t1[1] ^ t2[1])}
    for t in range(T):
        s = 1 << t
        for r in range(-R, R + 1):
            a, b, c = r % M2, (r - s * r2) % M2, (r - s * r3) % M2
            if not (r and b and c):
                continue
            f = a * b % M2 * c % M2
            if f and (f & -f).bit_length() + 6 < N2 and q2cls(f) ^ (t & 1) == 0:
                W.add((q2cls(a) ^ (t & 1), q2cls(b) ^ (t & 1)))
    return W


def to7(x):
    return Fraction(2 * x[0] + x[1], 2), Fraction(x[1], 2)                # a + b z₇ = A + B √−7


def mul7(x, y):
    return x[0] * y[0] - 7 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def v7(q):
    if q == 0:
        return 10 ** 9
    n, d, v = q.numerator, q.denominator, 0
    while n % 7 == 0:
        n, v = n // 7, v + 1
    while d % 7 == 0:
        d, v = d // 7, v - 1
    return v


def cls7(x):
    A, B = x
    v = min(2 * v7(A), 2 * v7(B) + 1)
    res = (A if v % 2 == 0 else B) / Fraction(-7) ** (v // 2)
    return (v & 1) | (int(leg(res.numerator * pow(res.denominator, -1, 7), 7) == -1) << 1)


def image7(dc, R=12, T=3):
    d = (Fraction(3 if dc >> 1 else 1), Fraction(0))
    d = mul7(d, (Fraction(0), Fraction(1))) if dc & 1 else d
    r2, r3 = mul7(d, to7(E2)), mul7(d, to7(E3))

    def sub(x, y):
        return x[0] - y[0], x[1] - y[1]
    t1 = (cls7(mul7(r2, r3)), cls7((-r2[0], -r2[1])))
    t2 = (cls7(r2), cls7(mul7(r2, sub(r2, r3))))
    W = {(0, 0), t1, t2, (t1[0] ^ t2[0], t1[1] ^ t2[1])}
    for t in range(-T, T + 1):
        for a in range(-R, R + 1):
            for b in range(-R, R + 1):
                x = (Fraction(a) * Fraction(7) ** t, Fraction(b) * Fraction(7) ** t)
                xa, xb = sub(x, r2), sub(x, r3)
                if x != (0, 0) and xa != (0, 0) and xb != (0, 0) and cls7(mul7(mul7(x, xa), xb)) == 0:
                    W.add((cls7(x), cls7(xa)))
    return W


def ann(W, nb):
    vecs = [a | (b << nb) for a, b in W]
    basis = []
    for f in range(1, 1 << 2 * nb):
        if any(bin(f & x).count("1") % 2 for x in vecs):
            continue
        span = {0}
        for g in basis:
            span |= {s ^ g for s in span}
        if f not in span:
            basis.append(f)
    return basis


def isgroup(W):
    return all((a[0] ^ b[0], a[1] ^ b[1]) in W for a in W for b in W)


def tables():
    W2 = [{dc: image2(dc, pl) for dc in range(8)} for pl in (0, 1)]
    W7 = {dc: image7(dc) for dc in range(4)}
    assert all(len(W) == 8 and isgroup(W) for pl in (0, 1) for W in W2[pl].values())
    assert all(len(W) == 4 and isgroup(W) for W in W7.values())
    return [{dc: ann(W, 3) for dc, W in W2[pl].items()} for pl in (0, 1)], {dc: ann(W, 2) for dc, W in W7.items()}


def rows_of(f, nb, cl):
    lo, hi = f & ((1 << nb) - 1), f >> nb
    return [bin(lo & c).count("1") % 2 for c in cl] + [bin(hi & c).count("1") % 2 for c in cl]


def twist_unit(gens, k3odd, plain=False):
    pi = (1, 0)
    for g in gens:
        pi = km(pi, g)
    w = (-1, 2) if k3odd and not plain else (1, 0)
    if not plain and at2(km(w, pi), 0) % 4 != 1:
        w = (-w[0], -w[1])
    return w, km(w, pi)


def selmer(ps, rs, gens, u, k3odd, A2, A7, plain=False, swap=False):
    """dim of the 2-Selmer group of E_D over K"""
    w, wpi = twist_unit(gens, k3odd, plain)
    delta = km(u, wpi)
    basis = GEN + list(gens)
    rows = []
    for pl in (0, 1):
        tab = A2[1 - pl] if swap else A2[pl]
        cl = [cls2(g, pl) for g in basis]
        rows += [rows_of(f, 3, cl) for f in tab[cls2(delta, pl)]]
    cl = [cls7(to7(g)) for g in basis]
    rows += [rows_of(f, 2, cl) for f in A7[cls7(to7(delta))]]
    for j, (p, r) in enumerate(zip(ps, rs)):
        def c(x, v=0):
            return v | (int(leg((x[0] + x[1] * r) % p, p) == -1) << 1)
        unit = km(km(u, w), E2)                                         # D e₂ = λ_j · unit
        for i, g in enumerate(gens):
            unit = km(unit, g) if i != j else unit
        de2 = c(unit, 1)
        t1 = (c((7, 0)), de2 ^ c((-1, 0)))
        t2 = (de2, c(km((1, -2), E2)))                                  # −√−7 = 1 − 2 z₇
        Wp = {(0, 0), t1, t2, (t1[0] ^ t2[0], t1[1] ^ t2[1])}
        cl = [c(g) for g in GEN] + [1 if i == j else c(g) for i, g in enumerate(gens)]
        rows += [rows_of(f, 2, cl) for f in ann(Wp, 2)]
    return 2 * len(basis) - rank2(rows)


F = None
FAMS = None


def init(P):
    global F, FAMS
    F = twist.Field(D)
    FAMS = {}
    for name, x in units16().items():
        for k3 in (False, True):
            FAMS[name, k3] = F.family(x, P, k3)


def job(w):
    ps, rs, gens = w
    k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
    keys = sorted(key for key in FAMS if key[1] == k3)
    xs = twist.values(F, list(ps), list(rs), [FAMS[key] for key in keys])
    return ps, rs, gens, {key[0]: round(x) for key, x in zip(keys, xs)}, max(abs(x - round(x)) for x in xs)


def check_twist(P, U):
    """φ_u is the character of E_D: (D/𝔮) a_q(49a1) = 2 Re φ_u(𝔮) at the split q < 2000, at a few 𝔫"""
    import cypari2
    pari = cypari2.Pari()
    E0 = pari.ellinit([0, 21, 0, 112, 0])
    ap = {q: int(pari.ellap(E0, q)) for q in P if q < 2000}
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if 3000 < p < 3400]
    work += list(itertools.islice(twist.products(P, 2, 3000, conj), 40))
    n = 0
    for ps, rs, gens in work:
        k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
        for name, x in U.items():
            T, ex, e = F.family(x, P, k3)
            delta = km(x, twist_unit(gens, k3)[1])
            for q, (r, A, B) in P.items():
                if q >= 2000 or q in ps or ap[q] == 0:
                    continue
                s = T[A % 8, B % 8] * leg(A + 4 * B, 7) ** e * math.prod(leg(A + B * rr, p) for p, rr in zip(ps, rs))
                assert leg((delta[0] + delta[1] * r) % q, q) * ap[q] == s * (2 * A + B), (name, ps, q)
                n += 1
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=50000)
    ap.add_argument("--max2", type=int, default=50000)
    ap.add_argument("--max3", type=int, default=300000)
    ap.add_argument("--max4", type=int, default=3000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 11, args.max3 // 253, args.max4 // 7337, 3400) + 1
    P = twist.Field(D).primes(top)
    init(P)
    U = units16()
    ntr = check_twist(P, U)
    A2, A7 = tables()
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = pool.map(job, work, chunksize=8)
    print(f"# d = 7: {len(rows)} 𝔫, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, all conjugates but the first; values within "
          f"{max(r[4] for r in rows):.1e} of an integer; E_D has the character φ_u at {ntr} traces")
    tab = defaultdict(Counter)
    for ps, rs, gens, vals, _ in rows:
        k = len(ps)
        k3 = sum(p % 4 == 3 for p in ps) % 2 == 1
        gens = [tuple(g) for g in gens]
        for name, V in vals.items():
            x = U[name]
            sig = (selmer(ps, rs, gens, x, k3, A2, A7) - 2) // 2
            e = None if V == 0 else v2(V) - k
            t = tab[name, k3]
            t["n"] += 1
            t[sig, e] += 1
            t["plain", (selmer(ps, rs, gens, x, k3, A2, A7, plain=True) - 2) // 2, e] += 1
            t["swap", (selmer(ps, rs, gens, x, k3, A2, A7, swap=True) - 2) // 2, e] += 1
    total = Counter()
    for (name, k3), t in sorted(tab.items()):
        f = min(kk[1] for kk in t if isinstance(kk, tuple) and len(kk) == 2 and kk[0] == 0 and kk[1] is not None)

        def law(prefix):
            ok = 0
            for kk, n in t.items():
                if not (isinstance(kk, tuple) and len(kk) == (3 if prefix else 2)):
                    continue
                if prefix and kk[0] != prefix:
                    continue
                sig, e = kk[-2:]
                ok += n * ((e is None and sig > 0) or (e is not None and e >= f + sig and (e == f) == (sig == 0)))
            return ok
        ok = law(None)
        bound2 = sum(n for kk, n in t.items() if isinstance(kk, tuple) and len(kk) == 2 and
                     (kk[1] is None or kk[1] >= f + 2 * kk[0]))
        eq = sum(n for kk, n in t.items() if isinstance(kk, tuple) and len(kk) == 2 and kk == (0, f))
        hi = sum(n for kk, n in t.items() if isinstance(kk, tuple) and len(kk) == 2 and kk[0] > 0)
        att = sum(n for kk, n in t.items() if isinstance(kk, tuple) and len(kk) == 2 and kk[0] > 0 and
                  kk[1] == f + kk[0])
        z = sum(n for kk, n in t.items() if isinstance(kk, tuple) and len(kk) == 2 and kk[1] is None)
        for key, val in (("n", t["n"]), ("ok", ok), ("eq", eq), ("hi", hi), ("att", att), ("z", z),
                         ("plain", law("plain")), ("swap", law("swap")), ("2ρ", bound2)):
            total[key] += val
        print(f"(123) u = {name}, k₃ {'odd' if k3 else 'even'}, f = {f}: {ok} of {t['n']}, at the floor {eq}, "
              f"ρ > 0 at {hi}, attained there {att}, zeros {z}; controls, w = 1 {law('plain')}, z₇ and z̄₇ swapped "
              f"{law('swap')}, 2ρ {bound2}")
    print(f"# all: {total['ok']} of {total['n']}, at the floor {total['eq']}, ρ > 0 at {total['hi']}, attained there "
          f"{total['att']}, zeros {total['z']}; controls, w = 1 {total['plain']}, swapped {total['swap']}, 2ρ "
          f"{total['2ρ']}")


if __name__ == "__main__":
    main()
