"""Laws 168, 169, 172 and 175: the untwisted square roots over Q(√−2) from an integer recursion, its Hasse
polynomial mod p, and its congruences mod p.

At n = 1 law (165) reads ϑ^(j) = m(j) θ₄(√−2)^(2j+1) / 2^((9j − 3δ)/4), δ = j mod 2, with ϑ^(2r) = ∂_(1/2)^r θ₄ and
ϑ^(2r+1) = ∂_(3/2)^r η³ at τ = √−2, and m(j) is the signed m of (167). With r = ⌊j/2⌋,

    (168) q_0 = 1, q_(−1) = 0, q_(r+1)(y) = 4(2y² − 1) q_r'(y) − (4r + 1 − 2δ) y q_r(y) − 2r(2r − 1 + 2δ) y² q_(r−1)(y)
          gives m(j) = q_r(1), and L(φ_j, j + 1) = π^(j+1) θ₄(√−2)^(4j+2) q_r(1)² / (2^(j + (3 − 2δ)/4) j!)
    (169) at δ = 1 and every odd prime p, with h = (p − 1)/2 and x = √2 y,
          2^(−h/2) q_h(x/√2) ≡ Σ_i C(h, i)² (x − 1)^i (x + 1)^(h−i) = (x + 1)^h H_p((x − 1)/(x + 1)) mod p,
          where H_p(λ) = Σ_i C(h, i)² λ^i is the Hasse invariant of y² = x(x − 1)(x − λ)
    (172) at every odd prime p and r ≥ 0, with q⁽⁰⁾ and q⁽¹⁾ the two branches,
          q_(r+h+1) ≡ (2r + δ + 1) q⁽⁰⁾_(h+1) q_r mod (p, q⁽¹⁾_h); at inert p, y = 1 is a root of q⁽¹⁾_h mod p, so
          m(j + p + 1) ≡ (j + 1) m(p + 1) m(j) mod p, m(j) ≡ 0 mod p for j ≥ p², and m(p² − 1) ≡ −1 where p ∤ m(p + 1)
    (175) at every prime p ≥ 5 and r ≥ 0, in F_p[y], with e = q⁽⁰⁾_(h+1) − q⁽¹⁾_h q⁽⁰⁾_1,
          q_(r+h+1) ≡ q⁽¹⁾_h q_(r+1) + (2r + δ + 1) e q_r; at split p, e(1) ≡ 0, so m(j + p − 1) ≡ m(p) m(j) for j ≥ 1

The recursion is Zagier's modified derivative f_[r+1] = ϑ f_[r] − r(k + r − 1) Ω/144 f_[r−1] with
φ = E₂ − (θ₂⁴ + θ₃⁴)/4, whose E₂* version vanishes at √−2, written in y = (2θ₂⁴ + θ₄⁴)/(√2 θ₄⁴), so y(√−2) = 1.
(169) at y = 1 gives m(p) ≡ 0 at inert p and m(p) ≡ a_p at split p. At inert p the constant of (170) is
m(p + 1) ≡ 2 q_h'(1).

Part 1 computes ϑ^(j) at n = 1 in mpmath from its q-series and checks (168) for j ≤ --hp-j, and the L line with
heegner18 for j ≤ --max-j. Part 2 checks (166) and (167) at n = 1 for j ≤ --far-j from the recursion. Part 3 checks
(169) at the odd p below --max-p. Part 4 checks (172) in F_p[y] at the odd p below --hasse-p for r ≤ 3p, and at y = 1
at the inert p below --max-p for j ≤ --far-j. Part 5 checks (175) in F_p[y] at the p below --hasse-p, and at y = 1
at the split p below --max-p for j ≤ --far-j.

Controls: in (168), the Ω term dropped, and the other seven characters in the L line; in (167), −a_p and
j = 0; in (169), δ = 0, and h + 1 for h; in (172), j + 2 for j + 1, q_(r+h) for q_(r+h+1), and mod p without the
Hasse polynomial; in (175), 2r + δ + 2 for 2r + δ + 1, and e(1) at the inert p.

usage: uv run --with numpy --with cypari2 --with mpmath python laws/sqrt2_recursion.py [--hp-j 60] [--max-j 10]
       [--far-j 600] [--max-p 400] [--hasse-p 102]
"""

import argparse
import math

import mpmath as mp

import heegner18 as H
from sqrt2_weights import frob


def qpolys(top, d, omega=1):
    """[q_0, …, q_top] at parity d as coefficient lists in y; omega = 0 drops the Ω term"""
    prev, cur, out = [0], [1], [[1]]
    for r in range(top):
        nxt = [0] * (len(cur) + 2)
        for i, c in enumerate(cur):
            if i:
                nxt[i + 1] += 8 * i * c
                nxt[i - 1] -= 4 * i * c
            nxt[i + 1] -= (4 * r + 1 - 2 * d) * c
        for i, c in enumerate(prev):
            nxt[i + 2] -= omega * 2 * r * (2 * r - 1 + 2 * d) * c
        prev, cur = cur, nxt
        out.append(cur)
    return out


def mseq(top, omega=1):
    """m(j) = q_⌊j/2⌋(1) for j ≤ top"""
    ev, od = qpolys(top // 2, 0, omega), qpolys(top // 2, 1, omega)
    return [sum((ev if j % 2 == 0 else od)[j // 2]) for j in range(top + 1)]


def direct(j):
    """m(j) from the q-series of θ₄ or η³ and the Maass operator, at the working precision"""
    r, d = j // 2, j % 2
    kap = mp.mpf(1) / 2 + d
    tau = mp.mpc(0, mp.sqrt(2))
    t = 1 / (4 * mp.pi * tau.imag)
    cs = [(-1) ** i * math.comb(r, i) * mp.gamma(kap + r) / mp.gamma(kap + r - i) for i in range(r + 1)]
    den = 2 if d == 0 else 8
    K = int(mp.sqrt((mp.mp.dps * 2.31 + 40 * j) * den / (2 * mp.pi * mp.sqrt(2)))) + 5
    X = (cs[r] * t ** r) if d == 0 else mp.mpf(0)
    for k in range(1, K + 1):
        if d == 0:
            a = 2 * (-1) ** k
        elif k % 2:
            a = (-1) ** ((k - 1) // 2) * k
        else:
            continue
        nu = mp.mpf(k * k) / den
        X += a * mp.fsum(cs[i] * nu ** (r - i) * t ** i for i in range(r + 1)) * mp.exp(-2 * mp.pi * nu * tau.imag)
    th4 = mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(2)))
    return X * mp.mpf(2) ** (mp.mpf(9 * j - 3 * d) / 4) / th4 ** (2 * j + 1)


def vp(m, p):
    m, v = abs(m), 0
    while m and m % p == 0:
        m //= p
        v += 1
    return v


def primes(top):
    return [p for p in range(3, top) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def hasse_x(h):
    """Σ_i C(h, i)² (x − 1)^i (x + 1)^(h−i), coefficients in x"""
    tot = [0] * (h + 1)
    for i in range(h + 1):
        t = [1]
        for e, s in ((i, -1), (h - i, 1)):
            for _ in range(e):
                t = [(t[k] if k < len(t) else 0) * s + (t[k - 1] if k else 0) for k in range(len(t) + 1)]
        for k, c in enumerate(t):
            tot[k] += math.comb(h, i) ** 2 * c
    return tot


def in_x(q, h, p):
    """2^(−h/2) q(x/√2) mod p: the y^k coefficient c_k, k ≡ h mod 2, becomes c_k 2^(−(h+k)/2) at x^k"""
    out = [0] * len(q)
    for k, c in enumerate(q):
        if c % p:
            if (h + k) % 2:
                return None
            out[k] = c * pow(2, -(h + k) // 2 % (p - 1), p) % p
    return out


def same(a, b, p):
    n = max(len(a), len(b))
    return all(((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p == 0 for i in range(n))


def pmul(a, b, p):
    out = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return out


def reduces(a, m, p):
    """whether m divides a in F_p[y]"""
    a = [c % p for c in a]
    m = [c % p for c in m]
    while m and m[-1] == 0:
        m.pop()
    inv = pow(m[-1], p - 2, p)
    while True:
        while a and a[-1] == 0:
            a.pop()
        if len(a) < len(m):
            return not a
        c, s = a[-1] * inv % p, len(a) - len(m)
        for i, mc in enumerate(m):
            a[s + i] = (a[s + i] - c * mc) % p


def hasse172(top_p):
    """(172) in F_p[y] at the odd p < top_p, r ≤ 3p, with its three controls"""
    ok = tot = c_j = c_h = c_p = tot_p = 0
    for p in primes(top_p):
        h = (p - 1) // 2
        q = {d: qpolys(3 * p + h + 1, d) for d in (0, 1)}
        hp, c = q[1][h], q[0][h + 1]
        for d in (0, 1):
            for r in range(3 * p + 1):
                j, lhs, base = 2 * r + d, q[d][r + h + 1], pmul(c, q[d][r], p)
                tot += 1

                def diff(f, x):
                    return [(x[i] if i < len(x) else 0) - f * (base[i] if i < len(base) else 0)
                            for i in range(max(len(x), len(base)))]
                ok += reduces(diff(j + 1, lhs), hp, p)
                c_j += reduces(diff(j + 2, lhs), hp, p)
                c_h += reduces(diff(j + 1, q[d][r + h]), hp, p)
                if p < 15:
                    tot_p += 1
                    c_p += not any(x % p for x in diff(j + 1, lhs))
    return ok, tot, c_j, c_h, c_p, tot_p


def law175(top_p):
    """(175) exactly in F_p[y] at the primes 5 ≤ p < top_p, r < 2p, with its control"""
    ok = tot = ctl = 0
    for p in primes(top_p):
        if p < 5:
            continue
        h = (p - 1) // 2
        q = {d: qpolys(2 * p + h + 1, d) for d in (0, 1)}
        hp = q[1][h]
        e = [(a - b) % p for a, b in zip(q[0][h + 1] + [0] * 3, pmul(hp, q[0][1], p) + [0] * 3)]
        for d in (0, 1):
            for r in range(2 * p):
                lhs, a, b = q[d][r + h + 1], pmul(hp, q[d][r + 1], p), pmul(e, q[d][r], p)
                n = max(len(lhs), len(a), len(b))

                def at(x, i):
                    return x[i] if i < len(x) else 0
                tot += 1
                ok += all((at(lhs, i) - at(a, i) - (2 * r + d + 1) * at(b, i)) % p == 0 for i in range(n))
                ctl += all((at(lhs, i) - at(a, i) - (2 * r + d + 2) * at(b, i)) % p == 0 for i in range(n))
    return ok, tot, ctl


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--hp-j", type=int, default=60)
    ap.add_argument("--max-j", type=int, default=10)
    ap.add_argument("--far-j", type=int, default=600)
    ap.add_argument("--max-p", type=int, default=400)
    ap.add_argument("--hasse-p", type=int, default=102)
    args = ap.parse_args()

    ms = mseq(max(args.hp_j, args.far_j))
    bad = mseq(args.hp_j, omega=0)
    mp.mp.dps = 220
    err, hit, ctl = 0, 0, 0
    for j in range(args.hp_j + 1):
        x = direct(j)
        err = max(err, abs(x - ms[j]))
        hit += abs(x - ms[j]) < mp.mpf(10) ** -100
        ctl += j >= 4 and abs(x - bad[j]) < mp.mpf(10) ** -100
    print(f"(168) m(j) = q_⌊j/2⌋(1) for j ≤ {args.hp_j}, against ϑ^(j) at n = 1 in mpmath at 220 digits: "
          f"{hit} of {args.hp_j + 1}, within {mp.nstr(err, 2)}; Ω term dropped (control): {ctl} of the "
          f"{args.hp_j - 3} with j ≥ 4")
    print(f"      m(j), j = 0..23: {', '.join(map(str, ms[:24]))}")
    H.init()
    mp.mp.dps = 30
    th4 = float(mp.jtheta(4, 0, mp.exp(-mp.pi * mp.sqrt(2))))
    good = others = 0
    for j in range(args.max_j + 1):
        u = "-1" if j % 2 == 0 else "1"
        Lv = abs(H.lval([], [], *H.series(True)[u], j=j))
        pred = math.pi ** (j + 1) * th4 ** (4 * j + 2) * ms[j] ** 2 / (2 ** (j + (3 - 2 * (j % 2)) / 4)
                                                                        * math.factorial(j))
        good += abs(Lv - pred) < 1e-8 * max(1, pred)
        others += sum(abs(abs(H.lval([], [], *H.series(odd)[v], j=j)) - pred) < 1e-8 * max(1, pred)
                      for odd in (True, False) for v in H.U if (odd, v) != (True, u))
    print(f"(168) L line at n = 1, j ≤ {args.max_j}: {good} of {args.max_j + 1}; other characters (control): "
          f"{others}")

    top = args.far_j
    split = [p for p in primes(top) if p % 8 in (1, 3)]
    inert = [p for p in primes(top) if p % 8 in (5, 7)]
    ok = tot = neg = zero = j0 = 0
    for p in split:
        a = frob(p)
        for j in range(1, top + 2 - p):
            tot += 1
            ok += (ms[j + p - 1] - a * ms[j]) % p == 0
            if ms[j] % p:
                neg += (ms[j + p - 1] + a * ms[j]) % p == 0
            else:
                zero += 1
        j0 += (ms[p - 1] - a * ms[0]) % p == 0
    print(f"(167) at n = 1 from (168), {len(split)} split p < {top}, 1 ≤ j ≤ {top} + 1 − p: {ok} of {tot}; −a_p "
          f"(control) {neg} of the {tot - zero} with m(j) ≢ 0; j = 0 (control): {j0} of {len(split)}")
    eq = above = below = 0
    for p in inert:
        for j in range(top + 1):
            want = vp(math.factorial(j), p) - vp(math.factorial(p * (j // (p + 1))), p)
            v = vp(ms[j], p)
            eq += v == want
            above += v > want
            below += v < want
    print(f"(166) at n = 1 from (168), {len(inert)} inert p < {top}, j ≤ {top}: v_p(m) equal to the bound at "
          f"{eq}, above at {above}, below at {below}")

    ps = primes(args.max_p)
    hold = ctl0 = ctl1 = ins = sps = dq = 0
    for p in ps:
        h = (p - 1) // 2
        od, ev = qpolys(h + 1, 1), qpolys(h, 0)
        hx = [c % p for c in hasse_x(h)]
        got = in_x(od[h], h, p)
        hold += got is not None and same(got, hx, p)
        g0 = in_x(ev[h], h, p)
        ctl0 += g0 is not None and same(g0, hx, p)
        g1 = in_x(od[h + 1], h + 1, p)
        ctl1 += g1 is not None and same(g1, hasse_x(h + 1), p)
        if p % 8 in (5, 7):
            ins += ms[p] % p == 0
            dq += (2 * sum(i * c for i, c in enumerate(od[h])) - ms[p + 1]) % p == 0
        else:
            sps += (ms[p] - frob(p)) % p == 0
    print(f"(169) at the {len(ps)} odd p < {args.max_p}: {hold} of {len(ps)}; δ = 0 (control) {ctl0}; h + 1 for h "
          f"(control) {ctl1}; m(p) ≡ 0 at {ins} of {sum(p % 8 in (5, 7) for p in ps)} inert p and ≡ a_p at {sps} "
          f"of {sum(p % 8 in (1, 3) for p in ps)} split p; at inert p, m(p + 1) ≡ 2 q_h'(1) at {dq}")

    ok, tot, c_j, c_h, c_p, tot_p = hasse172(args.hasse_p)
    print(f"(172) in F_p[y] mod q⁽¹⁾_h at the {len(primes(args.hasse_p))} odd p < {args.hasse_p}, r ≤ 3p, both δ: "
          f"{ok} of {tot}; j + 2 for j + 1 (control): {c_j}; q_(r+h) for q_(r+h+1) (control): {c_h}; mod p "
          f"without q⁽¹⁾_h at p < 15 (control): {c_p} of {tot_p}")
    inert = [p for p in ps if p % 8 in (5, 7)]
    ok = tot = nz = 0
    ends = []
    for p in inert:
        nz += ms[p + 1] % p != 0
        for j in range(args.far_j - p):
            tot += 1
            ok += (ms[j + p + 1] - (j + 1) * ms[p + 1] * ms[j]) % p == 0
        if p * p <= args.far_j:
            last = max(j for j in range(args.far_j + 1) if ms[j] % p)
            ends.append((p, ms[p * p - 1] % p == p - 1, last == p * p - 1))
    print(f"(172) at y = 1, the {len(inert)} inert p < {args.max_p}, j + p + 1 ≤ {args.far_j}: m(j + p + 1) ≡ "
          f"(j + 1) m(p + 1) m(j) at {ok} of {tot}; p ∤ m(p + 1) at {nz} of {len(inert)}; m(p² − 1) ≡ −1 and the "
          f"last j ≤ {args.far_j} with p ∤ m(j) is p² − 1 at p = "
          f"{', '.join(str(p) for p, a, b in ends if a and b)} of {', '.join(str(p) for p, _, _ in ends)}")

    ok, tot, ctl = law175(args.hasse_p)
    n175 = len([p for p in primes(args.hasse_p) if p >= 5])
    print(f"(175) in F_p[y] at the {n175} p with 5 ≤ p < {args.hasse_p}, r < 2p, both δ: {ok} of {tot}; "
          f"2r + δ + 2 for 2r + δ + 1 (control): {ctl}")
    e1 = {}
    for p in [p for p in ps if p >= 5]:
        h = (p - 1) // 2
        e1[p] = (ms[p + 1] - ms[p] * ms[2]) % p == 0        # e(1) = q⁽⁰⁾_(h+1)(1) − q⁽¹⁾_h(1) q⁽⁰⁾_1(1)
    split = [p for p in e1 if p % 8 in (1, 3)]
    ok = tot = 0
    for p in split:
        for j in range(1, args.far_j - p + 2):
            tot += 1
            ok += (ms[j + p - 1] - ms[p] * ms[j]) % p == 0
    print(f"(175) e(1) ≡ 0 at {sum(e1[p] for p in split)} of the {len(split)} split p < {args.max_p}, and at "
          f"{sum(e1[p] for p in e1 if p % 8 in (5, 7))} of the {sum(p % 8 in (5, 7) for p in e1)} inert (control); "
          f"m(j + p − 1) ≡ m(p) m(j), 1 ≤ j ≤ {args.far_j} − p + 1, split p: {ok} of {tot}")


if __name__ == "__main__":
    main()
