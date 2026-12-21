"""Laws 219–222 and 225: Hopkins's sum at p ≡ 1 mod 4, over the classes of discriminant −dp.

In the setting of (58): d = 7, 11, 19, 43, 67, 163, p ≡ 1 mod 4 split in K = Q(√−d), 𝔭 = (p, z_d − r), s ≡ √−d mod 𝔭,
and φ = ψ·(·/𝔭) of conductor √−d 𝔭. Let b be odd with b ≡ s mod p and b² ≡ −d mod 4dp, τ = (−b + √−d)/(2dp), and
θ_Q(τ) = Σ e(τ Q(x, y)) over the classes Q of discriminant −dp. Then

    (219) L(φ, 1) = π/√(dp) · conj(Σ_Q θ_Q(τ)),    |θ_Q(τ)| = c(Λ_Q) (dp)^¼ |η(z_d)|²

with c the constant of (215) on the class of the hermitian lattice Λ_Q = Z² + τ M_Q Z², the ratios θ_Q/θ_Q' real,
and θ_Q(τ) = 0 exactly where Λ_Q ≅ O_K². With A = [d, d, (d + p)/4] and χ the genus character (·/d),

    (220) θ_(QA)(τ) = ε χ(Q) θ_Q(τ),    ε = +1 exactly where 8 | h(−dp) at d = 7, and where 8 ∤ h(−dp) at the inert d

At d = 7 every c is 1, and with W^ε = Σ_Q θ_Q(τ)/θ_Q0(τ), λ = (1 + s)/2 and P_a = aω/√−d over the squares a mod 7,

    (221) W^ε ≡ −(λ/𝔭) s^((p−5)/4) · 2 Σ_a ℘^((p−3)/2)(P_a)   (mod 𝔭)

and where 8 | h(−7p), with B a class with B² = A,

    (222) θ_B(τ) = (−1)^(h/8) (λ/𝔭) (s/𝔭)₄ θ_Q0(τ)

so that v₂(W) = 1 where (s/𝔭) = −1, and v₂(W) = 2 where (s/𝔭) = 1 and (λ/𝔭)(s/𝔭)₄ = −1. At d = 11, 19 and 67,
v₂(W) = 2 exactly where 8 ∤ h(−dp) and p ≠ x² + dy². At the inert d the zeros are counted by the ternary of (215):

    (225) #{Q : θ_Q(τ) = 0} = ½ #{(y, w, z) : (2y + w)² + d w² + d z² = dp}
                           = ½ #{(x, w, z) : w² + z² + d x² = p, w ≡ x mod 2}

Controls: for (219), the same classes at the Heegner point (−t + √−d)/(2p) of level p; for (220), χ dropped; for
(221), +(λ/𝔭); for (222), (−1)^(h/8) dropped; for (225), the factor ¼ of (215).

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_dp.py [--max 3000] [--max7 9000]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import numpy as np

import heegner5
import hopkins_gross
from common import isprime
from heegner10 import lval
from heegner3 import eta2, roots
from heegner4 import primroot
from hopkins_signs import forms

FIELDS = (7, 11, 19, 43, 67, 163)


def theta(f, tau, n):
    """Σ e(τ Q(x, y)) for Q = f of discriminant −n, to e^(−14π)"""
    a, b, c = f
    top = 7.0 / tau.imag
    tot = 0j
    ymax = int(math.sqrt(4 * a * top / n)) + 2
    for y in range(-ymax, ymax + 1):
        disc = b * b * y * y - 4 * a * (c * y * y - top)
        if disc < 0:
            continue
        x0 = (-b * y - math.sqrt(disc)) / (2 * a)
        x = np.arange(math.floor(x0), math.ceil(x0 + math.sqrt(disc) / a) + 1)
        tot += np.sum(np.exp(2j * np.pi * tau * (a * x * x + b * x * y + c * y * y)))
    return tot


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def char0(f, tau):
    """the trace form of Λ_Q is even on the basis vectors, with x′·x″ as its quadratic form mod 2"""
    a, b, c = f
    m = np.array([[2 * a, b], [b, 2 * c]], dtype=float)
    adj = np.array([[2 * c, -b], [-b, 2 * a]], dtype=float)
    basis = [np.array([1, 0], dtype=complex), np.array([0, 1], dtype=complex), tau * m[:, 0], tau * m[:, 1]]
    g2 = np.rint(2 * np.array([[(x @ adj @ y.conj()).real for y in basis] for x in basis])).astype(int)
    odd = {(0, 2), (1, 3)}
    return (all(g2[i, i] % 4 == 0 for i in range(4))
            and all(g2[i, j] % 2 == ((i, j) in odd) for i in range(4) for j in range(i + 1, 4)))


def job(args):
    d, p = args
    try:
        import cypari2
        pari = cypari2.Pari()
        pari.allocatemem(400 * 10**6, silent=True)
        r = (-roots(d, p)[0]) % p
        s = (2 * r - 1) % p
        n = d * p
        fs = forms(-n)
        h = len(fs)
        b = next(b for b in range(1, 4 * n, 2) if (b * b + d) % (4 * n) == 0 and (b - s) % p == 0)
        tau = (-b + 1j * math.sqrt(d)) / (2 * n)
        unit = n ** 0.25 * eta2(d)
        th = {f: theta(f, tau, n) for f in fs}
        g = primroot(p)
        ind = np.zeros(p, dtype=np.int64)
        x = 1
        for i in range(p - 1):
            ind[x] = i
            x = x * g % p
        L, _ = lval(d, p, r, ind, 1, 2)
        S = sum(th.values())
        o = Counter(primes=1, classes=h)
        o["L"] += abs(L - math.pi * S.conjugate() / math.sqrt(n)) < 1e-6 * max(1.0, abs(L))
        t = next(x for x in range(1, 4 * p, 2) if (x * x + d) % (4 * p) == 0)
        Sc = sum(theta(f, (-t + 1j * math.sqrt(d)) / (2 * p), n) for f in fs)
        o["L control"] += abs(abs(L) - math.pi * abs(Sc) / math.sqrt(n)) < 1e-6 * max(1.0, abs(L))
        cs = {f: abs(th[f]) / unit for f in fs}
        labels = [(hopkins_gross.label(pari, f, tau), cs[f]) for f in fs]
        o["char 0"] += sum(char0(f, tau) for f in fs)
        nz = [f for f in fs if cs[f] > 1e-6]
        ref = fs[0] if fs[0] in nz else nz[0] if nz else None
        if ref is not None:
            for f in nz:
                q = th[f] / th[ref]
                o["real"] += abs(q.imag) < 1e-6 and abs(abs(q.real) - cs[f] / cs[ref]) < 1e-6
            vals, ctl = [], []
            for f in nz:
                gq = pari.qfbred(pari.qfbcomp(pari.Qfb(*f), pari.Qfb(d, d, (d + p) // 4)))
                key = (int(gq[0]), int(gq[1]), int(gq[2]))
                key = key if key in th else (key[0], -key[1], key[2])
                chi = next(leg(m, d) for m in (f[0], f[2], f[0] + f[1] + f[2]) if m % d)
                vals.append(th[key] / th[f] * chi)
                ctl.append(th[key] / th[f])
            eps = round(vals[0].real)
            o["(220)"] += sum(abs(v - eps) < 1e-6 for v in vals)
            o["(220) control"] += sum(abs(v - eps) < 1e-6 for v in ctl)
            o["(220) nonzero"] += len(vals)
            o["ε"] += eps == (1 if (h % 8 == 0) == (d == 7) else -1)
            o["ε primes"] += 1
        o["4 | h"] += h % 4 == 0
        W = round(abs(S) / unit)
        o["W even"] += W % 2 == 0
        o["4 | W"] += W % 4 == 0
        o["v2(W) = 1 iff 8 ∤ h"] += (W % 4 == 2) == (h % 8 != 0)
        rep = any(math.isqrt(p - d * y * y) ** 2 == p - d * y * y for y in range(1, math.isqrt(p // d) + 1))
        o["v2(W) = 2 rule"] += (W % 8 == 4) == (h % 8 != 0 and not rep)
        if d != 7:
            z = sum(cs[f] < 1e-6 for f in fs)
            r3 = hopkins_gross.ternary(d, n)
            o["(225)"] += 2 * z == r3
            o["(225) control"] += 4 * z == r3
        if d == 7:
            if 7 not in heegner5.TORS:
                heegner5.TORS[7] = heegner5.torsion(7)
            k = (p + 1) // 2
            tr = heegner5.esum(d, p, s, k) * math.factorial(k - 1) % p          # 2 Σ_a ℘^(k−2)(P_a)
            we = S / th[fs[0]]
            o["integer"] += abs(we - round(we.real)) < 1e-6
            lam = leg((1 + s) * pow(2, -1, p), p)
            base = pow(s, (p - 5) // 4, p) * tr % p
            o["(221)"] += round(we.real) % p == -lam * base % p
            o["(221) control"] += round(we.real) % p == lam * base % p
            o["ε = (s/𝔭)"] += ref == fs[0] and abs(th[(d, d, (d + p) // 4)] / th[fs[0]] - leg(s, p)) < 1e-6
            if h % 8 == 0:
                s4 = 1 if pow(s, (p - 1) // 4, p) == 1 else -1
                sq = pari.qfbred(pari.Qfb(d, d, (d + p) // 4))
                fb = next(f for f in fs if pari.qfbred(pari.qfbpow(pari.Qfb(*f), 2)) == sq)
                eb = th[fb] / th[fs[0]]
                o["8 | h"] += 1
                o["(222)"] += abs(eb - (-1) ** (h // 8) * lam * s4) < 1e-6
                o["(222) control"] += abs(eb - lam * s4) < 1e-6
                o["v2(W) = 2 at 8 | h"] += (W % 8 == 4) == (lam * s4 == -1)
        return d, o, labels
    except Exception as ex:
        raise RuntimeError(repr(ex)) from None


def reference(args):
    """label → c at p ≡ 3 mod 4, from (215)"""
    d, p, z, r, r0, out = hopkins_gross.job(args)
    return d, [(lab, v) for lab, v, _ in out]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    ap.add_argument("--max7", type=int, default=9000)
    ap.add_argument("--jobs", type=int, default=8)
    args = ap.parse_args()
    ref = {d: {} for d in FIELDS}
    rtasks = [(d, p, False) for d in FIELDS for p in range(5, 800)
              if isprime(p) and p % 4 == 3 and p != d and pow(-d % p, (p - 1) // 2, p) == 1]
    tasks = sorted(((d, p) for d in FIELDS for p in range(5, args.max7 if d == 7 else args.max)
                    if isprime(p) and p % 4 == 1 and pow(-d % p, (p - 1) // 2, p) == 1), key=lambda x: -x[0] * x[1])
    tot = {d: Counter() for d in FIELDS}
    with multiprocessing.Pool(args.jobs) as pool:
        for d, out in pool.imap_unordered(reference, rtasks):
            for lab, v in out:
                ref[d].setdefault(lab, set()).add(round(v, 6))
        for d, o, labels in pool.imap_unordered(job, tasks):
            tot[d].update(o)
            for lab, v in labels:
                tot[d]["known label"] += lab in ref[d]
                tot[d]["c of the label"] += lab in ref[d] and ref[d][lab] == {round(v, 6)}
                zero = ref[d].get(lab) == {0.0}
                tot[d]["zero iff O_K²"] += (v < 1e-6) == zero
                tot[d]["zeros"] += v < 1e-6
    print("# primes p ≡ 1 mod 4 split in Q(√−d), below " f"{args.max7:,} at d = 7 and {args.max:,} elsewhere; "
          "classes of discriminant −dp at τ = (−b + √−d)/(2dp)")
    for d in FIELDS:
        c = tot[d]
        print(f"(219) d = {d}: {c['primes']} primes, {c['classes']} classes; L(φ, 1) = π conj(Σ θ_Q)/√(dp) at "
              f"{c['L']}, at the level-p point (control) |L| at {c['L control']}; characteristic 0 at {c['char 0']}; "
              f"labels known from p ≡ 3 mod 4 at {c['known label']}, |θ_Q| = c of the label at {c['c of the label']}; "
              f"{c['zeros']} zeros, θ_Q = 0 iff Λ_Q ≅ O_K² at {c['zero iff O_K²']}; ratios real at {c['real']} of "
              f"{c['(220) nonzero']} nonzero")
        two = (f"W even at {c['W even']}, v₂(W) = 1 iff 8 ∤ h at {c['v2(W) = 1 iff 8 ∤ h']}" if d == 7
               else f"4 | W at {c['4 | W']}")
        if d in (11, 19, 67):
            two += f"; v₂(W) = 2 iff 8 ∤ h and p ≠ x² + dy² at {c['v2(W) = 2 rule']}"
        print(f"(220) d = {d}: θ_QA = ε χ(Q) θ_Q at {c['(220)']} of {c['(220) nonzero']} nonzero classes, without χ "
              f"(control) at {c['(220) control']}; ε from 8 | h(−dp) at {c['ε']} of {c['ε primes']} primes; "
              f"4 | h at {c['4 | h']}; {two}")
        if d != 7:
            print(f"(225) d = {d}: 2 × zeros = r(dp) at {c['(225)']} of {c['primes']} primes, 4 × zeros (control, the "
                  f"factor of (215)) at {c['(225) control']}")
    c = tot[7]
    print(f"(221) d = 7: W^ε an integer at {c['integer']} of {c['primes']} primes; the congruence at {c['(221)']}, "
          f"with +(λ/𝔭) (control) at {c['(221) control']}; ε = (s/𝔭) at {c['ε = (s/𝔭)']}")
    print(f"(222) d = 7: θ_B/θ_Q0 = (−1)^(h/8) (λ/𝔭)(s/𝔭)₄ at {c['(222)']} of the {c['8 | h']} primes with 8 | h, "
          f"without (−1)^(h/8) (control) at {c['(222) control']}; v₂(W) = 2 iff (λ/𝔭)(s/𝔭)₄ = −1 at "
          f"{c['v2(W) = 2 at 8 | h']}")


if __name__ == "__main__":
    main()
