"""Finite checks for twists-28.md, Step 5: the first line of (27) by 2-isogeny descent on y^2 = x^3 - 8p^3.

With p = 1 mod 12, E': Y^2 = X(X^2 + 6pX + 12p^2) is the twist of y^2 = x^3 + 1 by -2p, moved to its rational
2-torsion point (2p, 0), and E'': Y^2 = X(X^2 - 12pX - 12p^2) is its 2-isogenous curve. A class d in <-1, 2, 3, p> lies
in Sel^phi(E') where N^2 = d M^4 - 12p M^2 e^2 - (12p^2/d) e^4 has a point at every place, and in Sel^phihat(E'')
where N^2 = d M^4 + 6p M^2 e^2 + (12p^2/d) e^4 does.

The script finds the local images at 2 and 3 at every class of p mod 2^10 and mod 3^6, p = 1 mod 12: each point is
certified by its quartic's value mod a power of the prime, and each class without a point by a tree of residue classes
of (M, e), each with its value a certified nonsquare. So the images hold at every p in the class. It checks the images
at p of Step 5 against the same search at the primes below 100, assembles both Selmer groups for each value of
(3/p)_4, and compares dim Sel_2(E') with PARI's ell2cover at the primes p = 1 mod 12 below --max.

Control: (-3/p)_4 for (3/p)_4.

usage: uv run -q --with cypari2 python proofs/twists-28/descent27.py [--max 3000]
"""

import argparse
import itertools

import cypari2

pari = cypari2.Pari()
K = {2: 10, 3: 6}
D = list(itertools.product((1, -1), (0, 1), (0, 1), (0, 1)))   # d = s 2^b 3^c p^e


def name(d):
    s, b, c, e = d
    f = [x for x, y in (("2", b), ("3", c), ("p", e)) if y]
    return ("-" if s < 0 else "") + ("·".join(f) or "1")


def val(x, q):
    n = 0
    while x % q == 0:
        x //= q
        n += 1
    return n


def decide(x, j, q):
    """square class of f known mod q^j as x: True square, False nonsquare, None not yet known"""
    x %= q ** j
    if x == 0:
        return None
    n = val(x, q)
    if n % 2:
        return False
    need = 3 if q == 2 else 1
    if n + need > j:
        return None
    u = x // q ** n
    return u % 8 == 1 if q == 2 else pow(u, (q - 1) // 2, q) == 1


def solvable(f, q, k):
    """N^2 = f(M, e) at q with (M, e) primitive, f known mod q^k: True, False, or None past depth k"""
    unknown = False
    for chart in (0, 1):                             # e = 1 and M in Z_q, or M = 1 and e in q Z_q
        stack = [(0, 0)] if chart == 0 else [(0, 1)]
        while stack:
            r, j = stack.pop()
            if j:
                d = decide(f(r, 1) if chart == 0 else f(1, r), j, q)
                if d is True:
                    return True
                if d is False:
                    continue
            if j == k:
                unknown = True
                continue
            stack += [(r + t * q ** j, j + 1) for t in range(q)]
    return None if unknown else False


def quartic(d, p, hat):
    s, b, c, e = d
    dv = s * 2 ** b * 3 ** c * p ** e
    r = s * (12 // (2 ** b * 3 ** c)) * p ** (2 - e)
    a = 6 * p if hat else -12 * p
    r = r if hat else -r
    return lambda M, E: dv * M ** 4 + a * M ** 2 * E ** 2 + r * E ** 4


def image(p, q, k):
    out = {}
    for hat in (False, True):
        res = {d: solvable(quartic(d, p, hat), q, k) for d in D}
        if None in res.values():
            raise SystemExit(f"undecided at q = {q}, p = {p} mod {q}^{k}")
        out[hat] = frozenset(d for d, ok in res.items() if ok)
    return out


def at_p(d, eps, tau):
    """Step 5's image at p: (d/p) = 1 for a unit d, (d0/p) = (3/p)_4 for d = p d0; eps = (2/p)"""
    s, b, c, e = d
    return (eps ** b == 1) if not e else (eps ** b == tau)


def real(d, hat):
    return d[0] > 0 or not hat


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=3000)
    args = ap.parse_args()

    imgs = {}
    for q in (2, 3):
        rs = [r for r in range(1, q ** K[q]) if (r % 4 == 1 if q == 2 else r % 3 == 1)]
        ims = [image(r, q, K[q]) for r in rs]
        got = {im[False] for im in ims}, {im[True] for im in ims}
        print(f"at {q}: {len(rs)} classes of p mod {q}^{K[q]}, every one decided; "
              f"{len(got[0])} image of Sel^phi and {len(got[1])} of Sel^phihat over all classes")
        imgs[q] = (next(iter(got[0])), next(iter(got[1])))
        for h, label in ((0, "Sel^phi(E')"), (1, "Sel^phihat(E'')")):
            print(f"  {label}: " + ", ".join(name(d) for d in sorted(imgs[q][h], key=D.index)))

    ps = [int(q) for q in pari.primes([5, 100]) if int(q) % 12 == 1]
    bad = 0
    for p in ps:
        eps = 1 if p % 8 == 1 else -1
        tau = 1 if pow(3, (p - 1) // 4, p) == 1 else -1
        im = image(p, p, 3)
        for hat in (False, True):
            bad += sum((d in im[hat]) != at_p(d, eps, tau) for d in D)
    print(f"at p: the images of Step 5 agree with the search at the {len(ps)} primes p = 1 mod 12 below 100 "
          f"at {64 * len(ps) - bad} of {64 * len(ps)} (d, group)")

    for eps in (1, -1):
        for tau in (-1, 1):
            sel = [[d for d in D if d in imgs[2][h] and d in imgs[3][h] and at_p(d, eps, tau) and real(d, h)]
                   for h in (0, 1)]
            print(f"(2/p) = {eps:+d}, (3/p)_4 = {tau:+d}: Sel^phi(E') = {{{', '.join(map(name, sel[0]))}}}, "
                  f"Sel^phihat(E'') = {{{', '.join(map(name, sel[1]))}}}")

    rows, ctl = [], 0
    for q in pari.primes([13, args.max]):
        p = int(q)
        if p % 12 != 1:
            continue
        tau = 1 if pow(3, (p - 1) // 4, p) == 1 else -1
        tau2 = 1 if pow(p - 3, (p - 1) // 4, p) == 1 else -1
        dim = len(pari.ell2cover(pari.ellinit([0, 0, 0, 0, -8 * p ** 3])))
        rows.append((p, tau, dim))
        ctl += (dim == 1) == (tau2 == -1)
    ok = sum((dim == 1) == (tau == -1) for p, tau, dim in rows)
    print(f"dim Sel_2(E') = 1 exactly where (3/p)_4 = -1: {ok} of {len(rows)} primes p = 1 mod 12 below {args.max}; "
          f"dims {sorted({d for _, t, d in rows if t == -1})} at (3/p)_4 = -1, "
          f"{sorted({d for _, t, d in rows if t == 1})} at +1")
    print(f"control, (-3/p)_4 for (3/p)_4: {ctl} of {len(rows)}")


if __name__ == "__main__":
    main()
