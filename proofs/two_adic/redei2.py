"""Lemma 13: over Q(√−2) the √−2-Selmer group of the twist is the kernel of the page's R_s or R̂_z, plus ⟨−1⟩.

E_D: y² = x(x² + 4Dx + 2D²), D = u x π_𝔫 of Lemma 1, has T = (0, 0) as its one rational 2-torsion point. Its
2-isogeny Y² = X(X² − 8DX + 8D²) is E_D again by X = −2x, so P ↦ x(P) mod squares computes E_D(K_v)/√−2, with
T ↦ 2D² ≡ −1. By Schaefer's Lemma 3.8 the image W_v has order 2 at odd v and 4 at √−2, and W_v = W_v^⊥ for the
Hilbert symbol. With d = (−1)^a √−2^b ∏ λ_j^(x_j):

  - p_i ≡ 3 mod 8: W = ⟨2⟩, the unit classes, as 2 is not a square: x_i = 0.
  - p_i ≡ 1 mod 8: W = ⟨D(−2 + √2)⟩, from the point (D(−2 + √2), 0). With ζ a primitive 8th root of 1 and
    √2 = ζ + 1/ζ, −2 + √2 = ζ⁻¹(1 − ζ)², so ((−2 + √2)/p) = (−1)^((p−1)/8), which is (2/p)₄ (−4/p)₈. With
    (√−2/𝔭) = (−2/p)₄ = (2/p)₄ and (−1/𝔭) = 1, the row is that of R_s with border column α and no −1, where
    s = α + β + α [√−2 | ux].
  - √−2: W = ⟨−1, w⟩, and (·, −1) vanishes on −1, √−2 and the λ_j at p_j ≡ 1, so one row is (d, w) = 0.

Part 1 checks the finite facts at 2. A unit of square norm is ±η^c mod squares, η = −3 unramified, so λ_j ≡ ±η^(α_j)
at p_j ≡ 1, by (λ_j, √−2) = (√−2/𝔭_j); at p_j ≡ 3 the class mod 4√−2 gives ±μ η^(e_j), μ = 1 + √−2. Lemma 1's
x then makes D ≡ u η^(Σe) at k₃ even and u y₀ η^(Σe) at k₃ odd, y₀ = −√−2 μ, and the search for points gives w:

  - w = η where D is not ±η^c, so the row is b = 0 and the matrix is R_s: (77), (78) and (79);
  - w = √−2 η^(z + c) at D ≡ (−1)^z η^c. (λ_j, w) = α_j and (√−2, w) = z + c, so the matrix is R̂_z: (80).

So dim Sel_√−2 = 1 + corank, and as 2 = −√−2², dim Sel_√−2 = 1 exactly where Sel_2 = E_D(K)[2].

usage: uv run -q --with numpy --with cypari2 python proofs/two_adic/redei2.py
"""

import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import heegner18 as H                                                    # noqa: E402
import oneprime2 as O                                                    # noqa: E402

pari = O.pari
ETA, MU = "-3", "1 + s"


def sig(x):
    return O.sig(x)


def add(*vs):
    out = (0, 0, 0, 0)
    for v in vs:
        out = tuple(a ^ b for a, b in zip(out, v))
    return out


def hil2(x, y):
    return int(pari(f"nfhilbert(K2, {x}, {y}, Q2)") == -1)


def cell(a, b):
    return f"(({a}) + ({b})*s)"


def classes():
    reps = {}
    for a, b in H.CELLS:
        for e in (0, 1):
            x = str(O.red(f"{cell(a, b)}*s^{e}"))
            reps.setdefault(sig(x), x)
    assert len(reps) == 16
    return reps


def part1(reps):
    """the classes at 2: η, the λ_j, Lemma 1's D, and the images W(D)"""
    neg, eta, mu, rt = sig("-1"), sig(ETA), sig(MU), sig("s")
    assert all(hil2(ETA, cell(a, b)) == 0 for a, b in H.CELLS) and hil2(ETA, "s") == 1
    for a, b in H.CELLS:
        n = (a * a + 2 * b * b) % 8
        c = sig(cell(a, b))
        if n == 1:
            assert c in (add(), neg, eta, add(neg, eta))
        if n == 3:
            e = int((a % 8 in (5, 7)) != (b % 4 == 3))
            assert c in (add(mu, eta) if e else mu, add(neg, mu, eta) if e else add(neg, mu)), (a, b)
    assert hil2("-1", "-1") == hil2("-1", "s") == 0 and hil2("s", ETA) == 1
    tE = H.character(H.EPS_E)
    lemma1 = {}
    for odd in (0, 1):
        lemma1[odd] = {k for k, y in reps.items()
                       if all(hil2(y, cell(a, b)) == int(odd and tE[(a, b)] == -1) for a, b in H.CELLS)}
    y0 = add(neg, rt, mu)
    assert lemma1[0] == {add(), eta} and lemma1[1] == {y0, add(y0, eta)}
    images = {}
    for k, y in reps.items():
        W = O.image(f"{{x}}^2 + 4*({y})*{{x}} + 2*({y})^2")
        assert len(W) == 4 and neg in W
        images[k] = W
    for k, W in images.items():
        reps_W = [reps[v] for v in W]
        assert all(hil2(x, y) == 0 for x in reps_W for y in reps_W)               # W = W^⊥
        if k in (add(), neg, eta, add(neg, eta)):
            z, c = int(k in (neg, add(neg, eta))), int(k in (eta, add(neg, eta)))
            want = add(rt, eta) if (z + c) % 2 else rt
        else:
            want = eta
        assert W == {add(), neg, want, add(neg, want)}, (reps[k], W)
    return images, lemma1


def lemma1_x(prs, lemma1):
    """x ∈ ⟨−1, √−2⟩ with x π_𝔫 in the class Lemma 1 allows, by the Hilbert symbols against ε_E"""
    k3 = sum(p % 8 == 3 for p, r, a, b in prs)
    pi = "1"
    for p, r, a, b in prs:
        pi = str(O.red(f"({pi})*{cell(a, b)}"))
    hits = [x for x in ("1", "-1", "s", "-s") if sig(str(O.red(f"({x})*({pi})"))) in lemma1[k3 % 2]]
    assert len(hits) == 1
    return hits[0], pi


def tame(p, x, y):
    """(x, y) at 𝔭 for x, y given as (valuation, unit residue mod p)"""
    (va, a), (vb, b) = x, y
    out = va * vb * ((p - 1) // 2)
    out += vb * int(H.leg(a, p) == -1) + va * int(H.leg(b, p) == -1)
    return out % 2


def sqrt_mod(n, p):
    return int(pari(f"lift(sqrt(Mod({n}, {p})))"))


def selmer(prs, u, lemma1, images, reps):
    """dim Sel_√−2(E_D/K), with the images at 𝔭_i from the 2-torsion points over Q_p"""
    x, pi = lemma1_x(prs, lemma1)
    D = str(O.red(f"({u})*({x})*({pi})"))
    gens = ["-1", "s"] + [cell(a, b) for p, r, a, b in prs]
    rows = []
    W = images[sig(D)]
    for w in W:
        if any(w):
            rows.append([hil2(g, reps[w]) for g in gens])
    for i, (p, r, a, b) in enumerate(prs):
        def res(g):
            return int(pari(f"subst(lift(Mod({g}, s^2 + 2)), s, Mod({r}, {p}))").lift())

        def local(j):
            return (1, 1) if j == i + 2 else (0, res(gens[j]))
        Dp = res(f"({u})*({x})")
        for j, (q, _, a2, b2) in enumerate(prs):
            if j != i:
                Dp = Dp * res(cell(a2, b2)) % p
        tor = [(0, 2 * Dp * Dp % p)]                                     # T ↦ 2D², a unit at 𝔭_i
        if H.leg(2, p) == 1:
            t = sqrt_mod(2, p)
            tor.append((1, Dp * (t - 2) % p))                            # (D(−2 + √2), 0) ↦ D(−2 + √2)
        span = {(0, 0)}
        for v, c in tor:
            span |= {(v ^ v2, c2 ^ int(H.leg(c, p) == -1)) for v2, c2 in span}
        assert len(span) == 2
        gen = next((v, c) for v, c in tor if (v, int(H.leg(c, p) == -1)) != (0, 0))
        rows.append([tame(p, local(j), gen) for j in range(len(gens))])
    return len(gens) - rank2(rows)


def rank2(M):
    M = [list(r) for r in M]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(rk, len(M)) if M[i][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                M[i] = [x ^ y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


LAWS = (("(77)", 0, ("s", "-s"), lambda ps, u: H.redei(ps, lambda P: P["beta"])),
        ("(78)", 1, ("1", "-1"), lambda ps, u: H.redei(ps, lambda P: P["beta"])),
        ("(79)", 1, ("s", "-s"), lambda ps, u: H.redei(ps, lambda P: P["alpha"] + P["beta"])),
        ("(80)", 0, ("1", "-1"), lambda ps, u: H.bordered(ps, int(u == "-1"))))
CONTROLS = (("R_(α+β) in (77)", "(77)", lambda ps, u: H.redei(ps, lambda P: P["alpha"] + P["beta"])),
            ("R_(α+β) in (80)", "(80)", lambda ps, u: H.redei(ps, lambda P: P["alpha"] + P["beta"])),
            ("the other z in (80)", "(80)", lambda ps, u: H.bordered(ps, int(u != "-1"))))


def corank(M):
    return len(M) - rank2(M) if M else 0


def sample(P, rng, k):
    keys = sorted(P)
    ps = sorted(rng.sample(keys, k))
    out = []
    for p in ps:
        r, a, b = P[p]
        if rng.random() < 0.5:
            r, b = p - r, -b
        if rng.random() < 0.5:
            a, b = -a, -b
        out.append((p, r, a, b))
    return out


def part2(lemma1, images, reps):
    P = H.split(pari, 3000)
    for p, (r, a, b) in P.items():
        if p % 8 == 1:
            al = int(pow(2, (p - 1) // 4, p) != 1)
            be = int(pow(p - 4, (p - 1) // 8, p) != 1)
            t = sqrt_mod(2, p)
            assert int(H.leg(t - 2, p) == -1) == (p % 16 == 9) == (al ^ be)
            assert int(H.leg(r, p) == -1) == al
            assert hil2(cell(a, b), "s") == al
    rng = random.Random(2)
    counts, ctl = {}, {name: [0, 0] for name, _, _ in CONTROLS}
    n = 0
    for k, count in ((1, 120), (2, 160), (3, 160), (4, 120), (5, 60)):
        for _ in range(count):
            prs = sample(P, rng, k)
            ps = [H.bits(p, r, a, b) for p, r, a, b in prs]
            k3 = sum(p % 8 == 3 for p, r, a, b in prs)
            for law, odd, us, mat in LAWS:
                if k3 % 2 != odd:
                    continue
                for u in us:
                    sel = selmer(prs, u, lemma1, images, reps)
                    assert sel == 1 + corank(mat(ps, u)), (law, u, prs, sel)
                    counts[law] = counts.get(law, 0) + 1
                    n += 1
                    for name, where, m2 in CONTROLS:
                        if where == law:
                            ctl[name][0] += sel == 1 + corank(m2(ps, u))
                            ctl[name][1] += 1
    return n, counts, ctl


def part3(lemma1):
    """Lemma 1's twist: a_𝔮(E_D) = φ_u(𝔮) + its conjugate at split 𝔮 prime to 2𝔫"""
    P = H.split(pari, 400)
    rng = random.Random(5)
    n = 0
    for k in (1, 2, 3):
        for _ in range(6):
            prs = sample({p: v for p, v in P.items() if p < 120}, rng, k)
            k3 = sum(p % 8 == 3 for p, r, a, b in prs)
            S = H.series(k3 % 2 == 0)
            x, pi = lemma1_x(prs, lemma1)
            for u, name in (("1", "1"), ("-1", "-1"), ("s", "sqrt-2"), ("-s", "-sqrt-2")):
                D = str(O.red(f"({u})*({x})*({pi})"))
                E = pari(f"ellinit([0, 4*({D}), 0, 2*({D})^2, 0], K2)")
                t = S[name][0]
                for q, (rq, aq, bq) in P.items():
                    if q in [p for p, _, _, _ in prs] or q > 300:
                        continue
                    Q = next(pr for pr in pari.idealprimedec(pari("K2"), q)
                             if pari.idealval(pari("K2"), pari(f"s - {rq}"), pr) > 0)
                    chi = t[(aq % 8, bq % 4)]
                    for p, r, a, b in prs:
                        chi *= H.leg(aq + bq * r, p)
                    assert int(pari.ellap(E, Q)) == 2 * aq * chi, (prs, u, q)
                    n += 1
    return n


def main():
    reps = classes()
    images, lemma1 = part1(reps)
    print("at √−2: η = −3 pairs to 0 with every unit and to 1 with √−2; units of norm 1 mod 8 are ±η^c and of norm 3 "
          "are ±μ η^e, μ = 1 + √−2, e = [χ₋₈(a)χ₋₄(b) = −1], at all 16 classes mod 4√−2")
    print("Lemma 1: x π_𝔫 ≡ 1 or η at k₃ even, y₀ = −√−2 μ or y₀ η at k₃ odd")
    print("images at √−2, order 4 by a search for points and W = W^⊥ at all 16 classes of D: ⟨−1, √−2 η^(z + c)⟩ at "
          "D ≡ (−1)^z η^c, ⟨−1, η⟩ at the other 12")
    n, counts, ctl = part2(lemma1, images, reps)
    print("p ≡ 1 mod 8 below 3000: ((−2 + √2)/p) = (−1)^((p−1)/8) = (2/p)₄(−4/p)₈, (√−2/𝔭) = (2/p)₄ = (λ, √−2) at √−2")
    print(f"dim Sel_√−2 = 1 + corank of the page's matrix at all {n} cases of 620 𝔫 with k = 1 to 5, per law: "
          f"{dict(sorted(counts.items()))}")
    for name, (ok, total) in ctl.items():
        print(f"control, {name}: {ok} of {total}")
    print(f"Lemma 1's D: a_𝔮(E_D) = φ_u(𝔮) + its conjugate at all {part3(lemma1)} split 𝔮 below 300 checked")


if __name__ == "__main__":
    main()
