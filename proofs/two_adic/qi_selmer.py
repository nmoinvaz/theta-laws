"""The (1 + i)-Selmer group of y² = x³ − D²x over Q(i), D = u π_𝔫, as the kernel of S_u of (120) and (121).

Sel = Sel_(1+i)(E_D/K) is the group of d = i^a (1 + i)^b Π λ_j^(x_j) mod squares with x(P) ≡ d in the local image at
every place. At 𝔭_j the image is {1, D}, which gives the row Σ_(l≠j) c_jl x_l + x_j (L_jj + s_j) + a m_j + b α'_j = 0
with α'_j = [((1 + i)/𝔭_j) = −1]: these are the rows of L + diag s with the columns m and α'. At 1 + i the image I
has order 4 and depends on the class of D. d lies in I exactly where (d, e) = 1 at 1 + i for every e in I^⊥.

For each e the symbol (λ_j, e) is a character of the class of λ_j in C = (1 + (1 + i)³O)/squares, and the script
finds the 2-unit e' ∈ {1, i, 1 + i, 1 − i} with the same character on C. By reciprocity (λ_j, e') = (e'/𝔭_j), so
the row of e is the Legendre column of e' against x, plus a form g_e(a, b). The sum of the rows at the 𝔭_j is
s·x + a χ_i(π_𝔫) + b χ_(1+i)(π_𝔫), as L is symmetric with zero row sums. The script checks, for every unit and
every class of π_𝔫 in C:
  - every e' is 1, u, or i at u = 1;
  - the forms in (a, b) left after taking off the sum where e' = u cut (a, b) to the line of the unit of S_u,
    u at u ≠ 1 and i at u = 1;
  - a row with e' = i at u = 1 occurs exactly where k₅ is even, and is the last row of S_1 there.
So Sel is the kernel of S_u in coordinates on λ_1, …, λ_k and that unit.

usage: uv run -q --with cypari2 python proofs/two_adic/qi_selmer.py
"""

import itertools

import cypari2

pari = cypari2.Pari()
pari.allocatemem(400 * 10**6)
pari("K = nfinit(t^2 + 1); P = idealprimedec(K, 2)[1];")

BASIS = ["t", "1 + t", "-1 + 2*t", "-3"]                    # i, 1 + i, 1 + (1 + i)³, 1 + (1 + i)⁴
UNITS = {"1": "1", "i": "t", "1+i": "1 + t", "1−i": "1 - t"}            # 1 − i ≡ i(1 + i) mod squares
C = {a: f"1 + (1 + t)^3 * ({a})" for a in ("0", "1", "t", "1 + t")}


def hil(x, y):
    return int(pari(f"nfhilbert(K, {x}, {y}, P)") == -1)


def sig(x):
    """the class of x in K_2*/K_2*², by its symbols against BASIS"""
    return tuple(hil(x, b) for b in BASIS)


def elem(eps):
    """the product of BASIS with exponents eps"""
    return "*".join(f"({b})^{e}" for b, e in zip(BASIS, eps))


def image(D, R=12, T=8):
    """the image of E_D(K_2) under x mod squares, by a search for points"""
    W = {(0, 0, 0, 0)}
    for s in range(-T, T + 1):
        for a, b in itertools.product(range(-R, R + 1), repeat=2):
            if (a, b) == (0, 0):
                continue
            x = pari(f"lift(Mod(({a} + {b}*t)*(1 + t)^({s}), t^2 + 1))")
            y2 = pari(f"lift(Mod(({x})^3 - ({D})^2*({x}), t^2 + 1))")
            if y2 == 0 or any(sig(y2)):
                continue
            W.add(sig(x))
    W = {tuple(p ^ q for p, q in zip(v, w)) for v in W for w in W}
    return W


def main():
    # the symbols against BASIS separate the 16 classes, so BASIS is a basis of K_2*/K_2*² and (w, Π b^ε) = ε·sig(w)
    assert len({sig(elem(eps)) for eps in itertools.product((0, 1), repeat=4)}) == 16
    allv = list(itertools.product((0, 1), repeat=4))
    chiC = {n: tuple(hil(c, x) for c in C.values()) for n, x in UNITS.items()}
    assert len(set(chiC.values())) == 4                      # the 2-units give the 4 characters of C
    byC = {v: n for n, v in chiC.items()}
    print("# Sel_(1+i)(E_D/Q(i)): the conditions at 1 + i, by unit and class of π_𝔫 = 1 + (1 + i)³ a")
    for (un, u), (an, pi) in itertools.product(UNITS.items(), C.items()):
        D = f"({u})*({pi})"
        W = image(D)
        assert len(W) == 4, (un, an, len(W))
        perp = [e for e in allv if all(sum(p & q for p, q in zip(e, w)) % 2 == 0 for w in W)]
        assert len(perp) == 4
        k5odd = hil("t", pi)                                 # χ_i(π_𝔫) = Σ m_j = k₅ mod 2
        pure, extra, kinds = [], [], []
        for e in perp:
            if not any(e):
                continue
            ex = pari(f"lift(Mod({elem(e)}, t^2 + 1))")
            f = tuple(hil(c, ex) for c in C.values())
            ep = byC[f]
            g = (hil("t", ex), hil("1 + t", ex))             # g_e(a, b) = a g[0] + b g[1]
            kinds.append(ep)
            if ep == "1":
                pure.append(g)
            elif ep == un and un != "1":
                # the row minus the sum of the rows at the 𝔭_j: a form in (a, b)
                pure.append((g[0] ^ hil("t", pi), g[1] ^ hil("1 + t", pi)))
            elif un == "1" and ep == "i":
                extra.append(g)
            else:
                raise AssertionError((un, an, ep))
        if un == "1":
            pure.append((hil("t", pi), hil("1 + t", pi)))    # the sum of the rows at the 𝔭_j, which have s = 0
        line = [(a, b) for a, b in itertools.product((0, 1), repeat=2) if all((a * p + b * q) % 2 == 0 for p, q in
                                                                              pure)]
        unit = {"1": (1, 0), "i": (1, 0), "1+i": (0, 1), "1−i": (1, 1)}[un]          # i at u = 1
        assert sorted(line) == sorted([(0, 0), unit]) or (un == "1" and k5odd and line == [(0, 0)]), (un, an, line)
        if un == "1":
            assert bool(extra) == (not k5odd), (an, extra)
            for g in extra:
                # the last row of S_1: m·x + c Σ α_i, Σ α_i = χ_(1−i)(π_𝔫), at the unit i, (a, b) = (c, 0)
                assert g[0] == hil("1 - t", pi), (an, g)
        print(f"u = {un}, π_𝔫 class a = {an}, k₅ {'odd' if k5odd else 'even'}: image of order 4; rows of I^⊥ by e': "
              f"{sorted(kinds)}; (a, b) cut to {sorted(line)}; extra row: {bool(extra)}")
    print("# every case matches S_u")


if __name__ == "__main__":
    main()
