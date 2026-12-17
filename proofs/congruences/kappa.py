"""
The value of the nonholomorphic G_2^* at the lattice Λ_E of the curves of (53) and (55).

For lattices Λ ⊂ Λ' of index N, Hecke's limit gives Σ_{t ∈ Λ'/Λ, t ≠ 0} ℘_Λ(t) = G_2^*(Λ') − N G_2^*(Λ).
With Λ' = Λ/√−d, of index d, this is (−d − d) G_2^*(Λ), so G_2^*(Λ) = −Σ_{t ≠ 0} ℘(t)/(2d) over
the kernel of √−d. That kernel is a rational subgroup of order d, so it is the kernel of the unique
rational d-isogeny of E, whose kernel polynomial PARI's ellisomat gives exactly. Then
κ_d = G_2^* G_4/G_6 with G_4 = c_4/720 and G_6 = c_6/30240 is compared with the table of (56), and
G_2^* with (π²/3) E_2^*(τ)/ω² from the q-series.
"""
import cypari2

CURVES = {
    2: [0, 1, 0, -3, 1],
    7: [1, -1, 0, -2, -1],
    11: [0, -1, 1, -7, 10],
    19: [0, 0, 1, -38, 90],
    43: [0, 0, 1, -860, 9707],
    67: [0, 0, 1, -7370, 243528],
    163: [0, 0, 1, -2174420, 1234136692],
}
KAPPA = {2: "5/4", 7: "5/6", 11: "16/11", 19: "112/57", 43: "320/129", 67: "16720/6231",
         163: "38632640/12979527"}


def main():
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    pari.set_real_precision(80)
    ok = True
    for d, model in CURVES.items():
        E = pari.ellinit(model)
        L, M = pari.ellisomat(E)
        degs = [int(M[0, i]) for i in range(len(L))]
        idx = [i for i, g in enumerate(degs) if g == d]
        assert len(idx) == 1, (d, degs)                                  # one rational d-isogeny
        h = L[idx[0]][1][2]                                              # its kernel polynomial
        n = int(pari.poldegree(h))
        assert n == (d - 1) // 2 or (d == 2 and n == 1)
        sx = -pari.polcoef(h, n - 1) / pari.polcoef(h, n)               # Σ x over half the kernel
        b2 = E[5]
        sp = sx + n * b2 / 12                                            # ℘ = x + b_2/12
        tot = sp if d == 2 else 2 * sp                                   # Σ over t ≠ 0, ℘ even
        g2s = -tot / (2 * d)
        g4, g6 = E[9] / 720, E[10] / 30240
        kappa = g2s * g4 / g6
        # numeric checks: the roots of h are the ℘(P_s) − b_2/12, and G_2^* matches E_2^*
        w1, w2 = E.omega()[0], E.omega()[1]
        tau = w2 / w1 if pari.imag(w2 / w1) > 0 else w1 / w2
        om = w1 if pari.imag(w2 / w1) > 0 else w2
        q = pari.exp(2 * pari.Pi() * pari.I() * tau)
        e2 = 1 - 24 * sum(m * q ** m / (1 - q ** m) for m in range(1, 200))
        g2num = (pari.Pi() ** 2 / 3 * e2 - pari.Pi() / pari.imag(tau)) / om ** 2
        roots = pari.polroots(h)
        pts = None
        for w in (w1, w2):                                               # w/√−d generates the kernel
            try:
                pts = [pari.ellwp(E.omega(), s * w / pari.sqrt(-d)) for s in range(1, d)]
                break
            except cypari2.PariError:
                continue
        match = all(min(abs(r + b2 / 12 - p) for p in pts) < 1e-30 for r in roots)
        good = str(kappa) == KAPPA[d] and abs(g2num - g2s) < 1e-30 and match
        ok &= good
        print(f"d = {d}: c_6 = {E[10]}; kernel polynomial of degree {n}, Σ℘ = {sp}, G_2^* = {g2s}, κ = {kappa}"
              f" (table {KAPPA[d]}); |G_2^* − q-series| = {float(abs(g2num - g2s)):.1e}; roots of h"
              f" are ℘(P_s) − b_2/12: {match}; {'ok' if good else 'FAIL'}")
    print("all κ_d hold" if ok else "FAILURE")


if __name__ == "__main__":
    main()
