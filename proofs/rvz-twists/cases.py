"""The theta side of (41)–(44) as weights on O_K, and the bookkeeping that equates it with the L-value.

Each case is a twist ψ^(2k−1) ⊗ χ over K = Q(√−D) and a theta value θ_(p)[μ; ν](z) of RVZ's (23) at a CM point
z = (B + √−D′)/2A, p = k − 1. By (23) with a = 1 and Laguerre's form of ∂^p, |θ_(p)|² is a multiple of ∂^p Φ at
w₀ = i/(2√D′), where

    Φ(w) = Σ_{m,n} c(m, n) e^(2πi w f(m,n)),   f = C m² − B m n + A n²,   c = (−1)^(2νm + 2μn + mn).

With α = σ(mz − n) ∈ O_K and N(σ) = A, f(m, n) = N(α). Part 1 writes Φ as Σ_t a_t Θ_O(t w), Θ_O = Σ_{β ∈ O_K}
q^N(β), by averaged weights (ledger.decompose): Θ_O(t w) is the theta series of π_t O_K with N(π_t) = t. Part 2
takes the lattices M_t (Z + D t w₀ Z) ⊂ O_K of the Eisenstein series in Θ_O(t w) at w₀ and checks that the
weight Σ_t a_t M_t ε_D(Re α / M_t) [α ∈ M_t(Z + D t w₀ Z)] is κ times the weight of L(ψ^(2k−1) ⊗ χ, k), which
is (1/w) ψ̄_fin(α)^(2k−1) χ(N α) (ledger.value_split, value_other).

usage: uv run -q python proofs/rvz-twists/cases.py
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ledger import Field, Ledger, decompose, kron, value_other, value_split  # noqa: E402

H = Fr(1, 2)
CHI = {"1": lambda n: n % 2, "-4": lambda n: (0, 1, 0, -1)[n % 4], "8": lambda n: (0, 1, 0, -1, 0, -1, 0, 1)[n % 8],
       "-8": lambda n: (0, 1, 0, 1, 0, -1, 0, -1)[n % 8]}

# name: D, χ, (μ, ν), (A, B, C), σ as (x, y) in O_K with N(σ) = A, the parity of p where L can be nonzero
CASES = {
    "RVZ": (7, "1", (H, 0), (1, 1, 2), (1, 0), 0),
    "(41)": (7, "8", (0, 0), (1, 0, 7), (1, 0), 0),
    "(44) -4": (7, "-4", (H, H), (2, 3, 2), (0, 1), 1),
    "(44) -8": (7, "-8", (H, H), (1, 0, 7), (1, 0), 1),
    "(43) Y1 th3": (4, "1", (0, 0), (1, 0, 1), (1, 0), 0),
    "(43) Y1 eta": (4, "1", (H, H), (1, 0, 1), (1, 0), 1),
    "(43) Y8 th4": (4, "8", (0, H), (1, 0, 1), (1, 0), 0),
    "(42) X-4 th3": (3, "-4", (0, 0), (1, 1, 1), (1, 0), 0),
    "(42) X-8 th3": (3, "-8", (0, 0), (1, 0, 3), (1, 0), 0),
    "(42) X8 eta": (3, "8", (H, H), (1, 0, 3), (1, 0), 1),
    "(42) X1 eta z3": (3, "1", (H, H), (1, 1, 1), (1, 0), 1),             # κ = 4 at p ≡ 1 mod 3: L = 0 at even p
    "(42) X1 th2": (3, "1", (H, 0), (1, 0, 3), (1, 0), 0),
    "(42) X1 th4": (3, "1", (0, H), (1, 0, 3), (1, 0), 0),
}


def point(F, A, B, C):
    """z = (B + √−D′)/2A in K, with D′ = 4AC − B² = D s²"""
    Dp = 4 * A * C - B * B
    s2 = Fr(Dp, F.D)
    s = {Fr(1): 1, Fr(4): 2}[s2]
    sq = F.sqrt
    return (Fr(B + s * sq[0], 2 * A), Fr(s * sq[1], 2 * A)), Dp, s


def phi_weight(F, mu, nu, z, sigma):
    """c(m, n) at α = σ(mz − n), 0 off σ L_z"""
    si = F.inv(sigma)

    def W(a):
        u = F.mul(a, si)
        m = u[1] / z[1]
        n = m * z[0] - u[0]
        if m.denominator != 1 or n.denominator != 1:
            return 0
        m, n = int(m), int(n)
        return -1 if (int(2 * nu) * m + int(2 * mu) * n + m * n) % 2 else 1
    return W


def theta_weights(F, L, js):
    """1 on each ideal of norm 2^j (j in js), or 4^j over Q(√−3): λ^a λ̄^b over Q(√−7); with their exponents"""
    out = []
    for j in js:
        pairs = [(a, j - a) for a in range(j + 1)] if F.D == 7 else [(j,)]
        for ab in pairs:
            pi = (1, 0)
            for q, k in zip(L.pi, ab):
                pi = F.mul(pi, F.power(q, k))
            out.append((j, lambda a, pi=pi: 1 if F.divides(pi, a) else 0))
    return out


def norm_of(F, j):
    return {7: 2, 4: 2, 3: 4}[F.D] ** j


def lattices(F, s, ts):
    """M_t and the membership test of M_t (Z + (t/2s) √−D Z)"""
    out = []
    for t in ts:
        M = 1
        while (Fr(M * t, s).denominator != 1) or (F.dl and Fr(M * t, s) % 2 != 0):
            M *= 2
        bm = int(Fr(M * t, s))
        out.append((t, M, lambda a, M=M, bm=bm: F.ab(a)[0] % (2 * M) == 0 and F.ab(a)[1] % bm == 0))
    return out


def theta_value_weight(F, coeffs, lats):
    """2-adic part of Σ_t a_t M_t ε_D(Re α/M_t) [α ∈ Λ_t]: with ε_K factored out at odd D"""
    def W(a):
        tot = Fr(0)
        for c, (t, M, mem) in zip(coeffs, lats):
            if c == 0 or not mem(a):
                continue
            if F.D == 4:
                n = F.re(a) / M
                tot += c * M * kron(4, int(n))
            else:
                tot += c * M * kron(F.D, M)
        return tot
    return W


def L_weight(F, chi, k):
    """2-adic part of (1/w) ψ̄_fin(α)^(2k−1) χ(Nα), with ε_K factored out at odd D"""
    cond = {7: None, 4: (-2, 2), 3: (-2, 4)}[F.D]                      # (1 + i)³, 2√−3

    def W(a):
        if F.D == 7 and chi == "1":                                     # ψ has conductor √−7: every α counts
            return (H, Fr(0))
        if not F.odd(a):
            return (Fr(0), Fr(0))
        x = CHI[chi](F.norm(a))
        if x == 0:
            return (Fr(0), Fr(0))
        if F.D == 7:
            return (Fr(x, 2), Fr(0))
        if F.D == 3:                                                    # u = ε_K(α) ω^c, ω^c α ≡ 1 mod 2
            for u in [(1, 0), (-1, 1), (0, -1)]:                         # the cube roots of 1
                v = F.mul(u, a)
                if (v[0] - 1) % 2 == 0 and v[1] % 2 == 0:
                    ub = F.power(F.conj(u), (2 * k - 1) % 6)
                    return (Fr(x * ub[0], 6), Fr(x * ub[1], 6))
            raise ValueError(a)
        for u in F.units:
            v = F.mul(u, a)
            if F.divides(cond, (v[0] - 1, v[1])):
                ub = F.power(F.conj(u), (2 * k - 1) % 4)
                return (Fr(x * ub[0], 4), Fr(x * ub[1], 4))
        raise ValueError(a)
    return W


def memo(W, F, A):
    cache = {}

    def M(a):
        key = F.reduce(a, A)
        if key not in cache:
            cache[key] = W(key)
        return cache[key]
    return M


def run(name, verbose=True):
    D, chi, (mu, nu), (A, B, C), sigma, par = CASES[name]
    F = Field(D)
    z, Dp, s = point(F, A, B, C)
    assert F.norm(sigma) == A
    Lc = Ledger(F, 5)
    js = list(range(6)) if D != 3 else list(range(4))
    cols = theta_weights(F, Lc, js)
    thetas = [T for _, T in cols]
    ts = [norm_of(F, j) for j in js]
    Wphi = phi_weight(F, mu, nu, z, sigma)
    assert Lc.stable(Wphi) and all(Lc.stable(T) for T in thetas)
    Wphi = memo(Wphi, F, Lc.A)
    thetas = [memo(T, F, Lc.A) for T in thetas]
    sol, nrows = decompose(Lc, Wphi, thetas, {4: 2 * Lc.A, 3: Lc.A, 7: 0}[D])
    out = {"name": name, "D′": Dp, "rows": nrows}
    if sol is None:
        out["decomposition"] = None
        if verbose:
            print(f"{name}: Φ is not Σ a_t Θ_O(t w) on averaged weights ({nrows} distinct rows)")
        return out
    if isinstance(sol, tuple):                                          # ideals of one norm have one theta series
        sol = sol[1]
    coeffs = [sum((c for (jj, _), c in zip(cols, sol) if jj == j), Fr(0)) for j in js]
    out["a_t"] = {t: c for t, c in zip(ts, coeffs) if c != 0}
    lats = lattices(F, s, ts)
    Lv = Ledger(F, 6)
    Wt = theta_value_weight(F, coeffs, lats)
    assert Lv.stable(Wt)
    Wt = memo(Wt, F, Lv.A)
    res = {}
    if D == 7:
        Wl = L_weight(F, chi, 1)
        assert Lv.stable(lambda a: Wl(a)[0])
        Wl = memo(Wl, F, Lv.A)
        top = Lv.A + 2 ** (Lv.A - 2)
        ratios, nz = value_split(Lv, Wt, lambda a: Wl(a)[0], top)
        res["all p"] = (ratios, nz)
    else:
        e_top = 2 * Lv.A if D == 4 else Lv.A
        for p in range(12):
            Wl = L_weight(F, chi, p + 1)
            assert Lv.stable(Wl)
            Wl = memo(Wl, F, Lv.A)
            ratios, nz = value_other(Lv, lambda a: (Wt(a), Fr(0)), Wl, p, e_top)
            res[p] = (ratios, nz)
    out["kappa"] = res
    if verbose:
        print(f"{name}: D′ = {Dp}, a_t = {out['a_t']}, M_t = {[M for _, M, _ in lats]}, {nrows} rows")
        for key, (ratios, nz) in res.items():
            if ratios is None:
                print(f"   p = {key}: mismatch {nz}")
            else:
                print(f"   p = {key}: ratio {sorted(ratios, key=str)} on {nz} classes")
    return out


def run_x1(verbose=True):
    """(42) at χ = 1: Φ₂ + Φ₄ = 2 Θ_O(4w) by the count, and Φ₄ − Φ₂ = (2/π) Σ' (12/m)(−4/n) (4mw + n)^(−1),
    whose lattice sum at w₀ = i/(4√3) is 3 f(√−3) Σ_β W_G(β) f(β) over β = m − n√−3, W_G = (12/m)(−4/n).
    That sum is imaginary, so the count runs on √−3 W_G, and κ_G is the ratio for √−3 Σ W_G f.
    The sign comes from (23) with a = 2 at z = (−1 + √−3)/2: there Φ_× = Σ (−1)^n i^(mn) q^(m² + mn + n²), with
    ∂^p at the same w₀, and κ_× is the ratio for the weight of Re Φ_×."""
    F = Field(3)
    z, Dp, s = point(F, 1, 0, 3)
    Lc = Ledger(F, 5)
    cols = theta_weights(F, Lc, range(4))
    W2 = phi_weight(F, H, 0, z, (1, 0))
    W4 = phi_weight(F, 0, H, z, (1, 0))
    sol, nrows = decompose(Lc, lambda a: W2(a) + W4(a), [T for _, T in cols], Lc.A)
    sol = sol[1] if isinstance(sol, tuple) else sol
    coeffs = [sum((c for (jj, _), c in zip(cols, sol) if jj == j), Fr(0)) for j in range(4)]
    lats = lattices(F, s, [norm_of(F, j) for j in range(4)])
    Lv = Ledger(F, 6)
    Wt = memo(theta_value_weight(F, coeffs, lats), F, Lv.A)

    def WG(a):
        x, y = F.ab(a)                                                  # β = (x + y√−3)/2 = m − n√−3
        if x % 2 or y % 2:
            return (Fr(0), Fr(0))
        c = kron(4, x // 2) * kron(4, -(y // 2))                        # (12/m) = (−4/m) ε_K(β)
        return (Fr(-c), Fr(2 * c))                                      # times √−3: W_G(β̄) = −W_G(β)
    WG = memo(WG, F, Lv.A)
    assert Lv.stable(WG)

    def WR(a):                                                          # α = m(ω − 1) − n: m = y, n = −x − y
        m, n = a[1], -a[0] - a[1]
        sg = -1 if n % 2 else 1
        return {0: sg, 2: -sg}.get((m * n) % 4, 0)                     # (−1)^n Re i^(mn)
    assert Lc.stable(WR)
    WR = memo(WR, F, Lc.A)
    solx, nrx = decompose(Lc, WR, [memo(T, F, Lc.A) for _, T in cols], Lc.A)
    solx = solx[1] if isinstance(solx, tuple) else solx
    cx = [sum((c for (jj, _), c in zip(cols, solx) if jj == j), Fr(0)) for j in range(4)]
    Wx = memo(theta_value_weight(F, cx, lats), F, Lv.A)
    out = {"a_t": {norm_of(F, j): c for j, c in enumerate(coeffs) if c != 0},
           "a_t cross": {norm_of(F, j): c for j, c in enumerate(cx) if c != 0}, "plus": {}, "genus": {}, "cross": {}}
    for p in range(12):
        Wl = memo(L_weight(F, "1", p + 1), F, Lv.A)
        out["plus"][p] = value_other(Lv, lambda a: (Wt(a), Fr(0)), Wl, p, Lv.A)
        out["genus"][p] = value_other(Lv, WG, Wl, p, Lv.A)
        out["cross"][p] = value_other(Lv, lambda a: (Wx(a), Fr(0)), Wl, p, Lv.A)
    if verbose:
        print(f"(42) X1: Φ₂ + Φ₄ = Σ a_t Θ_O(t w), a_t = {out['a_t']}, {nrows} rows; "
              f"Re Φ_× = Σ a_t Θ_O(t w), a_t = {out['a_t cross']}, {nrx} rows")
        for p in range(12):
            line = []
            for key, lab in (("plus", "κ₊"), ("genus", "κ_G"), ("cross", "κ_×")):
                r, n = out[key][p]
                line.append(f"{lab} {sorted(r, key=str) if r is not None else n}")
            print(f"   p = {p}: " + ", ".join(line) + f" on {out['cross'][p][1]} classes")
    return out


if __name__ == "__main__":
    names = sys.argv[1:] or list(CASES) + ["X1"]
    for nm in names:
        if nm == "X1":
            run_x1()
        else:
            run(nm)
