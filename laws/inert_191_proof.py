"""The finite steps of the proof of (191) at odd fundamental m, in proofs/inert-191.md.

(191): y_(−m) = ±2 g₊(m) P for the Heegner points of X0(d²). Theorem C of Gross, Kohnen and Zagier gives
y_(−m) = c(n, r) y_f for (−m, 2d²) = 1 and a Jacobi form φ_f of weight 2 and index d²; the proof shows that
c(n, r) = κ g₊(m) and fixes κ and the sign from one m. The steps:

  hyp    the hypotheses of Theorem C at E: conductor d², CM by Q(√−d), root number −1 (so f has eigenvalue +1 under
         the Fricke involution and lies in S₂(Γ0*(d²))), E(Q) without torsion, the Atkin–Lehner eigenvalue from
         PARI's newforms at d ≤ 43, and the Heegner forms of the script of (191): h(−m) classes for m odd
         and fundamental.
  char   the character of H(τ) = Σ_μ h_μ(4Nτ): the transformation of ϑ(w, z) = Σ e(n²w + nz) under Γ0(4) with
         the factor e(c z²/(4(cw + δ))), and H(γτ) = v_θ(γ)⁻¹ (cτ + δ)^(k−1/2) H(τ) on Jacobi forms E_{4,1}|V_N
         with N = 1, 9, 2, 3 (control: v_θ in place of v_θ⁻¹), and the Hecke relation of Skoruppa–Zagier (5) on
         E_{4,1}.
  space  at d = 11 and 19, PARI's S_3/2(Γ0(4d²)): the part V where T(p²) = a_p(E), and the part W of V in
         the plus space with (−m/d) ≠ −1: dimension 1, spanned by g₊. Controls: dimensions without the plus
         condition or without the class condition, and the form g₊|U(4), which has the other sign on m ≡ 7 mod 8.
  data   y_(−m) = s g₊(m) P at the odd fundamental m, per class of m mod 8, with the least m of each class.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_191_proof.py
       [--step hyp|char|space|data] [--d 11 19 ...] [--top T]
"""

import argparse
import math
import resource
import sys
import time
from fractions import Fraction

import cypari2

import inert_heegner as IH
from inert_weighted import CURVES, kohnen, legendre

JCM = {11: -32768, 19: -884736, 43: -884736000, 67: -147197952000, 163: -262537412640768000}
DATA_TOP = {11: 800, 19: 500, 43: 600, 67: 600}


def peak_mb():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss >> 20 if sys.platform == "darwin" else rss >> 10


def done(name, t0):
    print(f"  [{name}: {time.time() - t0:.0f} s, peak memory {peak_mb()} MB]", flush=True)


def new_pari(gb=2):
    pari = cypari2.Pari()
    pari.allocatemem(gb * 10**9)
    pari.set_real_precision(60)
    return pari


def step_hyp(pari, d):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    N = int(pari.ellglobalred(E)[0])
    assert N == d * d and int(E.j()) == JCM[d] and int(pari.elltors(E)[0]) == 1
    rootno = int(pari.ellrootno(E))
    assert rootno == -1
    rank = pari.ellanalyticrank(E)
    assert int(rank[0]) == 1
    P = pari.ellsaturation(E, [pari.ellheegner(E)], 100)[0]
    print(f"d = {d}: conductor {N}, j = {JCM[d]} (CM by Q(√−{d})), E(Q) torsion free, root number {rootno}, "
          f"analytic rank 1 with L'(E,1) = {float(rank[1]):.6f}, P = {P}, height {float(pari.ellheight(E, P)):.6f}")
    if d <= 43:
        mf = pari.mfinit([N, 2], 0)
        an = [int(x) for x in pari.ellan(E, 40)]
        w = None
        for F, eps in zip(pari.mfeigenbasis(mf), pari.mfatkineigenvalues(mf, N)):
            if [str(x) for x in pari.mfcoefs(F, 40)[1:]] == [str(x) for x in an]:
                w = eps[0]
        assert w == 1
        print(f"  newform of E in S₂(Γ0({N})): Atkin–Lehner eigenvalue of w_N is {w}, sign of the functional "
              f"equation is −w = {-w}: f ∈ S₂(Γ0*({N}))")
    hits, tested = 0, 0
    for m in range(3, 400):
        if m % 4 != 3 or m % d == 0 or not pari.isfundamental(-m) or legendre(-m, d) != 1:
            continue
        beta = next(b for b in range(2 * N) if (b * b + m) % (4 * N) == 0)
        forms = IH.heegner_forms(pari, N, -m, beta)
        assert len(forms) == int(pari.qfbclassno(-m)) and all(math.gcd(math.gcd(A, B), C) == 1 for A, B, C in forms)
        assert all(A % N == 0 and (B - beta) % (2 * N) == 0 and B * B - 4 * A * C == -m for A, B, C in forms)
        tested += 1
        hits += len(forms)
    print(f"  Heegner forms of the script of (191): h(−m) primitive forms with N | A, B ≡ β (2N) at {tested} odd "
          f"fundamental m < 400, {hits} forms in all, with weight 1/3 at D = −3 (GKZ p. 499)")
    degs = 0
    for m in range(3, 400, 4):
        if m % d == 0 or legendre(-m, d) != 1:
            continue
        total = Fraction(0)
        for f in range(1, math.isqrt(m) + 1):
            if m % (f * f) == 0 and (-m // (f * f)) % 4 in (0, 1):
                total += Fraction(int(pari.qfbclassno(-m // (f * f))), {3: 3, 4: 2}.get(m // (f * f), 1))
        assert total == Fraction(str(pari.qfbhclassno(m)))
        degs += 1
    print(f"  weights of the script, summed over f² | m with the weights 1/3, 1/2 at the discriminants −3, −4: "
          f"the Hurwitz class number H(m), the degree of P_(D,r) (GKZ p. 542), at {degs} odd m < 400")
    IH.setup(pari, d)
    worst = 0.0
    for delta in (1, 3, 5):
        a = pow(delta, -1, N)
        b = (a * delta - 1) // N
        pari(f"t = (-{delta} + I) / {N}")
        diff = pari(f"phi(({a} * t + {b}) / ({N} * t + {delta})) - phi(t)")
        x = pari("coords")(diff)
        worst = max(worst, max(abs(float(x[i, 0] - pari.round(x[i, 0]))) for i in range(2)))
    assert worst < 1e-20
    print(f"  periods: φ(γτ) − φ(τ) lies in the period lattice of E to {worst:.0e} at three γ ∈ Γ0({N}) "
          f"(Manin constant 1 on this test)")
    done("hyp", t0)


def kron(pari, D, n):
    return int(pari.kronecker(D, n))


def bernoulli3(x):
    return x**3 - Fraction(3, 2) * x**2 + Fraction(1, 2) * x


def vartheta(w, z):
    import cmath
    return sum(cmath.exp(2j * math.pi * (n * n * w + n * z)) for n in range(-150, 151))


def cohen3(pari, N):
    """Cohen's H(3, N), the coefficient of E_{4,1}(τ, z) at 4n − r² = N, up to the factor of the constant term"""
    if N == 0:
        return Fraction(-1, 252)
    if (-N) % 4 not in (0, 1):
        return Fraction(0)
    s, t = 1, 1
    for p, e in [(int(p), int(e)) for p, e in zip(*[pari.factor(N)[i] for i in (0, 1)])]:
        s *= p ** (e % 2)
        t *= p ** (e // 2)
    D, f = (-s, t) if s % 4 == 3 else (-4 * s, t // 2)
    a = abs(D)
    bchi = Fraction(a) ** 2 * sum(kron(pari, D, x) * bernoulli3(Fraction(x, a)) for x in range(1, a + 1))
    tot = sum(int(pari.moebius(q)) * kron(pari, D, q) * q**2 * int(pari.sigma(f // q, 5))
              for q in range(1, f + 1) if f % q == 0)
    return -bchi / 3 * tot


def jacobi_coeff(pari, N):
    """c(n, r) of E_{4,1}|V_N: Σ_{a | (n, r, N)} a³ c₁(N n/a², r/a)"""
    def c(n, r):
        g = math.gcd(math.gcd(n, r), N)
        return sum(a**3 * cohen3(pari, 4 * (N * n // (a * a)) - (r // a) ** 2) for a in range(1, g + 1) if g % a == 0)
    return c


def theta(t):
    import cmath
    return sum(cmath.exp(2j * math.pi * n * n * t) for n in range(-150, 151))


def evaluate(coef, t):
    import cmath
    return sum(x * cmath.exp(2j * math.pi * m * t) for m, x in enumerate(coef))


def step_char(pari, ns=(1, 9, 2, 3)):
    import cmath
    import random
    t0 = time.time()
    random.seed(1)
    worst, worst_ctl = 0.0, 1e9
    for _ in range(40):
        c = 4 * random.randint(1, 3)
        delta = random.choice([x for x in range(-15, 16) if math.gcd(x, c) == 1])
        a = pow(delta, -1, c)
        b = (a * delta - 1) // c
        w = complex(random.uniform(-.5, .5), random.uniform(.3, .6))
        z = complex(random.uniform(-.5, .5), random.uniform(-.2, .2))
        gw = (a * w + b) / (c * w + delta)
        v = theta(gw) / (cmath.sqrt(c * w + delta) * theta(w))
        lhs = vartheta(gw, z / (c * w + delta))
        e = cmath.exp(2j * math.pi * c * z * z / (4 * (c * w + delta)))
        rhs = v * cmath.sqrt(c * w + delta) * e * vartheta(w, z)
        ctl = v * cmath.sqrt(c * w + delta) / e * vartheta(w, z)
        worst = max(worst, abs(lhs - rhs) / abs(lhs), abs(v**4 - 1))
        worst_ctl = min(worst_ctl, abs(lhs - ctl) / abs(lhs))
    print(f"ϑ(γw, z/(cw+δ)) = v_θ(γ) (cw+δ)^(1/2) e(c z²/(4(cw+δ))) ϑ(w, z) at 40 random γ ∈ Γ0(4): "
          f"relative error {worst:.1e}; control, e(−c z²/…): least error {worst_ctl:.2f}")
    assert worst < 1e-9 and worst_ctl > 1e-3
    err_s, ctl_s = 0.0, 1e9
    for N in (3, 5, 9):
        tau = complex(random.uniform(-.5, .5), random.uniform(.4, 1.0))
        z = complex(random.uniform(-.3, .3), random.uniform(-.2, .2))
        for mu in range(2 * N):
            def thmu(t, zz, mu=mu):
                rs = range(mu - 120 * N, mu + 120 * N, 2 * N)
                return sum(cmath.exp(2j * math.pi * (r * r * t / (4 * N) + r * zz)) for r in rs)
            lhs = thmu(-1 / tau, z / tau)
            for sg, store in ((-1, "err"), (1, "ctl")):
                rhs = cmath.sqrt(tau / (2j * N)) * cmath.exp(2j * math.pi * N * z * z / tau) * sum(
                    cmath.exp(sg * 2j * math.pi * mu * nu / (2 * N)) * thmu(tau, z, nu) for nu in range(2 * N))
                if store == "err":
                    err_s = max(err_s, abs(lhs - rhs) / abs(lhs))
                else:
                    ctl_s = min(ctl_s, abs(lhs - rhs) / abs(lhs)) if mu % N else ctl_s
    print(f"θ_μ(−1/τ, z/τ) = (τ/2Ni)^(1/2) e(N z²/τ) Σ_ν e(−μν/2N) θ_ν(τ, z) at N = 3, 5, 9: relative error "
          f"{err_s:.1e}; control, e(+μν/2N): least error {ctl_s:.2f}; v_θ⁴ = 1 at the 40 γ above (largest error in the "
          f"first line)")
    assert err_s < 1e-8 and ctl_s > 1e-3
    k = 4
    for N in ns:
        c = jacobi_coeff(pari, N)
        M = 4 * N * 40
        coef = []
        for m in range(M + 1):
            tot = Fraction(0)
            for mu in range(2 * N):
                if (mu * mu + m) % (4 * N) == 0:
                    tot += c((mu * mu + m) // (4 * N), mu)
            coef.append(float(tot))
        c4 = 4 * N
        errs, ctl = [], []
        for delta in (1, 5, 7, 11, 13, 17, 19, 23):
            if math.gcd(delta, c4) != 1:
                continue
            a = pow(delta, -1, c4)
            b = (a * delta - 1) // c4
            tau = complex(-delta / c4, 1 / c4)
            gt = (a * tau + b) / (c4 * tau + delta)
            v = theta(gt) / (cmath.sqrt(c4 * tau + delta) * theta(tau))
            r = evaluate(coef, gt) / (cmath.sqrt(c4 * tau + delta) ** (2 * k - 1) * evaluate(coef, tau))
            errs.append(abs(r - 1 / v))
            ctl.append(abs(r - v))
        print(f"  E_{{4,1}}|V_{N}: H(γτ) / ((cτ+δ)^(7/2) H(τ)) = v_θ(γ)⁻¹ at γ ∈ Γ0({c4}) with δ = 1, 5, 7, …: "
              f"largest error {max(errs):.1e}; control v_θ(γ): largest error {max(ctl):.2f}")
        assert max(errs) < 1e-7 and max(ctl) > 1.0
    bad = 0
    for ell in (2, 3, 5):
        for D in range(-1, -400, -1):
            if D % 4 not in (0, 1):
                continue
            val = cohen3(pari, -ell * ell * D) + kron(pari, D, ell) * ell**2 * cohen3(pari, -D)
            if D % (ell * ell) == 0:
                val += ell**5 * cohen3(pari, -D // (ell * ell))
            bad += val != (1 + ell**5) * cohen3(pari, -D)
    print(f"  Hecke relation c(ℓ²D) + (D/ℓ) ℓ^(k−2) c(D) + ℓ^(2k−3) c(D/ℓ²) = (1 + ℓ^5) c(D) for E_{{4,1}} (k = 4), "
          f"ℓ = 2, 3, 5 and −400 < D < 0: {bad} failures")
    assert bad == 0
    done("char", t0)


def space_part(pari, d, top):
    t0 = time.time()
    E = pari.ellinit(CURVES[d])
    mf = pari.mfinit([4 * d * d, pari("3/2")], 1)
    dim = int(pari.mfdim(mf))
    K = pari.matid(dim)
    used = []
    for p in [p for p in (3, 5, 7) if p != d]:
        K = K * pari.matker((pari.mfheckemat(mf, p * p) - pari.ellap(E, p)) * K)
        used.append(p)
    V = pari.mfcoefs(mf, top) * K
    print(f"d = {d}: dim S_3/2(Γ0({4 * d * d})) = {dim}; T(p²) = a_p(E) at p in {used}: dimension {len(K)}")

    def kernel(cond):
        off = [m for m in range(1, top + 1) if cond(m)]
        return pari.matker(pari.matrix(len(off), len(K), [V[m, j] for m in off for j in range(len(K))]))

    dims = {
        "plus, (−m/d) ≠ −1 (d | m allowed)": kernel(lambda m: m % 4 in (1, 2) or legendre(-m, d) == -1),
        "plus, (−m/d) = 1 only": kernel(lambda m: m % 4 in (1, 2) or legendre(-m, d) != 1),
        "plus, (−m/d) = −1 only": kernel(lambda m: m % 4 in (1, 2) or legendre(-m, d) != -1),
        "plus, no class condition": kernel(lambda m: m % 4 in (1, 2)),
        "no plus, (−m/d) ≠ −1": kernel(lambda m: legendre(-m, d) == -1),
    }
    for name, ker in dims.items():
        print(f"  {name}: dimension {len(ker)}, coefficients checked at 1 ≤ m ≤ {top}")
    W = dims["plus, (−m/d) ≠ −1 (d | m allowed)"]
    assert len(W) == 1 and len(dims["plus, (−m/d) = 1 only"]) == 1 and len(dims["plus, no class condition"]) == 2
    w = [sum(V[m, j] * W[0][j] for j in range(len(K))) for m in range(top + 1)]
    gg = kohnen(pari, d, CURVES[d], top)
    g = gg[1]
    scale = next(Fraction(int(pari.numerator(w[m])), int(pari.denominator(w[m]))) / int(g[m]) for m in range(1, top + 1)
                 if g[m])
    same = all(Fraction(int(pari.numerator(w[m])), int(pari.denominator(w[m]))) == scale * int(g[m])
               for m in range(top + 1))
    print(f"  the form of W is {scale} × g₊ of inert_weighted.py at all m ≤ {top}: {same}")
    assert same
    gu = [int(g[4 * j]) for j in range(top // 4 + 1)]
    ok = [m for m in range(3, top // 4 + 1, 4) if m % d and legendre(-m, d) == 1 and g[m]]
    pat = all(gu[m] == (1 if m % 8 == 3 else -1) * int(g[m]) for m in ok)
    print(f"  g₊(4m) = +g₊(m) at m ≡ 3 mod 8 and −g₊(m) at m ≡ 7 mod 8 at all {len(ok)} odd m ≤ {top // 4} with "
          f"g₊(m) ≠ 0: {pat}, so g₊|U(4), a form of V in the class (−m/d) ≠ −1, has the other sign on the odd m "
          f"of 7 mod 8 and is not in the plus space")
    assert pat
    rows = [[int(x) for x in gg[c][:top // 4 + 1]] for c in (1, -1)]
    rows += [[int(gg[c][4 * j]) for j in range(top // 4 + 1)] for c in (1, -1)]
    rank = int(pari.matrank(pari.matrix(4, top // 4 + 1, [x for r in rows for x in r])))
    print(f"  g₊, g₋, g₊|U(4), g₋|U(4) lie in V and have rank {rank} on m ≤ {top // 4}, and dim V = {len(K)}: "
          f"V is their span: {rank == len(K)}")
    assert rank == len(K)
    done("space", t0)


def step_space(pari, ds, top):
    for d in ds:
        space_part(pari, d, top)


def step_data(pari, d, top):
    t0 = time.time()
    N = d * d
    g, _ = IH.forms(pari, d, top)
    IH.setup(pari, d)
    rows = {3: [], 7: []}
    nonfund = 0
    for m in range(3, top + 1):
        if m % 4 != 3 or m % d == 0 or legendre(-m, d) != 1:
            continue
        beta = next(b for b in range(2 * N) if (b * b + m) % (4 * N) == 0)
        rows[m % 8].append((m, IH.trace(pari, d, -m, beta), Fraction(g[m])))
        nonfund += not pari.isfundamental(-m)
    allrows = rows[3] + rows[7]
    print(f"d = {d}, P = {pari('P')}: odd m ≤ {top} with d ∤ m and (−m/{d}) = 1: {len(allrows)}, {nonfund} not "
          f"fundamental")
    consts = set()
    for cl in (3, 7):
        r = rows[cl]
        ratios = sorted({str(y / gm) for _, y, gm in r if gm})
        zeros = all((y == 0) == (gm == 0) for _, y, gm in r)
        m0, y0, g0 = next((m, y, gm) for m, y, gm in r if gm)
        print(f"  m ≡ {cl} mod 8: {len(r)} values, y/g₊ = {', '.join(ratios)}, y = 0 exactly where g₊ = 0: {zeros}, "
              f"zero at {sum(1 for _, _, gm in r if not gm)}; least m with g₊ ≠ 0: m = {m0}, y = {y0} P, g₊ = {g0}")
        consts |= set(ratios)
        assert zeros
    assert len(consts) == 1
    s = {3: 1, 7: -1}
    wrong = sum(1 for cl in (3, 7) for m, y, gm in rows[cl] if gm and y == Fraction(next(iter(consts))) * s[cl] * gm)
    nz = sum(1 for _, _, gm in allrows if gm)
    print(f"  control, g₊ with the sign of m mod 8 (the pattern of g₊|U(4)): y = {next(iter(consts))}·(±g₊) P at "
          f"{wrong} of the {nz} nonzero values")
    assert wrong < nz
    done("data", t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--step", default="all")
    ap.add_argument("--d", type=int, nargs="*")
    ap.add_argument("--top", type=int, default=None)
    a = ap.parse_args()
    pari = new_pari()
    if a.step in ("hyp", "all"):
        for d in a.d or [11, 19, 43, 67, 163]:
            step_hyp(pari, d)
    if a.step in ("char", "all"):
        step_char(pari)
    if a.step in ("space", "all"):
        step_space(pari, a.d or [11, 19], a.top or 3000)
    if a.step in ("data", "all"):
        for d in a.d or [11, 19]:
            step_data(pari, d, a.top or DATA_TOP[d])


if __name__ == "__main__":
    main()
