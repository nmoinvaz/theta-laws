"""The level 4d² of the weighted counts of (190), by the Weil representation, at d = 11, 19, 43, 67 and 163.

For a form Q on L = Z³ with Gram matrix G, a prime q ∤ 4d, a linear form μ and a vector v isotropic mod q, the count
S(qm) is the m-th coefficient of F = Θ_w | U(q) = Σ_{x ∈ L, q | Q(x)} w(x) e((Q(x)/q) z), with
w(x) = (μ(x)/d) ω(x mod q). The steps:

  weil     K₀ = {y ∈ qL : μ(y) ≡ 0 mod d} with the form Q/q is an even lattice with F = Σ_γ v(γ) θ_{K₀+γ}, v supported
           on L/K₀ ⊂ D = K₀'/K₀, v = v_q ⊗ v'' for D = D_q ⊕ D'', D_q = (L/qL, Q/q) and v_q = ω·1_{Q ≡ 0}. This
           checks, for the forms of the proof and for every class of the genus,
             D has order 2^a q³ d^b and D_q has order q³;
             the level of K₀ is q·l'' with l'' | 4d², so D'' has level l'' | 4d²;
             v_q is fixed by ρ_{D_q}(T) and ρ_{D_q}(S), exactly in Z[ζ_q];
           and proves F ∈ M_3/2(Γ0(4d²)) with the theta multiplier (proofs/inert-190.md, "The level 4d²").
           Controls: the indicator of the cone Q ≡ 0 mod q, ω with one sign changed, and a linear character on the cone
           are not fixed.
  numeric  without the theory: G(γz)/θ(γz)³ = G(z)/θ(z)³ at z = −δ/c + i/c for γ = (a b; c δ) with c = 4d², outside
           Γ0(4d²q²), from the series of F and of θ. Controls: the same series with ω replaced by a linear
           character on the cone, and by ω with one sign changed.

usage: uv run --with numpy --with sympy --with cypari2 python laws/inert_190_level.py --d 11 [--step weil|numeric]
"""

import argparse
import itertools
import math
import time

import cypari2
import numpy as np

from inert_190_proof import AUX, COMBOS, done, level, sublattice
from inert_weighted import EXPLICIT, counts, genus, gram, isotropic, legendre, points, unit_form


def table(G, v, q, kind="omega", flip=None):
    """weights on (Z/q)³ in the order of itertools.product: ω·1_{Q ≡ 0 mod q}, or the cone indicator, with the sign of
    the flip-th point of the support changed"""
    Ga, v = np.array(G, dtype=np.int64), np.array(v, dtype=np.int64)
    P = np.array(list(itertools.product(range(q), repeat=3)), dtype=np.int64)
    cone = (np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q == 0
    ip = (P @ Ga @ v) % q
    k = next(i for i in range(3) if v[i] % q)
    Lq = np.array([legendre(i, q) for i in range(q)], dtype=np.int64)
    w = Lq[ip]
    on = ip == 0
    w[on] = Lq[(P[on, k] * pow(int(v[k]), -1, q)) % q]
    if kind == "cone":
        w = np.ones_like(w)
    elif kind == "linear":
        u = next(np.array(e) for e in itertools.product(range(2), repeat=3)
                 if (np.array(e) @ Ga @ np.array(e) // 2) % q)
        w = Lq[(P @ Ga @ u) % q]
    w = np.where(cone, w, 0)
    if flip is not None:
        w[np.flatnonzero(w)[flip]] *= -1
    return P, w


def fixed_by_S(G, P, w, q):
    """ρ(S) v = v for D_q = ((Z/q)³, Q/q), exactly: conj(Σ_x ζ^Q(x)) · Σ_δ ζ^(−B(γ,δ)) v(δ) = q³ v(γ) in Z[ζ_q] for
    every γ, where elements are polynomials mod ζ^q − 1 and equality in Z[ζ_q] is equality up to a constant vector"""
    Ga = np.array(G, dtype=np.int64)
    Qv = (np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q
    cg = np.bincount((-Qv) % q, minlength=q).astype(np.int64)
    circ = np.array([[cg[(k - j) % q] for j in range(q)] for k in range(q)], dtype=np.int64)
    supp = np.flatnonzero(w)
    for lo in range(0, len(P), 2000):
        B = (P[lo:lo + 2000] @ Ga @ P[supp].T) % q
        W = np.stack([((B == (-j) % q) * w[supp]).sum(1) for j in range(q)], axis=1)
        diff = W @ circ.T
        diff[:, 0] -= q ** 3 * w[lo:lo + 2000]
        if not (diff == diff[:, :1]).all():
            return False
    return True


def milgram(G, P, q):
    """the Witt invariant exponent k with Σ_x e(Q(x)/q) = √(q³) e(k/8), from the norm and the numerical sum"""
    Ga = np.array(G, dtype=np.int64)
    s = np.exp(2j * np.pi * ((np.einsum("ni,ij,nj->n", P, Ga, P) // 2) % q) / q).sum() / q ** 1.5
    k = round(float(np.angle(s)) * 4 / np.pi) % 8
    assert abs(s - np.exp(2j * np.pi * k / 8)) < 1e-9
    return k


def structure(pari, G, mu, d, q):
    """the Gram matrix of K₀, its determinant, level, and the level l'' of its non-q part"""
    G0 = sublattice(pari, G, mu, d, q)
    assert all(x % q == 0 for r in G0 for x in r) and all(G0[i][i] % (2 * q) == 0 for i in range(3))
    GK = [[x // q for x in r] for r in G0]
    det = int(pari.matdet(gram(pari, GK)))
    fac = {int(p): int(e) for p, e in zip(*pari.factor(det))}
    assert set(fac) <= {2, q, d} and fac[q] == 3
    N = level(pari, GK)
    assert N % q == 0 and N % (q * q) != 0
    return det, fac, N, N // q


def check_form(pari, d, q, G, mu, v):
    """the finite conditions of the theorem on one form; also returns the Witt exponent of D_q"""
    assert int(pari.matdet(gram(pari, G))) % q and math.gcd(q, 2 * d) == 1
    _, fac, N, lq = structure(pari, G, mu, d, q)
    assert (4 * d * d) % lq == 0
    P, w = table(G, v, q)
    assert fixed_by_S(G, P, w, q)
    return fac, N, milgram(G, P, q)


def controls(pari, d, q, G, v):
    """whether the cone indicator, ω with one sign changed, and the character (⟨u, x⟩/q) of a non-isotropic u on the
    cone are fixed by ρ(S)"""
    return tuple(fixed_by_S(G, *table(G, v, q, kind, flip), q)
                 for kind, flip in (("cone", None), ("omega", 0), ("linear", None)))


FORMS_19_Q3 = [
    ([[18, -8, -6], [-8, 88, 28], [-6, 28, 154]], (18, 11, 13), (1, 0, 0)),
    ([[10, -2, -4], [-2, 122, 16], [-4, 16, 184]], (10, 17, 15), (1, 0, 1)),
    ([[8, -4, -4], [-4, 154, -36], [-4, -36, 192]], (8, 15, 15), (0, 0, 1)),
    ([[58, -8, -6], [-8, 64, -28], [-6, -28, 74]], (1, 11, 13), (1, 0, 1)),
    ([[42, -2, -14], [-2, 58, 26], [-14, 26, 106]], (4, 17, 5), (1, 0, 0)),
    ([[42, -16, -14], [-16, 64, -20], [-14, -20, 106]], (4, 3, 5), (1, 0, 0)),
    ([[24, -4, -4], [-4, 26, -12], [-4, -12, 368]], (5, 15, 15), (1, 0, 0)),
    ([[16, -4, -4], [-4, 58, 20], [-4, 20, 248]], (16, 15, 15), (1, 1, 0)),
]

ROWS, CLASSES = {}, {}


def classes(pari, d):
    if d not in CLASSES:
        CLASSES[d] = genus(pari, d)
    return CLASSES[d]


def proof_rows(pari, d, q):
    if (d, q) not in ROWS:
        ROWS[d, q] = proof_rows_(pari, d, q)
    return ROWS[d, q]


def proof_rows_(pari, d, q):
    """(G, μ, v) of the forms in the proof's combinations: FORMS_19_Q3 are those of `solved` in inert_190_proof.py
    (867 s); at d = 163 the first classes of the genus, as the combinations are found in inert_190_proof.py by a
    16 minute run"""
    if d in EXPLICIT and EXPLICIT[d]["q"] == q:
        rows = [r for cls in (1, -1) for r in EXPLICIT[d]["forms"][cls]]
    elif (d, q) == (19, 3):
        return FORMS_19_Q3
    elif d in COMBOS:
        rows = [r for cls in (1, -1) for r in COMBOS[d][cls]]
    elif d == 163:
        return [(G, unit_form(G, d), isotropic(G, q)) for G in classes(pari, d)[:20]]
    else:
        raise ValueError((d, q))
    return [r[:3] for r in rows]


def step_weil(pari, d, q):
    t0 = time.time()
    rows = proof_rows(pari, d, q)
    print(f"weil: d = {d}, q = {q}: {len(rows)} forms of the proof's combinations", flush=True)
    seen = {}
    for G, mu, v in rows:
        fac, N, k = check_form(pari, d, q, G, mu, v)
        seen[(N, k, tuple(sorted(fac.items())))] = seen.get((N, k, tuple(sorted(fac.items()))), 0) + 1
    for (N, k, fac), n in sorted(seen.items()):
        print(f"  {n} forms: level of K₀ = {N} = {q}·{N // q}, {N // q} | {4 * d * d}; det K₀ = "
              f"{' '.join(f'{p}^{e}' for p, e in fac)}; Σ e(Q/q) = √{q ** 3} e({k}/8); v_q fixed by ρ(S) and ρ(T)",
              flush=True)
    G, mu, v = rows[0]
    ctl = controls(pari, d, q, G, v)
    assert not any(ctl)
    print(f"  controls on the first form, v_q = cone indicator, ω with one sign changed, (⟨u, x⟩/{q}) on the cone, "
          f"u not isotropic: fixed by ρ(S): {ctl}", flush=True)
    cl = classes(pari, d)
    levels, bad = {}, 0
    for G in cl:
        mu, v = unit_form(G, d), isotropic(G, q)
        if int(pari.matdet(gram(pari, G))) % q == 0:
            continue
        fac, N, k = check_form(pari, d, q, G, mu, v)
        levels[N] = levels.get(N, 0) + 1
        bad += any(controls(pari, d, q, G, v))
    assert bad == 0
    print(f"  all {sum(levels.values())} classes of the genus of level 4d² and rank 1 mod d, with their own μ and an "
          f"isotropic v: the same conditions hold; levels of K₀: {dict(sorted(levels.items()))}; controls fixed at "
          f"{bad}", flush=True)
    done("weil", t0)


def weighted_counts(X, G, mu, d, q, w, top):
    """Σ_{Q(x) = q m} (μ(x)/d) w(x mod q), m ≤ top, for the weight table w of table()"""
    Ga = np.array(G, dtype=np.int64)
    Q = np.einsum("ni,ij,nj->n", X, Ga, X) // 2
    keep = (Q % q == 0) & (Q <= q * top)
    X, Q = X[keep], Q[keep]
    Ld = np.array([legendre(i, d) for i in range(d)], dtype=np.int64)
    idx = ((X % q) * np.array([q * q, q, 1])).sum(1)
    S = np.zeros(top + 1, dtype=np.int64)
    np.add.at(S, Q // q, Ld[(X @ np.array(mu, dtype=np.int64)) % d] * w[idx])
    return S


def theta_and_series(S, z, c):
    """Σ S(m) e(m z) for z with Re z = x/c: exact reduction of the phase, and θ(z) = Σ e(n² z)"""
    m = np.arange(len(S), dtype=np.int64)
    num = round(z.real * c)
    F = (S * np.exp(2j * np.pi * (((m * num) % c) / c + 1j * z.imag * m))).sum()
    n = np.arange(-int(4 * math.sqrt(c)) - 5, int(4 * math.sqrt(c)) + 6, dtype=np.int64)
    th = np.exp(2j * np.pi * (((n * n * num) % c) / c + 1j * z.imag * n * n)).sum()
    return F, th


def step_numeric(pari, d, q):
    t0 = time.time()
    c = 4 * d * d
    delta = next(t for t in (3, 5, 7, 9, 11) if math.gcd(t, c) == 1)
    b = next(b for b in range(1, delta + 1) if (1 + b * c) % delta == 0)
    a = (1 + b * c) // delta
    assert a * delta - b * c == 1 and c % (q * q) != 0
    z = complex(-delta / c, 1 / c)
    gz = (a * z + b) / (c * z + delta)
    top = int(5.2 * c)
    rows = proof_rows(pari, d, q)
    tested = 0
    for G, mu, v in [rows[0]] + rows[:0:-1]:
        tested += numeric_form(pari, d, q, G, mu, v, z, gz, top, c, (a, b, delta))
        if tested == min(2, len(rows)):
            break
    assert tested
    done("numeric", t0)


def numeric_form(pari, d, q, G, mu, v, z, gz, top, c, gamma):
    X = points(pari, G, q * top)
    print(f"numeric: d = {d}, q = {q}, γ = ({gamma[0]} {gamma[1]}; {c} {gamma[2]}), z = {z:.3e}, γz = {gz:.3e}, series "
          f"to m = {top}, {len(X)} lattice points, G = {G}", flush=True)
    res = {}
    if not weighted_counts(X, G, mu, d, q, table(G, v, q)[1], top).any():
        print("  the counts of this class are zero: skipped", flush=True)
        return False
    for name, kind, flip in (("ω", "omega", None), ("(⟨u, x⟩/q) on the cone", "linear", None),
                             ("ω, one sign changed", "omega", 0)):
        P, w = table(G, v, q, kind, flip)
        S = weighted_counts(X, G, mu, d, q, w, top)
        if name == "ω":
            ref = counts(X, G, d, mu, q, v, 300)
            assert (ref == S[:301]).all()
        Fz, tz = theta_and_series(S, z, c)
        Fg, tg = theta_and_series(S, gz, c)
        ratio = (Fg / tg ** 3) / (Fz / tz ** 3)
        res[name] = ratio
        print(f"  {name}: F(γz)/θ(γz)³ ÷ F(z)/θ(z)³ = {ratio:.12f}   (|F(z)| = {abs(Fz):.4g})", flush=True)
    assert abs(res["ω"] - 1) < 1e-8 and all(abs(r - 1) > 1e-3 for k, r in res.items() if k != "ω")
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=11, choices=(11, 19, 43, 67, 163))
    ap.add_argument("--q", type=int)
    ap.add_argument("--step", choices=("weil", "numeric"))
    a = ap.parse_args()
    pari = cypari2.Pari()
    pari.allocatemem(2 * 10 ** 9)
    q = a.q or AUX[a.d]
    if a.step in (None, "weil"):
        step_weil(pari, a.d, q)
    if a.step in (None, "numeric"):
        step_numeric(pari, a.d, q)


if __name__ == "__main__":
    main()
