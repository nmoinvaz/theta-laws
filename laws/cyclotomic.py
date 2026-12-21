"""Laws (201) and (202): the products ϑ_ψ·ϑ_ψ̄ of laws (197)–(200), over ε·Q, lie in Z[ζ_m + ζ_m⁻¹], and at a prime n
they are the character sums of one integer function e on (Z/n)^×. Laws (203), (205) and (206) on e: its sum of
squares as a weight-2 modular form, its value at 1, and its value at a/c as a function of λ mod a² + c².

At values v_h, h ∈ (Z/m)^×, of the characters ψ^h, β_h = v_h·v_(−h)/(ε·Q) is in Z[ζ_m]⁺ with σ_h(β_1) = β_h when
β_h = P(ζ_m^h) for one P = c_0 + Σ_k c_k·(x^k + x^(−k)) with integer c_k, k below φ(m)/2: the c_k are solved from
the φ(m)/2 conjugates. The controls solve them with the conjugates in an order that no σ_h gives, and at ε = i with
σ_h(ε) = χ₋₄(h)·i, as if ε were the i of Q(ζ_m).
"""

import math

import numpy as np

TOP_DEGREE = 12
TOP_BETA = 1e7


def coordinates(vals, hs, m):
    """the c_k with vals[i] = c_0 + Σ_k c_k·2cos(2πk·hs[i]/m)"""
    a = np.array([[1.0] + [2 * math.cos(2 * math.pi * k * h / m) for k in range(1, len(hs))] for h in hs])
    return np.linalg.solve(a, np.array(vals))


def integral(cs):
    return all(abs(x - round(x)) < 1e-4 + 1e-9 * abs(x) for x in cs)


def scrambled(hs, m):
    """an order of hs that is not h ↦ ±g·h for any g, or None"""
    shifts = [hs[1:] + hs[:1], [hs[1], hs[0]] + hs[2:], hs[::-1]]
    units = [g for g in range(1, m) if math.gcd(g, m) == 1]
    for perm in shifts:
        if not any(all(q in (h * g % m, -h * g % m) for h, q in zip(hs, perm)) for g in units):
            return perm
    return None


def pairs(c, key, hv, m, q, eps=1, alt_eps=None):
    """count (201) at the values hv[h], h ∈ (Z/m)^×, with the scrambled conjugates and alt_eps as controls"""
    hs = sorted(h for h in hv if 2 * h < m)
    beta = [hv[h] * hv[m - h] / (eps * q) for h in hs]
    if any(abs(v) < 1e-9 for v in beta):
        return
    c[key + ("201 n",)] += 1
    real = all(abs(v.imag) < 1e-6 * abs(v) for v in beta)
    c[key + ("201 real",)] += real
    if alt_eps is not None and alt_eps != eps:
        c[key + ("201 ε n",)] += 1
        c[key + ("201 ε",)] += all(abs((v * eps / alt_eps).imag) < 1e-6 * abs(v) for v in beta)
    if not real:
        return
    re = [v.real for v in beta]
    if max(abs(v) for v in re) > TOP_BETA or len(hs) > TOP_DEGREE:
        return
    c[key + ("201 tested",)] += 1
    c[key + ("201",)] += integral(coordinates(re, hs, m))
    if eps != 1:
        twisted = [(v / (1 if h % 4 == 1 else -1)).real for v, h in zip(beta, hs)]
        c[key + ("201 σ(ε) n",)] += 1
        c[key + ("201 σ(ε)",)] += integral(coordinates(twisted, hs, m))
    perm = scrambled(hs, m) if len(hs) > 2 else None
    if perm:
        c[key + ("201 scrambled n",)] += 1
        c[key + ("201 scrambled",)] += integral(coordinates(re, perm, m))


def ring(c, key, beta, p, par):
    """count (202) at a prime p from beta[j], the β of χ^j with χ(g) = e(1/(p − 1)) at the root g of the grid:
    e at g^i is (2/(p − 1))·Σ_j e(−ij/(p − 1))·beta[j] over the j of parity par; at par = 0 only e − e(1) is tested.
    Returns the integers e over the g^i, or e − e(1) at par = 0, or None where they are not integers"""
    c[key + ("202 n",)] += 1
    out = None
    for tag, vals in (("", beta), ("|β| ", [abs(v) for v in beta])):
        v = np.array([vals[j] if j % 2 == par else 0 for j in range(p - 1)], dtype=complex)
        e = np.fft.fft(v) / ((p - 1) / 2)
        if par == 0:
            e = e - e[0]
        if np.max(np.abs(e.imag)) > 1e-5 or np.max(np.abs(e.real - np.round(e.real))) > 1e-4:
            continue
        c[key + (tag + "202",)] += 1
        if tag:
            continue
        r = np.round(e.real).astype(int)
        top = int(np.max(np.abs(r)))
        c[key + (f"202 max {top}",)] += 1
        c[key + ("202 even",)] += bool(np.all(r % 2 == 0))
        c[key + ("202 at 1",)] += par == 1 and abs(r[0]) == top
        c[key + (("203", p, int(np.sum(r * r))),)] += 1
        c[key + (("204", p, tuple(int(x) for x in r)),)] += 1
        out = [int(x) for x in r]
    return out


def ring_composite(c, key, beta, ps, par):
    """count (202) at squarefree n = Π ps from the grid beta over Π Z/(p − 1), indexed as in ring: D is the
    transform of beta over the primitive ψ of parity par, minus its values with coordinates set to 1, by
    inclusion and exclusion, which leaves the transform at primitive ψ unchanged. Returns D as integers, or None"""
    shape = beta.shape
    grids = np.meshgrid(*[np.arange(s) for s in shape], indexing="ij")
    mask = (sum(grids) % 2 == par) & np.all([g != 0 for g in grids], axis=0)
    c[key + ("202 n",)] += 1
    out = None
    for tag, vals in (("", beta), ("|β| ", np.abs(beta))):
        e = np.fft.fftn(np.where(mask, vals, 0)) / (beta.size / 2)
        d = np.zeros(shape, dtype=complex)
        for sub in range(1 << len(shape)):
            idx = tuple(slice(0, 1) if sub >> i & 1 else slice(None) for i in range(len(shape)))
            d += (-1) ** bin(sub).count("1") * np.broadcast_to(e[idx], shape)
        if np.max(np.abs(d.imag)) > 1e-5 or np.max(np.abs(d.real - np.round(d.real))) > 1e-4:
            continue
        c[key + (tag + "202",)] += 1
        if tag:
            continue
        r = np.round(d.real).astype(int)
        c[key + (f"202 max {int(np.max(np.abs(r)))}",)] += 1
        c[key + ("202 even",)] += bool(np.all(r % 2 == 0))
        out = r
    return out


def kappa(u, t):
    """0, 1 or −1 as λ = (u + t·√−d)/2 is 1, ω or ω² mod 2, with ω = (1 + √−d)/2 and d ≡ 3 mod 8"""
    return 0 if u % 2 == 0 else 1 if (u - t) % 4 == 0 else -1


def first(c, key, beta, p, want, alt):
    """count (205): e at g = 1 from beta as in ring at odd ψ, against its predicted value want; alt is the
    prediction of the control, counted where want ≠ 0"""
    e1 = 2 / (p - 1) * sum(beta[j] for j in range(1, p - 1, 2))
    c[key + ("205 n",)] += 1
    c[key + ("205",)] += abs(e1 - want) < 1e-6
    c[key + ("205 zero",)] += want == 0
    if want:
        c[key + ("205 alt n",)] += 1
        c[key + ("205 alt",)] += abs(e1 - alt) < 1e-6


SLOPES = ((1, 1), (2, 1), (3, 1), (4, 1), (2, 3), (3, 4), (2, 5))


def conductor(c, key, beta, p, g0, norm, A, B, par=1, scale=1, sign=None):
    """count (206) at a prime p: e from beta as in ring, read at g ≡ a/c for each (a, c) in SLOPES, keyed by the
    class of λ = A + B·ω mod scale·(a² + c²) up to scalars, and mod scale·(a² + c² + 1) as the control, skipping
    moduli that share a factor with norm = N(λ); at par = 0, sign·(e − e(1)), or |e − e(1)| without a sign"""
    v = np.array([beta[j] if j % 2 == par else 0 for j in range(p - 1)], dtype=complex)
    e = np.fft.fft(v) / ((p - 1) / 2)
    e = np.round((e if par else sign * (e - e[0]) if sign else np.abs(e - e[0])).real).astype(int)
    at = {pow(g0, i, p): int(x) for i, x in enumerate(e)}
    for a, k in SLOPES:
        for tag, n in (("206", scale * (a * a + k * k)), ("206 control", scale * (a * a + k * k + 1))):
            if p <= n or math.gcd(norm, n) != 1:
                continue
            cls = min((A * s % n, B * s % n) for s in range(1, n) if math.gcd(s, n) == 1)
            c[key + ((tag, a, k, cls, at[a * pow(k, -1, p) % p], p),)] += 1


def conductor_report(t, name="e", mod="a² + c²"):
    """one line on (206) from the counts t, of e or of e − e(1) with a sign or absolute value, at the modulus mod"""
    out = []
    for tag in ("206", "206 control"):
        vals, primes, cases = {}, {}, 0
        for k, v in t.items():
            if isinstance(k, tuple) and k[0] == tag:
                vals.setdefault(k[1:4], set()).add(k[4])
                primes.setdefault(k[1:4], set()).add(k[5])
                cases += v
        many = [cls for cls in vals if len(primes[cls]) > 1]
        out.append((len(many), sum(len(vals[cls]) == 1 for cls in many), cases))
    return (f"(206): {name} at g = a/c, a/c in {', '.join(f'{a}/{k}' for a, k in SLOPES)}, over {out[0][2]} cases: one "
            f"value per class of λ mod {mod} at {out[0][1]} of the {out[0][0]} classes met at two primes or more; "
            f"control with a² + c² + 1: one value at {out[1][1]} of {out[1][0]}")


def first_report(t, rule, control):
    """one line on (205) from the counts t"""
    return (f"(205): e_1 = {rule} at {t['205']} of {t['205 n']}, zero at {t['205 zero']}; control, {control}: "
            f"{t['205 alt']} of {t['205 alt n']} nonzero")


def ring_report(t, name="e"):
    """one line on (202) from the counts t, of e at a prime or D at composite n"""
    tops = sorted((int(k.split()[-1]), v) for k, v in t.items() if isinstance(k, str) and k.startswith("202 max"))
    tops = ", ".join(f"{k} at {v}" for k, v in tops)
    at1 = f"; |e_1| the max at {t['202 at 1']}" if name == "e" else ""
    return (f"(202): {name} integral at {t['202']} of {t['202 n']} n and b, every {name}_g even at {t['202 even']}; "
            f"max |{name}_g|: {tops}{at1}; control |β| for β {t['|β| 202']} of {t['202 n']}")


GP_ORBITS = (
    "orbits203(N, B) = my(mf = mfinit([N, 2], 0), L = mfeigenbasis(mf), F = mffields(mf), "
    "w = mfatkineigenvalues(mf, N), out = vector(#L)); for(i = 1, #L, my(c = mfcoefs(L[i], B), P = F[i]); "
    "out[i] = [poldegree(P), w[i][1], vector(poldegree(P), k, vector(B + 1, n, "
    "if(type(c[n]) == \"t_POLMOD\", trace(c[n] * Mod(variable(P)^(k - 1), P)), c[n])))]); out"
)


def moment(t, level):
    """(203) from the pairs (p, Σ_g e_g²) in t: solve Σ e² = c·(p + 1) + Σ_f Tr(λ_f·a_p(f)) exactly over Q, with f
    over the Galois orbits of newforms of weight 2 and level `level` and λ_f in the Hecke field of f"""
    import cypari2

    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 8)
    pts = sorted({(k[1], k[2]) for k in t if isinstance(k, tuple) and k[0] == "203"})
    if len({p for p, _ in pts}) != len(pts) or len(pts) < 30:
        return f"(203): {len(pts)} primes, not tested"
    pari(GP_ORBITS)
    orbs = pari(f"orbits203({level}, {pts[-1][0]})")
    cols, owner = [], []
    for i, (dim, w, traces) in enumerate(orbs):
        for tr in traces:
            cols.append([tr[p] for p, _ in pts])
            owner.append((i, int(dim), int(w)))

    def solve(sel, ys):
        rows = [[p, 1] + [cols[j][r] for j in sel] for r, (p, _) in enumerate(pts)]
        a = pari.matrix(len(rows), len(rows[0]), [x for row in rows for x in row])
        if int(pari.matrank(a)) < len(rows[0]):
            return None
        x = pari.matinverseimage(a, pari.Col(ys))
        return None if len(x) == 0 else [pari(v) for v in x]

    ys = [s for _, s in pts]
    x = solve(range(len(cols)), ys)
    if x is None:
        return f"(203): no exact fit at level {level} over {len(pts)} primes"
    lam = {}
    for j, (i, dim, w) in enumerate(owner):
        lam.setdefault((i, dim, w), []).append(x[2 + j])
    a1 = x[0] + sum(x[2 + j] * orbs[i][2][j - owner.index((i, dim, w))][1] for j, (i, dim, w) in enumerate(owner))
    used = [k for k, v in lam.items() if any(v)]
    minus = [k for k in lam if k[2] == -1]
    s = (f"(203): Σ e² = c·(p + 1) + cusp part exactly at {len(pts)} of {len(pts)} primes, level {level}, "
         f"c = {x[0]}{'' if x[0] == x[1] else f' and {x[1]}'}; orbits (dim, w): "
         + ", ".join(f"({d}, {w:+d}) {'λ ≠ 0' if (i, d, w) in used else 'λ = 0'}" for i, d, w in lam)
         + f"; a_1 = c + Σ Tr λ_f = {a1}")
    if len(lam) == 1 and lam[next(iter(lam))][0] == -x[0]:
        s += f"; so Σ e² = {x[0]}·(p + 1 − a_p)"
    sel = [j for j, k in enumerate(owner) if k[2] != -1]
    s += f"; controls: without the w = −1 forms {'fits' if solve(sel, ys) else 'no fit'}"
    shifted = ys[1:] + ys[:1]
    s += f", Σ e² moved to the next prime {'fits' if solve(range(len(cols)), shifted) else 'no fit'}"
    return s + ("" if minus else "; no w = −1 forms")


def report(t):
    """one line on (201) from the counts t"""
    s = (f"(201): β real at {t['201 real']} of {t['201 n']}; in Z[ζ_m]⁺ at {t['201']} of the {t['201 tested']} with "
         f"φ(m)/2 ≤ {TOP_DEGREE} and β < 10⁷; scrambled conjugates {t['201 scrambled']} of {t['201 scrambled n']}")
    if t["201 ε n"]:
        s += f"; ε by the parity of ψ real at {t['201 ε']} of {t['201 ε n']}"
    if t["201 σ(ε) n"]:
        s += f"; σ_h(ε) = χ₋₄(h)·ε {t['201 σ(ε)']} of {t['201 σ(ε) n']}"
    return s
