"""Laws (201) and (202): the products ϑ_ψ·ϑ_ψ̄ of laws (197)–(200), over ε·Q, lie in Z[ζ_m + ζ_m⁻¹], and at a prime n
they are the character sums of one integer function e on (Z/n)^×. Laws (203), (205) and (206) on e: its sum of
squares as a weight-2 modular form, its value at 1, and its value at a/c as a function of λ mod a² + c². Law (208):
at even ψ, e at g = 0, the lattice p | k, differs from e at 1 by an integer, and (203) holds for e − e_0.
Law (209): over the lattices of index n, the same, with the sum of squares the n-th coefficient of the form of
(203). Law (210): there e(L) − e(L_0) takes a few values, and each level set of |e(L) − e(L_0)| is a weight-2 form.

At values v_h, h ∈ (Z/m)^×, of the characters ψ^h, β_h = v_h·v_(−h)/(ε·Q) is in Z[ζ_m]⁺ with σ_h(β_1) = β_h when
β_h = P(ζ_m^h) for one P = c_0 + Σ_k c_k·(x^k + x^(−k)) with integer c_k, k below φ(m)/2: the c_k are solved from
the φ(m)/2 conjugates. The controls solve them with the conjugates in an order that no σ_h gives, and at ε = i with
σ_h(ε) = χ₋₄(h)·i, as if ε were the i of Q(ζ_m).
"""

import itertools
import math
from collections import Counter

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


def ring(c, key, beta, p, par, e0=None, rule=None):
    """count (202) at a prime p from beta[j], the β of χ^j with χ(g) = e(1/(p − 1)) at the root g of the grid:
    e at g^i is (2/(p − 1))·Σ_j e(−ij/(p − 1))·beta[j] over the j of parity par; at par = 0 only e − e(1) is tested.
    At par = 0, e0 is e at g = 0, 2·A_0·ϑ_1/Q with A_0 the theta sum over p | k: (208) tests e0 − e(1), and (203)
    takes e − e0 for e − e(1). rule is the pair of e0 − e(1) as predicted and by the control.
    Returns the integers e over the g^i, or e − e(1) at par = 0, or None where they are not integers"""
    c[key + ("202 n",)] += 1
    out = None
    for tag, vals in (("", beta), ("|β| ", [abs(v) for v in beta])):
        v = np.array([vals[j] if j % 2 == par else 0 for j in range(p - 1)], dtype=complex)
        e = raw = np.fft.fft(v) / ((p - 1) / 2)
        if par == 0:
            e = raw - raw[0]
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
        s2 = int(np.sum(r * r))
        if par == 0 and e0 is not None:
            c[key + ("208 n",)] += 1
            d0 = e0 - raw[0]
            for name, z in (("208", d0), ("208 half", e0 / 2 - raw[0])):
                c[key + (name,)] += bool(abs(z.imag) < 1e-5 and abs(z.real - round(z.real)) < 1e-4)
            if abs(d0.imag) < 1e-5 and abs(d0.real - round(d0.real)) < 1e-4:
                k0 = round(d0.real)
                c[key + (f"208 at {k0}",)] += 1
                if rule:
                    c[key + ("208 rule",)] += k0 == rule[0]
                    c[key + ("208 rule ctl",)] += k0 == rule[1]
                c[key + (("208 moved", p, s2),)] += 1
                s2 = int(np.sum((r - k0) ** 2))
        c[key + (("203", p, s2),)] += 1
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


def parity_part(A, ps, eps):
    """the part of A, an array over (k mod p), even or odd in each coordinate as eps[i] is 0 or 1"""
    for i, (p, e) in enumerate(zip(ps, eps)):
        idx = [slice(None)] * len(ps)
        idx[i] = (-np.arange(p)) % p
        A = (A + (-1) ** e * A[tuple(idx)]) / 2
    return A


def total_part(A, ps, par):
    """the part of A even or odd, as par is 0 or 1, under k → −k"""
    return (A + (-1) ** par * A[np.ix_(*[(-np.arange(p)) % p for p in ps])]) / 2


def local(p, e):
    """the lattices L ⊃ p^e Z² of index p^e, each p^j L' with L' cyclic of index p^(e − 2j), as (j, g, x, y): its p^e
    points (x, y) mod p^e, and g the point of P¹(Z/p^(e − 2j)) of L', p^(e − 2j) at ∞ when e = 2j + 1"""
    q, out = p ** e, []
    for j in range(e // 2 + 1):
        r = p ** (e - 2 * j)
        t, a = np.arange(r), np.arange(p ** j) * r
        cyc = [(g, g * t % r, t) for g in range(r)] + [(r + h, t, h * t % r) for h in range(0, r, p)]
        for g, x, y in cyc if r > 1 else [(0, np.zeros(1, dtype=int), np.zeros(1, dtype=int))]:
            xs = (x[:, None, None] + a[None, :, None] + 0 * a[None, None, :]).ravel()
            ys = (y[:, None, None] + 0 * a[None, :, None] + a[None, None, :]).ravel()
            out.append((j, g, p ** j * xs % q, p ** j * ys % q))
    return out


def lattices(c, key, parts, ps, alt=None, es=None):
    """count (209) at n = ∏ p^e: e(L) = Σ 2·Θ_A(L)·z over the pairs (A, z) in parts, at each lattice L ⊃ nZ² of index n,
    a point of ∏ P¹(F_p) at squarefree n, with A the theta sums over the residues mod n as an array over (k mod p^e)
    and Θ_A(L) the sum of A_x·A_y over the (x, y) of L mod n. Records e(L) − e(L_0), L_0 = {n | k}, as integers, and
    the sums of their squares over every L and, as the controls, over the cyclic L of the units g mod n and, at n with
    a square factor, over the cyclic L; alt in place of parts is the control on integrality. Returns the integers, or
    None"""
    es = es or [1] * len(ps)

    def values(prs):
        vals, unit, cyc = [], [], []
        for ls in itertools.product(*[local(p, e) for p, e in zip(ps, es)]):
            x = np.ix_(*[pt[2] for pt in ls])
            y = np.ix_(*[pt[3] for pt in ls])
            vals.append(sum(2 * np.sum(A[x] * A[y]) * z for A, z in prs))
            unit.append(all(j == 0 and 0 < g < p ** e and g % p for (j, g, _, _), p, e in zip(ls, ps, es)))
            cyc.append(all(j == 0 for j, _, _, _ in ls))
        f = np.array(vals) - vals[0]
        good = np.max(np.abs(f.imag)) < 1e-6 and np.max(np.abs(f.real - np.round(f.real))) < 1e-6
        return (np.round(f.real).astype(int) if good else None), np.array(unit), np.array(cyc)

    n = math.prod(p ** e for p, e in zip(ps, es))
    c[key + ("209 n",)] += 1
    if alt is not None:
        c[key + ("209 control",)] += values(alt)[0] is not None
    r, unit, cyc = values(parts)
    if r is None:
        return None
    c[key + ("209",)] += 1
    c[key + (("209 sum", n, sum(es), int(np.sum(r * r))),)] += 1
    c[key + (("209 units", n, sum(es), int(np.sum(r[unit] ** 2))),)] += 1
    if max(es) > 1:
        c[key + (("209 cyclic", n, sum(es), int(np.sum(r[cyc] ** 2))),)] += 1
    c[key + (("210 levels", n, sum(es), tuple(sorted(Counter(abs(int(x)) for x in r).items()))),)] += 1
    c[key + (("210 signed", n, sum(es), tuple(sorted(Counter(int(x) for x in r).items()))),)] += 1
    return tuple(int(x) for x in r)


def form_columns(ns, level, old=False):
    """pari, and at each n of ns the coefficients σ₁(n) and Tr(α^j·a_n(f)) over the newforms f of level `level`, or of
    every level dividing it when old"""
    import cypari2

    pari = cypari2.Pari()
    pari.allocatemem(10 ** 9)
    pari(GP_ORBITS)
    col = {n: [int(pari.sigma(n))] for n in ns}
    for m in [m for m in range(11, level + 1) if level % m == 0] if old else [level]:
        for dim, w, traces in pari(f"orbits203({m}, {ns[-1]})"):
            for tr in traces:
                for n in ns:
                    col[n].append(int(tr[n]))
    return pari, col


def form_fit(pari, col, v):
    """the coefficients x with Σ x_j·col[n]_j = s at the primes of v, a list of (n, Ω(n), s), or None; and the hits
    and count at the other n"""
    prime = [p for p in v if p[1] == 1]
    a = pari.matrix(len(prime), len(next(iter(col.values()))), [x for n, _, _ in prime for x in col[n]])
    x = pari.matinverseimage(a, pari.Col([s for _, _, s in prime]))
    if len(x) == 0:
        return None, len(prime), 0, 0
    hits = sum(sum(a * b for a, b in zip(col[n], x)) == s for n, w, s in v if w > 1)
    return x, len(prime), hits, sum(w > 1 for _, w, _ in v)


def lattice_report(t, level, old=False, name="λ̄ for λ"):
    """one line on (209) from the counts t: fit Σ_L (e(L) − e(L_0))² = c·σ₁(n) + Σ_f Tr(λ_f·a_n(f)) at the primes,
    over the newforms f of level `level`, or of every level dividing it when old, and test the fit at every n; the
    sum over the units is fit on its own, and the sum over the cyclic L is tested with the fit of the full sum"""
    pts = {tag: sorted({(k[1], k[2], k[3]) for k in t if isinstance(k, tuple) and k[0] == tag})
           for tag in ("209 sum", "209 units", "209 cyclic")}
    ns = sorted({n for v in pts.values() for n, _, _ in v})
    if not ns:
        return "(209): no n"
    pari, col = form_columns(ns, level, old)

    def fit(v):
        x, np_, _, _ = form_fit(pari, col, v)
        return x, np_

    def hits(v, x):
        return sum(sum(a * b for a, b in zip(col[n], x)) == s for n, w, s in v if w > 1), sum(w > 1 for _, w, _ in v)

    out = {}
    for tag in ("209 sum", "209 units"):
        v = pts[tag]
        out[tag] = None if len({n for n, _, _ in v}) != len(v) else (fit(v), v)
    s = f"(209): e(L) − e(L_0) integral over the lattices of index n at {t['209']} of {t['209 n']} n and b"
    if "209 control" in t:
        s += f", with {name} at {t['209 control']}"
    if out["209 sum"] is None:
        return s + "; one sum per n fails"
    (x, np_), v = out["209 sum"]
    if x is None:
        return s + f"; Σ_L (e(L) − e(L_0))² has no fit at level {level}{' and below' if old else ''} over {np_} primes"
    h = hits(v, x)
    s += (f"; Σ_L (e(L) − e(L_0))² = a_n(F), F fit at {np_} primes with c = {x[0]}, holds at {h[0]} of {h[1]} "
          f"composite n")
    u = out["209 units"]
    s += "; controls, the sum over the units mod n: " + (
        "one sum per n fails" if u is None else "no fit at the primes" if u[0][0] is None else
        "holds at {} of {} composite n".format(*hits(u[1], u[0][0])))
    if pts["209 cyclic"]:
        s += "; over the cyclic L alone, at n with a square factor: holds at {} of {}".format(
            *hits(pts["209 cyclic"], x))
    return s


def level_report(t, level, old=False):
    """one line on (210) from the counts t: the values of e(L) − e(L_0) over every lattice of every n, and each level
    set N_v(n) = #{L : |e(L) − e(L_0)| = v}, one count per n, fit at the primes as (209) and tested at every n; the
    control is the same for the signed level sets, where the values are not symmetric"""
    out = {}
    for tag in ("210 levels", "210 signed"):
        per = {}
        for k in t:
            if isinstance(k, tuple) and k[0] == tag:
                per.setdefault((k[1], k[2]), set()).add(k[3])
        out[tag] = per
    vals = sorted({v for cs in out["210 signed"].values() for c in cs for v, _ in c})
    s = "(210): e(L) − e(L_0) in {" + ", ".join(map(str, vals)) + "} at every L"
    per = out["210 levels"]
    if any(len(cs) > 1 for cs in per.values()):
        return s + "; the level sets differ between b at one n"
    ns = sorted({n for n, _ in per})
    pari, col = form_columns(ns, level, old)
    fits = []
    for v in sorted({v for cs in per.values() for c in cs for v, _ in c} - {0}):
        pts = [(n, w, dict(next(iter(cs))).get(v, 0)) for (n, w), cs in sorted(per.items())]
        x, np_, h, m = form_fit(pari, col, pts)
        fits.append(f"|e| = {v}: " + ("no fit" if x is None else f"c = {x[0]}, holds at {h} of {m} composite n"))
    s += f"; the level sets of |e(L) − e(L_0)|, fit at {np_ if fits else 0} primes: " + "; ".join(fits)
    sig = out["210 signed"]
    if any(len(cs) > 1 for cs in sig.values()):
        return s + "; the signed level sets differ between the b at one n"
    if all(dict(next(iter(cs))).get(v, 0) == dict(next(iter(cs))).get(-v, 0) for cs in sig.values() for v in vals):
        return s + "; symmetric in the sign at every n"
    ctl = []
    for v in [v for v in vals if v and -v in vals]:
        pts = [(n, w, dict(next(iter(cs))).get(v, 0)) for (n, w), cs in sorted(sig.items())]
        x, _, h, m = form_fit(pari, col, pts)
        ctl.append(f"{v}: " + ("no fit" if x is None else f"holds at {h} of {m}"))
    return s + ("; control, the signed level sets: " + "; ".join(ctl) if ctl else "")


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


def conductor(c, key, beta, p, g0, norm, A, B, par=1, scale=1, sign=None, e0=None):
    """count (206) at a prime p: e from beta as in ring, read at g ≡ a/c for each (a, c) in SLOPES, keyed by the
    class of λ = A + B·ω mod scale·(a² + c²) up to scalars, and mod scale·(a² + c² + 1) as the control, skipping
    moduli that share a factor with norm = N(λ); at par = 0, e − e0 with e0 as in ring, else sign·(e − e(1)), or
    |e − e(1)| without a sign"""
    v = np.array([beta[j] if j % 2 == par else 0 for j in range(p - 1)], dtype=complex)
    e = np.fft.fft(v) / ((p - 1) / 2)
    if not par:
        e = e - e0 if e0 is not None else sign * (e - e[0]) if sign else np.abs(e - e[0])
    e = np.round(e.real).astype(int)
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


def p1_report(t, rule="", control=""):
    """one line on (208) from the counts t, with the rule for e_0 − e_1 and its control"""
    ks = sorted((k for k in t if isinstance(k, str) and k.startswith("208 at ")), key=lambda k: int(k[7:]))
    vals = ", ".join(f"{k[7:]}: {t[k]}" for k in ks)
    return (f"(208): e_0 − e_1 an integer at {t['208']} of {t['208 n']}, e_0 = 2·A_0·ϑ_1/Q the lattice p | k; "
            f"values {vals}" + (f"; as {rule} at {t['208 rule']}" if rule else "")
            + f"; controls: A_0·ϑ_1/Q − e_1 an integer at {t['208 half']}"
            + (f", {control} at {t['208 rule ctl']}" if control else ""))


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


def moment(t, level, old=False):
    """(203) from the pairs (p, Σ_g e_g²) in t: solve Σ e² = c·(p + 1) + Σ_f Tr(λ_f·a_p(f)) exactly over Q, with f
    over the Galois orbits of newforms of weight 2 and level `level`, or of every level dividing it when old, and
    λ_f in the Hecke field of f. A form whose a_p on these primes are a combination of earlier ones is left out;
    N.i is the i-th orbit of mfeigenbasis at level N.
    Pairs ("208 moved", p, s) in t are fit as a control"""
    import cypari2

    pari = cypari2.Pari()
    pari.allocatemem(4 * 10 ** 8)
    pts = sorted({(k[1], k[2]) for k in t if isinstance(k, tuple) and k[0] == "203"})
    if len({p for p, _ in pts}) != len(pts) or len(pts) < 30:
        return f"(203): {len(pts)} primes, not tested"
    pari(GP_ORBITS)
    orbs, cols, owner = [], [], []
    for m in [m for m in range(11, level + 1) if level % m == 0] if old else [level]:
        for at, (dim, w, traces) in enumerate(pari(f"orbits203({m}, {pts[-1][0]})")):
            for k, tr in enumerate(traces):
                cols.append([tr[p] for p, _ in pts])
                owner.append((len(orbs), k))
            orbs.append((f"{m}.{at + 1}", int(dim), int(w), traces))

    def rank(sel):
        rows = [[p, 1] + [cols[j][r] for j in sel] for r, (p, _) in enumerate(pts)]
        return int(pari.matrank(pari.matrix(len(rows), len(rows[0]), [x for row in rows for x in row])))

    def independent(sel):
        keep = []
        for j in sel:
            if rank(keep + [j]) == len(keep) + 3:
                keep.append(j)
        return keep

    def solve(sel, ys):
        rows = [[p, 1] + [cols[j][r] for j in sel] for r, (p, _) in enumerate(pts)]
        a = pari.matrix(len(rows), len(rows[0]), [x for row in rows for x in row])
        if int(pari.matrank(a)) < len(rows[0]):
            return None
        x = pari.matinverseimage(a, pari.Col(ys))
        return None if len(x) == 0 else [pari(v) for v in x]

    ys = [s for _, s in pts]
    every = independent(range(len(cols)))
    x = solve(every, ys)
    where = f"level {level}" + (" and the levels dividing it" if old else "")
    if x is None:
        return f"(203): no exact fit at {where} over {len(pts)} primes"
    lam = {i: [0] * len(orbs[i][3]) for i in {owner[j][0] for j in every}}
    a1 = x[0]
    for n, j in enumerate(every):
        i, k = owner[j]
        lam[i][k] = x[2 + n]
        a1 += x[2 + n] * orbs[i][3][k][1]
    used = [i for i, v in lam.items() if any(v)]
    minus = [i for i in lam if orbs[i][2] == -1]
    name = (lambda i: f"{orbs[i][0]}: ({orbs[i][1]}, {orbs[i][2]:+d})") if old else \
        (lambda i: f"({orbs[i][1]}, {orbs[i][2]:+d})")
    s = (f"(203): Σ e² = c·(p + 1) + cusp part exactly at {len(pts)} of {len(pts)} primes, {where}, "
         f"c = {x[0]}{'' if x[0] == x[1] else f' and {x[1]}'}; orbits ({'level: ' if old else ''}dim, w): "
         + ", ".join(f"{name(i)} {'λ ≠ 0' if i in used else 'λ = 0'}" for i in sorted(lam))
         + (f", {len(cols) - len(every)} left out as combinations" if len(every) < len(cols) else "")
         + f"; a_1 = c + Σ Tr λ_f = {a1}")
    if len(used) == 1 and orbs[used[0]][1] == 1 and lam[used[0]][0] == -x[0]:
        s += f"; so Σ e² = {x[0]}·(p + 1 − a_p)"
    elif old:
        s += "; λ: " + ", ".join(f"{orbs[i][0]}: {lam[i][0] if len(lam[i]) == 1 else lam[i]}" for i in used)
    sel = independent([j for j in range(len(cols)) if orbs[owner[j][0]][2] != -1])
    s += f"; controls: without the w = −1 forms {'fits' if solve(sel, ys) else 'no fit'}"
    shifted = ys[1:] + ys[:1]
    s += f", Σ e² moved to the next prime {'fits' if solve(every, shifted) else 'no fit'}"
    moved = sorted({(k[1], k[2]) for k in t if isinstance(k, tuple) and k[0] == "208 moved"})
    if [p for p, _ in moved] == [p for p, _ in pts]:
        s += f", e − e_1 for e − e_0 {'fits' if solve(every, [v for _, v in moved]) else 'no fit'}"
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
