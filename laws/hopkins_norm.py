"""Laws 247 to 253: the product of Hopkins's terms over the class group, the pairing of its classes, the other
conductors, N ≡ 1 mod 4, and the orders.

Let D ≠ −3, −4 be a fundamental discriminant of class number h, K = Q(√D), and N = p_1 ⋯ p_n ≡ 3 mod 4 a product of
distinct primes split in K and prime to the first coefficients of the reduced forms of discriminant D, with
b_i² ≡ D mod 4p_i, 𝔭_i = (p_i, (√D − b_i)/2) and 𝔑 = ∏ 𝔭_i. For each class X = [a_X, b_X, c_X] of discriminant D let
τ_X = (−b + √D)/(2 a_X N) with b ≡ b_X mod 2a_X, b ≡ b_i mod p_i and b² ≡ D mod 4 a_X N, and let
η_X = η((−b_X + √D)/(2a_X)). At every class Q of discriminant −N,

    (247) |∏_X θ_Q(τ_X)| = 2^(h(1 − (D/2))/2) N^(h/4) ∏_X |η_X|² · u · m(Q),

with (D/2) the Kronecker symbol, m(Q) an integer, and u = √k at D = −4k with k a prime ≡ 1 mod 4 and (2/N) = −1,
else 1. (253) gives u at every order.
Every prime factor of m(Q) is inert or ramified in K and below |D|/4. At h = 1 this is the modulus of (240) and the
values under (214), at h = 2 it is (244).

The fit was at h ≤ 3 and one prime below 400. Control, at h ≥ 2: θ_Q(τ_A)^h, the principal point alone, for the
product.

    (248) θ_Q(τ_Y) = F · conj θ_Q(τ_X) whenever XY[𝔑] = 1, with F the same at every Q, F a_X √−N = γ in O_K, and
          (γ) the conjugate of 𝔞_X 𝔞_Y 𝔑, 𝔞_X = [a_X, (−b_X + √D)/2]; so |F|² = a_Y/a_X.

Proof: as for the real ratios at class number 1, by τ → −τ̄, the Fricke involution θ_Q(−1/(Nτ)) = −i√N τ θ_Q(τ)
and Γ0(N); the point W_N(−τ̄_X) has the root b of τ_X and the class (X[𝔑])⁻¹ = Y. Control: Y = X⁻¹, at the X with
X⁻¹ ≠ X and X⁻¹ ≠ Y, one count for each X with two classes Q where θ_Q(τ_X) ≠ 0; it fails if the ratio differs at
one Q. (248) is checked at the Q up to inversion, as θ_[a,−b,c] = θ_[a,b,c].

    (250) at X = Y and |D| = q prime, (2γ/q) = ∏ (b_i/p_i), the symbol (√D/𝔑).

Control: (2γ/q) = 1.

For a prime m | N let 𝔪 be the prime of 𝔑 above m, 𝔑_m = 𝔑 𝔪̄/𝔪, τ'_X the points of 𝔑_m, A_m = [m, m, (m + N/m)/4]
and χ_m(Q) = (Q(x, y)/m) at a value prime to m. Then, with X' = X[𝔪]⁻¹,

    (249) θ_Q(τ'_X) = F · χ_m(Q) · θ_{Q A_m}(τ_X'), with F the same at every Q and |F|² = a_X/a_X'.

At h = 1 this is (236) without the argument of F. So m(Q) of (247) at 𝔑_m is m(Q A_m) at 𝔑. Control: X[𝔪] for X', at
the X where they differ, one count for each X with two classes Q where θ_{Q A_m}(τ_X') ≠ 0.

At N ≡ 1 mod 4 and odd D, with n = |D| N, classes Q of discriminant −n, and points τ_X = (−b + √D)/(2 a_X n) with
|D| | b and a_X prime to D N,

    (251) ∏_X |θ_Q(τ_X)| (Im τ_X)^(1/2) / (|η_X|² (Im τ⁰_X)^(1/2)) = 2^(h(1 − (D/2))/2) n^(−h/4) m(Q),

with τ⁰_X the root of the form of X used, and m(Q) an integer with the primes of (247). This is (247) in a form that
does not depend on the forms chosen, with n for N. Control: |η_A|² for every |η_X|². The pairing of (248), with the
same proof, is checked at these points too.

At the order of odd conductor f in K, D = f² D_0 with D_0 ≠ −3, −4 fundamental, (247) holds as it stands, with the
classes of discriminant D:

    (252) (247) at D = f² D_0, f odd, with every prime of m(Q) inert or ramified in K, or dividing f, and below |D|/4.

At every order, D = f² D_0 with f ≥ 2 and D_0 ≠ −4 fundamental, let f' be the odd part of f and h' the class number
of f'² D_0, with 2^(h'(1 − (D_0/2))/2) read as 1 when D_0 = −3 and f' = 1. Then

    (253) |∏_X θ_Q(τ_X)| = 2^(h'(1 − (D_0/2))/2) N^(h/4) ∏_X |η_X|² · u · e^(Λ(f)/3 [D_0 = −3]) · m(Q),

with Λ the von Mangoldt function, u = √q at D = −4k with k a power of the odd prime q and (2/N) = −1, else 1, and
m(Q) an integer with the primes of (252). At odd f and D_0 ≠ −3 it is (252); at f = 1 the u of (247) is this u.

--orders runs these D in place of the fundamental ones, and skips (251). It counts (252) and (253) apart.

usage: uv run --with numpy --with sympy --with cypari2 python laws/hopkins_norm.py [--hmin 1] [--hmax 5]
       [--max1 1500] [--max2 4000] [--jobs 8]
"""

import argparse
import math
import multiprocessing
from collections import Counter

from common import isprime
from hopkins_class2 import eta2, kron, leg, prime_factors
from hopkins_dn import products

FIT = 400
PARI = []


def red(a, b, c):
    if not PARI:
        import cypari2
        PARI.append(cypari2.Pari())
    v = PARI[0].qfbred(PARI[0].Qfb(a, b, c))
    return tuple(int(x) for x in (v[0], v[1], v[2]))


def group(D, cm, N, ps, bs):
    """the composition table of the classes, their inverses, and the index of [𝔑]⁻¹"""
    idx = {red(*f): i for i, f in enumerate(cm)}
    pari = PARI[0]
    comp = [[idx[red(*(int(x) for x in pari.qfbcomp(pari.Qfb(*f), pari.Qfb(*g))))] for g in cm] for f in cm]
    inv = [idx[red(f[0], -f[1], f[2])] for f in cm]
    x = sum(b * (N // p) * pow(N // p, -1, p) for p, b in zip(ps, bs)) % N
    b = x if (x - D) % 2 == 0 else x + N
    return comp, inv, inv[idx[red(N, b, (b * b - D) // (4 * N))]]


def chi(q, m):
    a, b, c = q
    return next(leg(a * x * x + b * x * y + c * y * y, m) for x in range(m) for y in range(m)
                if (a * x * x + b * x * y + c * y * y) % m)


def atkin_lehner(D, cm, N, ps, bs, qs, T, comp, inv, o):
    from hopkins_dp import theta
    pari = PARI[0]
    idx = {red(*f): i for i, f in enumerate(cm)}
    qidx = {red(*q): i for i, q in enumerate(qs)}
    h = len(cm)
    for k, m in enumerate(ps):
        bm = list(bs)
        bm[k] = (-bs[k]) % (2 * m)
        am = pari.Qfb(m, m, (m + N // m) // 4)
        qa = [qidx[red(*(int(x) for x in pari.qfbcomp(pari.Qfb(*q), am)))] for q in qs]
        mc = idx[red(m, bs[k], (bs[k] ** 2 - D) // (4 * m))]
        pm = [point(D, f, N, ps, bm) for f in cm]
        tm = [[theta(q, t, N) for t in pm] for q in qs]
        cs = [chi(q, m) for q in qs]
        o["(249) n"] += h * sum(q[1] >= 0 for q in qs)
        o["(247) at 𝔑_m n"] += len(qs)
        o["(247) at 𝔑_m"] += sum(abs(math.prod(abs(t) for t in tm[i]) - math.prod(abs(t) for t in T[qa[i]]))
                                  < 1e-7 * (1 + math.prod(abs(t) for t in T[qa[i]])) for i in range(len(qs)))
        for x in range(h):
            for y, key in ((comp[x][inv[mc]], "(249)"), (comp[x][mc], "(249) control")):
                if key != "(249)" and y == comp[x][inv[mc]]:
                    continue
                ix = [i for i, q in enumerate(qs) if q[1] >= 0]
                j = max(ix, key=lambda i: abs(T[qa[i]][y]))
                f = tm[j][x] * cs[j] / T[qa[j]][y]
                ok = [abs(tm[i][x] * cs[i] - f * T[qa[i]][y]) < 1e-9 * (1 + abs(f)) for i in ix]
                if key == "(249)":
                    o[key] += sum(ok) if abs(abs(f) ** 2 - cm[x][0] / cm[y][0]) < 1e-8 else 0
                elif sum(abs(T[qa[i]][y]) > 1e-4 for i in ix) > 1:
                    o[key + " n"] += 1
                    o[key] += all(ok)


def gamma(D, cm, ps, bs, x, y, r):
    """(γ in O_K with the ideal of (248), (2γ/q) at prime q = −D or 0) for the ratio r = F at the classes x, y"""
    pari = PARI[0]
    N = math.prod(ps)
    g = r * cm[x][0] * 1j * math.sqrt(N)
    u, v = round(2 * g.real), round(2 * g.imag / math.sqrt(-D))
    if abs(2 * g.real - u) > 1e-6 or abs(2 * g.imag / math.sqrt(-D) - v) > 1e-6 or (u - v * D) % 2:
        return False, 0
    nf = pari.nfinit(pari(f"y^2 - ({D})"))
    w = pari(f"Mod(y, y^2 - ({D}))")
    want = pari.idealhnf(nf, 1)
    for a, b in [cm[x][:2], cm[y][:2]] + list(zip(ps, bs)):
        want = pari.idealmul(nf, want, pari.idealhnf(nf, a, (b + w) / 2))
    ok = pari.idealhnf(nf, (u + v * w) / 2) == want
    return ok, leg(u, -D) if isprime(-D) else 0


def near_int(x):
    """x is an integer to double precision; past 1e9 that cannot be told"""
    return abs(x) < 1e9 and abs(x - round(x)) < 1e-5 + 2e-13 * abs(x)


def conductor(D):
    """f and D_0 with D = f² D_0 and D_0 fundamental"""
    for f in range(math.isqrt(-D), 0, -1):
        if D % (f * f) == 0 and fundamental(D // (f * f)):
            return f, D // (f * f)


def prime_power(n):
    """the prime q if n is a power of q, else 1"""
    ps = prime_factors(n)
    return min(ps) if len(ps) == 1 else 1


def fundamental(D):
    if D % 4 == 1:
        m = -D
    elif D % 4 == 0 and (D // 4) % 4 in (2, 3):
        m = -D // 4
    else:
        return False
    return all(m % (q * q) for q in range(2, math.isqrt(m) + 1))


def point_b(D, f, N, ps, bs):
    a0, bX, _ = f
    x = sum(b * (N // p) * pow(N // p, -1, p) for p, b in zip(ps, bs)) % N
    return next(y for y in range(x, 4 * a0 * N, N) if (y * y - D) % (4 * a0 * N) == 0 and (y - bX) % (2 * a0) == 0)


def point(D, f, N, ps, bs):
    return (-point_b(D, f, N, ps, bs) + 1j * math.sqrt(-D)) / (2 * f[0] * N)


def exact_m(D, cm, N, ps, bs, Q, e2, uq, uc):
    """m(Q) of (247) to 40 digits, with every phase reduced in integers, for values doubles cannot settle"""
    import mpmath
    with mpmath.workdps(40):
        mp = mpmath.mp
        sq = mp.sqrt(-D)
        a, b, c = Q
        prod = mp.mpf(1)
        for f in cm:
            den = 2 * f[0] * N
            bb = point_b(D, f, N, ps, bs)
            im = sq / den
            top = float(50 * mp.log(10) / (2 * mp.pi * im))
            count = Counter()
            ymax = int(math.sqrt(4 * a * top / N)) + 2
            for y in range(-ymax, ymax + 1):
                disc = b * b * y * y - 4 * a * (c * y * y - top)
                if disc < 0:
                    continue
                x0 = (-b * y - math.sqrt(disc)) / (2 * a)
                for x in range(math.floor(x0), math.ceil(x0 + math.sqrt(disc) / a) + 1):
                    count[a * x * x + b * x * y + c * y * y] += 1
            prod *= abs(sum(k * mp.exp(-2 * mp.pi * im * v) * mp.expjpi(mp.mpf(2 * (-bb * v % den)) / den)
                            for v, k in count.items()))
        etas = mp.mpf(1)
        for a0, b0, _ in cm:
            iz = sq / (2 * a0)
            qs = (mp.exp(-2 * mp.pi * iz * n) * mp.expjpi(mp.mpf(-b0 * n) / a0) for n in range(1, 120))
            etas *= mp.exp(-mp.pi * iz / 6) * abs(mp.fprod(1 - x for x in qs)) ** 2
        return prod / (mp.mpf(2) ** mp.mpf(e2) * mp.mpf(N) ** (mp.mpf(len(cm)) / 4) * etas * mp.sqrt(uq)
                       * mp.cbrt(uc))


def rep(f, avoid):
    """a form of the class of f with first coefficient prime to avoid"""
    a, b, c = f
    for x in range(0, 30):
        for y in range(0, 30):
            if math.gcd(x, y) != 1:
                continue
            a1 = a * x * x + b * x * y + c * y * y
            if math.gcd(a1, avoid) != 1:
                continue
            z, w = next((z, w) for z in range(-30, 31) for w in range(-30, 31) if x * w - y * z == 1)
            b1 = 2 * a * x * z + b * (x * w + y * z) + 2 * c * y * w
            return a1, b1, (b1 * b1 - (b * b - 4 * a * c)) // (4 * a1)
    raise ValueError(f)


def job_dn(args):
    D, ps, bs, _ = args
    try:
        from hopkins_dp import theta
        from hopkins_signs import forms
        N = math.prod(ps)
        q = -D
        n = q * N
        cm = [rep(f, q * N) for f in forms(D)]
        h = len(cm)
        x0 = sum(b * (N // p) * pow(N // p, -1, p) for p, b in zip(ps, bs)) % N
        pts, inv0 = [], []
        for a0, bX, _ in cm:
            b = next(y for y in range(x0, 4 * a0 * n, N) if y % q == 0 and (y * y - D) % (4 * a0 * n) == 0
                     and (y - bX) % (2 * a0) == 0)
            pts.append((-b + 1j * math.sqrt(q)) / (2 * a0 * n))
        for a0, bX, _ in cm:
            z = (-bX + 1j * math.sqrt(q)) / (2 * a0)
            inv0.append(eta2(z) * math.sqrt(z.imag))
        scale = 2 ** (h * (1 - kron(D, 2)) / 2) * n ** (-h / 4)
        comp, inv, cn = group(D, forms(D), N, ps, bs)
        pair = [comp[inv[x]][cn] for x in range(h)]
        ratios = [[] for _ in range(h)]
        o = Counter(cases=1)
        vals = set()
        for Q in forms(-n):
            thc = [theta(Q, t, n) for t in pts]
            for x in range(h):
                if abs(thc[x]) > 1e-4 and Q[1] >= 0:
                    ratios[x].append(thc[pair[x]] / thc[x].conjugate())
            w = math.prod(abs(t) * math.sqrt(pt.imag) for t, pt in zip(thc, pts))
            o["classes"] += 1
            if w < 1e-9 * scale * math.prod(inv0):
                o["zeros"] += 1
                continue
            m = w / (scale * math.prod(inv0))
            ok = near_int(m)
            o["(251)"] += ok
            o["nonzero"] += 1
            if h > 1:
                o["control n"] += 1
                o["control"] += near_int(w / (scale * inv0[0] ** h))
            if ok:
                vals.add(round(m))
        for x in range(h):
            for r in ratios[x]:
                o["(248) n"] += 1
                o["(248)"] += abs(r - ratios[x][0]) < 1e-8
        return (h, D, "dn"), o, vals
    except Exception as ex:
        raise RuntimeError(f"{D} {ps} {ex!r}") from None


def run(args):
    return job_dn(args) if len(args) == 4 else job(args)


def job(args):
    D, ps, bs = args
    try:
        from hopkins_dp import theta
        from hopkins_signs import forms
        N = math.prod(ps)
        cm = forms(D)
        h = len(cm)
        etas = [eta2((-f[1] + 1j * math.sqrt(-D)) / (2 * f[0])) for f in cm]
        pts = [point(D, f, N, ps, bs) for f in cm]
        chi2 = math.prod(leg(2, p) for p in ps)
        f, D0 = conductor(D)
        f1 = f // (f & -f)
        h1 = 0 if D0 == -3 and f1 == 1 else len(forms(f1 * f1 * D0))
        k = -D // 4
        uq = prime_power(k) if D % 4 == 0 and k % 2 and chi2 == -1 else 1
        uc = prime_power(f) if D0 == -3 else 1
        u = math.sqrt(uq) * uc ** (1 / 3)
        e2 = h1 * (1 - kron(D0, 2)) / 2
        scale = 2 ** e2 * N ** (h / 4)
        comp, inv, cn = group(D, cm, N, ps, bs)
        pair = [comp[inv[x]][cn] for x in range(h)]
        o = Counter(cases=1)
        vals = set()
        ratios = [[] for _ in range(h)]
        ctl = [[] for _ in range(h)]
        qs = forms(-N)
        T = []
        for q in qs:
            thc = [theta(q, t, N) for t in pts]
            T.append(thc)
            ths = [abs(t) for t in thc]
            for x in range(h):
                if ths[x] > 1e-4 and q[1] >= 0:
                    ratios[x].append(thc[pair[x]] / thc[x].conjugate())
                    ctl[x].append(thc[inv[x]] / thc[x].conjugate())
            prod = math.prod(ths)
            o["classes"] += 1
            if prod < 1e-9 * scale * math.prod(etas):
                o["zeros"] += 1
                continue
            m = prod / (scale * math.prod(etas) * u)
            ok = near_int(m)
            if not ok and m > 0.5:
                o["40 digits"] += 1
                import mpmath
                m = exact_m(D, cm, N, ps, bs, q, e2, uq, uc)
                r = mpmath.nint(m)
                ok = abs(m - r) < 1e-20 * max(1, m)
                m = int(r)
            o["(247)"] += ok
            o["nonzero"] += 1
            if h > 3 or len(ps) > 1 or N > FIT:
                o["held out n"] += 1
                o["held out"] += ok
            if h > 1:
                o["control n"] += 1
                o["control"] += near_int(ths[0] ** h / (scale * math.prod(etas) * u))
            if ok:
                vals.add(round(m))
        sym = math.prod(leg(b, p) for b, p in zip(bs, ps))
        for x in range(h):
            if ratios[x]:
                ideal, sq = gamma(D, cm, ps, bs, x, pair[x], ratios[x][0])
                o["(248) γ n"] += 1
                o["(248) γ"] += ideal
                if pair[x] == x and sq:
                    o["(250) n"] += 1
                    o["(250)"] += sq == sym
                    o["(250) control"] += sq == 1
            for r in ratios[x]:
                o["(248) n"] += 1
                o["(248)"] += abs(r - ratios[x][0]) < 1e-8 and abs(abs(r) ** 2 - cm[pair[x]][0] / cm[x][0]) < 1e-8
            if inv[x] != x and inv[x] != pair[x] and len(ctl[x]) > 1:
                o["(248) control n"] += 1
                o["(248) control"] += all(abs(r - ctl[x][0]) < 1e-8 for r in ctl[x])
        if len(ps) > 1:
            atkin_lehner(D, cm, N, ps, bs, qs, T, comp, inv, o)
        return (h, D), o, vals
    except Exception as ex:
        raise RuntimeError(f"{D} {ps} {ex!r}") from None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--hmin", type=int, default=1)
    ap.add_argument("--hmax", type=int, default=5)
    ap.add_argument("--dmax", type=int, default=3000)
    ap.add_argument("--max1", type=int, default=1500)
    ap.add_argument("--max2", type=int, default=4000)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--orders", action="store_true", help="(252) and (253): the orders")
    ap.add_argument("--dn1", type=int, default=30000, help="n = |D| N bound at one prime of (251)")
    ap.add_argument("--dn2", type=int, default=60000, help="n = |D| N bound at two primes of (251)")
    a = ap.parse_args()
    from hopkins_signs import forms
    tasks = []
    for D in range(-5, -a.dmax, -1):
        if D % 4 in (2, 3) or not ((not fundamental(D) and conductor(D)[1] != -4) if a.orders else fundamental(D)):
            continue
        cm = forms(D)
        if not a.hmin <= len(cm) <= a.hmax:
            continue
        primes = [p for p in range(3, max(a.max1, a.max2 // 3)) if all(p % j for j in range(2, math.isqrt(p) + 1))
                  and D % p and all(f[0] % p for f in cm) and kron(D, p) == 1]
        roots = {p: next(r for r in range(2 * p) if (r * r - D) % (4 * p) == 0) for p in primes}
        tasks += [(D, (p,), [roots[p]]) for p in primes if p % 4 == 3 and p < a.max1]
        tasks += [(D, ps, [roots[x] for x in ps]) for ps in products(primes, 2, a.max2) if math.prod(ps) % 4 == 3]
        if D % 2 and not a.orders:
            allp = [p for p in range(3, a.dn1 // -D + 1) if all(p % j for j in range(2, math.isqrt(p) + 1))
                    and D % p and kron(D, p) == 1]
            rt = {p: next(r for r in range(2 * p) if (r * r - D) % (4 * p) == 0) for p in allp}
            tasks += [(D, (p,), [rt[p]], "dn") for p in allp if p % 4 == 1]
            allp2 = [p for p in range(3, a.dn2 // (-3 * D) + 1) if all(p % j for j in range(2, math.isqrt(p) + 1))
                     and D % p and kron(D, p) == 1]
            rt2 = {p: next(r for r in range(2 * p) if (r * r - D) % (4 * p) == 0) for p in allp2}
            tasks += [(D, ps, [rt2[x] for x in ps], "dn") for ps in products(allp2, 2, a.dn2 // -D)
                      if math.prod(ps) % 4 == 1]
    tasks.sort(key=lambda t: -math.prod(t[1]) * len(forms(t[0])))
    tot, vals = {}, {}
    with multiprocessing.Pool(a.jobs) as pool:
        for key, o, v in pool.imap_unordered(run, tasks, chunksize=4):
            tot.setdefault(key, Counter()).update(o)
            vals.setdefault(key, set()).update(v)
    kind = "orders D = f² D_0, D_0 ≠ −4," if a.orders else "fundamental D, without −3 and −4,"
    print(f"# {kind} down to −{a.dmax:,} of class number {a.hmin} to {a.hmax}; "
          f"N ≡ 3 mod 4 with one prime below {a.max1:,} or two below {a.max2:,}")
    by_h = {}
    for (h, D) in sorted((k for k in tot if len(k) == 2), key=lambda t: (t[0], -t[1])):
        o = tot[h, D]
        ps = sorted(set().union(*map(prime_factors, vals[h, D] - {0, 1})))
        rule = all(kron(D, q) != 1 and 4 * q < -D for q in ps)
        f, D0 = conductor(D)
        laws = (["(252)"] if f % 2 and D0 != -3 else []) + ["(253)"] if a.orders else [""]
        for law in laws:
            by_h.setdefault((law, h), Counter()).update(o + Counter(fields=1, rule=int(rule)))
        print(f"h = {h}, D = {D}: {o['cases']} cases, {o['classes']:,} classes, {o['zeros']:,} zeros; (247) at "
              f"{o['(247)']:,} of {o['nonzero']:,}, {o['held out']:,} of {o['held out n']:,} held out; with "
              f"θ_Q(τ_A)^h (control) at {o['control']:,} of {o['control n']:,}; m in "
              f"{{{', '.join(map(str, sorted(vals[h, D])))}}}; primes {ps}, none split and all below |D|/4: {rule}; "
              f"(248) at {o['(248)']:,} of {o['(248) n']:,} classes and γ at {o['(248) γ']:,} of {o['(248) γ n']:,}, "
              f"(250) at {o['(250)']:,} of {o['(250) n']:,} with (2γ/q) = 1 (control) at {o['(250) control']:,}; "
              f"with Y = X⁻¹ (control) at {o['(248) control']:,} "
              f"of {o['(248) control n']:,} points; (249) at {o['(249)']:,} of {o['(249) n']:,} classes, with X[𝔪] "
              f"(control) at {o['(249) control']:,} of {o['(249) control n']:,} points; (247) at 𝔑_m and Q A_m at "
              f"{o['(247) at 𝔑_m']:,} of {o['(247) at 𝔑_m n']:,}")
    for (law, h), o in sorted(by_h.items()):
        print(f"{law + ' ' if law else ''}h = {h}: {o['fields']} fields, {o['cases']:,} cases, "
              f"{o['classes']:,} classes, {o['zeros']:,} zeros; "
              f"(247) at {o['(247)']:,} of {o['nonzero']:,}, {o['held out']:,} of {o['held out n']:,} held out; "
              f"control at {o['control']:,} of {o['control n']:,}; the rule on the primes at {o['rule']} of "
              f"{o['fields']} fields; (248) at {o['(248)']:,} of {o['(248) n']:,} classes and γ at {o['(248) γ']:,} of "
              f"{o['(248) γ n']:,}, (250) at {o['(250)']:,} of {o['(250) n']:,}, control at {o['(250) control']:,}; "
              f"(248) control at "
              f"{o['(248) control']:,} of {o['(248) control n']:,} points; (249) at {o['(249)']:,} of "
              f"{o['(249) n']:,} classes, control at {o['(249) control']:,} of {o['(249) control n']:,} points; (247) "
              f"at 𝔑_m and Q A_m at {o['(247) at 𝔑_m']:,} of {o['(247) at 𝔑_m n']:,}")
    print(f"# (251): odd D as above, N ≡ 1 mod 4 with n = |D| N below {a.dn1:,} at one prime and {a.dn2:,} at two")
    by_h = {}
    for key in sorted((k for k in tot if len(k) == 3), key=lambda t: (t[0], -t[1])):
        h, D, _ = key
        o = tot[key]
        ps = sorted(set().union(*map(prime_factors, vals[key] - {0, 1})))
        rule = all(kron(D, q) != 1 and 4 * q < -D for q in ps)
        by_h.setdefault(h, Counter()).update(o + Counter(fields=1, rule=int(rule)))
        print(f"(251) h = {h}, D = {D}: {o['cases']} cases, {o['classes']:,} classes, {o['zeros']:,} zeros; (251) at "
              f"{o['(251)']:,} of {o['nonzero']:,}; with |η_A| (control) at {o['control']:,} of {o['control n']:,}; "
              f"m in {{{', '.join(map(str, sorted(vals[key])))}}}; primes {ps}, none split and all below |D|/4: "
              f"{rule}; (248) at {o['(248)']:,} of {o['(248) n']:,} classes")
    for h, o in sorted(by_h.items()):
        print(f"(251) h = {h}: {o['fields']} fields, {o['cases']:,} cases, {o['classes']:,} classes, {o['zeros']:,} "
              f"zeros; (251) at {o['(251)']:,} of {o['nonzero']:,}; control at {o['control']:,} of {o['control n']:,}; "
              f"the rule on the primes at {o['rule']} of {o['fields']} fields; (248) at {o['(248)']:,} of "
              f"{o['(248) n']:,} classes")


if __name__ == "__main__":
    main()
