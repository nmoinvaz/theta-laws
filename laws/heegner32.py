"""Law 122: the next power of 2 in (108) at u = 1 ± i, and in (109) at u = i, k₅ even, over Q(i).

Notation as in heegner24.py, with λ_i = A_i + B_i i primary. Let u = 1 ± i and L + diag s of corank 1, so that σ = 2
in (121), with y ≠ 0 in its kernel and every p_i with y_i = 1 ≡ 1 mod 8. Let λ_y = Π_(y_j = 0) λ_j. Then u λ_y is a
square mod 𝔭_i at every y_i = 1, and

    (122)  v₂(V_u(𝔫)) = k + 2  ⟺  Π_(y_i = 1) (u λ_y/𝔭_i)₄ = −1

at both parities of k₅. At one prime it says v₂(V_u(𝔭)) = 3 ⟺ (u/𝔭)₄ = −1, for p ≡ 1 mod 8 with (u/𝔭) = 1.
At u = i, k₅ even, in the same setting with L + diag s, and b_i = [B_i ≡ 4 mod 8] as in (117),

           v₂(V_i(𝔫)) = k + 1  ⟺  Π_(y_i = 1) (−1)^(b_i) (λ_y/𝔭_i)₄ = −1

which at k₅ odd is (117): there Σ_(y_j = 0) a_j is odd, so (i μ_y/𝔭_i)₄ = (λ_y/𝔭_i)₄. At k₅ = 0 the setting is
rank L = k − 1, y = (1, …, 1), and the product is (−1)^(Σ b_i).

The script lists 𝔫 at one prime below --max and at two, three and four primes with all choices of conjugates but the
first below --max2, --max3 and --max4, keeps those in the setting and computes V_u there.

Controls: u dropped; the conjugate 1 ∓ i for u; λ_j normalized to i^(a_j) λ_j as in (117); and the (−1)^(b_i) of
(117) added. At u = i, the b_i dropped, and (117) as stated.

usage: uv run --with numpy --with cypari2 python laws/heegner32.py [--max 100000] [--max2 100000] [--max3 1000000]
       [--max4 10000000] [--jobs 4]
"""

import argparse
import math
import multiprocessing
from collections import Counter

import gaussian
import heegner28 as H28
import twist
from gaussian import leg
from heegner24 import UNITS, conj
from twist import rank2, v2

G = None
FAMS = None


def setting(ps, rs, gens, u):
    k = len(ps)
    a, b = UNITS[u]
    cm = [[int(leg(gens[j][0] + gens[j][1] * rs[i], ps[i]) == -1) if i != j else 0 for j in range(k)]
          for i in range(k)]
    s = [int(leg(a + b * r, p) == -1) for p, r in zip(ps, rs)]
    R = [[(sum(cm[i]) + s[i]) % 2 if i == j else cm[i][j] for j in range(k)] for i in range(k)]
    if rank2(R) != k - 1:
        return None
    y = H28.left_kernel(R)
    if any(y[i] and ps[i] % 8 != 1 for i in range(k)):
        return None
    return y


def init(P):
    global G, FAMS
    G = gaussian.Gauss()
    FAMS = {}
    for u in ("1+i", "1−i", "i"):
        for sgn, fam in G.family(UNITS[u], P).items():
            FAMS[u, sgn] = fam


def job(w):
    ps, rs, gens = w
    sgn = -1 if sum(p % 8 == 5 for p in ps) % 2 else 1
    keys, ys = [], []
    for u in ("1+i", "1−i") + (("i",) if sgn == 1 else ()):
        y = setting(ps, rs, gens, u)
        if y is not None:
            keys.append((u, sgn))
            ys.append(y)
    if not keys:
        return None
    xs = gaussian.values(G, list(ps), list(rs), [FAMS[key] for key in keys])
    ys2 = [x * 2 ** ((2 if key[0] != "i" else 0) / 4) for key, x in zip(keys, xs)]
    return ps, rs, gens, [(key[0], y, round(x), abs(x - round(x))) for key, y, x in zip(keys, ys, ys2)]


def predict(ps, rs, gens, y, X, norm=False, use_b=False):
    return H28.predict(ps, rs, gens, y, X, use_b=use_b, norm=norm)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=100000)
    ap.add_argument("--max2", type=int, default=100000)
    ap.add_argument("--max3", type=int, default=1000000)
    ap.add_argument("--max4", type=int, default=10000000)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    top = max(args.max, args.max2 // 5, args.max3 // 65, args.max4 // 1105, 3000) + 1
    P = gaussian.Gauss().primes(top)
    init(P)
    work = [((p,), (r,), ((A, B),)) for p, (r, A, B) in P.items() if p < args.max]
    for k, t in ((2, args.max2), (3, args.max3), (4, args.max4)):
        work += list(twist.products(P, k, t, conj))
    work.sort(key=lambda w: -math.prod(w[0]))
    with multiprocessing.Pool(args.jobs, initializer=init, initargs=(P,)) as pool:
        rows = [r for r in pool.imap_unordered(job, work, chunksize=16) if r]
    err = max(e for r in rows for (_, _, _, e) in r[3])
    print(f"# K = Q(i): {len(work)} 𝔫 listed, one prime below {args.max:,}, two, three and four below {args.max2:,}, "
          f"{args.max3:,}, {args.max4:,}, all conjugates but the first; {len(rows)} in a setting, values within "
          f"{err:.1e} of an integer")
    c = Counter()
    for ps, rs, gens, items in rows:
        k = len(ps)
        par = "odd" if sum(p % 8 == 5 for p in ps) % 2 else "even"
        for u, y, V, _ in items:
            if u == "i":
                key = ("(122)", "i", par)
                got = predict(ps, rs, gens, y, (1, 0), use_b=True)
                floor = k + 1
                ctls = (("b dropped", predict(ps, rs, gens, y, (1, 0))),
                        ("(117) as stated", predict(ps, rs, gens, y, (0, 1), norm=True, use_b=True)))
            else:
                key = ("(122)", u, par)
                X = UNITS[u]
                Xc = UNITS["1−i" if u == "1+i" else "1+i"]
                got = predict(ps, rs, gens, y, X)
                floor = k + 2
                ctls = (("u dropped", predict(ps, rs, gens, y, (1, 0))),
                        ("conjugate unit", predict(ps, rs, gens, y, Xc)),
                        ("μ = i^a λ", predict(ps, rs, gens, y, X, norm=True)),
                        ("b added", predict(ps, rs, gens, y, X, use_b=True)))
            assert got is not None
            if V == 0:
                c[key, "zero"] += 1
                c[key, "zero ok"] += got == 1
                continue
            hit = v2(V) == floor
            c[key, k, "n"] += 1
            c[key, k, "ok"] += (got == -1) == hit and v2(V) >= floor
            c[key, "hit"] += hit
            for name, g in ctls:
                if g is not None:
                    c[key, name] += (g == -1) == hit
                    c[key, name, "n"] += 1
    keys = sorted({x[0] for x in c})
    for key in keys:
        ks = sorted({x[1] for x in c if x[0] == key and isinstance(x[1], int)})
        n = sum(c[key, k, "n"] for k in ks)
        line = "; ".join(f"{k}: {c[key, k, 'ok']} of {c[key, k, 'n']}" for k in ks)
        names = [x[1] for x in c if x[0] == key and len(x) == 3 and x[2] == "n" and isinstance(x[1], str)]
        ctl = ", ".join(f"{name} {c[key, name]} of {c[key, name, 'n']}" for name in names)
        print(f"{key[0]} u = {key[1]}, k₅ {key[2]}: {line}; at the next power {c[key, 'hit']} of {n}; zeros "
              f"{c[key, 'zero']}, product +1 at {c[key, 'zero ok']}" + (f"; controls, {ctl}" if ctl else ""))


if __name__ == "__main__":
    main()
