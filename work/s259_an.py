"""analyse work/s259/d<d>.json: constancy of s on the 16 classes, additivity of t over the primes of n"""
import sys, json
from math import gcd
from sympy import factorint, jacobi_symbol


def kron(a, q):
    return jacobi_symbol(a % q, q)


def solve(rows, rhs, nvar):
    piv = {}
    for r, b in zip(rows, rhs):
        v = r | (b << nvar)
        while True:
            low = v & ((1 << nvar) - 1)
            if not low:
                if v >> nvar:
                    return None
                break
            h = low.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return piv


def two_class(m):
    return ("m", m % 8) if m % 2 else ("4n", m // 4 % 8)


def analyse(name, rec, tfun, d):
    q1, q2 = map(int, name.split(","))
    data = {int(m): v for m, v in rec["data"].items() if v[0] % d}
    rk = rec["rank"]
    bad = [m for m, (n, r0, r1, s) in data.items() if r1 + s != rk]
    classes = {}
    cls = {}
    for m, (n, r0, r1, s) in data.items():
        c = (two_class(m), kron(-n, q1), kron(-n, q2))
        cls[m] = c
        classes.setdefault(c, []).append(s)
    const = sum(1 for c, v in classes.items() if len(set(v)) == 1)
    big = sum(1 for c, v in classes.items() if len(v) >= 6)
    constbig = sum(1 for c, v in classes.items() if len(v) >= 6 and len(set(v)) == 1)
    cl_idx = {c: i for i, c in enumerate(sorted(classes))}
    ps = sorted({p for m, (n, *_ ) in data.items() for p in factorint(n)})
    pi = {p: len(cl_idx) + i for i, p in enumerate(ps)}
    nvar = len(cl_idx) + len(ps)
    rows, rhs, rows1, rhs1 = [], [], [], []
    for m, (n, r0, r1, s) in data.items():
        t = tfun(s, rk)
        mask = sum(1 << pi[p] for p in factorint(n))
        rows.append(mask | (1 << cl_idx[cls[m]]))
        rhs.append(t)
        rows1.append(mask | 1)   # single kappa in variable 0 (shares index with class 0; use separate var below)
        rhs1.append(t)
    # single kappa: variable index len(cl_idx) + len(ps)
    rows1 = [r & ~((1 << len(cl_idx)) - 1) | (1 << nvar) for r in rows]
    ok16 = solve(rows, rhs, nvar) is not None
    ok1 = solve(rows1, rhs1, nvar + 1) is not None
    return dict(pair=name, rank=rk, v=rec["v"], c=rec["c"], tw=len(data), rank_bad=len(bad), classes=len(classes),
                const_all=const, big=big, const_big=constbig, nprimes=len(ps), add16=ok16, add1=ok1,
                s_hist={k: sum(1 for m, v in data.items() if v[3] == k) for k in (0, 2, 4)})


if __name__ == "__main__":
    d = int(sys.argv[1])
    res = json.load(open(f"/home/sprite/w11/work/s259/d{d}.json"))
    for name, rec in res.items():
        for tn, tf in (("s=R", lambda s, R: int(s == R)), ("s/2", lambda s, R: (s // 2) % 2)):
            r = analyse(name, rec, tf, d)
            print(d, tn, {k: v for k, v in r.items()})
