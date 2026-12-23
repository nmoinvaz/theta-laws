import sys, os, itertools, json, glob, random
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import numpy as np
import feat

def features(d, emb):
    p, a = d["p"], d["a"]
    sy = feat.symbols(p, d["w1"], a if emb else 1)
    F = {}
    for k, j in sy.items():
        F[f"{k}:b0"] = j & 1
        F[f"{k}:b1"] = (j % 4) >> 1
        F[f"{k}:m4=1"] = int(j % 4 == 1)
        F[f"{k}:3|"] = int(j % 3 == 0)
        F[f"{k}:3=1"] = int(j % 3 == 1)
        F[f"{k}:6|"] = int(j % 6 == 0)
    x, y = d["x"], d["y"]
    F["sx"] = int(x < 0); F["sy"] = int(y < 0); F["x0"] = int(x == 0); F["y0"] = int(y == 0)
    for m in (2, 3, 4):
        F[f"x%{m}=0"] = int(x % m == 0); F[f"y%{m}=0"] = int(y % m == 0)
    A, Bc = d["pr"]
    for m in (2, 4, 8, 3, 9):
        for nm, v in (("a", A), ("b", Bc), ("a+b", A + Bc), ("a-b", A - Bc)):
            F[f"pi{nm}%{m}=0"] = int(v % m == 0)
            if m in (4, 8, 9): F[f"pi{nm}%{m}=1"] = int(v % m == 1)
    for m in (8, 16, 24, 72, 144):
        F[f"p%{m}b"] = int(p % m >= m // 2)
    F["p%8=5"] = int(p % 8 == 5); F["p%3=1"] = int(p % 3 == 1)
    F["p%9=1"] = int(p % 9 == 1); F["p%27=1"] = int(p % 27 == 1); F["p%36=1"] = int(p % 36 == 1); F["p%72=1"] = int(p % 72 == 1)
    F["p%16=1"] = int(p % 16 == 1); F["p%32=1"] = int(p % 32 == 1); F["p%5=1"] = int(p % 5 == 1)
    F["a5"] = int(a == 5)
    F["one"] = 1
    return F

def gf2_solve(M, y):
    """solve M x = y over GF(2); return x or None"""
    M = M.copy().astype(np.uint8); y = y.copy().astype(np.uint8)
    n, m = M.shape
    A = np.concatenate([M, y[:, None]], 1)
    piv = []
    r = 0
    for c in range(m):
        rows = np.nonzero(A[r:, c])[0]
        if len(rows) == 0: continue
        k = rows[0] + r
        A[[r, k]] = A[[k, r]]
        for i in range(n):
            if i != r and A[i, c]: A[i] ^= A[r]
        piv.append(c); r += 1
        if r == n: break
    if np.any(A[r:, m]): return None
    x = np.zeros(m, np.uint8)
    for i, c in enumerate(piv): x[c] = A[i, m]
    return x

def run(data, tgt, emb, label, fit_hi):
    fit = [d for d in data if d["p"] < fit_hi]; hold = [d for d in data if d["p"] >= fit_hi]
    Fs = [features(d, emb) for d in data]
    names = sorted(set().union(*[f.keys() for f in Fs]))
    X = np.array([[f.get(n, 0) for n in names] for f in Fs], np.uint8)
    y = np.array([tgt(d) for d in data], np.uint8)
    idx_fit = [i for i, d in enumerate(data) if d["p"] < fit_hi]; idx_h = [i for i, d in enumerate(data) if d["p"] >= fit_hi]
    sol = gf2_solve(X[idx_fit], y[idx_fit])
    res = dict(label=label, nfit=len(idx_fit), nhold=len(idx_h), linear=None)
    if sol is not None:
        pred = (X[idx_h] @ sol) % 2
        res["linear"] = (int(np.sum(pred == y[idx_h])), len(idx_h))
    # best small subsets
    best = []
    cols = list(range(len(names)))
    for k in (1, 2, 3):
        cand = []
        sub = cols if k < 3 else None
        if k == 3:
            sc = sorted(cols, key=lambda c: -max(np.mean(X[idx_fit, c] == y[idx_fit]), 1 - np.mean(X[idx_fit, c] == y[idx_fit])))
            sub = sc[:60]
        for comb in itertools.combinations(sub, k):
            v = X[idx_fit][:, comb].sum(1) % 2
            ag = np.mean(v == y[idx_fit])
            ag = max(ag, 1 - ag)
            cand.append((ag, comb))
        cand.sort(reverse=True)
        for ag, comb in cand[:3]:
            v = X[idx_fit][:, comb].sum(1) % 2; flip = np.mean(v == y[idx_fit]) < 0.5
            vh = X[idx_h][:, comb].sum(1) % 2
            agh = np.mean((vh == y[idx_h]) != flip) if len(idx_h) else float("nan")
            best.append((k, [names[c] for c in comb], round(ag, 3), round(float(agh), 3)))
    res["best"] = best
    res["nfeat"] = len(names)
    return res

if __name__ == "__main__":
    files = sorted(glob.glob(os.path.expanduser("~/w53/work/pr_*.json")))
    data = feat.load(files)
    print(len(data), "cases")
    for a in (1, 5):
        da = [d for d in data if d["a"] == a]
        print("a =", a, len(da), "min/max p", min(d["p"] for d in da), max(d["p"] for d in da))
