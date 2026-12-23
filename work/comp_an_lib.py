import sys, os
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import feat
def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def v2(m):
    v = 0
    while m % 2 == 0: m //= 2; v += 1
    return v
def eta(B):
    return 1 if (B // (-2) ** v2(abs(B))) % 4 == 1 else -1
def isqrt1(p):
    return next(x for x in range(2, p) if x * x % p == p - 1)
_cache = {}
def base(p, w):
    if (p, w) not in _cache:
        g, s = feat.base(p, w); _cache[(p, w)] = (s, {pow(s, j, p): j for j in range(12)}, isqrt1(p))
    return _cache[(p, w)]
def feats(d):
    ps, w1n = d["ps"], d["w1"]
    F = {}
    for r in (0, 1):
        p, q = ps[r], ps[1 - r]
        w = w1n % p
        s, dl, i = base(p, w)
        F[f"eps{r}"] = int(leg(w + i, p) == -1)
        F[f"leg{r}"] = int(leg(q, p) == -1)
        j = dl[pow(q % p, (p - 1) // 12, p)]
        F[f"q@p{r}:b0"] = j & 1; F[f"q@p{r}:b1"] = (j % 4) >> 1; F[f"q@p{r}:3|"] = int(j % 3 == 0); F[f"q@p{r}:3=1"] = int(j % 3 == 1)
        for nm, v in (("2", 2), ("3", 3), ("1+i", 1 + i), ("i+w", i + w)):
            jj = dl[pow(v % p, (p - 1) // 12, p)]
            F[f"{nm}@p{r}:b0"] = jj & 1; F[f"{nm}@p{r}:b1"] = (jj % 4) >> 1
        F[f"lam{r}"] = int(pow(-3 % p, (p - 1) // 4, p) == p - 1)
        j3 = dl[pow((-3) % p, (p - 1) // 12, p)]; F[f"-3@p{r}:b0"] = j3 & 1; F[f"-3@p{r}:b1"] = (j3 % 4) >> 1
        j5 = dl[pow((-1) % p, (p - 1) // 12, p)]; F[f"-1@p{r}:b1"] = (j5 % 4) >> 1
        F[f"p{r}%8"] = int(p % 8 == 5); F[f"p{r}%9"] = int(p % 9 == 1); F[f"p{r}%16"] = int(p % 16 == 1)
    return F
