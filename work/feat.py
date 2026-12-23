import json, math, glob, os, sys
from sympy import factorint, primitive_root

def load(files):
    out = []
    for f in files:
        for o in json.load(open(f)):
            for e in (1, 5):
                if o[f"zero{e}"]: continue
                B = o[f"B{e}"]; Bi = round(B)
                assert abs(B - Bi) < 1e-6 and Bi != 0, (o["p"], e, B)
                T = o["T"][0]; T5 = o["T5"][0]
                x = round((T + T5) / 2); y = round((T - T5) / (2 * math.sqrt(3))) if True else 0
                out.append(dict(p=o["p"], a=e, B=Bi, x=x, y=y, w1=o["w1"], pr=o["primary"], zero_other=o[f"zero{5 if e==1 else 1}"]))
    return out

def nat(m):
    s = 1
    for l, e in factorint(m).items():
        if l == 2 or l == 3 or l % 4 == 3: s *= (-1) ** e
    return s

def base(p, w1):
    g = primitive_root(p)
    r6 = (-w1 * w1) % p
    s = next(x for x in (pow(g, (p - 1) // 12 * j, p) for j in (1, 5, 7, 11)) if x * x % p == r6)
    return g, s

def zeta_val(k, s, p):
    return pow(s, k % 12, p)

def symbols(p, w1, a, extra=()):
    """12th-power residue symbols (alpha/P_a)_12 for alpha in Z[zeta12], P_a: zeta12 -> s^a"""
    g, s = base(p, w1)
    sa = pow(s, a, p)
    z = lambda k: pow(sa, k % 12, p)
    i, w = z(3), z(4)
    r3 = (z(1) + z(11)) % p  # sqrt3
    dlog = {pow(sa, j, p): j for j in range(12)}
    def sym(v):
        v %= p
        if v == 0: return None
        return dlog[pow(v, (p - 1) // 12, p)]
    A = {"z": z(1), "i": i, "w": w, "1+i": 1 + i, "s3": r3, "2+s3": 2 + r3, "1+s3": 1 + r3, "2": 2, "3": 3, "5": 5, "7": 7,
         "11": 11, "13": 13, "-1": p - 1, "1-w": 1 - w, "1+w": 1 + w, "1+z": 1 + z(1), "1-z": 1 - z(1), "2+w": 2 + w,
         "1+i+w": 1 + i + w, "s3+i": r3 + i, "2-s3": 2 - r3, "1+z5": 1 + z(5), "z-i": z(1) - i, "1+2i": 1 + 2 * i, "2+i": 2 + i,
         "i+w": i + w, "1+2w": 1 + 2 * w, "1-2w": 1 - 2 * w, "3+s3": 3 + r3, "1-i": 1 - i, "z+w": z(1) + w, "2+z": 2 + z(1)}
    out = {}
    for k, v in A.items():
        j = sym(v)
        if j is not None: out[k] = j
    return out
