import sys, os, json, cmath, math
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import numpy as np
import dlib, duodecic as D, fermatcomposite as FC
from collections import Counter
cnt = Counter()
for p in (37, 73, 109, 181, 433, 541, 577, 613, 757, 829, 1009, 1117):
    d = dlib.prime_data(p)
    n, b, w1 = FC.point([p])
    j = D.table(p, n, w1)       # chi(k)=zeta12^j(k)
    ks = np.arange(p)
    e = np.exp(2j * np.pi * ks / p)
    out = []
    for a in (1, 5):
        u, c = d["U"][a]; u7 = d["U"][7 * a % 12][0]
        A = u * u7
        B, _ = dlib.Bval(d, a)
        for cub in (4, 8):
            ch = np.where(j >= 0, D.Z12[(cub * np.where(j >= 0, j, 0)) % 12], 0)
            g = np.sum(ch * e)
            q = A / (c * B * g ** 2) * p ** (2 / 3) if abs(B) > 0 else None
            out.append((a, cub, round(abs(q), 3), round(cmath.phase(q) / (math.pi / 3), 3)))
    print(p, out)
