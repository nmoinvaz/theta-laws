import sys, os, cmath, math
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import numpy as np
import dlib, duodecic as D, fermatcomposite as FC
from collections import Counter
from common import isprime
cnt = Counter(); rows = []
for p in range(37, 4000, 36):
    if not isprime(p): continue
    d = dlib.prime_data(p)
    n, b, w1 = FC.point([p]); j = D.table(p, n, w1)
    e = np.exp(2j * np.pi * np.arange(p) / p)
    for cub in (4, 8):
        ch = np.where(j >= 0, D.Z12[(cub * np.where(j >= 0, j, 0)) % 12], 0)
        g = np.sum(ch * e)
        for a, f in ((1, 2), (5, 4)):
            u, c = d["U"][a]; u7 = d["U"][7 * a % 12][0]
            B, _ = dlib.Bval(d, a)
            if abs(B) < .5: continue
            q = u * u7 / (c * B * g ** f) * p ** (f - f / 3)
            k = cmath.phase(q) / (2 * math.pi / 3)
            cnt[(cub, a, round(abs(q), 3) == 1.0, abs(k - round(k)) < 1e-5)] += 1
print(sorted(cnt.items()))
