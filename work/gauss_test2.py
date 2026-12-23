import sys, os, json, cmath, math
sys.path.insert(0, os.path.expanduser("~/w53/work")); sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import numpy as np
import dlib, duodecic as D, fermatcomposite as FC
from collections import Counter
from common import isprime
cnt = Counter(); rows = []
for p in range(37, 3000, 36):
    if not isprime(p): continue
    d = dlib.prime_data(p)
    n, b, w1 = FC.point([p]); j = D.table(p, n, w1)
    e = np.exp(2j * np.pi * np.arange(p) / p)
    ch = np.where(j >= 0, D.Z12[(8 * np.where(j >= 0, j, 0)) % 12], 0)
    g = np.sum(ch * e)
    u, c = d["U"][1]; u7 = d["U"][7][0]
    B, _ = dlib.Bval(d, 1)
    if abs(B) < .5: continue
    q = u * u7 / (c * B * g ** 2) * p ** (2 / 3)
    k = cmath.phase(q) / (2 * math.pi / 3)
    rows.append((p, round(abs(q), 4), round(k, 4), int(round(B))))
    cnt[round(k) % 3] += abs(k - round(k)) < 1e-5
print(cnt, len(rows))
print(rows[:25])
json.dump(rows, open("work/gauss_rows.json", "w"))
