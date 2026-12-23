import sys, os, glob, json, cmath
sys.path.insert(0, os.path.expanduser("~/w53/work"))
import feat
def leg(a, p): 
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
tot = ok = nz = 0; ok_nat = 0
from collections import Counter
cnt = Counter()
for f in sorted(glob.glob(os.path.expanduser("~/w53/work/pr_*.json"))):
    for o in json.load(open(f)):
        p = o["p"]; pib = complex(*o["pib"]); u3 = complex(*o["U"]["3"]); u9 = complex(*o["U"]["9"])
        if abs(u3) < 1e-9: continue
        odd = ((p - 1)//12) % 2 == 1; c = 4 if odd else 9   # parity of psi^3 equals that of psi
        T = u3 * u9 / (c * pib)
        assert abs(T.imag) < 1e-6 * abs(T) and abs(T.real - round(T.real)) < 1e-6
        B = round(T.real)
        w1 = o["w1"]; i = next(x for x in range(2, p) if x * x % p == p - 1)
        eps = leg(w1 + i, p)
        s = (1 if B > 0 else -1) * feat.nat(abs(B))
        nz += 1; ok_nat += (s == -eps); cnt[(feat.nat(abs(B)), B > 0, -eps)] += 1
print(nz, ok_nat)

print(sorted(cnt.items()))
