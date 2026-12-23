import math, os, sys
import numpy as np
sys.path.insert(0, os.path.expanduser("~/w53/laws"))
import duodecic as D
import fermatcomposite as FC
import sexticcomposite as SC
from hexagon import W, primary
Z12 = D.Z12

def prime_data(p):
    n, b, w1 = FC.point([p])
    b = next(x for x in range(b, b + 36 * n * n, 6 * n * n) if x % 36 == 9)
    th, va = SC.thetas(n, b)
    x, y = primary(p)
    pib = -(x + y * W.conjugate())
    j = D.table(p, n, w1)
    unit = j >= 0
    out = {}
    for e in range(1, 12):
        ch = np.where(unit, Z12[np.where(unit, j, 0) * e % 12], 0)
        odd = ch[n - 1].real < 0
        out[e] = (np.sum(ch * (va if odd else th)), 4 if odd else 9)
    return dict(p=p, pib=pib, U=out, w1=w1, b=b, primary=(x, y))

def Bval(d, e):
    u, cc = d["U"][e]; u7, _ = d["U"][7 * e % 12]
    f = (e + 7 * e % 12) // 4
    R = (u * u7) ** 3 / d["pib"] ** f
    return np.cbrt(R.real) / cc, abs(R.imag) / abs(R)

if __name__ == "__main__":
    for p in (13, 37, 61, 73, 97, 109):
        d = prime_data(p)
        print(p, [(e, round(Bval(d, e)[0], 4)) for e in (1, 5)], [abs(d["U"][e][0]) < 1e-9 for e in (1, 5)])
