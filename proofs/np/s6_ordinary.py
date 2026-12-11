"""Step 6: ordinarity at z7 = (1+sqrt(-7))/2 (j = -3375), exactly.
For p = 1 mod 4, m = (p-1)/4:  E_{p-1} = sum_b c_b E4^a E6^b (4a + 6b = p-1, b even),  R_p = E_{p-1}(z7)/E4(z7)^m =
sum_b c_b (E6^2/E4^3)^(b/2),
E6^2/E4^3 = 1 - 1728/j = 189/125.  R_p is rational; v_p(R_p) = 0 iff E_{p-1}(z7) is a unit at the primes over p
(ordinary), > 0 iff supersingular.
Also the same at i (j = 1728, E6 = 0): R_p = c_0 ... must be a unit for every p = 1 mod 4 (split in Q(i))."""

from fractions import Fraction as Fr
import cypari2
from base import jacobi, pgood

pari = cypari2.Pari()
pari.allocatemem(10**9)
T = 60


def sig(k, j):
    return sum(d**k for d in range(1, j + 1) if j % d == 0)


def ser_mul(a, b):
    out = [0] * T
    for i, x in enumerate(a):
        if x:
            for j in range(T - i):
                out[i + j] += x * b[j]
    return out


def ser_pow(a, e):
    out = [1] + [0] * (T - 1)
    for _ in range(e):
        out = ser_mul(out, a)
    return out


E4 = [Fr(1)] + [Fr(240 * sig(3, j)) for j in range(1, T)]
E6 = [Fr(1)] + [Fr(-504 * sig(5, j)) for j in range(1, T)]


def val(x, p):
    if x == 0:
        return 99
    v, n, d = 0, x.numerator, x.denominator
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


rows = []
for p in [q for q in range(5, 120) if pgood(q)]:
    k = p - 1
    m = k // 4
    bs_ = [b for b in range(0, k // 6 + 1, 2) if (k - 6 * b) % 4 == 0]
    mons = [ser_mul(ser_pow(E4, (k - 6 * b) // 4), ser_pow(E6, b)) for b in bs_]
    x = pari.bernfrac(k)
    c = -Fr(2 * k) / Fr(int(x.numerator()), int(x.denominator()))
    target = [Fr(1)] + [c * sig(k - 1, j) for j in range(1, T)]
    # solve sum c_b mons_b = target using the first len(bs_) coefficients (triangular enough); verify on all T
    n_ = len(bs_)
    A = [[mons[c_][r] for c_ in range(n_)] + [target[r]] for r in range(n_)]
    for col in range(n_):
        piv = next(r for r in range(col, n_) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        A[col] = [v / A[col][col] for v in A[col]]
        for r in range(n_):
            if r != col and A[r][col] != 0:
                A[r] = [u - A[r][col] * v for u, v in zip(A[r], A[col])]
    cb = [A[r][n_] for r in range(n_)]
    assert all(sum(cb[c_] * mons[c_][r] for c_ in range(n_)) == target[r] for r in range(T)), p
    R7 = sum(cb[i] * Fr(189, 125) ** (bs_[i] // 2) for i in range(n_))
    Ri = cb[bs_.index(0)] if 0 in bs_ else Fr(0)
    rows.append((p, jacobi(p, 7), val(R7, p), val(Ri, p)))
print(" p   (p/7)  v_p(E_{p-1}(z7)/E4^m)   v_p(E_{p-1}(i)/E4^m)")
for r in rows:
    print(f"{r[0]:3d}  {r[1]:+d}   {r[2]:3d}   {r[3]:3d}")
sp = [r for r in rows if r[1] == 1]
ins = [r for r in rows if r[1] == -1]
print(
    f"split in Q(sqrt-7): unit at {sum(r[2] == 0 for r in sp)} of {len(sp)}; inert: divisible by p at "
    f"{sum(r[2] > 0 for r in ins)} of {len(ins)}; at i: unit at {sum(r[3] == 0 for r in rows)} of {len(rows)}"
)
