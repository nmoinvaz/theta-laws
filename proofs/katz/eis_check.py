"""E_{k,χ_p} with k = (p-1)/2: is the normalized q-expansion 1 + c Σ σ^χ_{k-1}(n) q^n ≡ 1 mod p?  (cypari2 for B_{k,χ})
control: k = (p-1)/2 + 2 and the trivial character weight p-1 / other weight"""

import cypari2
from fractions import Fraction

from sympy import primerange

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)


def Bkchi(k, p):
    # B_{k,χ} = p^{k-1} Σ_{a=1}^{p} χ(a) B_k(a/p), χ = Legendre
    return pari(f"my(k={k},p={p}); p^(k-1)*sum(a=1,p,kronecker(a,p)*subst(bernpol(k),x,a/p))")


def check(p, k, N=60):
    B = Bkchi(k, p)
    c = pari(f"-2*{k}/({B})")  # 2/L(1-k,χ), L(1-k,χ) = -B_{k,χ}/k
    c = Fraction(int(c.numerator()), int(c.denominator()))
    ok = True
    vals = []
    for n in range(1, N):
        s = sum(
            (1 if pow(d, 1, p) == 0 else pari(f"kronecker({d},{p})")) * d ** (k - 1)
            for d in range(1, n + 1)
            if n % d == 0 and d % p
        )
        a = c * int(s)
        # p-adic valuation >= 1 ?
        num, den = a.numerator, a.denominator
        if den % p == 0:
            ok = False
            vals.append(("den", n))
            break
        if num % p:
            ok = False
            vals.append(("unit", n))
            break
    return ok


res = {}
for p in primerange(13, 200):
    if p % 4 != 1:
        continue
    k = (p - 1) // 2
    res[p] = (
        check(p, k),
        check(p, k + 2) if k + 2 < 10**4 else None,
        check(p, (p - 1) // 2 - 2) if (p - 1) // 2 > 4 else None,
    )
    print(p, "k=(p-1)/2:", res[p][0], " control k+2:", res[p][1], " control k-2:", res[p][2], flush=True)
print(
    "pass",
    sum(v[0] for v in res.values()),
    "of",
    len(res),
    "; control k+2 pass",
    sum(bool(v[1]) for v in res.values()),
    "; k-2 pass",
    sum(bool(v[2]) for v in res.values()),
)
