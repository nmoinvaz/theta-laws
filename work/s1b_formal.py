"""Step 1b. The rewriting  sum_k chi(k) theta_{r(k)}(tau) = c_p chi(6)^-1 eta_chi(tau/(3p^2)) is a bijection of terms:
(k mod p, n) <-> m = 6pn + 6r - p, r = r(k) = 1 mod 6, r = k mod p;  m runs once over m = -1 mod 6, p not| m;
(-1)^n chi(k) = c_p chi(6)^-1 chi(m) (-1)^((m+1)/6), c_p = -(-1)^((p-1)/6).   chi = (./pibar1)_3 as a power of w.
Exact integer check at every p = 1 mod 18 below 600 and every (k,n), n in [-8,8]; controls: -c_p, and chi(6) dropped."""
from base import *

tot = ok = c1 = c2 = c3 = 0
seen_ok = 0
for p in [q for q in range(19, 600, 18) if isprime(q)]:
    S = setup(p)
    w1 = S["w1"]
    cp = -((-1) ** ((p - 1) // 6))
    e6 = chi_exp(6, p, w1)                 # chi(m) = w^(-e)
    ms = set()
    good = True
    for k in range(1, p):
        r = next(x for x in range(k, 6 * p, p) if x % 6 == 1)
        for n in range(-8, 9):
            m = 6 * p * n + 6 * r - p
            assert m % 6 == 5 and m % p != 0
            ms.add(m)
            lhs_sign = (-1) ** n
            # characters as exponents mod 3: chi(k) = w^(-ek), chi(m)=w^(-em), chi(6)^-1 = w^(+e6)
            ek, em = chi_exp(k, p, w1), chi_exp(m, p, w1)
            rhs_sign = cp * (-1) ** ((m + 1) // 6)
            lhs_ph = (-ek) % 3
            rhs_ph = (-em + e6) % 3
            tot += 1
            ok += (lhs_sign * 1 == rhs_sign) and lhs_ph == rhs_ph
            c1 += (lhs_sign == -rhs_sign) and lhs_ph == rhs_ph
            c2 += (lhs_sign == rhs_sign) and lhs_ph == (-em) % 3
    # bijection: all m = -1 mod 6, p not| m, in the window, hit once
    lo, hi = min(ms), max(ms)
    expect = {m for m in range(lo, hi + 1) if m % 6 == 5 and m % p != 0}
    seen_ok += len(ms) == (p - 1) * 17 and ms <= expect
print(f"terms (k,n) with sign and phase equal: {ok} of {tot}; control -c_p: {c1}; control without chi(6): {c2}")
print(f"m distinct for distinct (k,n): {seen_ok} of {len([q for q in range(19,600,18) if isprime(q)])} primes")
