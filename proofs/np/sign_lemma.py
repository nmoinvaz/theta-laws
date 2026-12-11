"""eps(n,p) = P_np / (P_n P_p) = +-1 against (pi_n / conj pi_p)_2 and (conj pi_p / pi_n)_2."""

from collections import Counter

import numpy as np
from base import allowed_n, bs, gconj, gmul, isprime, legendre_at, pgood, piof, Plog, sym2

tot = ok_target = ok_recip = ok_bar = 0
by = Counter()
byok = Counter()
byctl = Counter()
ctl1 = ctl2 = 0
rows = []
for n in [1, 5, 13, 17, 29, 37, 41, 53, 61, 65, 85, 89, 97, 109, 113, 145, 185, 221]:
    if not allowed_n(n):
        continue
    for p in [q for q in range(5, 130) if pgood(q) and n % q]:
        M = n * n * p * p
        for b in bs(M):
            piN = piof(b, n * p)
            pin = piof(b, n)
            pip = piof(b, p)
            assert gmul(pin, pip) == piN or True
            if gmul(pin, pip) != piN:  # primary product is primary, so equal
                raise SystemExit("product not equal")
            e = np.exp(Plog(piN, n * p) - Plog(pin, n) - Plog(pip, p))
            assert abs(e.imag) < 1e-6 and abs(abs(e.real) - 1) < 1e-6, (n, p, b, e)
            e = round(e.real)
            r = (-b) % p  # canonical prime: pi-bar_p -> 0
            target = legendre_at(pin, r, p)  # (pi_n / conj pi_p)_2
            recip = sym2(gconj(pip), n, b)  # (conj pi_p / pi_n)_2
            other = legendre_at(pin, b % p, p)  # (pi_n / pi_p)_2  (control)
            cls = "n=1" if n == 1 else ("n prime" if isprime(n) else "n composite")
            by[cls] += 1
            byok[cls] += e == target
            byctl[cls] += e == other
            tot += 1
            ok_target += e == target
            ok_recip += e == recip
            ctl1 += e == other
            if e != target:
                rows.append((n, p, b, e, target, recip, other))
print(f"cases (n, p, b): {tot}")
print(f"eps == (pi_n/conj pi_p)_2 : {ok_target}")
print(f"eps == (conj pi_p/pi_n)_2 : {ok_recip}")
print(f"control (pi_n/pi_p)_2     : {ctl1}")
print(rows[:10])

for c in by:
    print(f"  {c}: {byok[c]} of {by[c]}; control (pi_n/pi_p)_2: {byctl[c]}")
