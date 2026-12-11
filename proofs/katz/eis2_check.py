"""Mod p²: E^{(2)} = E_{k',χ_p}, k' = p(p-1)/2.  Claim v_p(c') = 2 for c' = -2k'/B_{k',χ}, so E^{(2)} ≡ 1 mod p².
(B_{k',χ} = p^{k'-1} Σ_a χ(a) B_{k'}(a/p); its j = 0 term p^{-1} S_{k'} has v_p = -1, S_{k'} ≡ p-1 mod p², and v_p(k')
= 1.)
Control: k = (p-1)/2 gives v_p(c) = 1 only (≡ 1 mod p, not mod p²)."""

import cypari2

pari = cypari2.Pari()
pari.allocatemem(4 * 10**9)


def vc(p, k):
    B = pari(f"my(k={k},p={p}); p^(k-1)*sum(a=1,p,kronecker(a,p)*subst(bernpol(k),x,a/p))")
    c = pari(f"-2*{k}/({B})")
    return int(pari(f"valuation({c},{p})"))


ok = ctl = n = 0
for p in (5, 13, 17, 29, 37, 41, 53):
    v2, v1 = vc(p, p * (p - 1) // 2), vc(p, (p - 1) // 2)
    n += 1
    ok += v2 == 2
    ctl += v1 >= 2
    print(p, "v_p(c') =", v2, " v_p(c) =", v1, flush=True)
print(f"v_p(c') = 2 at {ok} of {n}; control (weight (p-1)/2) has v_p >= 2 at {ctl}")
