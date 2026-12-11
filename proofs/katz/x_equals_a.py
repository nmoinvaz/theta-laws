"""The theta-side quantity X_p = p^{1/4} θ(τ_p) / (−β (θ3(i)/2) G_4(π)) equals a_p = θ(τ_p)/(−(i/π)_4 (θ3(i)/2) P_p), p
≡ 1 mod 8
(Matthews' formula + Gauss's lemma, proofs/congruent-hexagonal.md 'Laws (3) and (4) are equivalent at primes').
Control: (2i/π)_4 for (i/π)_4."""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "laws"))
from square import cases, theta, TH3, gauss4, beta, quartic, product

n = ok = ctl = 0
for p, b, pi_ in cases(500, True):
    if p % 8 != 1:
        continue
    G = gauss4(p, pi_)
    X = theta(p, b) * p**0.25 / (-(1j ** beta(p, pi_)) * TH3 / 2 * G)
    P = product(p, pi_)
    a = theta(p, b) / (-(1j ** quartic(lambda i: i, pi_, p)) * TH3 / 2 * P)
    a2 = theta(p, b) / (-(1j ** quartic(lambda i: 2 * i, pi_, p)) * TH3 / 2 * P)
    n += 1
    ok += abs(X - a) < 1e-6 * max(1, abs(a))
    ctl += abs(X - a2) < 1e-6 * max(1, abs(a)) and abs(a) > 1e-9
print(f"p = 1 mod 8 below 500: {n}; X_p = a_p at {ok}; control ((2i/π)_4 for (i/π)_4) at {ctl}")
