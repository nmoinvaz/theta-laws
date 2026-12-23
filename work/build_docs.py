import re
import sys

sys.path.insert(0, "/home/sprite/w53/work")
from apply_docs import parse  # noqa: E402

P1 = parse("primes 13 12000")
P2 = parse("primes 12000 50000")
Q1 = parse("pairs 0 12000")
Q2 = parse("pairs 12000 40000")
R = parse("triples 0 45000")
f = lambda n: f"{n:,}"  # noqa: E731

allb = [P1, P2, Q1, Q2, R]
tot = sum(b["int"] for b in allb)
ctl = lambda b, k: b["ctl"][k]  # noqa: E731

SECTION = f"""
## The sign at order 12

(194) leaves the sign of $`B`$ open. It is fixed by the class of $`B`$ mod 4, which is one Legendre symbol at each prime of $`n`$ where $`\\psi_p`$ has order 4 or 12. Let $`n`$, $`\\bar\\pi_p`$, $`\\psi`$, $`c`$ and $`f_p`$ be as in (194), and $`B`$ the integer with $`(U_\\psi U_{{\\psi^7}})^3 = c^3 B^3 \\prod_p \\bar\\pi_p^{{f_p}}`$, a real cube root, so that $`B`$ has a sign. Let $`n_o`$ be the primes with $`a_p`$ odd, where $`\\psi_p`$ has order 4 or 12 and $`p \\equiv 1 \\pmod{{12}}`$, $`n_s`$ the primes with $`a_p = 2, 6, 10`$, where $`\\psi_p`$ has order 2 or 6, and $`n_e`$ the product of the primes of $`n`$ outside $`n_o`$. At $`p \\in n_o`$ let $`w_1 \\equiv \\omega \\pmod{{\\pi_p}}`$ and $`i^2 \\equiv -1 \\pmod p`$. For an integer $`m \\ne 0`$ let $`\\eta(m) = \\pm 1`$ be the class of $`m/(-2)^v`$ mod 4, $`v = v_2(m)`$, and let $`\\lambda_p`$ be that of (184). Then:

```math
\\text{{(263)}}\\quad \\eta(B) = (-1)^{{\\lvert n_o \\rvert}} \\Bigl(\\frac{{n_e}}{{n_o}}\\Bigr) \\prod_{{p \\in n_o}} \\delta_p \\prod_{{p \\in n_s}} \\lambda_p, \\qquad \\delta_p = \\Bigl(\\frac{{w_1 + i}}{{p}}\\Bigr)
```

- $`\\delta_p`$ is the Legendre symbol, the same at $`i`$ and $`-i`$, as $`(w_1 + i)(w_1 - i) = -w_1`$ is a square. At a prime, $`n_o = \\{{p\\}}`$ and $`n_s`$ and $`n_e`$ are empty, so $`\\eta(B) = -\\delta_p`$: $`B \\equiv -\\delta_p\\, (-2)^v \\pmod{{2^{{v+2}}}}`$, and $`B \\equiv -\\delta_p \\pmod 4`$ at odd $`B`$. At $`n`$ each prime of $`n_s`$ adds the factor $`\\lambda_p`$ and the primes outside $`n_o`$ the Jacobi symbol mod $`n_o`$, as in the sign of (184).
- With $`s`$ of order 12 mod $`p`$ and $`s^4 \\equiv w_1`$, $`\\delta_p = (-1)^{{(p-1)/12}} \\bigl(\\frac{{1 + s}}{{p}}\\bigr)`$: the quadratic symbol of the unit $`1 + \\zeta_{{12}}`$ at the prime of $`\\mathbb Z[\\zeta_{{12}}]`$ over $`\\pi_p`$ with $`\\zeta_{{12}} \\mapsto s`$, times $`\\psi_p(-1)`$. As $`(1 + \\zeta_{{12}})^2 = \\zeta_{{12}}(2 + \\sqrt3)`$, it is a quartic symbol of $`2 + \\sqrt 3`$. It mixes the cubic datum $`w_1`$ and the quartic datum $`i`$ of $`p`$.
- Proved from (194). $`(U_\\psi U_{{\\psi^7}})(U_{{\\psi^5}} U_{{\\psi^{{11}}}}) = (U_\\psi U_{{\\bar\\psi}})(U_{{\\psi^5}} U_{{\\bar\\psi^5}}) = c^2\\, \\bar\\Pi^2\\, T_\\psi T_{{\\psi^5}}`$, and $`f_p`$ at $`\\psi`$ and $`\\psi^5`$ add to 6, as the residues of $`a`$, $`7a`$, $`5a`$ and $`11a`$ mod 12 add to 24 at every $`a \\not\\equiv 0`$. So $`(B(\\psi) B(\\psi^5))^3 = (T_\\psi T_{{\\psi^5}})^3`$ and $`B(\\psi)\\, B(\\psi^5) = x^2 - 3y^2`$ as integers.
- Every $`x^2 - 3y^2 \\ne 0`$ has $`\\eta = 1`$: write $`(x, y) = 2^k (x', y')`$ with $`x'`$ or $`y'`$ odd. One odd and one even gives $`x'^2 - 3y'^2 \\equiv 1 \\pmod 4`$, and both odd gives 6 mod 8, which is $`-2`$ times a number $`\\equiv 1 \\pmod 4`$. So $`\\eta(B(\\psi)) = \\eta(B(\\psi^5))`$: the sign of $`B`$ is one bit for the pair $`\\{{\\psi, \\psi^5\\}}`$. Their product has the sign of $`N(T_\\psi)`$, which (202) and (212) give at a prime, as $`T_\\psi = \\beta_\\psi`$.
- $`B/(-3)^{{v_3}}`$ is also $`\\equiv \\eta(B) \\pmod 3`$, and $`\\lvert B \\rvert`$ has no prime $`\\equiv 5, 7 \\pmod{{12}}`$ to an odd power. $`\\mathbb Z[\\sqrt3]`$ has class number 1, and the sign of the norm of a generator of an ideal is fixed by the class of the norm mod 4, so every integer $`m`$ with these properties and $`m/(-2)^v \\equiv 1 \\pmod 4`$ is a norm $`x^2 - 3y^2`$. Hence $`B = \\eta\\, N(\\gamma)`$ with $`\\gamma \\in \\mathbb Z[\\sqrt3]`$. As $`-1`$ is no norm, $`\\eta`$ is the part of the sign that $`\\lvert B \\rvert`$ does not give. The two classes agree by the product formula for the Hilbert symbol $`(\\cdot, 3)`$.
- At order 4, $`\\psi^7 = \\bar\\psi`$, $`B`$ is $`\\beta_\\psi`$ of (201), and (263) holds there. At a prime $`\\psi^3`$ has order 4 and $`\\eta(B(\\psi)) = \\eta(B(\\psi^3))`$: the order 12 bit is the class mod 4 of the integer that (212) reads from $`\\mathcal O/3\\mathcal O`$.
- [duodecic_sign.py](../laws/duodecic_sign.py) checks (263) at {f(P1['int'])} values of $`B`$ at the primes $`\\equiv 1 \\pmod{{12}}`$ below 12,000, where the law was fit, and at {f(P2['int'])} more at the {f(P2['n'])} primes from 12,000 to 50,000, held out. The form at $`n`$ was read off the values at the $`n`$ below 40,000 with two primes $`\\equiv 1 \\pmod{{12}}`$. It holds at all {f(Q1['int'])} values at the {f(Q1['n'])} $`n`$ below 12,000 with two primes, at {f(Q2['int'])} at the {f(Q2['n'])} from 12,000 to 40,000, and at {f(R['int'])} at the {f(R['n'])} $`n`$ with three primes up to 45,000, which were not used to read it, as were the values at the $`n`$ with a prime $`\\equiv 7 \\pmod{{12}}`$. That is {f(tot)} values, with $`B \\gt 0`$ at {f(sum(b['pos'] for b in allb))}. $`\\delta_p`$ is also the symbol of $`1 + s`$ at all {f(P1['dp'][0] + P2['dp'][0])} primes of those ranges, and at the primes, $`\\eta(B(\\psi)) = \\eta(B(\\psi^3))`$ at {f(P1['o4'][0] + P2['o4'][0])} of {f(P1['o4'][1] + P2['o4'][1])}.
- Search at the primes below 36,000, fit below 12,000 and held out above, on 893 values of $`B`$: 180 bits, the 12th power residue symbols modulo a prime over $`\\pi_p`$ of 24 elements of $`\\mathbb Z[\\zeta_{{12}}]`$ (among them $`1 + i`$, $`\\sqrt3`$, $`2 + \\sqrt3`$, $`1 + \\sqrt3`$, $`\\omega`$ and the primes up to 13), the signs and residues of $`x`$ and $`y`$, the coordinates of $`\\pi_p`$ mod 2, 3, 4, 8 and 9, and $`p`$ mod 8 to 144. For the sign of $`B`$, no set of the bits fits the 178 and 149 values at $`\\psi`$ and $`\\psi^5`$ below 12,000, and the best one, two and three bits are right at 45 to 59% of the values held out. For $`\\eta(B)`$, the one bit $`(i + \\omega)`$ is right at all 297 and 269.
- Controls, counted where they predict another value. $`w_1^2`$ for $`w_1`$, which is $`\\pi_p`$ for $`\\bar\\pi_p`$, is right at {sum(ctl(b, 'w₁² for w₁ in δ_p')[0] for b in allb)} of {f(sum(ctl(b, 'w₁² for w₁ in δ_p')[1] for b in allb))}; the raw sign of $`B`$ for $`\\eta`$ at {sum(ctl(b, 'the raw sign of B')[0] for b in allb)} of {f(sum(ctl(b, 'the raw sign of B')[1] for b in allb))}; the value at the next $`n`$ in the list at {sum(ctl(b, 'the η of the next n')[0] for b in allb)} of {f(sum(ctl(b, 'the η of the next n')[1] for b in allb))}. Without $`(-1)^{{\\lvert n_o \\rvert}}`$ it is right at {sum(ctl(b, 'without (−1)^|n_o|')[0] for b in allb)} of {f(sum(ctl(b, 'without (−1)^|n_o|')[1] for b in allb))}, without $`\\prod \\lambda_p`$ at {sum(ctl(b, 'without ∏ λ_p')[0] for b in allb)} of {f(sum(ctl(b, 'without ∏ λ_p')[1] for b in allb))}, and without $`(n_e/n_o)`$ at {sum(ctl(b, 'without (n_e/n_o)')[0] for b in allb)} of {f(sum(ctl(b, 'without (n_e/n_o)')[1] for b in allb))}. With $`\\bar\\psi`$ for $`\\psi^7`$ the cube is an integer at {sum(b['ctl']['bar'][0] for b in allb)} of {f(sum(b['ctl']['bar'][1] for b in allb))}, and with $`\\pi_p`$ for $`\\bar\\pi_p`$ it is real at {sum(b['ctl']['pi'][0] for b in allb)} of {f(tot)}.
- (263) is checked only, and no source found gives it.
"""

if __name__ == "__main__":
    print(SECTION)
