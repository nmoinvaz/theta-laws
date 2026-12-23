# N_{3@2} as a sum of local terms, and κ as one governed function plus one symbol

[inert-kappa-3.md](inert-kappa-3.md) proves $`\kappa(q) = P_2 + [q \equiv 3 \bmod 4] + N_{3@1}(g^\circ) + N_{3@2}(g^\circ) + R_2(g^\circ)`$ for a normalized totally positive generator $`g^\circ`$ of $`\mathfrak Q_2'`$ (Theorem 5 there). This page proves that $`N_{3@2}(g^\circ)`$ is a sum of local Hilbert symbols at the places of $`L`$ over $`2`$, $`d`$ and $`\infty`$, a function of the class of $`g^\circ`$ modulo $`8 d`$ (Theorem 6), so that $`\kappa = G + N_{3@1}`$ with $`G`$ governed (Theorem 7). It then reports tests of whether $`N_{3@1}`$ is governed (data only) and two loose ends. The script is the parts `spin`, `link`, `pair`, `bias` of [inert_kappa_field.py](../laws/inert_kappa_field.py), output in [inert_kappa_field.txt](../results/inert_kappa_field.txt). Notation of [inert-kappa-3.md](inert-kappa-3.md) and [inert-kappa-2.md](inert-kappa-2.md): $`L`$ the cubic field (one real place, one complex), $`F = L(\sqrt{\xi_E})`$, $`s = \sqrt{\xi_E}`$, $`\sigma`$ the involution of $`F/L`$, $`\mathfrak q_2`$ the prime of $`L`$ of degree 2 over $`q`$, $`\mathfrak Q_2 = \sigma\mathfrak Q_2'`$, $`S_0 = \{2, d\}`$. For $`g \in F^\times`$ write $`\mathrm{Tr}\, g = g + \sigma g`$ and $`N g = g\,\sigma g`$ (relative to $`F/L`$). $`(a, b)_v`$ is the Hilbert symbol of $`L_v`$, and $`(a, b)_W`$ that of $`F_W`$.

## Statement

For a place $`v`$ of $`L`$ and $`g \in F^\times`$ with $`\mathrm{Tr}\, g \ne 0`$ put

```math
\varphi_v(g) = [(\mathrm{Tr}\, g,\, -\xi_E\, N g)_v = -1] .
```

**Theorem 6.** Let $`g \in F^\times`$ with $`(g) = \mathfrak Q_2' \mathfrak a`$ and $`\mathfrak a`$ supported on the primes of $`F`$ over $`2`$ and $`d`$ (for example $`g^\circ`$). Then:

1. $`N_{3@2}(g) = \sum_v \varphi_v(g) \bmod 2`$ over the places $`v`$ of $`L`$ over $`2`$, $`d`$ and $`\infty`$.
2. $`\varphi_v(g)`$ depends only on the class of $`g`$ in $`(F \otimes L_v)^\times / \square`$. So it is a function of $`g`$ modulo $`8`$ at $`v \mid 2`$, modulo the primes of $`F`$ over $`v`$ at $`v \mid d`$, and of the signs at $`\infty`$.
3. At $`v = \infty`$: $`\varphi_\infty(g) = 1`$ exactly when $`g`$ is negative at both real places of $`F`$; it is 0 for $`g`$ totally positive.
4. At $`v \mid d`$. If $`F/L`$ is split at $`v`$ ($`d = 43, 163`$): $`\varphi_v(g) = [(g, \sigma g)_W = -1]`$ for either prime $`W \mid v`$. If $`F/L`$ is ramified at $`v`$ ($`d = 11, 19, 67`$) and $`g`$ is a unit at the prime $`W \mid v`$: $`\varphi_v(g) = 1 + [g \text{ is a nonsquare mod } W]`$, so the two terms at $`d`$ add to $`[g \text{ nonsq. mod } W_a] + [g \text{ nonsq. mod } W_b]`$.
5. At $`v \mid 2`$: $`\varphi_v`$ is a quadratic function on the finite group $`V_v = (F \otimes L_v)^\times / \square`$ (restricted to units), with $`\varphi_v(gh) + \varphi_v(g) + \varphi_v(h) + \varphi_v(1) = \sum_{W \mid v} (g, \sigma h)_W`$. Its table is in the output of the script.

For $`d = 19`$, where $`F/L`$ splits at $`w_2`$, 5 reads $`\varphi_{w_2}(g) = [(g, \sigma g)_{W_1} = -1]`$ as in 4.

**Theorem 7.** For $`d \in \{11, 19, 43, 67, 163\}`$, $`q`$ eligible and $`g^\circ`$ of Theorem 5 of [inert-kappa-3.md](inert-kappa-3.md),

```math
\kappa(q) = G(q, g^\circ) + N_{3@1}(g^\circ), \qquad G(q, g) = P_2 + [q \equiv 3 \bmod 4] + R_2(g) + \sum_v \varphi_v(g) .
```

$`G`$ depends on $`q`$ only through the Frobenius bits $`P_2`$ and $`q \bmod 8`$, and on $`g`$ only through its class in $`(\mathcal O_F / 8 d)^\times`$, that is, through the ray class of $`g`$ modulo $`8 d \infty`$ (the sign at $`\infty`$ is trivial for totally positive $`g`$). The modulus $`8 d`$ is sharp for the quadratic symbols: the quadratic characters of $`(\mathcal O_F / 2^k d)^\times`$ do not grow past $`k = 3`$ (data below).

## Proof of Theorem 6

Write $`x = \mathrm{Tr}\, g`$, $`n = N g`$, both in $`L`$. $`(n) = \mathfrak q_2`$ times primes over $`d`$ at the primes where $`g`$ is not a unit.

**Step 1 (to a symbol in $`L`$).** $`\mathfrak Q_2 = \sigma\mathfrak Q_2'`$ is the prime $`(\sigma g)`$ up to primes over $`S_0`$, with $`F_{\mathfrak Q_2} = L_{\mathfrak q_2}`$ ($`F/L`$ splits at $`\mathfrak q_2`$). As $`g = x - \sigma g \equiv x \bmod \mathfrak Q_2`$, $`N_{3@2}(g) = [(x / \mathfrak Q_2) = -1] = [(x / \mathfrak q_2)_L = -1]`$ (FIMR, Lemma 12.3 and Corollary 12.4 are this step, with $`\alpha \alpha^\sigma`$ for $`\mathfrak q_2`$). $`x`$ is a unit at $`\mathfrak q_2`$: $`x \equiv g \bmod \sigma g`$ and $`g \notin \mathfrak Q_2`$. So $`N_{3@2}(g) = [(x, n)_{\mathfrak q_2} = -1]`$, since $`n`$ generates $`\mathfrak q_2`$ there.

**Step 2 (places outside $`S_0 \cup \{\infty\}`$).** Let $`v \ne \mathfrak q_2`$ be a place of $`L`$ outside $`S_0 \cup \{\infty\}`$. $`g`$ is a unit at the primes of $`F`$ over $`v`$ and $`\xi_E`$ is a unit at $`v`$ ($`\xi_E \in L(S_0, 2)`$, taken as an $`S_0`$-unit). If $`v \nmid x`$ both $`(x, n)_v`$ and $`(x, -\xi_E)_v`$ are 1. If $`v \mid x`$, then $`\sigma g \equiv -g`$ modulo the primes over $`v`$ and $`n \equiv -g^2`$. If $`v`$ splits in $`F`$, $`n`$ is $`-1`$ times a square mod $`v`$. If $`v`$ is inert, with $`k_W`$ the quadratic extension of $`k_v`$ and $`g^{\lvert k_v \rvert} = -g`$, then $`n = g^{\lvert k_v \rvert + 1}`$ is a square in $`k_v`$ iff $`g^{(\lvert k_v \rvert^2 - 1)/2} = (-1)^{(\lvert k_v \rvert + 1)/2} = 1`$, so $`(n / v) = -(-1 / v)`$. In both cases $`(n / v) = (-\xi_E / v)`$, the Legendre symbol with $`(\xi_E / v) = 1`$ at split and $`-1`$ at inert $`v`$. Hence $`(x, n)_v = (x, -\xi_E)_v`$ for all such $`v`$. At $`\mathfrak q_2`$, $`(x, -\xi_E)_{\mathfrak q_2} = 1`$ (both units).

**Step 3 (reciprocity).** The product formula for $`(x, n)`$ and for $`(x, -\xi_E)`$ in $`L`$ gives

```math
(x, n)_{\mathfrak q_2} = \prod_{v \in S} (x, n)_v \prod_{v \notin S,\, v \ne \mathfrak q_2} (x, -\xi_E)_v = \prod_{v \in S} (x, n)_v (x, -\xi_E)_v = \prod_{v \in S} (x, -\xi_E n)_v ,
```

with $`S`$ the places over $`2`$, $`d`$, $`\infty`$ (the complex place has symbol 1). This is part 1.

**Step 4 (Lemma 7: invariance under squares).** Let $`g \in (F \otimes L_v)^\times`$ and $`h = a + b s`$ with $`a, b \in L_v`$, $`\mathrm{Tr}\, g \ne 0 \ne \mathrm{Tr}(g h^2)`$. Then $`\mathrm{Tr}(g)\, \mathrm{Tr}(g h^2) = \mathrm{Tr}(g h)^2 + n (h - \sigma h)^2`$: expand $`(g + \sigma g)(g h^2 + \sigma g\, \sigma h^2)`$ and use $`\mathrm{Tr}(gh)^2 = (gh)^2 + (\sigma g\, \sigma h)^2 + 2 n\, N h`$. With $`(h - \sigma h)^2 = 4 b^2 \xi_E`$ this is $`A^2 - y B^2`$ with $`A = \mathrm{Tr}(gh)`$, $`B = 2b`$, $`y = -\xi_E n`$. This is a norm from $`L_v(\sqrt y)`$ (any $`A, B`$; if $`y`$ is a square the symbol is 1). As $`N(g h^2) = n\, (N h)^2`$,

```math
\varphi_v(g h^2) + \varphi_v(g) = [(\mathrm{Tr}(g)\, \mathrm{Tr}(g h^2),\, y)_v = -1] = 0 .
```

Every class of $`(F \otimes L_v)^\times / \square`$ has a representative with nonzero trace, so $`\varphi_v`$ is a function on the classes. A class modulo squares is fixed by the residue modulo $`1 + \mathfrak P^{2e + 1}`$ ($`e = v_{\mathfrak P}(2)`$, since $`1 + z`$ is a square if $`v(z) \gt 2e`$ by Hensel), so by $`g`$ modulo $`4\mathfrak P \mid 8`$ at 2. At an odd place the class is fixed by $`g`$ modulo the prime and the parity of the valuation. This is part 2.

**Step 5 (parts 3 and 4).** At $`\infty`$, $`F \otimes L_\infty = \mathbb R \times \mathbb R`$, $`\xi_E \gt 0`$, and $`(g_1 + g_2, -g_1 g_2)_{\mathbb R} = -1`$ iff $`g_1 + g_2 \lt 0`$ and $`g_1 g_2 \gt 0`$, that is both negative. At a split $`v`$, $`F \otimes L_v = L_v \times L_v`$, $`g = (g_1, g_2)`$, $`\xi_E`$ a square, $`u = g_1 + g_2`$. Steinberg's relation $`(g_1 / u, g_2 / u) = 1`$ (as $`g_1 / u + g_2 / u = 1`$) expands to $`(g_1, g_2)(u, g_1 g_2)(u, -1) = 1`$, so $`(u, -g_1 g_2)_v = (g_1, g_2)_v`$; and $`(g, \sigma g)_W = (g_1, g_2)_v`$. At an odd $`v`$ where $`F/L`$ is ramified ($`v(\xi_E)`$ odd, $`v(\xi_E) = 1`$ after scaling by squares at $`w_a`$ and $`w_b`$, parities agree for the classes of $`Z_d`$, [inert-kappa-3.md](inert-kappa-3.md)): $`g = a + b s`$ is a unit, $`a`$ a unit of $`L_v`$, $`\mathrm{Tr}\, g = 2a`$, $`N g = a^2 - \xi_E b^2 \equiv a^2 \bmod v`$ is a square, so $`\varphi_v(g) = [(2a, -\xi_E)_v = -1] = [(2a / k_v) = -1]`$. $`d \equiv 3 \bmod 8`$ at $`d = 11, 19, 67`$ gives $`(2 / k_v) = -1`$, hence $`1 + [a \text{ nonsq.}]`$, with $`a \equiv g \bmod W`$.

**Step 6 (part 5).** At $`v \mid 2`$ $`V_v`$ is a finite group ($`2^7`$ for the units of the totally ramified prime, $`2^8`$ for the two primes at $`d = 19`$). The script builds a basis of global elements from random elements of the integral basis, tests the symbols against a set of test elements until the matrix is invertible, evaluates $`\varphi_v`$ (by Lemma 7 at any representative with nonzero trace) at all $`2^m`$ classes, and computes the algebraic normal form. Exact finite checks: the degree of the form is 2 at every $`v`$; the polarization identity holds for all pairs of basis elements (the output lists the counts); the tables built from two independent random bases agree with the data. $`\square`$

## Remark: FIMR, Proposition 12.1

FIMR (arXiv:1110.6331, Section 12) prove for totally real Galois $`K/\mathbb Q`$ with an involution $`\sigma`$, $`K/L`$ of odd discriminant $`D`$, $`U^+ = U^2`$ and $`\alpha \equiv 1 \bmod 8`$ totally positive: $`\mathrm{spin}(\sigma, \mathfrak a) = (\tfrac12 \mathrm{Tr}_{K/L} \alpha / D)_L`$. Steps 1 and 2 above are their Lemma 12.3, Corollary 12.4 and the reduction $`\alpha \equiv -\sigma\alpha`$ modulo $`\mathrm{Tr}\,\alpha`$; the symbols at the primes over 2 in their reciprocity step vanish by their Lemma 12.5, which needs $`\beta = \tfrac12 \mathrm{Tr}\,\alpha \equiv 1 \bmod 4`$, a consequence of $`\alpha \equiv 1 \bmod 8`$. Without the congruence the terms at 2 stay, as in Step 6, and are quadratic and not linear in the bits of $`g`$. At the primes over $`d`$ where $`F/L`$ is ramified the term of Theorem 6, part 4 is $`(\mathrm{Tr}\, g / 2 \,/\, W)`$ up to the constant $`(2/d)`$, the character of FIMR. Here $`\sigma`$ does not fix a Galois field, $`F`$ is not totally real, and the generator is only totally positive, so FIMR's equidistribution theorem (12.2) does not apply; Theorem 6 is the algebraic identity only.
