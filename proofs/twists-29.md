# Proof of (29): the quadratic twists of $`y^2 = x^3 + 1`$

The statement is (29) on [hexagonal.md](../docs/hexagonal.md). The finite checks are [twists-29/check29.py](twists-29/check29.py), and their output is [proofs_twists-29.txt](../results/proofs_twists-29.txt).

| Part of (29) | Status | Rests on |
|---|---|---|
| First line, $`d \gt 0`$, $`d \equiv 1 \pmod 4`$ | proved, citing Waldspurger | Steps 1, 3, 4 |
| Second line, $`d \lt 0`$, $`d \not\equiv 1 \pmod 4`$, odd and even $`\lvert d \rvert`$ | proved, citing Waldspurger | Steps 2, 3, 4 |
| $`L(E^{(d)}, 1) = 0`$ at the other $`d`$ prime to 3 | proved, citing Rohrlich | Step 5 |
| $`L(E^{(3d)}, 1) = L(E^{(-d)}, 1)`$ | proved | Step 6 |

The proof is Tunnell's: the generating functions of the counts are forms of weight 3/2 in the part of Shimura's decomposition that belongs to $`E`$, so Waldspurger's theorem makes $`L(E^{(d)}, 1)\sqrt{\lvert d \rvert}`$ a constant times the square of a coefficient on each class of $`d`$ in $`\mathbb Q_2^\times/\square`$ and $`\mathbb Q_3^\times/\square`$. One $`d`$ per class fixes the constant. There are 16 classes. Purkait proved the first line in another form, and the second at odd $`\lvert d \rvert`$ up to a constant for each class mod 24. At even $`\lvert d \rvert`$ he observed one constant for each class mod 24 and left it open, as each such class holds two classes of $`\mathbb Q_2^\times/\square`$. Step 4 checks both.

## Setting

$`E: y^2 = x^3 + 1`$ has conductor 36, newform $`\varphi`$ (36a). $`E' = E^{(-1)}: y^2 = x^3 - 1`$ has conductor 144 and newform $`\varphi' = \varphi \otimes (-4/\cdot)`$. For squarefree $`n \gt 0`$, $`L(E^{(-n)}, s) = L(\varphi \otimes \chi_{-n}, s)`$ and $`L(E^{(n)}, s) = L(\varphi' \otimes \chi_{-n}, s)`$, with $`\chi_{-n}`$ the character of $`\mathbb Q(\sqrt{-n})`$. $`I`$, $`J`$, $`K`$ are as on [notation.md](../docs/notation.md).

$`\Omega^+`$ is the real period of $`E`$ and $`i\Omega^-`$ the imaginary one, as PARI's `msfromell` defines them.

- $`\Omega^+ = \sqrt3\, \Gamma(\frac13)^3/(2^{4/3}\pi) = 3^{1/4}\pi\, \theta_3(\sqrt{-3})^2`$, by Chowla–Selberg and Lemma P3 of [rvz-twists.md](rvz-twists.md).
- The period lattice is stable under $`\omega`$, from the automorphism $`(x, y) \mapsto (\omega x, y)`$. So it is $`c\,\mathbb Z[\omega]`$, and as it is stable under conjugation, $`\Omega^-/\Omega^+`$ is $`\sqrt3`$ or $`1/\sqrt3`$. PARI's periods give $`\Omega^- = \Omega^+/\sqrt3`$ to 60 digits.
- At $`\sqrt{-3}`$, $`1 - \lambda = (2 + \sqrt3)/4`$, so $`\theta_4^2 = \theta_3^2 \sqrt{2 + \sqrt3}/2`$. With $`3 + 2\sqrt3 = \sqrt3\,(2 + \sqrt3)`$ this gives $`\sqrt{2 + \sqrt3}/\sqrt{9 + 6\sqrt3} = 3^{-3/4}`$.

So the constants of (29) are $`3\pi\theta_4(\sqrt{-3})^2/(2\sqrt{9 + 6\sqrt3}) = \Omega^+/4`$ and $`\sqrt3\,\pi\theta_4(\sqrt{-3})^2/(2\sqrt{9 + 6\sqrt3}) = \Omega^-/4`$, and the first two lines read

```math
L(E^{(d)}, 1)\, \sqrt d = \frac{\Omega^+}{4} \cdot \frac{c_2\, \bigl(J(d) - 2K(d)\bigr)^2}{3 - (d/3)}, \qquad L(E^{(-n)}, 1)\, \sqrt n = \frac{\Omega^-}{4} \cdot \frac{\bigl(I(n) - J(n)\bigr)^2}{3 - (n/3)} .
```

**Waldspurger's corollary.** Purkait (*Explicit application of Waldspurger's theorem*, LMS J. Comput. Math. 16 (2013), [arXiv:1208.4329](https://arxiv.org/abs/1208.4329)), Corollary 5.2, from Waldspurger (J. Math. Pures Appl. 60 (1981), p. 483), at weight 3/2 and trivial character:

- $`\varphi`$ is a newform of weight 2, level $`M_\varphi`$ and trivial character. By Vignéras (Purkait's Theorem 6) it satisfies Flicker's condition (H1).
- $`g = \sum a(n) q^n \in S_{3/2}(N, \varphi)`$, with $`M_\varphi \mid N/2`$. Here $`S_{3/2}(N, \varphi)`$ is the space of cusp forms with $`T(p^2) g = \lambda_p(\varphi)\, g`$ at all $`p \nmid N`$.
- $`n_1, n_2 \gt 0`$ are squarefree with $`n_1/n_2 \in \mathbb Q_p^{\times 2}`$ for every $`p \mid N`$.

Then $`a(n_1)^2\, L(\varphi \otimes \chi_{-n_2}, 1) \sqrt{n_2} = a(n_2)^2\, L(\varphi \otimes \chi_{-n_1}, 1) \sqrt{n_1}`$.

Purkait's Theorem 2 (from *On Shimura's decomposition*, IJNT 9 (2013)) tests membership in $`S_{3/2}(N, \varphi)`$ at finitely many primes. If $`p_1, \ldots, p_r \nmid N`$ separate $`\varphi`$ from every other newform of weight 2 and level dividing $`N/2`$, then $`S_{3/2}(N, \varphi)`$ is the set of cusp forms with $`T(p_i^2) g = \lambda_{p_i}(\varphi)\, g`$ for $`i \le r`$.

## Step 1: the form of the first line

$`G_1 = \sum (J(n) - 2K(n))\, q^n = \theta(\tau)\theta(4\tau)\theta(9\tau) - 2\,\theta(\tau)\theta(9\tau)\theta(16\tau)`$, with $`\theta = \sum q^{n^2}`$. Each $`\theta(t\tau)`$ lies in $`M_{1/2}(4t, (t/\cdot))`$ (Shimura, Ann. of Math. 97 (1973), Prop. 2.2), so $`G_1 \in M_{3/2}(576)`$ with trivial character. Its constant term is $`-1`$, so it is not a cusp form.

On $`M_{3/2}(576)`$, of dimension 72, the minimal polynomials of $`T(25)`$ and $`T(49)`$ are $`x(x - 6)(x + 2)`$ and $`x(x \pm 4)(x \pm 8)`$. Both are squarefree, so both operators are diagonalizable. Let $`w`$ be the projection of $`G_1`$ on $`\ker T(25) \cap \ker(T(49) - 4)`$, a polynomial in the two, and $`R = G_1 - w`$.

- $`w`$ is a cusp form (PARI).
- The newforms of weight 2 and level dividing 288 have $`(a_5, a_7)`$ as listed in part 3 of the output. $`\varphi'`$ (level 144) has $`(0, 4)`$, and no other has. By Purkait's Theorem 2, $`w \in S_{3/2}(576, \varphi')`$.
- The odd part of $`R`$ is $`-\frac83 U_1 - 12\, U_9`$, with $`U_t = \sum_m (-4/m)\, m\, q^{tm^2} = \eta(8t\tau)^3`$. Conjugation by $`\bigl(\begin{smallmatrix} 1 & 1/2 \\ 0 & 1 \end{smallmatrix}\bigr)`$ preserves $`\Gamma_0(576)`$ and the theta multiplier, so the odd part $`\frac12 (R(\tau) - R(\tau + \frac12))`$ has level 576. The identity holds to $`q^{600}`$, past the Sturm bound 144.

So $`R`$ vanishes at odd $`n`$ that are not squares, and $`w(d) = J(d) - 2K(d)`$ at every odd squarefree $`d \gt 1`$. At $`d = 1`$, $`w(1) = \frac23`$, while $`J(1) - 2K(1) = -2`$. This is why the first line fails at $`d = 1`$: there it holds with $`w(1)`$ in place of the count.

## Step 2: the form of the second line

$`G = \sum (I(n) - J(n))\, q^n = \theta(\tau)^2\theta(36\tau) - \theta(\tau)\theta(4\tau)\theta(9\tau) \in M_{3/2}(144)`$. The forms $`x^2 + y^2 + 36z^2`$ and $`x^2 + 4y^2 + 9z^2`$ have one genus: both are $`\langle 1, 1, 4\rangle`$ over $`\mathbb Z_2`$ and $`\langle 1, 1, 9\rangle`$ over $`\mathbb Z_3`$, as 9 and 4 are squares there, and both have determinant 36. So $`G`$ is a cusp form (Siegel). PARI confirms it, in a space of dimension 4.

$`T(25)\, G = 0`$, by PARI's Hecke matrix and by the coefficients to the Sturm bound 36, with $`T(p^2)`$ acting by $`a(p^2 n) + (-n/p)\, a(n) + p\, a(n/p^2)`$. The newforms of level dividing 72 are 24a, 36a and 72a, with $`a_5 = -2, 0, 2`$. So $`p = 5`$ separates $`\varphi`$, and $`G \in S_{3/2}(144, \varphi)`$.

## Step 3: classes

Waldspurger's corollary at $`N = 576`$ and $`N = 144`$ makes $`L\sqrt{\lvert d \rvert}/a(\lvert d \rvert)^2`$ constant on each class of $`\lvert d \rvert`$ in $`\mathbb Q_2^\times/\square \times \mathbb Q_3^\times/\square`$. For squarefree $`\lvert d \rvert`$ prime to 3, the class is fixed by $`\lvert d \rvert \bmod 3`$, by whether $`\lvert d \rvert`$ is even, and by its odd part mod 8.

- First line: $`d \equiv 1 \pmod 8`$ or $`5 \pmod 8`$, times $`d \bmod 3`$. 4 classes, with $`a = w`$.
- Second line: $`n = -d \equiv 1, 5 \pmod 8`$, or $`n = 2m`$ with $`m \equiv 1, 3, 5, 7 \pmod 8`$, times $`n \bmod 3`$. 12 classes, with $`a = I - J`$.

The constant of each class is fixed by one $`n_2`$ in it with $`a(n_2) \ne 0`$. If the law holds at $`n_2`$, then at every $`n_1`$ of the class, $`L(n_1)\sqrt{n_1} = a(n_1)^2 \cdot L(n_2)\sqrt{n_2}/a(n_2)^2`$ is the law, including $`L = 0`$ where $`a(n_1) = 0`$.

## Step 4: one $`d`$ per class

For a fundamental discriminant $`D`$ of sign $`\varepsilon`$, Birch's formula gives $`r = L(E^{(D)}, 1)\sqrt{\lvert D \rvert}/\Omega^{\varepsilon} = \sum_{0 \le a \lt \lvert D \rvert} (D/a)\, x^{\varepsilon}(\{\infty, a/\lvert D \rvert\})`$, with $`x^\pm`$ the modular symbols of $`E`$. PARI computes $`r`$ exactly. Part 4 of the output also checks $`r`$ against `lfun` to 60 digits, which confirms the normalization.

First line, $`D = d`$: the law is $`4r\,(3 - (d/3)) = c_2\, w(d)^2`$.

| $`d`$ | $`d \bmod 8`$ | $`d \bmod 3`$ | $`r`$ | $`4r\,(3 - (d/3))`$ | $`c_2\, w(d)^2`$ |
|---|---|---|---|---|---|
| 1 | 1 | 1 | $`1/6`$ | $`4/3`$ | $`3 \cdot (2/3)^2`$ |
| 5 | 5 | 2 | 1 | 16 | $`4^2`$ |
| 13 | 5 | 1 | 2 | 16 | $`4^2`$ |
| 17 | 1 | 2 | 3 | 48 | $`3 \cdot 4^2`$ |

Second line, $`d = -n`$, $`D = -n`$ or $`-4n`$: the law is $`4r\,(3 - (n/3))\sqrt{n/\lvert D \rvert} = (I(n) - J(n))^2`$.

| $`n`$ | odd part mod 8 | $`n \bmod 3`$ | $`r`$ | $`4r\,(3 - (n/3))\sqrt{n/\lvert D\rvert}`$ | $`(I - J)^2`$ |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 4 | $`2^2`$ |
| 5 | 5 | 2 | 2 | 16 | $`4^2`$ |
| 13 | 5 | 1 | 4 | 16 | $`4^2`$ |
| 17 | 1 | 2 | 2 | 16 | $`4^2`$ |
| 2 | 1 | 2 | 2 | 16 | $`4^2`$ |
| 10 | 5 | 1 | 4 | 16 | $`4^2`$ |
| 14 | 7 | 2 | 8 | 64 | $`8^2`$ |
| 22 | 3 | 1 | 16 | 64 | $`8^2`$ |
| 34 | 1 | 1 | 4 | 16 | $`4^2`$ |
| 46 | 7 | 1 | 16 | 64 | $`8^2`$ |
| 74 | 5 | 2 | 8 | 64 | $`8^2`$ |
| 86 | 3 | 2 | 32 | 256 | $`16^2`$ |

Each is an exact equality of rationals. $`n = 74`$ and $`n = 2`$ are Purkait's example of two such classes in one class mod 24. With Steps 1–3 this proves the first two lines at every squarefree $`d`$ prime to 3, $`d \ne 1`$, and the first line at $`d = 1`$ with $`w(1)`$. ∎

## Step 5: the zeros

The other $`d`$ prime to 3 are $`d \lt 0`$ with $`d \equiv 1`$, and $`d \gt 0`$ with $`d \equiv 2, 3 \pmod 4`$. The root number of $`E^{(d)}`$ is $`w_\infty w_2 w_3 \prod_{p \mid d,\, p \ge 5} w_p`$, with $`w_\infty = -1`$.

- At $`p \ge 5`$ dividing $`d`$, $`E^{(d)}`$ has reduction type $`I_0^*`$, as $`E`$ has good reduction there. Rohrlich (Compositio Math. 87 (1993), Proposition 2) gives $`w_p = (-1/p)`$. The product is $`(-1/d')`$, with $`d'`$ the odd part of $`\lvert d \rvert`$.
- $`w_2`$ and $`w_3`$ depend only on $`E^{(d)}`$ over $`\mathbb Q_2`$ and $`\mathbb Q_3`$, so only on the class of $`d`$ in $`\mathbb Q_p^\times/\square`$.

So the root number depends only on the sign of $`d`$, its class in $`\mathbb Q_2^\times/\square`$ and $`d \bmod 3`$. There are 16 such classes among the other $`d`$. PARI's `ellrootno` gives $`-1`$ at one $`d`$ in each (part 5), so $`L(E^{(d)}, 1) = 0`$ by the functional equation. ∎

## Step 6: $`3 \mid d`$

$`E^{(-3)}`$ is $`y^2 = x^3 - 27`$, which is 3-isogenous to $`E`$ (PARI's `ellisomat` lists it with the isogeny). Twisting keeps the isogeny, so $`E^{(3d)} = (E^{(-3)})^{(-d)}`$ is isogenous to $`E^{(-d)}`$, and the two have one L-function. ∎

## Notes

- The proof needs no count beyond the 16 values of Step 4, the Sturm-bound checks, and PARI's exact linear algebra on $`M_{3/2}(144)`$ and $`M_{3/2}(576)`$.
- Purkait's Theorem 11 uses $`E'`$ at level 576 with a basis of four forms and weights $`1/\sqrt6`$, $`\sqrt2`$, $`\sqrt3`$. Step 1 replaces it by $`w`$, which differs from $`G_1`$ only at $`n = 1`$, even $`n`$ and odd squares.
- On hexagonal.md the note "At $`d = 1`$ the first line fails" could add that it holds there with $`\frac23`$ in place of $`J(1) - 2K(1) = -2`$.
