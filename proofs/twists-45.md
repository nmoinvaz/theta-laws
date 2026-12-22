# Proof of (45): the twists of 49a1 by $`p`$ and $`2p`$

The statement is (45) on [sqrt-7.md](../docs/sqrt-7.md). The finite checks are [twists-45/check45.py](twists-45/check45.py), and their output is [proofs_twists-45.txt](../results/proofs_twists-45.txt).

| Part of (45) | Status | Rests on |
|---|---|---|
| First line, both equalities, every prime $`p \equiv 3 \pmod 4`$, $`p \ne 7`$ | proved, citing Waldspurger and RVZ | Steps 1–4 |
| Second line at split $`p`$, $`(p/7) = 1`$ | proved, citing Hida–Tilouine and Betina–Hsieh | Step 5: (48) at split $`p`$, (44), the first line |
| Second line at inert $`p`$ | reduced to (48) at inert $`p`$ for $`E^{(-4)}`$ and $`E^{(-8)}`$ | Step 5 |
| Third line squared | proved | Step 6 |
| Fourth line squared, with its last congruence squared | reduced to (48) at inert $`p`$ | Step 6 |
| The signs of the third and fourth lines | no route found | each is the sign of a square root mod $`p`$, which the squared laws do not see |
| (51), first line squared | proved assuming the square-root identity for $`B(1, p)`$ of sqrt-7.md | Step 7 |
| (38) squared, at split $`p`$ | proved assuming the square-root identity for $`B_2(p)`$ of sqrt-7.md, citing Hida–Tilouine and Betina–Hsieh | Step 8: (48) for $`E^{(8)}`$, (41) |
| (38) squared, at inert $`p`$ | reduced to (48) at inert $`p`$ and the same identity | Step 8 |

The proof of the first line is Tunnell's, as in [twists-29.md](twists-29.md). Dombrowsky ([arXiv:2510.25251](https://arxiv.org/abs/2510.25251), Lemma 3.11 and §4) put her four ternary forms in the part of $`S_{3/2}(196, (28/\cdot))`$ that belongs to 49a1, and used Waldspurger to decide when $`L(E^{(d)}, 1) = 0`$, assuming BSD only to speak of ranks. She did not fix the constants, and her Step 3 reads the twist at 2 through an Euler factor that depends on the class of $`d`$. Steps 1–2 below redo her membership argument with exact checks, and Step 4 fixes the constant of each class from an exact L-value.

## Setting

$`E`$ is 49a1, $`y^2 + xy = x^3 - x^2 - 2x - 1`$, with newform $`\varphi`$ of level 49. It has CM by $`\mathbb Z[(1 + \sqrt{-7})/2]`$, so $`a_n(\varphi) = 0`$ unless $`(-7/n) = 1`$ or $`7 \mid n`$, and $`a_{7^j} = 0`$. Hence $`\varphi \otimes (-7/\cdot) = \varphi`$, and the automorphic representation of $`\varphi`$ is fixed by the twist by $`\chi_{-7}`$.

For squarefree $`d \gt 0`$ prime to 7, let

```math
\Lambda(d) = \frac{\sqrt{7d}\, L(E^{(d)}, 1)}{2\pi\Omega}, \qquad \Omega = \frac{\Gamma(\tfrac17)\, \Gamma(\tfrac27)\, \Gamma(\tfrac47)}{4\pi^2},
```

so that the first line of (45) reads $`\Lambda(p) = \tfrac12 (3 - (p/7))\, \Theta(p)^2`$ and $`\Lambda(2p) = \tfrac12 (3 - (p/7))\, \Theta(2p)^2`$.

**Periods.** Rodriguez Villegas and Zagier, (1) and (2) of *Square roots of central values of Hecke L-series* (1993), with $`B(1) = 1/2`$, give $`L(E, 1) = \pi\Omega/\sqrt7`$ at $`k = 1`$. Modular symbols give $`L(E, 1)/\Omega^+ = 1/2`$ (part 4), so $`\Omega^+ = 2\pi\Omega/\sqrt7`$, as in [p-adic-triage.md](p-adic-triage.md). For a fundamental discriminant $`D \gt 0`$, Birch's formula gives $`r = L(E^{(D)}, 1)\sqrt D/\Omega^+ = \sum_{0 \le a \lt D} (D/a)\, x^+(\{\infty, a/D\})`$ exactly, and

```math
\Lambda(d) = \frac{r}{2 r_0} \sqrt{\frac dD}, \qquad r_0 = \frac{L(E, 1)}{\Omega^+} = \frac12 .
```

**The forms.** With $`\theta_Q = \sum_n r_Q(n)\, q^n`$, let $`\Theta_s = \frac12 (\theta_{Q_4} - \theta_{Q_7})`$ and $`\Theta_i = \frac12 (\theta_{Q_{12}} - \theta_{Q_{13}})`$, for Dombrowsky's forms as on sqrt-7.md. Then $`\Theta(d)`$ of (45) is the coefficient of $`q^d`$ in $`\Theta_s`$ at $`(d/7) = 1`$ and in $`\Theta_i`$ at $`(d/7) = -1`$.

**Waldspurger's corollary.** Purkait (*Explicit application of Waldspurger's theorem*, LMS J. Comput. Math. 16 (2013), [arXiv:1208.4329](https://arxiv.org/abs/1208.4329)), Corollary 5.2, from Waldspurger (J. Math. Pures Appl. 60 (1981), p. 483), at weight $`k/2 = 3/2`$ and character $`\chi = (28/\cdot)`$:

- $`\varphi`$ is a newform of weight 2, level $`M_\varphi = 49`$ and trivial character $`\chi^2`$. By Vignéras (Purkait's Theorem 6) it satisfies (H1). As $`M_\varphi`$ is odd, $`\rho_2`$ is unramified, so (H2) holds as well.
- $`g = \sum a(n) q^n \in S_{3/2}(N, \chi, \varphi)`$ with $`N = 196`$, so $`M_\varphi \mid N/2 = 98`$. This space is the set of $`g`$ in $`S'_{3/2}(N, \chi)`$, the orthogonal complement of the unary theta series, with $`T(p^2) g = a_p(\varphi)\, g`$ at all $`p \nmid N`$.
- $`n_1, n_2 \gt 0`$ are squarefree with $`n_1/n_2 \in \mathbb Q_p^{\times 2}`$ at $`p = 2`$ and $`p = 7`$.

Then $`a(n_1)^2\, L(\varphi \chi_0^{-1} \chi_{n_2}, 1)\, \chi(n_2/n_1) \sqrt{n_2} = a(n_2)^2\, L(\varphi \chi_0^{-1} \chi_{n_1}, 1) \sqrt{n_1}`$, with $`\chi_0 = \chi \cdot (-4/\cdot)`$.

- $`\chi_0`$ is $`(-7/\cdot)`$ on integers prime to 14, so $`\chi_0^{-1} \chi_n`$ is $`\chi_{-7} \chi_n`$. As $`\varphi`$ is fixed by $`\chi_{-7}`$, $`L(\varphi \chi_0^{-1} \chi_n, s) = L(E^{(n)}, s)`$ when the twist is read as a primitive character. Read through $`\chi_0`$ mod 28, it loses the Euler factors at 2 and 7. The one at 7 is 1, as $`a_{7^j} = 0`$, and the one at 2 depends only on $`\chi_n(2)`$, so on the class of $`n`$ in $`\mathbb Q_2^\times/\square`$. Either reading gives the conclusion below.
- In one class, $`\chi(n_2/n_1) = 1`$. For odd $`n`$, $`(28/n)`$ is fixed by $`n \bmod 4`$ and $`(n/7)`$. For $`n = 2n'`$, the factor 2 cancels.

So on each class of $`n`$ in $`\mathbb Q_2^\times/\square \times \mathbb Q_7^\times/\square`$, the ratio $`L(E^{(n)}, 1)\sqrt n/a(n)^2`$ is constant where $`a(n) \ne 0`$, and $`L(E^{(n)}, 1) = 0`$ where $`a(n) = 0`$, once the class holds one $`n_2`$ with $`a(n_2) \ne 0`$.

Purkait's Theorem 2 (from *On Shimura's decomposition*, IJNT 9 (2013)): if $`p_1, \ldots, p_r \nmid N`$ separate $`\varphi`$ from every other newform of weight 2 and level dividing $`N/2`$, then $`S_{3/2}(N, \chi, \varphi)`$ is the set of $`g \in S'_{3/2}(N, \chi)`$ with $`T(p_i^2) g = a_{p_i}(\varphi)\, g`$.

## Step 1: the four theta series lie in $`M_{3/2}(196, (28/\cdot))`$

Each of $`Q_4, Q_7, Q_{12}, Q_{13}`$ has level 196 and Gram determinant 2744 (part 1). To avoid citing a theorem on ternary theta series, the proof goes through rank 4. $`\theta_Q \cdot \theta = \theta_{Q \perp x^2}`$, with $`\theta = \sum q^{n^2}`$, is the theta series of a quaternary form. In even rank the theta series has trivial multiplier (Hanke, *Quadratic forms and automorphic forms*, [arXiv:1105.5759](https://arxiv.org/abs/1105.5759), Theorem 2.2.3 and Corollary 2.3.2). $`Q \perp x^2`$ has level 196 and determinant $`2 \cdot 2744`$, so the character is $`(5488/\cdot) = (28/\cdot)`$ on integers prime to 14, and $`\theta_{Q \perp x^2} \in M_2(196, (28/\cdot))`$. PARI's `mffromqf` places it there too.

PARI finds $`G_Q \in M_{3/2}(196, (28/\cdot))`$, of dimension 24, whose coefficients are those of $`\theta_Q`$ to $`q^{400}`$. Then $`G_Q\, \theta \in M_2(196, (28/\cdot))`$ and $`\theta_{Q \perp x^2}`$ agree to $`q^{120}`$, past the Sturm bound $`2 \cdot 336/12 = 56`$, so they are equal. Dividing by the power series $`\theta`$ gives $`\theta_Q = G_Q`$.

The counts are by `qfrep` and by a direct count over a box, which agree to $`q^{400}`$.

## Step 2: $`\Theta_s`$ and $`\Theta_i`$ lie in $`S_{3/2}(196, \chi, \varphi)`$

$`S_{3/2}(196, (28/\cdot))`$ has dimension 9, and PARI places $`\Theta_s`$ and $`\Theta_i`$ in it. On it, $`T(9)`$ has minimal polynomial $`x(x - 2)(x + 2)(x + 4)`$, and $`T(9)\, \Theta_s = T(9)\, \Theta_i = 0`$. The same follows from the coefficients to the Sturm bound $`\tfrac32 \cdot 336/12 = 42`$, with $`T(9)`$ acting by $`a(9n) + \chi(3)\, (-n/3)\, a(n) + 3\chi(9)\, a(n/9)`$ and $`\chi(3) = (28/3) = 1`$.

- **Unary theta series.** By Purkait §2, $`S^0_{3/2}(196, \chi)`$ is spanned by $`\sum \psi(m)\, m\, q^{tm^2}`$ with $`4 r_\psi^2 t \mid 196`$, $`\psi`$ odd primitive of conductor $`r_\psi`$ and $`\chi = (-4t/\cdot)\, \psi`$. $`r_\psi = 1`$ gives no odd $`\psi`$, so $`r_\psi = 7`$, $`t = 1`$ and $`\psi = (-7/\cdot)`$. So $`S^0`$ is spanned by $`h = \sum (-7/m)\, m\, q^{m^2}`$, and $`T(9)\, h = -4h`$. The Hecke operators at $`p \nmid N`$ preserve $`S^0`$ and its orthogonal complement $`S'`$. Writing $`\Theta = c\, h + \Theta'`$ with $`\Theta' \in S'`$, $`T(9)\, \Theta = 0`$ forces $`c = 0`$. So $`\Theta_s, \Theta_i \in S'`$.
- **Separation.** The newforms of weight 2 and level dividing 98 are 14a, 49a, 98a and the pair 98b, with $`a_3 = -2, 0, 2, \pm\sqrt2`$ (part 3). So $`p = 3`$ alone separates $`\varphi`$, and Purkait's Theorem 2 puts $`\Theta_s`$ and $`\Theta_i`$ in $`S_{3/2}(196, \chi, \varphi)`$.

## Step 3: classes

For squarefree $`d \gt 0`$ prime to 7, the class in $`\mathbb Q_2^\times/\square \times \mathbb Q_7^\times/\square`$ is fixed by $`d \bmod 8`$ at odd $`d`$, by $`d/2 \bmod 8`$ at even $`d`$, and by $`(d/7)`$. That makes 16 classes. On the 8 with $`(d/7) = 1`$ the form is $`\Theta_s`$, and on the other 8 it is $`\Theta_i`$.

The first line of (45) lives on 8 of them: $`d = p`$ with $`p \equiv 3, 7 \pmod 8`$ and $`d = 2p`$ with $`p \equiv 3, 7 \pmod 8`$, each with $`(p/7) = \pm 1`$. Here $`(2p/7) = (p/7)`$, as $`(2/7) = 1`$, so $`\Theta(2p)`$ is taken from the form of $`p`$.

By Step 2 and the corollary, $`\kappa = \Lambda(d)/\Theta(d)^2`$ is constant on each class where $`\Theta(d) \ne 0`$, and $`\Lambda(d) = 0`$ where $`\Theta(d) = 0`$. One $`d`$ per class with $`\Theta(d) \ne 0`$ fixes $`\kappa`$.

## Step 4: one $`d`$ per class

Part 5 of the output computes $`r`$ exactly by modular symbols, and checks it against `lfun` to 60 digits. $`D = d`$ at $`d \equiv 1 \pmod 4`$ and $`D = 4d`$ otherwise.

| $`d`$ | class | $`(d/7)`$ | $`\Theta(d)`$ | $`r`$ | $`\Lambda(d)`$ | $`\kappa`$ | (45) |
|---|---|---|---|---|---|---|---|
| 51 | $`d \equiv 3 \pmod 8`$ | 1 | $`-2`$ | 8 | 4 | 1 | 1 |
| 15 | $`d \equiv 7 \pmod 8`$ | 1 | 2 | 8 | 4 | 1 | 1 |
| 22 | $`d/2 \equiv 3 \pmod 8`$ | 1 | $`-2`$ | 8 | 4 | 1 | 1 |
| 30 | $`d/2 \equiv 7 \pmod 8`$ | 1 | 2 | 8 | 4 | 1 | 1 |
| 3 | $`d \equiv 3 \pmod 8`$ | $`-1`$ | 1 | 4 | 2 | 2 | 2 |
| 31 | $`d \equiv 7 \pmod 8`$ | $`-1`$ | $`-2`$ | 16 | 8 | 2 | 2 |
| 6 | $`d/2 \equiv 3 \pmod 8`$ | $`-1`$ | $`-1`$ | 4 | 2 | 2 | 2 |
| 94 | $`d/2 \equiv 7 \pmod 8`$ | $`-1`$ | 2 | 16 | 8 | 2 | 2 |

The last column is $`\tfrac12 (3 - (d/7))`$. Each row is an exact equality of rationals. With Steps 1–3 this proves the first line of (45) at every squarefree $`d \gt 0`$ in these classes, so at $`d = p`$ and $`d = 2p`$ for every prime $`p \equiv 3 \pmod 4`$ other than 7, including $`p = 3`$. ∎

The other 8 classes give, at $`d = 1, 5, 17, 29`$ and $`d = 2, 26, 34, 58`$:

- $`\kappa = \tfrac12 (3 - (d/7))`$ at even $`d`$ with $`d/2 \equiv 1, 5 \pmod 8`$, as in the second equality of (45). So it holds at $`2p`$ for every prime $`p \ne 7`$.
- $`\kappa = \tfrac14 (3 - (d/7))`$ at $`d \equiv 1 \pmod 8`$, and $`\tfrac1{16} (3 - (d/7))`$ at $`d \equiv 5 \pmod 8`$.

So $`\Lambda(d) = \kappa\, \Theta(d)^2`$ at every squarefree $`d \gt 0`$ prime to 7. At $`d \lt 0`$ prime to 7, $`E^{(d)}`$ has root number $`-1`$ (Dombrowsky, Lemma 4.2), and $`L(E^{(-7d)}, s) = L(E^{(d)}, s)`$ covers $`7 \mid d`$.

## Step 5: the second line

Let $`p \equiv 3 \pmod 4`$, $`p \ne 7`$, $`m = (p-3)/4`$, $`k = (p+1)/2 = 2m + 2`$. Let $`E_4 = E^{(-4)}`$ and $`E_8 = E^{(-8)}`$, of conductors 784 and 3136. Both have CM by $`\mathbb Z[(1 + \sqrt{-7})/2]`$, with Hecke characters $`\psi \cdot (\chi_{-4} \circ N)`$ and $`\psi \cdot (\chi_{-8} \circ N)`$. As $`2k - 1`$ is odd, their $`(2k-1)`$-th powers are $`\psi^{2k-1} \otimes (-4/\cdot)`$ and $`\psi^{2k-1} \otimes (-8/\cdot)`$, the characters of (44). Their L-series have no Euler factors at 2 and 7, as (48) requires. $`E_4^{(-p)} = E^{(p)}`$ and $`E_8^{(-p)} = E^{(2p)}`$.

(48) at $`p \equiv 3 \pmod 4`$ uses $`\Omega^-`$. Birch's formula for $`E_j`$ at $`D = -3`$ and part 5 at $`d = 3, 6`$ give, exactly (part 6),

```math
\Omega^-(E_4) = \tfrac12\, \Omega^+, \qquad \Omega^-(E_8) = \tfrac12\, \Omega^+/\sqrt2 .
```

Here $`\Omega^-`$ is PARI's; other normalizations differ by a power of 2. (48) is unchanged when its period is multiplied by a rational $`c`$ prime to $`p`$: the left side changes by $`c^{-p}`$ and the right by $`c^{-1}`$. So it may be used with $`\Omega^+ = 2\pi\Omega/\sqrt7`$ for $`E_4`$, and $`\Omega^+/\sqrt2`$ for $`E_8`$. With (44) at $`k = 2m + 2`$, $`k - 1 = 2m + 1`$:

```math
\frac{(k-1)!\, \pi^{k-1}\, L(\psi^{2k-1} \otimes (-4/\cdot), k)}{(\Omega^+)^{2k-1}} = \Bigl(\frac{\sqrt7}{2}\Bigr)^{2m+1} \frac{\sqrt7\, Z_4(m)^2}{4 \cdot 16^m} = \frac{7^{m+1}\, Z_4(m)^2}{2^{6m+3}} ,
```

and the same computation with $`(\Omega^+/\sqrt2)^{2k-1}`$ and $`\sqrt{14}\, Z_8(m)^2/(16 \cdot 64^m)`$ gives $`7^{m+1} Z_8(m)^2/2^{6m+3}`$. The right sides of (48) are $`\sqrt p\, L(E^{(p)}, 1)/\Omega^+ = \Lambda(p)`$ and $`\sqrt{2p}\, L(E^{(2p)}, 1)/\Omega^+ = \Lambda(2p)`$. So (48) for $`E_4`$ and $`E_8`$ reads

```math
7^{m+1}\, Z_4(m)^2 \equiv 2^{6m+3}\, \Lambda(p), \qquad 7^{m+1}\, Z_8(m)^2 \equiv 2^{6m+3}\, \Lambda(2p) \pmod p .
```

Now $`2^{6m+3} = (2^{(p-1)/2})^3 \equiv (2/p)`$ and $`7^{m+1} = 7^{(p-1)/2} \cdot 7^{-m} \equiv (7/p)\, 7^{-m}`$, with $`(7/p) = -(p/7)`$ at $`p \equiv 3 \pmod 4`$. So the congruences read $`Z(m)^2 \equiv -(p/7)\, (2/p)\, 7^m \Lambda`$. As $`(2/p) = -(-1)^m`$ at $`p \equiv 3 \pmod 4`$, this is $`(p/7)\, (-7)^m \Lambda`$, the second line of (45).

- At split $`p`$, (48) is proved for both curves in [weights-p-adic.md](weights-p-adic.md), citing Hida–Tilouine and Betina–Hsieh: $`p \nmid 6 \cdot 3136`$ and $`p`$ splits in $`\mathbb Q(\sqrt{-7})`$. So the second line holds. ∎
- At inert $`p`$, the same algebra makes the second line equivalent to (48) for $`E_4`$ and $`E_8`$, which is open there.

## Step 6: the third and fourth lines squared

At $`(p/7) = 1`$, $`\sigma^2 = (-7)^m`$: at odd $`m`$, $`((x/7)\, x/y)^2 = x^2/y^2 \equiv -7`$ as $`p = x^2 + 7y^2`$. The first line gives $`\Lambda = \Theta^2`$, and the second $`Z^2 \equiv (-7)^m \Lambda`$. So $`Z_4(m)^2 \equiv \sigma^2\, \Theta(p)^2`$ and $`Z_8(m)^2 \equiv \sigma^2\, \Theta(2p)^2`$, the third line squared. ∎

At $`(p/7) = -1`$, sqrt-7.md gives $`\sigma^2 = -2\, (-7)^m`$, and the first line gives $`\Lambda = 2\Theta^2`$. The fourth line squared, $`Z^2 \equiv -2\, (-7)^m\, \Theta^2`$, is then the second line, so it rests on (48) at inert $`p`$. So does the square of $`Z_4(m)\, \Theta(2p) \equiv (-1)^{m+1} Z_8(m)\, \Theta(p)`$, as both sides squared are $`-2\, (-7)^m\, \Theta(p)^2\, \Theta(2p)^2`$ by the second line.

The signs, $`-(-1)^{\Theta(d)/2}`$ and the choice of $`\sigma`$, need the sign of a square root mod $`p`$, as in (40) and (46) of [hexagonal-congruences.md](hexagonal-congruences.md). No route was found.

## Step 7: (51) squared

At $`p \equiv 1 \pmod 4`$, $`D(p) = 2\,\Theta(p)`$, and (51) squared is $`B(1, p)^2 = D(p)^2/k^2`$ with $`k = \tfrac12 (3 + (p/7))(3 - (2/p))`$. The square-root identity of sqrt-7.md, $`L(\psi \otimes (\cdot/p), 1) = \tfrac12 (3 + (p/7)) \cdot \tfrac{2\pi}{\sqrt7} \cdot \tfrac{\Omega}{\sqrt p}\, B(1, p)^2`$, reads $`\Lambda(p) = \tfrac12 (3 + (p/7))\, B(1, p)^2`$. So (51) squared is equivalent to

```math
\Lambda(p) = \frac{2\, \bigl(3 + (p/7)\bigr)}{k^2}\, \Theta(p)^2 ,
```

once the square-root identity holds. Part 5 gives exactly this $`\kappa`$ on the four classes of $`d \equiv 1 \pmod 4`$:

| $`d`$ | $`d \bmod 8`$ | $`(d/7)`$ | $`k`$ | $`\kappa`$ | $`2\,(3 + (d/7))/k^2`$ |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 4 | $`1/2`$ | $`1/2`$ |
| 29 | 5 | 1 | 8 | $`1/8`$ | $`1/8`$ |
| 17 | 1 | $`-1`$ | 2 | 1 | 1 |
| 5 | 5 | $`-1`$ | 4 | $`1/4`$ | $`1/4`$ |

So the L-value form of (51) squared is proved, citing Waldspurger and RVZ. (51) squared itself follows from it and the square-root identity, which sqrt-7.md checks with PARI and [p-adic-triage.md](p-adic-triage.md) also leaves open. RVZ (§8) state the formula for $`B(1, p)`$ without proof; with (176) the identity at split $`p`$ is one between theta values, $`|\theta_p(\tau)|^2 = (4 \cdot 28^{1/4}/\sqrt7)\, \Omega\, \sqrt p\, B(1, p)^2`$. Conversely, the square-root identity is now equivalent to (51) squared. The sign $`\varepsilon`$ of (51) is untouched.

## Step 8: (38) squared

Let $`p \equiv 1 \pmod 4`$, $`m = (p-1)/4`$ and $`k = (p+1)/2 = 2m + 1`$. As sqrt-7.md notes, $`S(\chi)(r)^2 \equiv (3 + (p/7))\, 7^{-m}`$, so (38) squared reads $`C(2m+1)^2 \equiv (3 + (p/7))\, 7^{-m} B_2(p)^2`$. The square-root identity for $`B_2(p)`$ of sqrt-7.md, $`L(E^{(2p)}, 1) = (3 + (p/7)) \cdot \tfrac{2\pi}{\sqrt7} \cdot \tfrac{\Omega}{\sqrt{2p}}\, B_2(p)^2`$, reads $`\Lambda(2p) = (3 + (p/7))\, B_2(p)^2`$. With it, (38) squared is $`C(2m+1)^2 \equiv 7^{-m} \Lambda(2p) \pmod p`$.

$`E^{(8)}`$ has conductor 3136, CM by $`\mathbb Z[(1 + \sqrt{-7})/2]`$ and Hecke character $`\psi \cdot (\chi_8 \circ N)`$, whose $`(2k-1)`$-th power is the $`\psi^{2k-1} \otimes (8/\cdot)`$ of (41). Modular symbols give $`L(E^{(8)}, 1)/\Omega^+(E^{(8)}) = 2`$, and part 5 at $`d = 2`$ gives $`L(E^{(8)}, 1) = \Omega^+/\sqrt2`$, so $`\Omega^+(E^{(8)}) = \tfrac12\, \Omega^+/\sqrt2`$ (part 6). With (41), as in Step 5,

```math
\frac{(k-1)!\, \pi^{k-1}\, L(\psi^{2k-1} \otimes (8/\cdot), k)}{(\Omega^+/\sqrt2)^{2k-1}} = \Bigl(\frac{\sqrt7}{2}\Bigr)^{2m} 2^{2m}\, C(2m+1)^2 = 7^m\, C(2m+1)^2 ,
```

and the right side of (48) is $`\sqrt p\, L(E^{(2p)}, 1)/(\Omega^+/\sqrt2) = \Lambda(2p)`$, as $`(E^{(8)})^{(p)} = E^{(2p)}`$. So (48) for $`E^{(8)}`$ at split $`p`$, proved in weights-p-adic.md, gives

```math
C(2m+1)^2 \equiv 7^{-m}\, \Lambda(2p) \equiv 7^{-m}\, \Theta(2p)^2 \pmod p, \qquad (p/7) = 1,
```

the second by Step 4, where $`\kappa = 1`$ on the split classes of $`2p`$. This is proved, and (38) squared follows from it and the identity for $`B_2(p)`$. By Step 4 that identity is equivalent to $`\lvert B_2(p) \rvert = \lvert \Theta(2p) \rvert/2`$ at split $`p`$ and $`\lvert B_2(p) \rvert = \lvert \Theta(2p) \rvert`$ at inert $`p`$, the analog of (51) for $`B_2`$.

The same algebra with $`V(k) = 2^{1-2m}\, 7^m B(2m+1)^2`$ of [p-adic-triage.md](p-adic-triage.md) and $`\Lambda(p) = \kappa\, \Theta(p)^2`$ gives, at split $`p \equiv 1 \pmod 4`$ and without the identity for $`B(1, p)`$,

```math
B(2m+1)^2 \equiv (2/p)\, 7^m \Bigl(\frac{2\, \Theta(p)}{k}\Bigr)^2 \pmod p, \qquad k = \tfrac12\, \bigl(3 + (p/7)\bigr)\bigl(3 - (2/p)\bigr) .
```

With (51) squared this is (17) squared, so that law now needs only the identity for $`B(1, p)`$ through (51). Rodriguez Villegas and Zagier announce that identity in §8 of their paper and defer its proof to a later publication; no proof was found.

## Notes

- The proof needs no count beyond the 16 values of Step 4, PARI's exact linear algebra on $`M_{3/2}(196, (28/\cdot))`$, and the Sturm-bound comparisons.
- Dombrowsky's Theorem 1.1, cases (i) and (ii), gives the zeros of the first line, and her Step 4 uses the same representatives 51, 15, 22, 30, 3, 31, 6 and 94. Her case (iii) forms were not needed here.
- On sqrt-7.md the note "In (45), ... $`p \ge 11`$ is prime" could say that the first line holds at every squarefree $`d`$ in its classes, including $`p = 3`$, and that its second equality also holds at $`2p`$ for $`p \equiv 1 \pmod 4`$.
