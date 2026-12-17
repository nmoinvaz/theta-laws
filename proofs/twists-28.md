# Proofs: (28) squared, the first lines of (26) and (27), and (30) and (31)

The statements are on [hexagonal.md](../docs/hexagonal.md), and the notation is on [notation.md](../docs/notation.md). The finite checks are [twists-28/check28.py](twists-28/check28.py) and [twists-28/descent27.py](twists-28/descent27.py), and their output is [proofs_twists-28.txt](../results/proofs_twists-28.txt) and [proofs_twists-28-descent27.txt](../results/proofs_twists-28-descent27.txt). In Steps 2 and 3, $`p \equiv 1 \pmod{12}`$ is prime.

| Law | Status | Rests on |
|---|---|---|
| (31), second line | proved | Step 1: an identity of theta products in $`M_{3/2}(144)`$ |
| (28), first line squared: $`M_p^2/c_2 = \bigl((J - 2K)/4\bigr)^2`$ | proved, citing Waldspurger | Step 2: (9) and (29) |
| (28), second line squared: $`(M'_p)^2 = \bigl((J' - 3K')/8\bigr)^2`$ | proved, citing Waldspurger | Step 2: (10), (29) and Step 1 |
| (28), third and fourth lines squared | proved, citing Waldspurger | Step 2 |
| (28), the signs $`\delta`$ and $`\delta'`$ | no route found | each is the sign of a real square root, which the squared laws do not see |
| (26), first line | proved, citing Waldspurger and biquadratic reciprocity | Step 3 |
| (26), second line | no route found | it is the sign of $`M_p`$ when $`M_p/\sqrt{c_2}`$ is odd, the same gap as $`\delta`$ |
| (27), first line | proved, citing Burungale–Flach and Burungale–Tian | Step 5: 2-isogeny descent on $`E^{(-2p)}`$ |
| (27), second line | no route found | it is the sign of $`M'_p`$, the same gap as $`\delta'`$ |
| (30), both lines squared | reduced to $`Z_1`$ and $`Z_2`$, the first and third lines of (19) at composite $`n`$ | Step 4: (7), (29) and Step 1 |
| (31), first line squared | reduced to $`Z_3`$, the same for the character of the first line | Step 4 |
| (30) and (31), the signs, $`\nu_p`$ included | no route found | signs of square roots, as for (28) |

The third lines of (26) and (27) are left to the 2-adic work, as they need the Cassels–Tate pairing.

## Step 1: the second line of (31)

Let $`\theta = \sum_{x \in \mathbb Z} q^{x^2}`$ and $`\theta_t = \theta(t\tau)`$, which lies in $`M_{1/2}(4t, (t/\cdot))`$ (Shimura, Ann. of Math. 97 (1973), Prop. 2.2). Each restricted sum below is a sum of products of three $`\theta_t`$.

- $`x^2 + 3y^2 + 6z^2 \equiv x^2 \pmod 3`$, so $`m \equiv 1 \pmod 3`$ exactly when $`3 \nmid x`$.
- $`x^2 + 2y^2 + 9z^2 \equiv x^2 + 2y^2 \pmod 3`$, so $`m \equiv 1`$ exactly when $`3 \nmid x`$ and $`3 \mid y`$.
- $`n = x^2 + 4y^2 + 9z^2`$ is $`\equiv 2 \pmod 3`$ exactly when $`3 \nmid x`$ and $`3 \nmid y`$, and even exactly when $`x \equiv z \pmod 2`$.
- $`n = x^2 + y^2 + 36z^2`$ is $`\equiv 2 \pmod 3`$ exactly when $`3 \nmid x`$ and $`3 \nmid y`$, and even exactly when $`x \equiv y \pmod 2`$.

With $`e = \theta_4 - \theta_{36}`$ and $`o = \theta_1 - \theta_4 - \theta_9 + \theta_{36}`$, the sums over $`x`$ prime to 3 that are even or odd, and the same split of $`z`$ in $`9z^2`$ into $`\theta_{36}`$ and $`\theta_9 - \theta_{36}`$:

```math
\begin{aligned}
\sum_{m \equiv 1 \ (3)} \bigl(J'(m) - 3K'(m)\bigr)\, q^{2m} &= (\theta_2 - \theta_{18})\, \theta_6\, \theta_{12} - 3\, (\theta_2 - \theta_{18})\, \theta_{36}\, \theta_{18}, \\
\sum_{n \equiv 2 \ (6)} \bigl(J(n) - I(n)\bigr)\, q^n &= e\, \bigl(e\, \theta_{36} + o\, (\theta_9 - \theta_{36})\bigr) - \theta_{36}\, \bigl(e^2 + o^2\bigr).
\end{aligned}
```

In every product the three indices multiply to a square, so both sides lie in $`M_{3/2}(144)`$ with trivial character. Part 1 of the output checks each side against direct counts, and the two sides against each other to $`q^{400}`$, past the Sturm bound $`\tfrac32 \cdot 288/12 = 36`$. So $`J'(m) - 3K'(m) = J(2m) - I(2m)`$ at every $`m \equiv 1 \pmod 3`$, squarefree or not. ∎

## Step 2: (28) squared

The third lines of (9) and (10), as proved in [congruent-hexagonal.md](congruent-hexagonal.md), define $`M_p`$ and $`M'_p`$ and show that they are real, with

```math
M_p^2 = \frac{\lvert \theta(\tau) \rvert^2}{12\sqrt p\, \theta_4(\sqrt{-3})^2}, \qquad (M'_p)^2 = \frac{\lvert \theta(\tau + \tfrac12) \rvert^2}{4\sqrt p\, \theta_3(\sqrt{-3})^2}.
```

With the first lines of (9) and (10), $`L(E^{(p)}, 1) = 12\pi\, \theta_4^2\, M_p^2/(\sqrt{9 + 6\sqrt3}\, \sqrt p)`$ and $`L(E^{(-2p)}, 1) = 4\pi\, \theta_3^2\, (M'_p)^2/(12^{1/4} \sqrt p)`$, with $`\theta_3, \theta_4`$ at $`\sqrt{-3}`$.

**First line.** (29) at $`d = p`$, with $`(p/3) = 1`$, gives $`L(E^{(p)}, 1) = 3\pi\, \theta_4^2\, c_2\, (J - 2K)^2/(4\sqrt{9 + 6\sqrt3}\, \sqrt p)`$. So $`M_p^2 = c_2\, (J - 2K)^2/16`$.

**Second line.** (29) at $`d = -2p`$, with $`3 - (2p/3) = 4`$, gives $`L(E^{(-2p)}, 1) = \sqrt3\, \pi\, \theta_4^2\, (I(2p) - J(2p))^2/(8\sqrt2\, \sqrt{9 + 6\sqrt3}\, \sqrt p)`$. As in [twists-29.md](twists-29.md), $`\theta_4^2 = \theta_3^2\sqrt{2 + \sqrt3}/2`$ and $`\sqrt{2 + \sqrt3}/\sqrt{9 + 6\sqrt3} = 3^{-3/4}`$, so this is $`3^{-1/4}\, \pi\, \theta_3^2\, (I(2p) - J(2p))^2/(16\sqrt2\, \sqrt p)`$. With $`12^{1/4} = \sqrt2\, 3^{1/4}`$, $`(M'_p)^2 = (I(2p) - J(2p))^2/64`$, and by Step 1 at $`m = p`$ this is $`(J' - 3K')^2/64`$.

So $`M_p/\sqrt{c_2} = \pm (J - 2K)/4`$ and $`M'_p = \pm (J' - 3K')/8`$. Both are integers without the Birch and Swinnerton-Dyer formula. $`J - 2K \equiv 0 \pmod 4`$ by Step 3. In $`2p = x^2 + y^2 + 36z^2`$, $`x`$ and $`y`$ are odd and $`x \ne \pm y`$ when $`z = 0`$, so sign changes and the swap of $`x, y`$ make orbits of at least 8 points. In $`2p = x^2 + 4y^2 + 9z^2`$, $`x`$ and $`z`$ are odd, and $`y = 0`$ is impossible, as $`2p \equiv 2 \pmod 3`$ is not $`x^2 + (3z)^2`$. So $`I(2p)`$ and $`J(2p)`$ are $`\equiv 0 \pmod 8`$. ∎

**Third and fourth lines.** By the third line of (9), the third line of (28) squared says $`12\, (2/\mathfrak P)_{12}^2\, M_p^2 = \tfrac34\, c_2\, (2/q)_3^2\, \bigl((3/p)_4\, \iota\bigr)^2 (J - 2K)^2`$. Congruent-hexagonal.md gives $`(2/\mathfrak P)_{12}^2 = (2/p)\, (2/q)_3^2`$, and $`\bigl((3/p)_4\, \iota\bigr)^2 = (2/p)`$: it is $`(3/p) = 1`$ at $`p \equiv 1`$ and $`-1`$ at $`p \equiv 13 \pmod{24}`$. So the third line squared is the first line squared. By the third line of (10), the fourth line squared is the second line squared, as $`\delta' = \pm 1`$. ∎

The signs $`\delta`$ and $`\delta'`$ are not reached: the squared laws determine $`M_p`$ and $`M'_p`$ only up to sign.

## Step 3: the first line of (26)

Let $`p = a^2 + b^2`$ with $`a`$ odd, $`b`$ even, and $`a, b > 0`$. As $`p \equiv 1 \pmod 3`$, exactly one of $`a`$, $`b`$ is divisible by 3.

**Counts mod 8.** Sign changes of $`x, y, z`$ act on the solutions of $`p = x^2 + 4y^2 + 9z^2`$. An orbit has 8 points if no coordinate is 0 and 4 if one is. Two zero coordinates would make $`p`$ a square times 1, 4 or 9. So $`J \equiv 4\,(N_x + N_y + N_z) \pmod 8`$, with $`N_x`$ the number of solutions with $`x = 0`$ and $`y, z > 0`$, and so on.

- $`N_z = \#\{x^2 + (2y)^2 = p\} = 1`$, with $`x = a`$, $`2y = b`$.
- $`N_y = \#\{x^2 + (3z)^2 = p\} = 1`$: $`3z`$ is whichever of $`a, b`$ is divisible by 3.
- $`N_x = \#\{(2y)^2 + (3z)^2 = p\} = [3 \mid a]`$, as $`2y = b`$ forces $`3z = a`$.

So $`J \equiv 4\,[3 \mid a] \pmod 8`$. The same count for $`x^2 + 9y^2 + 16z^2`$ gives $`K \equiv 4\,([3 \mid a]\,[4 \mid b] + [4 \mid b] + 1) \equiv 0 \pmod 4`$, so $`2K \equiv 0 \pmod 8`$. Hence

```math
\frac{J - 2K}{4} \equiv [3 \mid a] \pmod 2 .
```

**The symbol.** Take $`\pi = \pm a \pm bi`$ primary, of norm $`p`$. $`-3`$ is a primary prime of $`\mathbb Z[i]`$ of norm 9. Biquadratic reciprocity (Ireland and Rosen, *A Classical Introduction to Modern Number Theory*, Ch. 9, §9, Theorem 2) gives $`\chi_\pi(-3) = \chi_{-3}(\pi)`$, as $`\tfrac{9-1}{4}`$ is even. In $`\mathbb Z[i]/3 = \mathbb F_9`$, $`\chi_{-3}(\pi) = \pi^2 \equiv a^2 - b^2 + 2abi`$, which is $`1`$ if $`3 \mid b`$ and $`-1`$ if $`3 \mid a`$. And $`\chi_\pi(-3) \equiv (-3)^{(p-1)/4} \pmod \pi`$ is $`(-3/p)_4`$. So $`(-3/p)_4 = -1`$ exactly when $`3 \mid a`$.

**The doc's form.** With $`p = h^2 + 3v^2`$, $`h \equiv 1 \pmod 3`$: $`h`$ is odd and $`v = 2^e v'`$ with $`v'`$ odd, $`e = 1`$ at $`p \equiv 5`$ and $`e \ge 2`$ at $`p \equiv 1 \pmod 8`$. Jacobi reciprocity gives $`(v'/p) = (p/v') = (h^2/v') = 1`$, so $`(v/p) = (2/p)^e = (2/p)`$. As $`-3 \equiv (h/v)^2`$, $`(-3/p)_4 = (h/p)(v/p) = (2h/p)`$, as the note under (26) says.

By Step 2, $`M_p/\sqrt{c_2} = \pm (J - 2K)/4`$. So $`M_p/\sqrt{c_2}`$ is odd exactly when $`3 \mid a`$, exactly when $`(2h/p) = -1`$. ∎

Part 2 of the output checks each of these facts at the 555 primes $`p \equiv 1 \pmod{12}`$ below 20,000. Part 3 checks Step 2 end to end at the 21 primes below 500: PARI's analytic Ш of $`E^{(p)}`$ and $`E^{(-2p)}`$ equals $`((J - 2K)/4)^2`$ and $`((J' - 3K')/8)^2`$.

## Step 4: (30) and the first line of (31), squared

Let $`n`$ be squarefree with every prime factor $`\equiv 1 \pmod 3`$, and $`b`$, $`\tau`$, $`q`$, $`Q_q`$ as in (30). Then $`(n/3) = 1`$ and $`(2n/3) = -1`$. By (7), $`Q_q^2`$ is a root of unity times a generator of $`q`$, so $`\lvert Q_q \rvert^2 = \sqrt n`$; a unit change of $`q`$ only moves $`Q_q`$ by a root of unity, as $`f(\varepsilon z) = \varepsilon f(z)`$. The factors $`(2/q)_3`$, $`(-1)^{(h-1)/2}`$, $`\iota`$, $`\nu_p`$ and $`i^{(b+1)/2}`$ have modulus 1. So, taking moduli:

- **(30), first line**, $`n \equiv 1 \pmod 4`$: $`\lvert \theta(\tau) \rvert^2 = \tfrac34\, c_2\, \theta_4^2\, \bigl(J(n) - 2K(n)\bigr)^2 \sqrt n`$. (29) at $`d = n`$ gives $`L(E^{(n)}, 1)\sqrt n = 3\pi\, \theta_4^2\, c_2\, (J(n) - 2K(n))^2/(4\sqrt{9 + 6\sqrt3})`$. So the line squared is equivalent to $`Z_1(n)`$: $`L(E^{(n)}, 1) = \pi \lvert \theta(\tau) \rvert^2/(\sqrt{9 + 6\sqrt3}\; n)`$.
- **(30), second line**: $`\lvert \theta(\tau + \tfrac12) \rvert^2 = \tfrac1{16}\, \theta_3^2\, \bigl(J'(n) - 3K'(n)\bigr)^2 \sqrt n`$. By Step 1 at $`m = n`$, $`J'(n) - 3K'(n) = J(2n) - I(2n)`$. (29) at $`d = -2n`$ gives, as in Step 2, $`L(E^{(-2n)}, 1) = 3^{-1/4}\, \pi\, \theta_3^2\, (I(2n) - J(2n))^2/(16\sqrt2\, \sqrt n)`$. So the line squared is equivalent to $`Z_2(n)`$: $`L(E^{(-2n)}, 1) = \pi \lvert \theta(\tau + \tfrac12) \rvert^2/(12^{1/4}\, n)`$.
- **(31), first line**, $`n \equiv 3 \pmod 4`$: with $`S`$ its left side, $`\lvert S \rvert^2 = \tfrac1{16}\, \theta_3^2\, \bigl(I(2n) - J(2n)\bigr)^2 \sqrt n`$. By the same value of (29), the line squared is equivalent to $`Z_3(n)`$: $`L(E^{(-2n)}, 1) = \pi \lvert S \rvert^2/(12^{1/4}\, n)`$.

At a prime $`n = p`$, $`Z_1`$ and $`Z_2`$ are the first and third lines of (19), proved in [cubic.md](cubic.md). For $`n \equiv 1 \pmod 4`$, $`(\cdot/n)`$ is the character of $`\mathbb Q(\sqrt n)`$, so $`E \otimes (\cdot/n) = E^{(n)}`$ and $`E^{(-2)} \otimes (\cdot/n) = E^{(-2n)}`$, and $`Z_1`$, $`Z_2`$ are (19) with $`n`$ for $`p`$. The checks of (30) and (31) on status.md, at 1,267 and 1,336 composite and prime $`n`$, are checks of $`Z_1`$, $`Z_2`$ and $`Z_3`$ through these equivalences.

The proof of (19) in cubic.md sorts the $`\beta`$ by the lines of $`\mathbb Z[\omega]/p`$ and applies Poisson summation on each. At composite $`n`$ the lines of $`\mathbb Z[\omega]/n`$ include mixed ones, of the form $`x + \omega`$ at some primes of $`n`$ and $`1`$ at others. The terms with $`\beta`$ divisible by some but not all primes of $`n`$ still cancel, as $`(\cdot/n)`$ is primitive at each prime. But the Poisson step splits into cases by the primes where $`u \equiv 1`$, which was not carried out. Guo, Ye and Yin prove the analog for the congruent number curves at composite $`n`$ through Shimura reciprocity. No source found gives it for $`y^2 = x^3 + 1`$.

## Step 5: the first line of (27)

Let $`p \equiv 1 \pmod{12}`$ be prime, $`\tau = (3/p)_4 = 3^{(p-1)/4} \bmod p`$, and $`E' = E^{(-2p)}: y^2 = x^3 - 8p^3`$. Its only rational 2-torsion point is $`T = (2p, 0)`$, as $`x^2 + 2px + 4p^2`$ has discriminant $`-12p^2`$. Moved to $`T`$, and with its 2-isogenous curve,

```math
E': Y^2 = X(X^2 + 6pX + 12p^2), \qquad E'': Y^2 = X(X^2 - 12pX - 12p^2),
```

with $`\varphi: E' \to E''`$ of kernel $`\langle T \rangle`$ and dual $`\hat\varphi`$. Both have bad reduction only at 2, 3 and $`p`$. So $`\mathrm{Sel}^{\varphi}(E')`$ is the set of $`d \in \langle -1, 2, 3, p \rangle`$ for which $`N^2 = dM^4 - 12p M^2 e^2 - (12p^2/d) e^4`$ has a point at 2, 3, $`p`$ and $`\infty`$, and $`\mathrm{Sel}^{\hat\varphi}(E'')`$ the same for $`N^2 = dM^4 + 6p M^2 e^2 + (12p^2/d) e^4`$. They contain $`-3`$ and $`3`$, the images of the two points $`(0, 0)`$.

**Lemma.** $`\mathrm{Sel}^{\varphi}(E') = \langle -3 \rangle`$ and $`\mathrm{Sel}^{\hat\varphi}(E'') = \langle 3 \rangle`$ where $`\tau = -1`$; both gain $`p`$ where $`\tau = 1`$.

*Proof.* At $`\infty`$: for $`d < 0`$ the second quartic is negative definite, its discriminant being $`-12p^2`$, and the first is positive at $`(M, e) = (0, 1)`$.

At $`p`$, for a unit $`d`$: with $`p \nmid M`$ the quartic is $`dM^4 \bmod p`$, and with $`p \mid M`$ it is $`p^2`$ times $`\mp 12 e^4/d \equiv d`$ modulo squares, as $`(-1/p) = (3/p) = 1`$. So $`d`$ is in the image exactly where $`(d/p) = 1`$. For $`d = pd_0`$ the quartic is $`p\, g(M, e)`$, with $`g = d_0 M^4 - 12 M^2 e^2 - (12/d_0) e^4`$ or $`d_0 M^4 + 6 M^2 e^2 + (12/d_0) e^4`$, and it needs $`v_p(g)`$ odd. As $`g(t, 1) = d_0 (t^2 - r_1)(t^2 - r_2)`$ with distinct roots $`r_i \in \mathbb Z_p^\times`$, this happens exactly where $`r_1`$ is a square, and then $`g/p`$ takes every unit class. $`r_1 r_2 = \mp 12/d_0^2`$ is a square, so $`r_2`$ gives nothing new. For the first, $`r_1 = (6 + 4\sqrt3)/d_0 = \sqrt3 (1 + \sqrt3)^2/d_0`$. For the second, $`r_1 = (-3 + \sqrt{-3})/d_0 = 2\sqrt{-3}\, \zeta/d_0`$ with $`\zeta = (1 + \sqrt{-3})/2`$ of order 6, a square as $`12 \mid p - 1`$. With $`(\sqrt3/p) = \tau`$, $`(\sqrt{-3}/p) = (-1)^{(p-1)/4} \tau`$ and $`(2/p) = (-1)^{(p-1)/4}`$, both give: $`pd_0`$ is in the image exactly where $`(d_0/p) = \tau`$.

At 2 and 3, [descent27.py](twists-28/descent27.py) finds the images at every class of $`p`$ mod $`2^{10}`$ and mod $`3^6`$. Each point is certified by its quartic's value mod a power of the prime, and each class without a point by a tree of residue classes of $`(M, e)`$, each with a certified nonsquare value, so the images hold at every $`p`$ of the class. They do not depend on the class. [Descent27.lean](../lean/ThetaLaws/Ternary/Descent27.lean) proves them in Lean from the classes mod $`2^7`$ and $`3^2`$, which suffice, with Hensel's lemma as a hypothesis:

| | at 2 | at 3 |
|---|---|---|
| $`\mathrm{Sel}^{\varphi}(E')`$ | $`1, -3, p, -3p`$ | $`1, -3, -2, 6`$ and their products with $`p`$ |
| $`\mathrm{Sel}^{\hat\varphi}(E'')`$ | $`\pm 1, \pm 3`$ and their products with $`p`$ | $`1, 3, -2, -6`$ and their products with $`p`$ |

The intersections are $`\langle -3, p \rangle`$ and, with $`d > 0`$, $`\langle 3, p \rangle`$. At $`p`$, $`-3`$ and $`3`$ pass, and $`p`$, $`-3p`$ and $`3p`$ pass exactly where $`\tau = 1`$. ∎

**Theorem.** $`M'_p`$ is odd exactly where $`(3/p)_4 = -1`$.

*Proof.* From $`0 \to E'[\varphi] \to E'[2] \to E''[\hat\varphi] \to 0`$ comes the exact sequence

```math
0 \to \langle -3 \rangle \to \mathrm{Sel}^{\varphi}(E') \to \mathrm{Sel}_2(E') \to \mathrm{Sel}^{\hat\varphi}(E''),
```

the first term the image of $`E''(\mathbb Q)[\hat\varphi]`$, as $`\varphi(E'(\mathbb Q)[2]) = 0`$. The last map sends $`T`$ to $`3 \ne 1`$.

- Where $`\tau = -1`$, the Lemma gives $`\dim \mathrm{Sel}_2(E') \le 0 + 1`$, so $`\mathrm{Sel}_2(E') = \langle T \rangle`$: $`E'(\mathbb Q)`$ is finite and $`Ш(E')[2] = 0`$, so $`\mathrm{Sel}_{2^\infty}(E') = 0`$. $`E'^{(-3)}: y^2 = x^3 + 216p^3`$ is 3-isogenous to $`E'`$, so $`\mathrm{Sel}_{2^\infty}(E'/\mathbb Q(\sqrt{-3}))`$, of corank the sum of those of $`E'`$ and $`E'^{(-3)}`$ over $`\mathbb Q`$, has corank 0, and [Burungale and Tian](https://arxiv.org/abs/2506.03465), Theorem 1.1, give $`L(E'/\mathbb Q(\sqrt{-3}), 1) = L(E', 1)\, L(E'^{(-3)}, 1) \ne 0`$. By [Burungale and Flach](https://arxiv.org/abs/2206.09874), Corollary 2, $`(M'_p)^2`$ is then the order of $`Ш(E')`$, which is odd.
- Where $`\tau = 1`$, $`p`$ and $`T`$ give $`\dim \mathrm{Sel}_2(E') \ge 2`$. If $`L(E', 1) = 0`$, $`M'_p = 0`$. Otherwise $`E'(\mathbb Q)`$ is finite, so $`Ш(E')[2] \ne 0`$, and $`(M'_p)^2 = \lvert Ш(E') \rvert`$ is even. ∎

So $`L(E^{(-2p)}, 1) \ne 0`$ wherever $`(3/p)_4 = -1`$. The script also checks the images at $`p`$ against the same search at the 5 primes below 100, and $`\dim \mathrm{Sel}_2(E')`$ against PARI's `ell2cover` at the 99 primes $`p \equiv 1 \pmod{12}`$ below 3,000: 1 exactly where $`\tau = -1`$, and 3 at every other. With $`(-3/p)_4`$ for $`(3/p)_4`$ the rule holds at 46 of the 99.

## What is left

- **The signs** of (26), (27) and (28) are signs of real square roots of $`c_2 Ш`$ and Ш. They depend on the theta value $`\theta(\tau)`$ itself, not on its modulus, and nothing here reaches them.
- On hexagonal.md, the note that (12) gives $`I(2p) - J(2p) = \pm 8M'_p`$ is Step 2's second line, and "$`M_p = 0 \iff J = 2K`$" and "$`M'_p = 0 \iff J' = 3K'`$" are now proved.
