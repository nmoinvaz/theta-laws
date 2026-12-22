# Proofs: the phases of the quartic twists over Q(i)

The statements are on [congruent.md](../docs/congruent.md), and the notation is on [notation.md](../docs/notation.md). The finite checks are [twist-phases/phase.py](twist-phases/phase.py) and [twist-phases/integrality.py](twist-phases/integrality.py), with output in [proofs_twist-phases.txt](../results/proofs_twist-phases.txt) and [proofs_twist-phases-integrality.txt](../results/proofs_twist-phases-integrality.txt).

| Law | Status | Rests on |
|---|---|---|
| (185): the fourth powers at $`\tau_n`$ and $`\tau_n + \tfrac12`$ | proved | Theorem P and Corollary F below; law (2) and the even point of (3) on [congruent-hexagonal.md](congruent-hexagonal.md#law-2); Lemma J of [root-numbers-higher.md](root-numbers-higher.md) |
| (185): $`U`$ and $`W`$ are real, with $`U^2`$ and $`W^2`$ the products of the values at $`\varphi`$ and $`\bar\varphi`$ | proved | Corollary R below |
| (24), (25): the four fourth powers, $`U^2 = SS'`$ and $`W^2 = S^+S'^+`$ | proved | Corollaries F and R at $`n = p`$ |
| (185): $`2^{\omega-1}S`$ and $`2^{\omega-2}S^+`$ are the BSD quotients of $`y^2 = x^3 \mp \prod_p p^{a_p}x`$ | proved | Theorem B below; (178) and [gaussian-lines.md](gaussian-lines.md#the-θτ_n-form-at-even-φ); Ireland–Rosen; Tate's algorithm |
| (185): $`S`$, $`S^+`$, $`U`$, $`W`$ are integers, and $`S`$, $`S^+`$ squares at every $`a_p`$ odd | proved, citing Burungale–Flach | Theorem B; at $`D = p^2`$, Tunnell and Guo–Ye–Yin through (3) |
| (24), (25): $`S`$, $`S'`$, $`S^+`$, $`S'^+`$ are the analytic orders of Ш | proved | Theorem B |
| (24), (25): those are squares, and $`U`$, $`W`$ integers | proved, citing Burungale–Flach | Theorem B |
| (24), (25): the congruences of $`S`$, $`S'`$, $`S^+`$, $`S'^+`$ | not proved | see the last section |

The $`U`$ and $`W`$ congruences of (24) and (25) are proved on [congruent-hexagonal.md](congruent-hexagonal.md#the-u-and-w-congruences-of-24-and-25).

## Setting

Let $`n \ne 1`$ be squarefree with every prime $`\equiv 1 \pmod 4`$, $`b`$ even with $`b^2 \equiv -1 \pmod{n^2}`$, $`\pi_p`$ primary with $`\pi_p \mid b - i`$ at each $`p \mid n`$, and $`\pi_n = \prod_p \pi_p`$. Then $`\pi_n`$ is primary of norm $`n`$ and $`\bar\pi_n^2 \mid b + i`$: $`p^2 \mid (b + i)(b - i)`$, and $`\bar\pi_p \nmid b - i`$, as $`p \nmid 1`$.

Let $`\beta = b`$ or $`\beta = b + n^2`$, and $`z = (\beta + i)/(2n^2)`$, which is $`\tau_n`$ or $`\tau_n + \tfrac12`$. Let $`\theta_c = \theta_3`$ and $`\varepsilon_\beta = 1`$ at $`\beta`$ even, and $`\theta_c = \theta_4`$ and $`\varepsilon_\beta = (2/n)`$ at $`\beta`$ odd. With $`\theta_0(\tau) = \sum_k e^{2\pi i k^2 \tau}`$:

```math
\theta_0(n^2 z) = \theta_0\Bigl(\frac{\beta + i}{2}\Bigr) = \theta_c(i), \qquad \theta_0(z) = \varepsilon_\beta\, \pi_n\, \theta_c(i).
```

The second is law (2) at $`\beta`$ even, and the second bullet of [the even point of (3)](congruent-hexagonal.md#law-3-up-to-sign-even) at $`\beta`$ odd.

For a primitive character $`\varphi`$ mod $`n`$, let $`\vartheta_\varphi(\tau) = \sum_{k \in \mathbb Z} \varphi(k)\, e^{2\pi i k^2 \tau}`$ and $`G(\varphi) = \sum_{x \bmod n} \varphi(x)\, e^{2\pi i x/n}`$. At odd $`\varphi`$, $`\vartheta_\varphi = 0`$, so only even $`\varphi`$ matter.

Let $`m = (\beta^2 + 1)/n^2`$. The form $`n^2X^2 + 4\beta XY + 4mY^2`$ is primitive and positive definite of discriminant $`-16`$, so it represents 1, at $`(e, f)`$ say. Then $`\gcd(f, n) = 1`$, $`n^2 e^2 \equiv 1 \pmod{4f}`$, and $`f \ne 0`$ as $`n \ne 1`$. Let

```math
M = \begin{pmatrix} n^2 e & -mf - \beta e \\ 4n^2 f & n^2 e \end{pmatrix}.
```

At $`\beta`$ odd this is the $`M`$ of the even point of (3).

## Lemma M

$`\det M = n^2`$, $`Mz = -\bar z`$, $`4n^2fz + n^2e = \pm\bar\pi_n^2`$, and $`(f/p) = (2/p)`$ at each $`p \mid n`$.

*Proof.* $`\det M = n^4e^2 + 4n^2f(mf + \beta e) = n^2`$ by the form. $`Mz = -\bar z`$ is $`n^2e(\beta + i) - 2n^2(mf + \beta e) = -(\beta - i)\bigl(2f(\beta + i) + n^2e\bigr)`$, which expands to the same, as $`(\beta - i)(\beta + i) = mn^2`$.

$`4n^2fz + n^2e = n^2e + 2f(\beta + i)`$ has norm $`(n^2e + 2f\beta)^2 + 4f^2 = n^2(n^2e^2 + 4\beta ef + 4mf^2) = n^2`$, and $`\bar\pi_n^2`$ divides it. So it is $`u\bar\pi_n^2`$ with a unit $`u`$. Its real part is odd, and $`\bar\pi_n^2`$ has odd real part and even imaginary part, so $`u = \pm 1`$.

Mod $`\pi_p`$, $`\beta \equiv i`$ and $`n \equiv 0`$, so $`\pm\bar\pi_n^2 \equiv 4fi`$. $`\bar\pi_n`$ is prime to $`\pi_p`$, and $`-1 = i^2`$, so $`(4fi/\pi_p)_2 = 1`$ for the quadratic symbol mod $`\pi_p`$. As $`\mathbb Z[i]/\pi_p = \mathbb F_p`$, $`(f/p) = (i/\pi_p)_2 = (-1)^{(p-1)/4} = (2/p)`$. ∎

[TwistPhase.lean](../lean/ThetaLaws/Congruent/TwistPhase.lean) formalizes Lemma M at every $`\beta`$ with $`\nu\bar\pi_n^2 = \beta + i`$: $`N(\nu)n^2 = \beta^2 + 1`$, $`\det M = n^2`$, $`Mz = -\bar z`$, $`4n^2fz + n^2e = \pm\bar\pi_n^2`$, and at each prime divisor of $`\pi_n`$ the two symbols $`(f/p) = (2/p)`$ and $`(2f/p) = 1`$. It also formalizes the sign step of Corollary F, $`\prod_{p \mid n_1} (-\chi_p(-1))\, ((n/p)/p) = (-1)^{\omega(n_1)} (n_2/n_1)`$, by reciprocity in pairs. The laws of the Jacobi symbol are a hypothesis, as in the other modules of [Congruent.lean](../lean/ThetaLaws/Congruent.lean), with models at $`n = 5`$, 13 and 65.

## Lemma A

At every even primitive $`\varphi`$ mod $`n`$ and every $`\tau`$ in the upper half plane,

```math
\frac{\vartheta_\varphi(M\tau)}{\theta_0(M\tau)} = \frac{G(\varphi)\, \varphi(2f)}{n} \cdot \frac{\vartheta_{\bar\varphi}(\tau)}{\theta_0(n^2\tau)}.
```

*Proof.* By the form, $`M\tau = \frac{e}{4f} - \frac{1}{16n^2f^2 s}`$ with $`s = \tau + \frac{e}{4f}`$. Let $`g(t) = e^{-2\pi i t^2/(16n^2f^2s)}`$, so that $`\vartheta_\varphi(M\tau) = \sum_k \varphi(k)\, e^{2\pi i k^2 e/(4f)}\, g(k)`$. The weight $`\varphi(k)\, e^{2\pi i k^2 e/(4f)}`$ depends only on $`k \bmod N`$, $`N = 4\lvert f \rvert n`$. The Fourier transform of $`g`$ at $`\ell/N`$ is $`c\, e^{2\pi i \ell^2 s/4}`$, with $`c = (-8in^2f^2s)^{1/2}`$, and Poisson summation gives

```math
\vartheta_\varphi(M\tau) = \frac{c}{N} \sum_{\ell \in \mathbb Z} H_\varphi(\ell)\, e^{2\pi i \ell^2 s/4}, \qquad H_\varphi(\ell) = \sum_{x \bmod N} \varphi(x)\, e^{2\pi i (x^2 e/(4f) + \ell x/N)}.
```

Write $`x = 4fc_1x_1 + nc_2x_2`$ with $`4fc_1 \equiv 1 \pmod n`$ and $`nc_2 \equiv 1 \pmod{4f}`$, $`x_1 \bmod n`$ and $`x_2 \bmod 4f`$. Then $`H_\varphi(\ell) = \bar\varphi(c_1\ell)\, G(\varphi)\, H(c_2\ell)`$ with $`H(\ell) = \sum_{x \bmod 4f} e^{2\pi i (ex^2 + \ell x)/(4f)}`$. The first factor uses $`\sum_x \varphi(x)\, e^{2\pi i a x/n} = \bar\varphi(a)\, G(\varphi)`$ at every integer $`a`$. At $`a`$ prime to $`n`$ it is the substitution $`x \mapsto x/a`$. At $`p \mid a`$ with $`p \mid n`$, the terms with $`x`$ fixed mod $`n/p`$ have the same exponential, and their characters sum to 0, as $`\varphi`$ is nontrivial mod $`p`$.

$`H(\ell) = 0`$ at odd $`\ell`$: $`x \mapsto x + 2f`$ multiplies each term by $`e^{\pi i \ell} = -1`$. At even $`\ell = 2l`$, let $`\bar e = n^2e`$, so $`e\bar e \equiv 1 \pmod{4f}`$. Completing the square, $`H(2l) = H(0)\, e^{-2\pi i \bar e l^2/(4f)}`$. $`c_2`$ is odd, so only $`\ell = 2l`$ remain, and $`\bar e c_2^2 \equiv e \pmod{4f}`$, as $`n^2c_2^2 \equiv 1`$. The phase $`e^{-2\pi i e l^2/(4f)}`$ cancels that of $`e^{2\pi i l^2 s} = e^{2\pi i l^2 \tau}\, e^{2\pi i l^2 e/(4f)}`$. So

```math
\vartheta_\varphi(M\tau) = \frac{c}{N}\, G(\varphi)\, H(0)\, \bar\varphi(2c_1)\, \vartheta_{\bar\varphi}(\tau).
```

The same steps with $`N = 4\lvert f \rvert`$ and no character give $`\theta_0(M\tau) = \frac{c}{4\lvert f \rvert} H(0)\, \theta_0(n^2\tau)`$, as $`e^{2\pi i n^2 l^2 s} = e^{2\pi i n^2 l^2 \tau}\, e^{2\pi i \bar e l^2/(4f)}`$. $`\theta_0`$ has no zeros in the upper half plane, so $`H(0) \ne 0`$. Divide, and use $`\bar\varphi(2c_1) = \bar\varphi(2)\, \varphi(4f) = \varphi(2f)`$. ∎

At $`\varphi = (\cdot/n)`$ this is the identity of the even point of (3), with $`G = \sqrt n`$.

## Lemma G

[IR] is K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Springer 1990.

1. If $`n = n_1n_2`$ with $`\gcd(n_1, n_2) = 1`$ and $`\varphi = \varphi_1\varphi_2`$ with $`\varphi_j`$ mod $`n_j`$, then $`G(\varphi) = \varphi_1(n_2)\, \varphi_2(n_1)\, G(\varphi_1)\, G(\varphi_2)`$.
2. Let $`\chi = (\cdot/\pi_p)_4`$. Then $`G(\chi)^2 = -(2/p)\sqrt p\, \pi_p`$, $`G(\bar\chi)^2 = -(2/p)\sqrt p\, \bar\pi_p`$ and $`G(\chi^2)^2 = p`$.

*Proof.* (1): $`x = x_1n_2 + x_2n_1`$ runs over $`\mathbb Z/n`$ as $`x_j`$ runs over $`\mathbb Z/n_j`$, with $`e^{2\pi i x/n} = e^{2\pi i x_1/n_1}\, e^{2\pi i x_2/n_2}`$ and $`\varphi(x) = \varphi_1(x_1n_2)\, \varphi_2(x_2n_1)`$. (2): Lemma J of [root-numbers-higher.md](root-numbers-higher.md), with $`\chi(-1) = (-1)^{(p-1)/4} = (2/p)`$, and $`G(\chi^2) = \sqrt p`$ [IR, Ch. 6 §4]. ∎

## Theorem P

At every even primitive $`\varphi`$ mod $`n`$,

```math
\vartheta_\varphi(z) = \varepsilon_\beta\, \frac{G(\varphi)\, \varphi(2f)}{\bar\pi_n}\, \overline{\vartheta_\varphi(z)}.
```

*Proof.* $`Mz = -\bar z`$ by Lemma M, so $`\vartheta_\psi(Mz) = \overline{\vartheta_{\bar\psi}(z)}`$ for every $`\psi`$, and $`\theta_0(Mz) = \overline{\theta_0(z)}`$. Lemma A at $`\bar\varphi`$ and $`\tau = z`$, with the values of $`\theta_0`$ in the setting, gives

```math
\overline{\vartheta_\varphi(z)} = \frac{G(\bar\varphi)\, \bar\varphi(2f)}{n}\, \varepsilon_\beta\, \bar\pi_n\, \vartheta_\varphi(z).
```

$`G(\varphi)\, G(\bar\varphi) = \varphi(-1)\, n = n`$ [IR, Ch. 8 §2], with Lemma G (1) at composite $`n`$. Multiply by $`G(\varphi)\, \varphi(2f)\, \varepsilon_\beta/\bar\pi_n`$. ∎

## Corollary F: the fourth powers

Let $`\varphi = \prod_p (\cdot/\pi_p)_4^{a_p}`$ be even, with $`1 \le a_p \le 3`$, and $`n_1`$, $`n_2`$ and $`\varepsilon_\varphi = (-1)^{\omega(n_1)}(n_2/n_1)`$ as in (185). Then at both points

```math
\vartheta_\varphi(z)^4 = \varepsilon_\varphi\, \lvert \vartheta_\varphi(z) \rvert^4 \prod_p \frac{\pi_p^{4 - a_p}}{p^{(4 - a_p)/2}}.
```

*Proof.* Theorem P gives $`\vartheta_\varphi^4 = \bigl(G(\varphi)\, \varphi(2f)/\bar\pi_n\bigr)^2 \lvert \vartheta_\varphi \rvert^4`$.

- $`\varphi(2f)^2 = \prod_p (2f/p)^{a_p} = 1`$, by $`(f/p) = (2/p)`$ of Lemma M.
- By Lemma G (1), $`G(\varphi)^2 = \prod_p ((n/p)/p)^{a_p}\, G(\varphi_p)^2`$ with $`\varphi_p = (\cdot/\pi_p)_4^{a_p}`$.
- $`\varphi`$ is even, so $`\prod_{p \mid n_1} (2/p) = \varphi(-1) = 1`$, and Lemma G (2) gives $`G(\varphi)^2 = (-1)^{\omega(n_1)} \prod_{p \mid n_1} ((n/p)/p) \cdot \prod_{a_p = 1} \sqrt p\, \pi_p \prod_{a_p = 3} \sqrt p\, \bar\pi_p \prod_{a_p = 2} p`$.
- $`\prod_{p \mid n_1} ((n/p)/p) = (n_2/n_1) \prod_{p \ne q} (q/p)`$ over the primes $`p, q`$ of $`n_1`$. Each pair gives $`(q/p)(p/q) = 1`$ by reciprocity, so this is $`(n_2/n_1)`$.
- Dividing by $`\bar\pi_p^2 = p^2/\pi_p^2`$ turns $`\sqrt p\, \pi_p`$, $`\sqrt p\, \bar\pi_p`$ and $`p`$ into $`\pi_p^3/p^{3/2}`$, $`\pi_p/p^{1/2}`$ and $`\pi_p^2/p`$. ∎

With the $`S`$ and $`S^+`$ of (185), $`\lvert \vartheta_\varphi(\tau_n) \rvert^4 = 2^{2\omega+4}\, \theta_3(i)^4\, S^2 \prod_p p^{(4 - a_p)/2}`$ and $`\lvert \vartheta_\varphi(\tau_n + \tfrac12) \rvert^4 = 2^{2\omega}\, \theta_4(i)^4\, S^{+2} \prod_p p^{(4 - a_p)/2}`$. So Corollary F is the fourth power of each line of (185).

At $`n = p \equiv 1 \pmod 8`$, $`\varphi = (\cdot/\pi)_4`$ has $`a_p = 1`$ and $`\bar\varphi`$ has $`a_p = 3`$, both with $`\varepsilon = -1`$. With the constants $`8\theta_3(i)^2`$ and $`2\theta_4(i)^2`$ of (24) and (25), Corollary F gives their four fourth powers: $`-2^6\, \theta_3(i)^4 S^2 \pi^3`$, $`-2^6\, \theta_3(i)^4 S'^2 \pi`$, $`-2^2\, \theta_4(i)^4 S^{+2} \pi^3`$ and $`-2^2\, \theta_4(i)^4 S'^{+2} \pi`$.

## Corollary R: U and W

At every even primitive $`\varphi`$ mod $`n`$, $`\vartheta_\varphi(z)\, \vartheta_{\bar\varphi}(z)/\pi_n`$ is real.

*Proof.* Multiply Theorem P at $`\varphi`$ and $`\bar\varphi`$: $`\vartheta_\varphi \vartheta_{\bar\varphi} = G(\varphi)\, G(\bar\varphi)\, \bar\pi_n^{-2}\, \overline{\vartheta_\varphi \vartheta_{\bar\varphi}} = (\pi_n/\bar\pi_n)\, \overline{\vartheta_\varphi \vartheta_{\bar\varphi}}`$. ∎

So the $`U`$ and $`W`$ of (185), (24) and (25) are real, and $`U^2 = \lvert U \rvert^2`$. With $`\pi_n\bar\pi_n = n = \prod_p p^{(4 - a_p)/4}\, p^{a_p/4}`$, $`U^2`$ is the product of the $`S`$ at $`\varphi`$ and at $`\bar\varphi`$, and $`W^2`$ that of the $`S^+`$. At $`n = p`$ these are $`U^2 = SS'`$ and $`W^2 = S^+S'^+`$ of (24) and (25).

## The checks

[twist-phases/phase.py](twist-phases/phase.py) checks each step at every character of the 13 primes below 110 and of four products of two primes, and at the quartic characters of the primes below 700, of the 42 products of two primes below 2,000 and of two products of three primes, at both points:

| Step | Holds | Control, which fails |
|---|---|---|
| Lemma M | 206 of 206 $`(n, \beta)`$ | $`\pm\pi_n^2`$ for $`\pm\bar\pi_n^2`$: 0 |
| the values of $`\theta_0(z)`$ | 206 of 206 | no $`\varepsilon_\beta`$: 0 of 52 |
| Lemma A, at $`\tau = z + (0.013 + 0.021i)/n^2`$ | 1,450 of 1,450 | $`\varphi(f)`$ for $`\varphi(2f)`$: 0 of 1,122; $`\bar\varphi(2f)`$: 0 of 650 |
| Theorem P, at 29 orders of $`\varphi`$ | 1,058 of 1,058 nonzero | $`\pi_n`$ for $`\bar\pi_n`$: 0; no $`\varphi(2f)`$: 0 of 714 |
| Lemma G | 323 of 323 | $`\bar\pi_p`$ for $`\pi_p`$: 0 |
| Corollary F | 327 of 327 | $`(-1)^\omega`$ for $`\varepsilon_\varphi`$: 0 of 79 |
| Corollary R | 252 of 252 | $`\bar\pi_n`$ for $`\pi_n`$: 0 |

## Theorem B: the curves and Ш

Let $`\varphi`$ be even, $`D = \prod_p p^{a_p}`$, $`E_D: y^2 = x^3 - Dx`$ and $`E_{-D}: y^2 = x^3 + Dx`$, and let $`k`$ be the number of $`p`$ with $`a_p = 2`$ and $`(Dp^{-2}/p) = 1`$. Write $`Ш(E)`$ for $`L(E, 1)\, \lvert E(\mathbb Q)_{\mathrm{tors}} \rvert^2/(\Omega(E) \prod_\ell c_\ell)`$, the analytic order.

**Theorem B.**

1. $`L(E_D, 1)/\Omega(E_D) = 2^{\omega-1} S`$ and $`L(E_{-D}, 1)/\Omega(E_{-D}) = 2^{\omega-2} S^+`$.
2. $`S = 2^k\, Ш(E_D)`$ if $`D`$ is not a square, $`S = 2^{\omega-2}\, Ш(E_D)`$ if $`D = n^2`$, and $`S^+ = 2^k\, Ш(E_{-D})`$.
3. $`S`$, $`S^+`$, $`U`$ and $`W`$ are integers, and at every $`a_p`$ odd $`S`$ and $`S^+`$ are squares, given the Birch and Swinnerton-Dyer formula of Burungale and Flach.

In (24) and (25), $`k = 0`$, so $`S`$, $`S'`$, $`S^+`$ and $`S'^+`$ are the analytic orders of Ш of $`y^2 = x^3 - px`$, $`y^2 = x^3 - p^3x`$, $`y^2 = x^3 + px`$ and $`y^2 = x^3 + p^3x`$. Given Burungale–Flach they are squares, and $`U`$ and $`W`$ are integers.

*Proof.* **The curve.** Let $`\beta`$ be a primary prime of $`\mathbb Z[i]`$ prime to $`2n`$. As $`i \equiv b \pmod{\pi_p}`$, $`\varphi(\bar\beta/\beta \bmod q)`$ in (178) is $`\prod_p \bigl((\bar\beta/\pi_p)_4 \overline{(\beta/\pi_p)_4}\bigr)^{a_p}`$. Complex conjugation gives $`(\bar\beta/\pi_p)_4 = \overline{(\beta/\bar\pi_p)_4}`$. Quartic reciprocity [IR, Ch. 9 §9, Theorem 2] turns $`(\beta/\pi_p)_4`$ and $`(\beta/\bar\pi_p)_4`$ into $`(\pi_p/\beta)_4`$ and $`(\bar\pi_p/\beta)_4`$, each times the same sign $`\pm 1`$. So

```math
\varphi(\bar\beta/\beta \bmod q) = \prod_p \overline{(p/\beta)_4}^{\,a_p} = \overline{(D/\beta)_4},
```

and both sides are multiplicative in $`\beta`$. At a split prime $`\ell = \pi\bar\pi \nmid 2D`$, Ireland and Rosen [IR, Ch. 18 §4, Theorem 5] give $`a_\ell(E_D) = \overline{(D/\pi)_4}\, \pi + (D/\pi)_4\, \bar\pi`$. At $`q \equiv 3 \pmod 4`$, $`x \mapsto -x`$ negates $`x^3 - Dx`$ and $`-1`$ is not a square, so $`a_q = 0`$; there the primary generator is $`-q`$, and $`(D/{-q})_4 = 1`$ as $`4 \mid q + 1`$. $`E_D`$ has additive reduction at 2 and at each $`p \mid n`$, so those Euler factors are 1. Hence $`L(E_D, s) = L(E_0 \otimes \varphi, s)`$. For $`E_{-D}`$, $`\overline{(-1/\beta)_4} = (-1)^{c/2} = i^c`$ at primary $`\beta = a + ci`$: at a split prime by Euler's criterion, $`(-1)^{(a^2 + c^2 - 1)/4} = (-1)^{c/2}`$, at $`-q`$ both are 1, and both sides are multiplicative. So $`L(E_{-D}, s) = L(E_2 \otimes \varphi, s)`$.

**The values.** The $`\theta(\tau_n)`$ form on [gaussian-lines.md](gaussian-lines.md#the-θτ_n-form-at-even-φ) gives $`L(E_0 \otimes \varphi, 1) = \pi \lvert \vartheta_\varphi(\tau_n) \rvert^2/(4\sqrt2\, n)`$. (178) at $`b + n^2`$, with the same $`q`$, gives $`L(E_2 \otimes \varphi, 1) = \pi \lvert \vartheta_\varphi(\tau_n + \tfrac12) \rvert^2/(2\sqrt2\, n)`$.

**The periods.** $`\Delta = 64D^3`$, so $`v_p(\Delta) = 3a_p`$ and $`v_2(\Delta) = 6`$, and both models are minimal. $`(x, y) \mapsto (D^{1/2}x, D^{3/4}y)`$ maps $`E_{\pm 1}(\mathbb R)`$ onto $`E_{\pm D}(\mathbb R)`$ and pulls $`dx/2y`$ back to $`D^{-1/4}\, dx/2y`$. $`E_1(\mathbb R)`$ has two components, and $`x = 1/t^2`$ on the one with $`x \ge 1`$ and $`x = -t^2`$ on the other give $`2 \int_0^1 dt/\sqrt{1 - t^4} = \varpi`$ each. $`E_{-1}(\mathbb R)`$ is connected, and $`x = t^2`$ gives $`2\int_0^\infty dt/\sqrt{1 + t^4} = \tfrac12 B(\tfrac14, \tfrac14) = \sqrt2\, \varpi`$. So $`\Omega(E_D) = 2\varpi/D^{1/4}`$ and $`\Omega(E_{-D}) = \sqrt2\, \varpi/D^{1/4}`$.

With $`\theta_3(i) = \pi^{1/4}/\Gamma(\tfrac34)`$ and $`\theta_4(i) = 2^{-1/4}\theta_3(i)`$ ([Fungrim](https://fungrim.org/topic/Specific_values_of_Jacobi_theta_functions)) and $`\Gamma(\tfrac14)\Gamma(\tfrac34) = \sqrt2\, \pi`$, $`\theta_3(i)^2 = \sqrt2\, \varpi/\pi`$ and $`\theta_4(i)^2 = \varpi/\pi`$. As $`D^{1/4} \prod_p p^{(4 - a_p)/4} = n`$, the definitions of $`S`$ and $`S^+`$ in (185) give part 1.

**The local data.** At $`p \mid n`$, Tate's algorithm [Silverman, Advanced Topics, IV.9.4] on $`y^2 = x^3 \mp Dx`$ stops at step 4 with type III and $`c_p = 2`$ where $`a_p = 1`$, at step 9 with type III\* and $`c_p = 2`$ where $`a_p = 3`$, and at step 6 with type $`I_0^*`$ where $`a_p = 2`$. There the cubic is $`T^3 \mp (Dp^{-2})T`$, so $`c_p = 1 + \#\{\text{roots mod } p\} = 3 + (Dp^{-2}/p)`$, as $`(-1/p) = 1`$. Over $`\mathbb Q_2`$, $`E_{\pm D} \cong E_{\pm Du^4}`$ for units $`u`$, and $`(\mathbb Z_2^\times)^4 = 1 + 16\mathbb Z_2`$. $`D \equiv 1 \pmod 4`$, so $`c_2`$ depends only on $`D \bmod 16`$. PARI's Tate algorithm gives $`c_2 = 2`$ for $`E_D`$ and $`c_2 = 1`$ for $`E_{-D}`$ at all four classes. $`D`$ is fourth-power free, so $`\lvert E_D(\mathbb Q)_{\mathrm{tors}} \rvert`$ is 4 if $`D`$ is a square and 2 otherwise, and $`\lvert E_{-D}(\mathbb Q)_{\mathrm{tors}} \rvert = 2`$ ([arXiv:1812.10415](https://arxiv.org/abs/1812.10415), Proposition 6.2). Putting these into part 1 gives part 2.

**Integrality.** Where $`L(E, 1) \ne 0`$, Burungale and Flach ([arXiv:2206.09874](https://arxiv.org/abs/2206.09874), Corollary 2) prove that Ш is finite of the analytic order, and the Cassels–Tate pairing makes that order a square. Where $`L(E, 1) = 0`$, $`S = 0`$. So $`S`$ and $`S^+`$ are integers by part 2, except possibly at $`D = n^2`$ with $`\omega = 1`$. There $`\varphi = (\cdot/p)`$ and $`\vartheta_\varphi`$ is the $`\theta`$ of (3). Guo–Ye–Yin and Tunnell give $`\lvert \theta(\tau_p) \rvert = \tfrac{\theta_3(i)}{2} \lvert A - 2B \rvert p^{1/4}`$ ([congruent-hexagonal.md](congruent-hexagonal.md#law-3-up-to-sign-odd)), so $`S = (A - 2B)^2/32`$. At $`p \equiv 5 \pmod 8`$, $`\theta(\tau_p) = 0`$ ([congruent-hexagonal.md](congruent-hexagonal.md#law-3-vanishes-at-n--5-mod-8)) and $`S = 0`$. At $`p \equiv 1 \pmod 8`$, the solutions of $`x^2 + 2y^2 + 8z^2 = p`$ fall into sign orbits of 8, or of 4 where $`yz = 0`$. The orbits with $`yz = 0`$ are those of $`x^2 + 2y^2 = p`$ and of $`x^2 + 2(2z)^2 = p`$. $`p = x^2 + 2y^2`$ has one solution with $`x, y \gt 0`$, and $`y`$ is even, as $`x^2 \equiv 1 \pmod 8`$. So there are two such orbits and $`A \equiv 0 \pmod 8`$. Every orbit of $`x^2 + 2y^2 + 32z^2 = p`$ has 4 or 8 elements, so $`B \equiv 0 \pmod 4`$. Hence $`8 \mid A - 2B`$, and $`S = 2\bigl((A - 2B)/8\bigr)^2`$ is an integer.

At every $`a_p`$ odd, $`k = 0`$ and $`D`$ is not a square, so $`S = Ш(E_D)`$ and $`S^+ = Ш(E_{-D})`$, squares. For $`U`$: if $`D`$ is not a square, neither is $`\bar D = \prod_p p^{4 - a_p}`$, which has the same $`k`$, as $`\bar Dp^{-2}`$ is $`Dp^{-2}`$ times a square. So $`U^2 = S\bar S = 4^k\, Ш(E_D)\, Ш(E_{\bar D})`$ is the square of an integer, or 0, and $`U`$ is real by Corollary R. If $`D = n^2`$, $`\bar\varphi = \varphi`$ and $`U = \pm S`$. $`W`$ is the same with $`E_{-D}`$ and $`E_{-\bar D}`$. ∎

[twist-phases/integrality.py](twist-phases/integrality.py) checks each step, with output in [proofs_twist-phases-integrality.txt](../results/proofs_twist-phases-integrality.txt):

| Step | Holds | Control, which fails |
|---|---|---|
| the character, at split and inert $`\beta`$ and every quartic $`\varphi`$ of eight $`n`$ | 3,642 of 3,642 | no conjugate: 0 of 1,012 |
| Ireland–Rosen's $`a_\ell`$ at ten $`D`$ | 496 of 496 | no conjugate: 0 of 240 |
| the periods and $`\theta_3(i)^2`$, $`\theta_4(i)^2`$ | 18 of 18 | constants swapped: 0 |
| part 1, against PARI's $`L(1)`$ at the even $`\varphi`$ of eight $`n`$ | 48 of 48 | twice that: 0 of 22 nonzero |
| $`c_2`$ at the four classes mod 16, every odd fourth-power-free $`D`$ below 400 | all | $`D \equiv 3 \pmod 4`$: $`c_2`$ takes 1 and 2 |
| $`c_p`$ | 294 of 294 | $`3 - (Dp^{-2}/p)`$: 0 of 98 |
| the torsion | 132 of 132 | |
| $`A \equiv 0 \pmod 8`$ and $`B \equiv 0 \pmod 4`$ at the 556 primes $`p \equiv 1 \pmod 8`$ below 20,000 | 556 | $`16 \mid A - 2B`$: fails, $`A - 2B \equiv 8`$ occurs |

## What remains

- **The congruences of $`S`$ in (24) and (25).** They fix $`S`$ with its sign, a square root of the fourth power that Corollary F gives. With $`U^2 = SS'`$ and $`(2/p)_4^2 = 1`$ at $`p \equiv 1 \pmod 8`$, the product of the two is the square of the $`U`$ congruence. Neither is proved.
