# Proofs: the phases of the quartic twists over Q(i)

The statements are on [congruent.md](../docs/congruent.md), and the notation is on [notation.md](../docs/notation.md). The finite checks are [twist-phases/phase.py](twist-phases/phase.py), whose output is [proofs_twist-phases.txt](../results/proofs_twist-phases.txt).

| Law | Status | Rests on |
|---|---|---|
| (185): the fourth powers at $`\tau_n`$ and $`\tau_n + \tfrac12`$ | proved | Theorem P and Corollary F below; law (2) and the even point of (3) on [congruent-hexagonal.md](congruent-hexagonal.md#law-2); Lemma J of [root-numbers-higher.md](root-numbers-higher.md) |
| (185): $`U`$ and $`W`$ are real, with $`U^2`$ and $`W^2`$ the products of the values at $`\varphi`$ and $`\bar\varphi`$ | proved | Corollary R below |
| (24), (25): the four fourth powers, $`U^2 = SS'`$ and $`W^2 = S^+S'^+`$ | proved | Corollaries F and R at $`n = p`$ |
| (185), (24), (25): $`S`$, $`U`$ and the others are integers; $`S = Ш`$ | not proved | see the last section |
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

## What remains

- **Integrality.** Nothing above makes $`S`$, $`S^+`$, $`U`$ or $`W`$ an integer. (178) and the $`\theta(\tau_n)`$ form on [gaussian-lines.md](gaussian-lines.md#the-θτ_n-form-at-even-φ) give $`L(1)`$. $`S = Ш`$ needs the real period, the Tamagawa numbers and the torsion of $`y^2 = x^3 \mp \prod_p p^{a_p}x`$, and then Burungale–Flach's Birch and Swinnerton-Dyer formula for CM curves with $`L(1) \ne 0`$ ([arXiv:2206.09874](https://arxiv.org/abs/2206.09874), Corollary 2). Then $`U^2 = SS'`$ with $`S`$ and $`S'`$ squares makes $`U`$ an integer at $`n = p`$.
- **The congruences of $`S`$ in (24) and (25).** They fix $`S`$ with its sign, a square root of the fourth power that Corollary F gives. With $`U^2 = SS'`$ and $`(2/p)_4^2 = 1`$ at $`p \equiv 1 \pmod 8`$, the product of the two is the square of the $`U`$ congruence. Neither is proved.
