# Proof: the L line over Q(√−7), law (176)

The statement is on [sqrt-7.md](../docs/sqrt-7.md), and the notation is on [notation.md](../docs/notation.md). The proof is that of (158) on [sqrt-2-lines.md](sqrt-2-lines.md), over $`\mathcal O_K = \mathbb Z[(1 + \sqrt{-7})/2]`$, with no sign weights.

Let $`n`$ be odd and squarefree with every prime split in $`K = \mathbb Q(\sqrt{-7})`$, so $`(p/7) = 1`$ at each $`p \mid n`$. Let $`b^2 \equiv -7 \pmod{16n^2}`$, $`\tau = (b + \sqrt{-7})/(8n^2)`$ and $`q = \prod_{p \mid n} q_p`$ with $`\sqrt{-7} \equiv b \pmod{q_p}`$, and let $`\varphi`$ be a character of $`(\mathbb Z/n)^\times`$ that is nontrivial at each prime of $`n`$. $`E`$ = 49a1 has Hecke character $`\varepsilon(\beta)\, \beta`$, with $`\varepsilon(\beta) = (a/7)`$ for $`\beta = (a + c\sqrt{-7})/2`$, as $`\beta \equiv a/2 \pmod{\sqrt{-7}}`$ and $`(2/7) = 1`$. Put

```math
L(E \otimes \varphi, s) = \frac12 \sum_\beta \varepsilon(\beta)\, \varphi(\bar\beta/\beta \bmod q)\, \beta\, N\beta^{-s}
```

over $`\beta`$ prime to $`n`$. With $`\theta_\varphi(\tau) = \sum_k \varphi(k)\, e^{2\pi i k^2 \tau}`$, the claim is

```math
L(E \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau)|^2}{28^{1/4}\, n}.
```

**Lines.** For $`u \in (\mathbb Z/n)^\times`$ let $`m`$ be the product of the $`p \mid n`$ with $`u \not\equiv 1 \pmod p`$, $`n' = n/m`$, and $`h`$ odd with $`h \equiv (1 + u)/(1 - u) \pmod m`$. Take $`x`$ odd with $`7 \mid x`$ and $`x \equiv bh \pmod m`$, and put $`\mathfrak b = m\mathbb Z + n'\tfrac{x + \sqrt{-7}}{2}\mathbb Z`$ and $`z = n'(x + \sqrt{-7})/(2m)`$.

- $`\beta = (a + c\sqrt{-7})/2`$ has $`\beta \equiv (a + cb)/2`$ and $`\bar\beta \equiv (a - cb)/2 \pmod{q_p}`$. So $`\bar\beta/\beta \equiv u`$ exactly when $`a(1 - u) \equiv cb(1 + u) \pmod p`$: $`a \equiv cx`$ at $`p \mid m`$ and $`p \mid c`$ at $`p \mid n'`$.
- Those $`\beta`$ form $`\mathfrak b`$, of index $`n`$: $`\beta = m(j + kz)`$ has $`a = 2mj + kn'x`$ and $`c = kn'`$.
- A $`\beta`$ divisible by $`q_p`$ or $`\bar q_p`$ but not by $`p`$ lies in no $`\mathfrak b`$, and the $`\beta`$ divisible by some $`p`$ lie in the lines of every $`u`$ mod $`p`$, so they cancel against $`\varphi`$.

So with Hecke's limit at $`s = 1`$, and $`T_u = \sum_{k \equiv ul\ (n)} e^{2\pi i (k^2\tau - l^2\bar\tau)}`$ over all $`k, l`$,

```math
L = \frac12 \sum_u \varphi(u)\, E(\mathfrak b_u), \qquad E(\mathfrak b) = \sum_{\beta \in \mathfrak b} \frac{\varepsilon(\beta)}{\bar\beta}, \qquad |\theta_\varphi(\tau)|^2 = \sum_u \varphi(u)\, T_u.
```

In the last sum the $`(k, l)`$ with $`p \mid l`$ have $`p \mid k`$, sit in the lines of every $`u`$ mod $`p`$, and cancel.

**Expansion.** Let $`\Theta(w) = \sum_{\gamma \in \mathcal O_K} e^{2\pi i N(\gamma) w}`$. As $`7 \mid x`$, $`a \equiv 2mj \pmod 7`$, and $`(2m/7) = 1`$, so $`\varepsilon(\beta) = (j/7)`$.

- For $`\mathrm{Im}\, w \gt 0`$, $`\pi\cot`$ and the Gauss sum $`\sum_{r \bmod 7} (r/7)\, e^{2\pi i \nu r/7} = i\sqrt7\, (\nu/7)`$ give $`\sum_j (j/7)/(j + w) = (2\pi/\sqrt7) \sum_{\nu \ge 1} (\nu/7)\, e^{2\pi i \nu w/7}`$.
- The $`k = 0`$ term is $`2L(1, \chi_{-7}) = 2\pi/\sqrt7`$, and $`\pm k`$ give the same sum, as $`(\cdot/7)`$ is odd.
- Hecke's correction term of weight 1 is the same at every class of $`(j, k)`$ mod 7, and cancels as $`\sum_j (j/7) = 0`$.
- So $`\sum (j/7)/(j + kz) = (2\pi/\sqrt7)\bigl(1 + 2\sum_N c(N)\, e^{2\pi i N z/7}\bigr)`$ with $`c(N) = \sum_{d \mid N} (d/7)`$. As $`\Theta`$ has $`r(N) = 2c(N)`$ terms of norm $`N`$, this is $`(2\pi/\sqrt7)\, \Theta(z/7)`$.

As $`1/\bar\beta = \overline{1/(m(j + kz))}`$,

```math
\frac{\sqrt7\, m}{2\pi}\, E(\mathfrak b) = \overline{\Theta(z/7)}.
```

**Poisson.** $`k \equiv ul \pmod n`$ exactly when $`n' \mid d = k - l`$ and $`l \equiv d/(u - 1) \pmod m`$. Put $`d = n't`$ and $`L = (k + l)/2`$, so $`k^2 - l^2 = 2dL`$, $`k^2 + l^2 = 2L^2 + d^2/2`$, and $`2L \equiv -hd \pmod{2m}`$. Poisson summation over $`L`$ in its class, with $`\int e^{-\pi\sqrt7 L^2/(2n^2)}\, dL = \sqrt2\, n/7^{1/4}`$, gives

```math
T_u = \frac{\sqrt2\, n}{7^{1/4}\, m} \sum_{M, t} e^{-\pi i h n' t M/m}\, e^{-\pi N(\alpha)/(8\sqrt7\, m^2)}, \qquad \alpha = t(b + \sqrt{-7}) - 4nM.
```

- $`\alpha/2 = t\beta_0 - 2nM`$ with $`\beta_0 = (b + \sqrt{-7})/2`$. The pairs $`(M, t)`$ give the ideal $`2n\mathbb Z + \beta_0\mathbb Z`$ of norm $`2n`$ once, which is $`\mu\mathcal O_K`$ with $`N\mu = 2n`$. So $`\alpha/2 = \mu\gamma`$, with $`\gamma`$ running over $`\mathcal O_K`$ once.
- With $`b^2 + 7 = 16n^2c`$, $`N(\alpha) = (tb - 4nM)^2 + 7t^2 = 8n\, N(\gamma)`$ and $`N(\gamma) = 2nct^2 - bMt + 2nM^2`$. So the Gaussian is $`e^{-2\pi\, \mathrm{Im}(z/7) N(\gamma)}`$, as $`\mathrm{Im}(z/7) = n'/(2\sqrt7\, m)`$.
- With $`x = 7x'`$, $`x'b \equiv -h \pmod{2m}`$: modulo $`m`$ as $`b^2 \equiv -7`$, and modulo 2 as all are odd. So $`2m \mid n'x'N(\gamma) - hn'tM`$, and the phase is $`e^{-2\pi i\, \mathrm{Re}(z/7) N(\gamma)}`$. The sum is $`\overline{\Theta(z/7)}`$.
- At $`m = 1`$ the same holds with $`x = 7`$ and $`h = 1`$.

So $`T_u = (\sqrt2/7^{1/4})(n/m)\, \overline{\Theta(z/7)}`$, and with the expansion, at every line,

```math
T_u = \frac{7^{1/4}}{\sqrt2}\, \frac n\pi\, E(\mathfrak b_u).
```

Summing against $`\varphi`$ gives $`L = \tfrac12 (\sqrt2/7^{1/4})(\pi/n)\, |\theta_\varphi(\tau)|^2`$, the claim. ∎

At $`\varphi = (\cdot/n)`$ with $`n \equiv 1 \pmod 4`$, $`\varphi(\bar\beta/\beta) = (N\beta/n)`$, so $`E \otimes \varphi = E^{(n)}`$. There the claim is Theorem 3.2 of [Rodriguez Villegas and Yang](https://people.math.wisc.edu/~tonghaiyang/center.pdf) at $`k = 0`$, $`D = 7`$ and $`D_1 = 1`$, whose constant $`\kappa = 2^{-1/2}\, 7^{-1/4}\, \pi/n`$ is this one. Their proof is by theta lifting; the one here is elementary.

## Checks

[sqrt7lines.py](../laws/sqrt7lines.py), output in [sqrt7lines.txt](../results/sqrt7lines.txt):

- The expansion, the Poisson sum and the per-line identity at all 3,332 lines of 10 $`n`$ up to $`667 = 23 \cdot 29`$, 316 of them mixed, at both classes of $`b \bmod 8`$.
- The line against PARI at every character of $`n = 11, 23, 29, 37`$ and $`253 = 11 \cdot 23`$, 281 in all, 142 of them odd with both sides 0; the Hecke step at all.
- At $`\varphi = (\cdot/n)`$, against $`L(E^{(n)}, 1)`$ of PARI's twist of 49a1 at 12 $`n \equiv 1 \pmod 4`$ below 400.

Controls, counted where they predict a different value: $`x + 2m`$ for $`x`$ in the expansion, $`\Theta`$ for $`\overline\Theta`$ in the Poisson sum, $`\varepsilon = 1`$ in the per-line identity, and $`\theta_{\bar\varphi}`$ for $`\theta_\varphi`$ against PARI. Each holds at none.

[Sqrt7.lean](../lean/ThetaLaws/Sqrt7.lean) proves the membership of the lines, the norm and phase of the Poisson step, the weight, the Gauss sum of $`\chi_{-7}`$ as $`g^2 = -7 + \Phi_7`$ and $`g(X^\nu) = (\nu/7)\, g`$ in $`\mathbb Z[X]/(X^7 - 1)`$, the coefficients of the expansion for $`N \le 300`$, and the constants, with Rodriguez Villegas and Yang's.
