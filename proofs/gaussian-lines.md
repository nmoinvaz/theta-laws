# Proof: the L line over Q(i), law (178)

The statement is on [congruent.md](../docs/congruent.md#every-character), and the notation is on [notation.md](../docs/notation.md). The proof is that of (177) on [inert-2-lines.md](inert-2-lines.md), with primary generators in place of the units $`\pm 1`$, and the four curves $`y^2 = x^3 - Dx`$ with $`D \mid 2`$ up to sign in place of one.

Let $`n`$ be squarefree with every prime $`\equiv 1 \pmod 4`$, $`b^2 \equiv -1 \pmod{n^2}`$, $`w = (b + i)/(16n^2)`$ and $`q = \prod_{p \mid n} q_p`$ with $`i \equiv b \pmod{q_p}`$, and let $`\varphi`$ be a character of $`(\mathbb Z/n)^\times`$ that is nontrivial at each prime of $`n`$. Each odd ideal of $`\mathbb Z[i]`$ has one primary generator $`\beta = a + ci`$: $`a`$ odd, $`c`$ even, $`a + c \equiv 1 \pmod 4`$. For $`\kappa = 0, 1, 2, 3`$, $`\psi_\kappa(\beta) = i^{\kappa c/2}\, \beta`$ is the Hecke character of $`E_\kappa`$: $`y^2 = x^3 - x`$, $`y^2 = x^3 - 2x`$, $`y^2 = x^3 + x`$ and $`y^2 = x^3 + 2x`$, of conductor 32, 256, 64 and 256. Put

```math
L(E_\kappa \otimes \varphi, s) = \sum_\beta \varphi(\bar\beta/\beta \bmod q)\, \psi_\kappa(\beta)\, N\beta^{-s}
```

over primary $`\beta`$ prime to $`n`$. With $`S_\varphi(w) = \sum_{k \equiv 1 \ (4)} \varphi(k)\, e^{2\pi i k^2 w}`$ and $`\theta_\varphi(\tau) = \sum_k \varphi(k)\, e^{2\pi i k^2 \tau}`$, the claim is

```math
L(E_0 \otimes \varphi, 1) = \frac{\pi\, |S_\varphi(w)|^2}{2n} \ (b \text{ odd}), \qquad L(E_3 \otimes \varphi, 1) = \frac{\pi\, |S_\varphi(w)|^2}{n} \ (b \text{ even}), \qquad L(E_2 \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(8w)|^2}{2\sqrt2\, n} \ (b \text{ odd}), \qquad L(E_1 \otimes \varphi, 1) = 0.
```

**Lines.** For $`u \in (\mathbb Z/n)^\times`$ let $`m = \prod_{p \nmid u - 1} p`$, $`n' = n/m`$, $`h \equiv (1 + u)/(1 - u) \pmod m`$, $`x`$ odd with $`x \equiv bh \pmod m`$, $`\mathfrak b = m\mathbb Z + n'(x + i)\mathbb Z`$ and $`z = n'(x + i)/m`$. $`\bar\beta \equiv u\beta \pmod q`$ says $`p \mid c`$ at $`p \mid n'`$ and $`a \equiv bhc`$ at $`p \mid m`$, so these $`\beta`$ form $`\mathfrak b`$. The $`\beta`$ that share a prime with $`n`$ cancel, as for (176), since $`\varphi`$ is nontrivial at each prime. Let

```math
T_u = \sum_{\substack{k \equiv ul \ (n) \\ k \equiv l \equiv 1 \ (4)}} e^{2\pi i (k^2 w - l^2 \bar w)}, \qquad T'_u = \sum_{k \equiv ul \ (n)} e^{2\pi i (k^2 \cdot 8w - l^2 \cdot 8\bar w)}.
```

The pairs with $`p \mid l`$ have $`p \mid k`$ and cancel in the same way, so

```math
L(E_\kappa \otimes \varphi, 1) = \sum_u \varphi(u)\, E_\kappa(\mathfrak b_u), \qquad E_\kappa(\mathfrak b) = \sum_{\beta \in \mathfrak b \text{ primary}} \frac{i^{\kappa c/2}}{\bar\beta}, \qquad |S_\varphi(w)|^2 = \sum_u \varphi(u)\, T_u, \qquad |\theta_\varphi(8w)|^2 = \sum_u \varphi(u)\, T'_u.
```

**Expansion.** In $`\mathfrak b`$, $`\beta = mj + kn'(x + i)`$. As $`x`$ is odd and $`m \equiv n' \equiv 1 \pmod 4`$, $`\beta`$ is primary exactly when $`k = 2k_1`$ and $`j \equiv 1 \pmod 4`$, and then $`i^{\kappa c/2} = i^{\kappa k_1}`$. So $`E_\kappa(\mathfrak b) = \overline{G_\kappa(2z)}/m`$ with

```math
G_\kappa(\tau) = \sum_{j \equiv 1 \ (4)} \sum_k \frac{i^{-\kappa k}}{j + k\tau}.
```

By Lipschitz, $`\sum_{j \equiv 1 \ (4)} 1/(j + k\tau) = \tfrac\pi4 \cot\tfrac{\pi(1 + k\tau)}{4}`$ for $`k \ne 0`$, and the terms at $`\pm k`$ give the coefficient $`\tfrac\pi4 (-2i) \sum_{rk = N} (w(k)\, i^r - w(-k)\, i^{-r})`$ of $`e^{2\pi i N\tau/4}`$, $`w(k) = i^{-\kappa k}`$. With $`i^r - i^{-r} = 2i\chi(r)`$, $`\chi = \chi_{-4}`$, it is $`\pi`$ times

| $`\kappa`$ | coefficient | value |
|---|---|---|
| 0 | $`\sum_{rk = N} \chi(r)`$ | $`r(N)/4`$ |
| 1 | $`\sum_{rk = N} \chi(r - k)`$ | 0, as $`r \leftrightarrow k`$ changes its sign |
| 2 | $`\sum_{rk = N} (-1)^k \chi(r)`$ | $`(-1)^N r(N)/4`$, as $`k`$ has the parity of $`N`$ where $`\chi(r) \ne 0`$ |
| 3 | $`\sum_{rk = N} \chi(r + k)`$ | $`\tfrac12 [2 \mid N]\, (-1)^{N/2}\, r(N/2)`$ |

with $`r(N) = \#\{p^2 + q^2 = N\} = 4\sum_{\delta \mid N} \chi(\delta)`$. At $`\kappa = 3`$, $`r + k`$ is even at odd $`N`$; at $`N \equiv 2 \pmod 4`$ one of $`r, k`$ is odd and the other $`\equiv 2`$, so $`\chi(r + k) = -\chi`$ of the odd one; at $`4 \mid N`$ it is $`\chi`$ of the odd one. Hecke's constant $`\tfrac\pi4 (w(0) - \tfrac i2 (w(1) - w(3)))`$ is $`\pi/4`$, 0, $`\pi/4`$ and $`\pi/2`$. With $`\Theta(v) = \sum_{\gamma \in \mathbb Z[i]} e^{2\pi i N(\gamma) v}`$:

```math
\frac{4m}{\pi}\, E_0(\mathfrak b) = \overline{\Theta(z/2)}, \qquad E_1(\mathfrak b) = 0, \qquad \frac{4m}{\pi}\, E_2(\mathfrak b) = \overline{\Theta(z/2 + \tfrac12)}, \qquad \frac{2m}{\pi}\, E_3(\mathfrak b) = \overline{\Theta(z + \tfrac12)}.
```

So $`E_1`$ vanishes at every line, and $`L(E_1 \otimes \varphi, 1) = 0`$ at every $`\varphi`$.

**Poisson over $`k \equiv l \equiv 1 \pmod 4`$.** $`k \equiv ul \pmod n`$ exactly when $`n' \mid k - l`$ and $`l \equiv (k - l)/(u - 1) \pmod m`$. As $`4 \mid k - l`$, $`k - l = 4n't`$. Put $`L = (k + l)/2`$, so $`L \equiv -2hn't \pmod m`$ and, as $`n' \equiv 1 \pmod 4`$, $`L \equiv 1 + 2t \pmod 4`$; let $`L_0`$ be this class mod $`4m`$. Then $`k^2 w - l^2 \bar w = bn'tL/(2n^2) + i(L^2 + 4n'^2t^2)/(8n^2)`$. Poisson summation over $`L`$ in its class, with $`\int e^{-\pi L^2/(4n^2)}\, dL = 2n`$, gives

```math
T_u = \frac{n}{2m} \sum_{M, t} e^{\pi i M L_0/(2m)}\, e^{-\pi N(\alpha)/(4m^2)}, \qquad \alpha = 2t(b + i) - nM.
```

- $`(M, t)`$ and $`(-M, -t)`$ give $`\pm\alpha`$. The class of $`-t`$ is $`\equiv L_0 \pmod 4`$ and $`\equiv -L_0 \pmod m`$, so at odd $`M`$ the two phases differ by $`e^{\pi i M(L_0 + L_0')/(2m)} = -1`$ and cancel. So $`M = 2M_1`$ and $`\alpha = 2(t\beta_0 - nM_1)`$ with $`\beta_0 = b + i`$.
- With $`b^2 + 1 = n^2c`$, $`i\beta_0 = b\beta_0 - n^2c`$ and $`in = n\beta_0 - nb`$. So $`n\mathbb Z + \beta_0\mathbb Z`$ is an ideal of norm $`n`$, $`\mu\mathbb Z[i]`$ with $`\mu \equiv 1 \pmod 2`$, and $`t\beta_0 - nM_1 = \mu\gamma`$ with $`\gamma`$ over $`\mathbb Z[i]`$ once. $`N(t\beta_0 - nM_1) = n\, N(\gamma)`$ with $`N(\gamma) = nct^2 - 2bM_1t + nM_1^2`$, so the Gaussian is $`e^{-2\pi\, \mathrm{Im}(z/2) N(\gamma)}`$, as $`\mathrm{Im}(z/2) = n'/(2m)`$.
- $`xb \equiv b^2 h \equiv -h \pmod m`$, so $`m`$ divides $`M_1L_0 + n'x\, N(\gamma)`$.
  - At $`b`$ odd, $`c`$ is even, and the sum is $`\equiv M_1 + M_1^2 \equiv 0 \pmod 2`$. So $`2m`$ divides it, and the phase $`e^{\pi i M_1 L_0/m}`$ is $`e^{-2\pi i\, \mathrm{Re}(z/2) N(\gamma)}`$, that of $`\overline{\Theta(z/2)}`$.
  - At $`b`$ even, $`c`$ is odd, and the sum is $`\equiv t \pmod 2`$, so the phase carries $`(-1)^t`$. As $`t = \mathrm{Im}(t\beta_0 - nM_1)`$ and $`\mu \equiv 1 \pmod 2`$, $`t \equiv \mathrm{Im}\, \gamma \pmod 2`$. The sum is $`\overline{\Theta'(z/2)}`$ with $`\Theta'(v) = \sum_{p, q} (-1)^q e^{2\pi i (p^2 + q^2) v}`$, which is $`\Theta(2v + \tfrac12)`$ by $`\theta_3(q)\, \theta_4(q) = \theta_4(q^2)^2`$.
- At $`m = 1`$ the same holds with $`x = 1`$.

So $`T_u = (n/(2m))\, \overline{\Theta(z/2)}`$ at $`b`$ odd and $`(n/(2m))\, \overline{\Theta(z + \tfrac12)}`$ at $`b`$ even.

**Poisson over all $`k, l`$ at $`8w`$, $`b`$ odd.** Now $`k - l = n't`$, and $`s = k + l`$ has $`s \equiv t \pmod 2`$ and $`s \equiv -hn't \pmod m`$; let $`s_0`$ be this class mod $`2m`$. Poisson summation over $`s`$, with $`\int e^{-\pi s^2/(2n^2)}\, ds = \sqrt2\, n`$, gives

```math
T'_u = \frac{n}{\sqrt2\, m} \sum_{M, t} e^{\pi i M s_0/m}\, e^{-\pi N(\alpha)/(2m^2)}, \qquad \alpha = t\beta_0 - nM.
```

- $`i\alpha = t'\beta_0 - nM'`$ with $`t' = tb - nM`$ and $`M' = ntc - bM \equiv M \pmod 2`$, as $`c`$ is even. At odd $`M`$, $`M's_0' - Ms_0`$ is $`\equiv 0 \pmod m`$ and $`\equiv M \equiv 1 \pmod 2`$, so the phases of $`\alpha`$ and $`i\alpha`$ are opposite, while $`-\alpha`$ has the phase of $`\alpha`$. The odd $`M`$ cancel in fours.
- At $`M = 2M_1`$, $`\alpha`$ runs over $`(1 + i)\mu\mathbb Z[i]`$, as $`\beta_0 \in (1 + i)`$ and $`n \notin (1 + i)`$. $`N(\alpha) = 2n\, N(\gamma)`$ with $`N(\gamma) = nc't^2 - 2bM_1t + 2nM_1^2`$, $`c = 2c'`$, and the Gaussian is $`e^{-2\pi\, \mathrm{Im}(z/2) N(\gamma)}`$.
- $`2m`$ divides $`2M_1s_0 + (n'x + m) N(\gamma)`$: mod $`m`$ as before, and $`n'x + m`$ is even. So the phase $`e^{2\pi i M_1 s_0/m}`$ is $`(-1)^{N(\gamma)}\, e^{-2\pi i\, \mathrm{Re}(z/2) N(\gamma)}`$, that of $`\overline{\Theta(z/2 + \tfrac12)}`$.

So $`T'_u = (n/(\sqrt2\, m))\, \overline{\Theta(z/2 + \tfrac12)}`$, and with the expansion, at every line,

```math
T_u = \frac{2n}{\pi}\, E_0(\mathfrak b_u) \ (b \text{ odd}), \qquad T_u = \frac{n}{\pi}\, E_3(\mathfrak b_u) \ (b \text{ even}), \qquad T'_u = \frac{2\sqrt2\, n}{\pi}\, E_2(\mathfrak b_u).
```

Summing against $`\varphi`$ gives the claim. ∎

$`T'_u = T'_{-u}`$, as $`k \mapsto -k`$ keeps the class, so $`E_2(\mathfrak b_u) = E_2(\mathfrak b_{-u})`$ and $`L(E_2 \otimes \varphi, 1) = 0`$ at odd $`\varphi`$, where $`\theta_\varphi = 0`$. At $`\varphi = (\cdot/n)`$, $`\varphi(\bar\beta/\beta) = (N\beta/n)`$, the character of $`\mathbb Q(\sqrt n)`$, so $`E_\kappa \otimes \varphi = E_\kappa^{(n)}`$: $`y^2 = x^3 - n^2x`$ at $`\kappa = 0`$, the congruent number curve, and $`y^2 = x^3 + n^2x`$ at $`\kappa = 2`$, isogenous to $`y^2 = x^3 - 4n^2x`$.

## The θ(τ_n) form at even φ

At $`b`$ even, $`8w = (b + i)/(2n^2)`$ is the $`\tau_n`$ of (3), and the claim is

```math
L(E_0 \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(8w)|^2}{4\sqrt2\, n} \quad (b \text{ even}, \ \varphi \text{ even}).
```

**Rotation.** $`\bar\beta \equiv u\beta \pmod q`$ gives $`\overline{i\beta} = -i\bar\beta \equiv -u \cdot i\beta`$, so $`i\mathfrak b_u = \mathfrak b_{-u}`$. As $`1/\overline{i\beta} = i/\bar\beta`$,

```math
E_0(\mathfrak b_u) + E_0(\mathfrak b_{-u}) = \sum_{\beta \in \mathfrak b_u} \frac{[\beta \text{ primary}] + i\, [i\beta \text{ primary}]}{\bar\beta}.
```

**Expansion.** With $`\beta = mj + kn'(x + i)`$, $`i\beta = -kn' + (mj + kn'x)\, i`$ is primary exactly when $`k`$ is odd and $`j \equiv x \pmod 4`$. The class of $`j`$ is the same at $`k \equiv 1`$ and $`k \equiv 3 \pmod 4`$, so Hecke's constant gets nothing from odd $`k`$. By Lipschitz, $`\sum_{j \equiv x \ (4)} 1/(j + kz) = \tfrac\pi4 \cot\tfrac{\pi(x + kz)}{4}`$, and the terms at $`\pm k`$ give $`\pi\, \chi(x) \sum_{rk = N} \chi(r)`$ at $`e^{2\pi i Nz/4}`$, for odd $`k`$ and $`N`$. So the odd $`k`$ give $`\tfrac\pi4 \chi(x)\, \Theta_{\mathrm{odd}}(z/4)`$, with $`\Theta_{\mathrm{odd}}`$ the part of $`\Theta`$ at odd norms, and with the expansion of $`E_0`$,

```math
\frac{4m}{\pi} \big(E_0(\mathfrak b_u) + E_0(\mathfrak b_{-u})\big) = \overline{\Theta(z/2) - i\chi(x)\, \Theta_{\mathrm{odd}}(z/4)}.
```

**Poisson at $`b`$ even.** The sum for $`T'_u`$ over $`M, t`$ is as at $`b`$ odd. Now $`c`$ is odd, so $`i\alpha`$ has $`M' \equiv t \pmod 2`$ and the odd $`M`$ stay. $`\alpha`$ runs over $`\mu\mathbb Z[i]`$ once, $`N(\alpha) = n\, N(\gamma)`$ with $`N(\gamma) = nct^2 - 2bMt + nM^2`$, and the Gaussian is $`e^{-2\pi\, \mathrm{Im}(z/4) N(\gamma)}`$.

- $`l \equiv \bar v t \pmod m`$ with $`v = (u - 1)/n'`$, so $`s = (2\bar v + n')t + mK`$, with $`K`$ even as $`s \equiv t \pmod 2`$. $`2\bar v + n' \equiv -hn' \pmod m`$, so $`n'xb - 2\bar v - n' = mR`$ with $`R`$ odd, as $`b`$ is even.
- Then $`2Ms + n'x\, N(\gamma) = mY`$ with $`Y = 2MK + n'^2x(ct^2 + M^2) - 2RMt`$. As $`c \equiv 1 \pmod 4`$, $`Y \equiv 0 \pmod 4`$ at $`t \equiv M \pmod 2`$ and $`Y \equiv x`$ otherwise, while $`N(\gamma) \equiv t + M \pmod 2`$.
- So the phase $`e^{\pi i M s/m}`$ is $`i^Y e^{-2\pi i\, \mathrm{Re}(z/4) N(\gamma)}`$, with $`i^Y = 1`$ at even $`N(\gamma)`$ and $`i^x = i\chi(x)`$ at odd $`N(\gamma)`$. The even norms give $`\overline{\Theta(z/2)}`$.

So $`T'_u = (n/(\sqrt2\, m))\, \overline{\Theta(z/2) - i\chi(x)\, \Theta_{\mathrm{odd}}(z/4)}`$, and at every line

```math
T'_u = \frac{2\sqrt2\, n}{\pi} \big(E_0(\mathfrak b_u) + E_0(\mathfrak b_{-u})\big) \quad (b \text{ even}).
```

At even $`\varphi`$, $`\varphi(-u) = \varphi(u)`$, so $`\sum_u \varphi(u)\, T'_u = (4\sqrt2\, n/\pi)\, L(E_0 \otimes \varphi, 1)`$. ∎

By (180) the same steps hold at every conductor $`N`$ built from primes $`\equiv 1 \pmod 4`$, for $`\Phi`$ primitive mod $`N`$, with the lines $`m\mathbb Z + (A_0 + n'i)\mathbb Z`$ of [power-lines.md](power-lines.md) and $`A_0`$ for $`n'x`$.

## Checks

[gaussianlines.py](../laws/gaussianlines.py), output in [gaussianlines.txt](../results/gaussianlines.txt):

- $`a_p = \psi_\kappa(\pi) + \psi_\kappa(\bar\pi)`$ for PARI's $`y^2 = x^3 - Dx`$ at all 94 odd primes below 500, and the conductors, at each $`\kappa`$.
- The expansion at the four $`\kappa`$, the Poisson sums and the per-line identities at all 748 lines of 12 $`n`$, 126 of them mixed. The largest are $`n = 185`$ and $`221 = 13 \cdot 17`$.
- The line against PARI at every character of six $`n`$, 134 at each curve, and the Hecke step at all. Both sides are 0 at 73, 134, 72 and 6 of them.
- At $`\varphi = (\cdot/n)`$, against $`L(E_\kappa^{(n)}, 1)`$ of PARI's twist, at all 47 squarefree $`n \lt 400`$ with every prime $`\equiv 1 \pmod 4`$, at each curve.
- At the two quartic $`\varphi`$ mod each prime $`p \equiv 1 \pmod 4`$ below 400, the pair of values at $`\kappa = 0`$ against $`L(1)`$ of $`y^2 = x^3 - px`$ and $`y^2 = x^3 - p^3x`$, and at $`\kappa = 2`$ against $`y^2 = x^3 + px`$ and $`y^2 = x^3 + p^3x`$: 37 of 37 at each.
- At the 66 even $`\varphi`$ of those six $`n`$, $`L(E_0 \otimes \varphi, 1) = \pi\, |\theta_\varphi(\tau_n)|^2/(4\sqrt2\, n)`$ with $`\tau_n`$ of (3).

Controls, counted where they predict a different value: $`x + m`$ for $`x`$ in the expansion, $`\Theta`$ for $`\overline\Theta`$ in the Poisson sum, $`T_u`$ at $`b`$ even for $`b`$ odd in the line, $`S_{\bar\varphi}`$ for $`S_\varphi`$, and $`\theta_\varphi(w)`$ for $`S_\varphi(w)`$ against PARI. Each holds at none.

[gaussiantau.py](../laws/gaussiantau.py), output in [gaussiantau.txt](../results/gaussiantau.txt), checks the $`\theta(\tau_n)`$ form at every conductor of (180):

- $`i\mathfrak b_u = \mathfrak b_{-u}`$, the paired sum, its expansion, the Poisson sum at $`b`$ even and the per-line identity at all 1,188 lines of 13 $`N`$, 188 of them mixed. Five $`N`$ have a square factor: 25, 125, 169, 289 and $`325 = 5^2 \cdot 13`$.
- The form against PARI at all 248 even primitive $`\Phi`$ mod 25, 125, 169 and 289, with both sides 0 at 124.

Controls, counted where they predict a different value: $`+i\chi`$ for $`-i\chi`$ in the expansion and the Poisson sum, $`2E_0(\mathfrak b_u)`$ for $`E_0(\mathfrak b_u) + E_0(\mathfrak b_{-u})`$ in the line, and $`\theta_{\bar\Phi}`$ for $`\theta_\Phi`$ against PARI. Each holds at none.

[Gaussian.lean](../lean/ThetaLaws/Gaussian.lean) proves the membership of the lines and when their elements are primary, that $`n\mathbb Z + \beta_0\mathbb Z`$ is an ideal and its norms, the cancellation of odd $`M`$ by $`\pm\alpha`$ and by $`i\alpha`$, and the phases of the three Poisson sums. Counterexamples show that the phase at $`b`$ odd needs $`x`$ odd and that at $`b`$ even needs $`(-1)^t`$. It proves the coefficients of the four expansions for $`N \le 300`$, with $`\Theta'(v) = \Theta(2v + \tfrac12)`$, Hecke's constants and the constants. [GaussianTau.lean](../lean/ThetaLaws/GaussianTau.lean) proves the steps of the $`\theta(\tau_n)`$ form in the notation of (180): $`i\mathfrak b_u = \mathfrak b_{-u}`$, when $`i\beta`$ is primary, the phase of the Poisson step at $`b`$ even with its value mod 4, and the parities of $`K`$, $`R`$ and $`c`$. It proves the rotation at every line of $`N = 25`$, 65 and 125 by decide.
