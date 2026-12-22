# Proof: the L line where 2 is inert, law (177)

The statement is on [inert-2.md](../docs/inert-2.md), and the notation is on [notation.md](../docs/notation.md). The proof is that of (176) on [sqrt-7-lines.md](sqrt-7-lines.md), with the weights $`(-4/k)`$ of the fourth line of (19) in place of the ideal of norm $`2n`$ that the split prime 2 gives there.

Let $`d = 11`$, 19, 43, 67 or 163, so that $`K = \mathbb Q(\sqrt{-d})`$ has class number 1 and units $`\pm 1`$, and 2 is inert in $`K`$. Let $`n`$ be odd and squarefree with every prime split in $`K`$, so $`(p/d) = 1`$ at each $`p \mid n`$. Let $`b^2 \equiv -d \pmod{4n^2}`$, $`\tau = (b + \sqrt{-d})/(16n^2)`$ and $`q = \prod_{p \mid n} q_p`$ with $`\sqrt{-d} \equiv b \pmod{q_p}`$, and let $`\varphi`$ be a character of $`(\mathbb Z/n)^\times`$ that is nontrivial at each prime of $`n`$. $`E`$, of conductor $`d^2`$, has Hecke character $`\varepsilon(\beta)\, \beta`$, with $`\varepsilon(\beta) = (2a/d)`$ for $`\beta = (a + c\sqrt{-d})/2`$, as $`\beta \equiv a/2 \pmod{\sqrt{-d}}`$. Put

```math
L(E \otimes \varphi, s) = \frac12 \sum_\beta \varepsilon(\beta)\, \varphi(\bar\beta/\beta \bmod q)\, \beta\, N\beta^{-s}
```

over $`\beta`$ prime to $`n`$. With $`\vartheta_\varphi(\tau) = \sum_k (-4/k)\, \varphi(k)\, e^{2\pi i k^2 \tau}`$, the claim is

```math
L(E \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi(\tau)|^2}{d^{1/4}\, n}.
```

**Lines.** For $`u \in (\mathbb Z/n)^\times`$ take $`m`$, $`n'`$, $`h`$, $`\mathfrak b`$ and $`z`$ as for (176) with $`d`$ for 7, and $`x`$ odd with $`d \mid x`$ and $`x \equiv bh \pmod m`$. The $`\beta`$ with $`\bar\beta/\beta \equiv u`$ form $`\mathfrak b`$, and the $`\beta`$ that share a prime with $`n`$ cancel, as there. Let

```math
T_u = \sum_{\substack{k \equiv ul \ (n) \\ k,\, l \text{ odd}}} (-4/k)(-4/l)\, e^{2\pi i (k^2\tau - l^2\bar\tau)}
```

over all such $`k, l`$. The pairs with $`p \mid l`$ have $`p \mid k`$ and cancel in the same way, so

```math
L = \frac12 \sum_u \varphi(u)\, E(\mathfrak b_u), \qquad E(\mathfrak b) = \sum_{\beta \in \mathfrak b} \frac{\varepsilon(\beta)}{\bar\beta}, \qquad |\vartheta_\varphi(\tau)|^2 = \sum_u \varphi(u)\, T_u.
```

**Expansion.** As $`d \mid x`$, $`a \equiv 2mj \pmod d`$, and $`(m/d) = 1`$, so $`\varepsilon(\beta) = (4mj/d) = (j/d)`$. With the Gauss sum $`\sum_{r \bmod d} (r/d)\, e^{2\pi i \nu r/d} = i\sqrt d\, (\nu/d)`$, $`2L(1, \chi_{-d}) = 2\pi/\sqrt d`$ and $`r(N) = 2\sum_{\delta \mid N} (\delta/d)`$, the steps of (176) give

```math
\frac{\sqrt d\, m}{2\pi}\, E(\mathfrak b) = \overline{\Theta(z/d)}, \qquad \Theta(w) = \sum_{\gamma \in \mathcal O_K} e^{2\pi i N(\gamma) w}.
```

**Poisson.** $`k \equiv ul \pmod n`$ exactly when $`n' \mid k - l`$ and $`l \equiv (k - l)/(u - 1) \pmod m`$. As $`k`$ and $`l`$ are odd, $`k - l = 2n't`$ and $`(-4/k)(-4/l) = (-1)^{(k-l)/2} = (-1)^t`$. Put $`L = (k + l)/2`$, so $`L \equiv -hn't \pmod m`$ and $`L \equiv 1 + t \pmod 2`$, and let $`L_0`$ be this class mod $`2m`$. Poisson summation over $`L`$ in its class, with $`\int e^{-\pi\sqrt d\, L^2/(4n^2)}\, dL = 2n/d^{1/4}`$, gives

```math
T_u = \frac{n}{d^{1/4}\, m} \sum_{M, t} (-1)^t\, e^{\pi i M L_0/m}\, e^{-\pi N(\alpha)/(4\sqrt d\, m^2)}, \qquad \alpha = t(b + \sqrt{-d}) - 2nM.
```

- $`\alpha/2 = t\beta_0 - nM`$ with $`\beta_0 = (b + \sqrt{-d})/2`$. With $`b^2 + d = 4n^2c`$, $`c`$ odd, $`\omega\beta_0 = \tfrac{b+1}{2}\beta_0 - n^2c`$ and $`\omega n = n\beta_0 - n\tfrac{b-1}{2}`$ for $`\omega = (1 + \sqrt{-d})/2`$. So the pairs $`(M, t)`$ give the ideal $`n\mathbb Z + \beta_0\mathbb Z`$ of norm $`n`$ once, which is $`\mu\mathcal O_K`$ with $`N\mu = n`$, and $`\alpha/2 = \mu\gamma`$ with $`\gamma`$ over $`\mathcal O_K`$ once.
- $`N(\alpha) = (tb - 2nM)^2 + dt^2 = 4n\, N(\gamma)`$ with $`N(\gamma) = nct^2 - bMt + nM^2`$. So the Gaussian is $`e^{-2\pi\, \mathrm{Im}(z/d) N(\gamma)}`$, as $`\mathrm{Im}(z/d) = n'/(2\sqrt d\, m)`$.
- With $`x = dx'`$, $`x'b \equiv -h \pmod m`$ as $`b^2 \equiv -d`$, so $`m`$ divides $`ML_0 + mt + n'x'N(\gamma)`$. Mod 2, with $`m, n', x', b, c, h`$ odd, $`ML_0 + mt \equiv M(1 + t) + t`$ and $`n'x'N(\gamma) \equiv t + tM + M`$, so $`2m`$ divides it too. The phase $`(-1)^t e^{\pi i M L_0/m}`$ is then $`e^{-2\pi i\, \mathrm{Re}(z/d) N(\gamma)}`$, and the sum is $`\overline{\Theta(z/d)}`$.
- At $`m = 1`$ the same holds with $`x = d`$ and $`h = 1`$.

The sign $`(-1)^t`$ from the weights is what makes the phase that of $`\Theta`$: without it the phase is off by $`(-1)^t`$. With weight 1 over all $`k`$, the dual lattice at this $`\tau`$ is not an ideal. At $`\tau = (b + \sqrt{-d})/(2n^2)`$ it is a lattice of discriminant $`-4d`$, whose theta series has a cusp form part, as $`h(-4d) = 3`$.

So $`T_u = (n/(d^{1/4} m))\, \overline{\Theta(z/d)}`$, and with the expansion, at every line,

```math
T_u = d^{1/4}\, \frac{n}{2\pi}\, E(\mathfrak b_u).
```

Summing against $`\varphi`$ gives $`|\vartheta_\varphi(\tau)|^2 = d^{1/4} (n/\pi)\, L`$, the claim. ∎

At even $`\varphi`$, $`(-4/k)\, \varphi(k)`$ is odd in $`k`$, so both sides vanish. At $`\varphi = (\cdot/n)`$, $`\varphi(\bar\beta/\beta) = (N\beta/n)`$, the character of $`\mathbb Q(\sqrt{n^*})`$ with $`n^* = (-1/n)\, n`$, so $`E \otimes \varphi = E^{(n^*)}`$. It is odd at $`n \equiv 3 \pmod 4`$, where the claim gives $`L(E^{(-n)}, 1)`$.

## Checks

[inert2lines.py](../laws/inert2lines.py), output in [inert2lines.txt](../results/inert2lines.txt):

- $`E`$ is PARI's minimal twist of the curve with $`j = j(\mathcal O_K)`$, of conductor $`d^2`$, and $`a_p = \psi(\pi) + \psi(\bar\pi)`$ at all 93 primes below 500, at each $`d`$.
- The expansion, the Poisson sum and the per-line identity at all 2,608 lines of 25 $`n`$, 202 of them mixed. The largest $`n`$ are $`115 = 5 \cdot 23`$, 55, 143, 323 and $`1{,}763 = 41 \cdot 43`$ at the five fields.
- The line against PARI at every character of ten $`n`$, 172 in all, 87 of them with both sides 0; the Hecke step at all.
- At $`\varphi = (\cdot/n)`$, against $`L(E^{(n^*)}, 1)`$ of PARI's twist of $`E`$, at all 232 split squarefree $`n \lt 400`$ over the five fields, 117 with $`L = 0`$.

Controls, counted where they predict a different value: $`x + 2m`$ for $`x`$ in the expansion, $`\Theta`$ for $`\overline\Theta`$ in the Poisson sum, $`T_u`$ with weight 1 for the weights $`(-4/k)`$, $`\varepsilon = 1`$ in the per-line identity, and $`\vartheta_{\bar\varphi}`$ and $`\theta_\varphi`$ for $`\vartheta_\varphi`$ against PARI. Each holds at none.

[Inert2.lean](../lean/ThetaLaws/Inert2.lean) proves the membership of the lines, that $`n\mathbb Z + \beta_0\mathbb Z`$ is an ideal, the norm and the phase mod $`2m`$ of the Poisson step, and with a counterexample that the phase needs the sign $`(-1)^t`$. It proves the multiplicativity of $`(\cdot/d)`$ by Euler's criterion and the weight, the Gauss sum of $`\chi_{-d}`$ as $`g^2 = -d + \sum_s X^s`$ in $`\mathbb Z[X]/(X^d - 1)`$, the coefficients of the expansion for $`N \le 300`$ and the constants, at each $`d`$.
