# Proofs: (19) at composite n, a fourth line, (181), (182) and (183)

The statement of (19) is on [hexagonal.md](../docs/hexagonal.md), its proof at primes is on [cubic.md](cubic.md#law-19), and the notation is on [notation.md](../docs/notation.md).


Let $`n`$ be squarefree with every prime $`\equiv 1 \pmod 3`$, and take $`b`$, $`\tau`$, $`q = \prod_{p \mid n} q_p`$ and $`w \equiv \omega \pmod q`$ as in (19) with $`n`$ for $`p`$. Let $`\varphi`$ be a character of $`(\mathbb{Z}/n)^\times`$ that is nontrivial at each prime of $`n`$. Then the first and third lines of (19) hold with $`n`$ for $`p`$, and $`\theta_\varphi(\tau) = 0`$ if $`\varphi(w) = \omega^2`$. With $`\vartheta_\varphi(z) = \sum_k (-4/k)\, \varphi(k)\, e^{2\pi i k^2 z}`$, there is also a fourth line:

```math
L(E^{(2)} \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi(\tau/4)|^2}{12^{1/4}\, n}.
```

Here $`E^{(2)}`$ is $`y^2 = x^3 + 8`$, and $`E^{(2)} \otimes \varphi`$ multiplies each term of $`L(E \otimes \varphi, s)`$ by $`(2/N\beta)`$. At even $`\varphi`$ both sides vanish: $`(-4/k)\varphi(k)`$ is odd in $`k`$, and the root number is $`-\varphi(-1)`$.

**Lines.** For $`u \in (\mathbb{Z}/n)^\times`$ let $`m`$ be the product of the $`p \mid n`$ with $`u \not\equiv 1 \pmod p`$, and $`n' = n/m`$. Take $`x \equiv 2 \pmod 3`$ with $`x \equiv (uw - w^2)/(1 - u) \pmod m`$, so that $`u \equiv (x + w^2)/(x + w)`$ at each $`p \mid m`$. Put $`\mathfrak{b} = m\mathbb{Z} + n'(x + \omega)\mathbb{Z}`$. Mod $`p \mid m`$ it is the line of $`x + \omega`$, and mod $`p \mid n'`$ the line of 1, so it has index $`n`$. A $`\beta`$ prime to $`n`$ lies in $`\mathfrak{b}`$ exactly when $`\bar\beta/\beta \equiv u \pmod q`$. The prime case is $`m = p`$ and $`m = 1`$.

A $`\beta`$ divisible by $`q_p`$ but not by $`p`$ lies in no $`\mathfrak{b}`$. Let $`P`$ be a nonempty set of primes of $`n`$, and $`\beta`$ divisible by each $`p \in P`$ and prime to the others. It lies in the $`\mathfrak{b}`$ of every $`u`$ with $`u \equiv \bar\beta/\beta`$ at the primes outside $`P`$, whatever $`u`$ is at $`P`$. These terms cancel, as $`\varphi`$ is nontrivial at each $`p \in P`$. The pairs $`(k, l)`$ in $`T_u`$ with $`p \mid l`$ cancel the same way. So $`L(E \otimes \varphi, 1) = \sum_u \varphi(u)\, E(\mathfrak{b}_u)`$ as in (19), and $`|\theta_\varphi(\tau)|^2 = \sum_u \varphi(u)\, T_u`$ with $`T_u`$ over all $`k \equiv ul \pmod n`$.

**Expansion.** $`\beta = m(j + kz)`$ with $`z = n'(x + \omega)/m`$, $`\nu = m`$ and $`\eta = (-1)^x i`$. As $`m \equiv n' \equiv 1 \pmod 6`$, $`\beta \equiv (nj + kx) + k\omega \pmod 6`$, the $`\beta`$ of a prime line with $`n`$ for $`p`$. Since $`n'^2 \equiv 1 \pmod{24}`$, $`n'\beta`$ is that $`\beta`$ mod 24, and $`N(n'\beta) \equiv N\beta \pmod 8`$. So the expansions of $`E_1`$, $`E_2`$ and $`E'`$ hold with $`(-1/n)`$ for $`(-1/p)`$. Let $`E''(\mathfrak{b})`$ be $`E(\mathfrak{b})`$ with weights $`(2/N\beta)`$. For $`\beta = A + B\omega`$ with $`A`$ odd and $`B`$ even, $`N\beta \equiv 1 - B \pmod 4`$. So $`(2/N\beta) = (-2/N\beta)`$ at $`4 \mid k`$, and $`-(-2/N\beta)`$ at $`k \equiv 2 \pmod 4`$, which are the parts of $`a'`$ and of $`\alpha'`$:

```math
\frac{2\sqrt3\, \nu}{\pi}\, E'' = a' - (-1/n)\, \eta\alpha'.
```

**Poisson.** Here $`(M, t)`$ are the summation variables that the prime case calls $`(m, t)`$. Now $`k \equiv ul \pmod n`$ exactly when $`n' \mid d = k - l`$ and $`l \equiv d/(u - 1) \pmod m`$. Put $`d = n't`$ and take $`h`$ odd with $`h \equiv (1+u)/(1-u) \pmod m`$. Poisson summation over $`l`$ in its class mod $`m`$ gives

```math
\sqrt{2\sqrt3}\; T_u = \frac{n}{m} \sum_{M, t} e^{\pi i h n' t M / m}\, e^{-\pi N(\alpha)/(2\sqrt3\, m^2)}, \qquad \alpha = nM + t(b + \sqrt{-3}).
```

- As before, $`\alpha = \bar q\gamma`$ with $`\gamma = Mq + 2t\gamma_0`$, $`N(\alpha) = nN(\gamma)`$ and $`m \mid n \mid N(\gamma_0)`$. As $`(1+u)/(1-u) = (2x - 1)/(2w + 1)`$ and $`b \equiv 2w + 1`$ at each $`p \mid m`$, $`3h \equiv (1 - 2x)b \pmod m`$. The phase is then $`e^{\pi i (1-2x) n' (N(\gamma) - nM^2)/(6m)}`$.
- Even $`M`$ give $`a`$. Odd $`M`$ give $`\alpha`$ times $`e^{-\pi i (1-2x) n'^2 M^2/6} = i^{(2x-1)/3} = \eta`$, as $`n'^2 M^2 \equiv 1 \pmod 4`$. In $`T'_u`$ the extra sign is $`(-1)^d = (-1)^t`$, and the parity step with $`n`$ for $`p`$ gives $`(-1/n)\, \eta\alpha'`$.
- Let $`T''_u = \sum (-4/k)(-4/l)\, e^{2\pi i (k^2\tau - l^2\bar\tau)/4}`$ over odd $`k \equiv ul \pmod n`$, so that $`|\vartheta_\varphi(\tau/4)|^2 = \sum_u \varphi(u)\, T''_u`$. Here $`(-4/k)(-4/l) = (-1)^{(k-l)/2}`$ and $`d = 2n't`$, so the sign is $`(-1)^t`$, as in $`T'_u`$. Poisson summation now runs over odd $`l`$ in a class mod $`2m`$, and the Gaussian factor is that of $`T_u`$. In $`T_u`$ the phase comes from the class of $`k + l`$ mod $`2m`$, which is $`\equiv n't\,(1+u)/(u-1) \pmod m`$ and $`\equiv t \pmod 2`$. In $`T''_u`$ it comes from the class of $`(k + l)/2`$, which has the same residue mod $`m`$ and the other parity. So it is shifted by $`m`$, which gives the term of $`M`$ an extra $`(-1)^M`$.

So $`\sqrt{2\sqrt3}\, T_u = (n/m)(a + \eta\alpha)`$, $`\sqrt{2\sqrt3}\, T'_u = (n/m)(a' + (-1/n)\, \eta\alpha')`$ and $`\sqrt{2\sqrt3}\, T''_u = (n/m)(a' - (-1/n)\, \eta\alpha')`$. With the expansions, at every line,

```math
\sqrt{2\sqrt3}\; T_u = \frac{n}{\pi} \bigl[(\sqrt3 + 1)\, E_1(\mathfrak{b}) + (\sqrt3 - 1)\, E_2(\mathfrak{b})\bigr], \qquad T'_u = 12^{1/4}\, \frac{n}{\pi}\, E'(\mathfrak{b}), \qquad T''_u = 12^{1/4}\, \frac{n}{\pi}\, E''(\mathfrak{b}).
```

**Summing against $`\varphi`$.** Multiplying by $`\varepsilon = \omega^j`$ moves $`u`$ to $`uw^j`$, so the cases by $`\varphi(w)`$ are those of (19). The third and fourth identities give their lines for every $`\varphi`$ nontrivial at each prime of $`n`$. ∎

The second line of (19) needs every $`\varphi`$, including those trivial at some prime of $`n`$, so this proof does not give it at composite $`n`$. Nor does it give $`L(E \otimes \varphi, 1)`$ at $`\varphi(w) = \omega^2`$, which (20) gives at primes.

**$`\varphi = (\cdot/n)`$.** At each $`q_p`$, $`\bigl((\bar\beta/\beta)/p\bigr) = (N\beta/p)`$, so $`\varphi(\bar\beta/\beta \bmod q) = (N\beta/n)`$. At $`n \equiv 1 \pmod 4`$ this is the character of $`\mathbb{Q}(\sqrt n)`$, so $`E \otimes \varphi = E^{(n)}`$ and $`E^{(-2)} \otimes \varphi = E^{(-2n)}`$: the first and third lines are $`Z_1`$ and $`Z_2`$ of [twists-28.md](twists-28.md#step-4-30-and-the-first-line-of-31-squared). At $`n \equiv 3 \pmod 4`$ it is the character of $`\mathbb{Q}(\sqrt{-n})`$, so $`E^{(2)} \otimes \varphi = E^{(-2n)}`$, and the fourth line is $`Z_3`$. So (30) holds squared, and so does the first line of (31).

[ringcomposite.py](../laws/ringcomposite.py) checks each step at every line of 12 values of $`n`$, among them $`n = 1729`$ and $`4123 = 7 \cdot 19 \cdot 31`$ with 774 mixed lines. It checks each line of the law at every $`\varphi`$ of the primes below 38 and of $`n = 91`$ against PARI, and $`Z_1`$, $`Z_2`$, $`Z_3`$ against $`L(1)`$ of the twisted curves. Its output is [ringcomposite.txt](../results/ringcomposite.txt). The finite steps are formalized in [Composite19.lean](../lean/ThetaLaws/Composite19.lean).

## Law (181)

The statement is on [hexagonal.md](../docs/hexagonal.md). Take $`n`$, $`b`$, $`\tau`$, $`\varphi`$ and the lines as above. $`E^{(-1)}`$ is $`y^2 = x^3 - 1`$, and $`E^{(-1)}(\mathfrak b)`$ is $`E(\mathfrak b)`$ with weights $`(-4/N\beta)`$. Let $`\Theta(v) = \sum_{\lambda \in O_K} e^{2\pi i N\lambda\, v}`$, $`A(v)`$ the same sum over $`\lambda \equiv 1 \pmod 2`$, and

```math
T_u = \sum_{k \equiv ul\ (n)} e^{\pi i (k^2 \tau - l^2 \bar\tau)}, \qquad S(v) = \sum_{a, c} (-1)^{a+c}\, e^{2\pi i (a^2 + 3c^2) v} = \Theta(4v) - A(v).
```

The last equality holds as $`\mathbb Z[\sqrt{-3}] = 2O_K \cup (1 + 2O_K)`$, with $`a + c`$ even on $`2O_K`$ and odd on $`1 + 2O_K`$. The terms that share a prime with $`n`$ cancel as above, so $`L(E^{(-1)} \otimes \varphi, 1) = \sum_u \varphi(u)\, E^{(-1)}(\mathfrak b_u)`$ and $`|\theta_\varphi(\tau/2)|^2 = \sum_u \varphi(u)\, T_u`$.

**Expansion.** $`\beta = A + B\omega`$ with $`A = mj + kn'x`$ and $`B = kn'`$. As $`m \equiv n' \equiv 1 \pmod 6`$ and $`x \equiv 2 \pmod 3`$, $`\beta`$ is primary exactly when $`k`$ is even and $`j \equiv 1 \pmod 6`$. Then $`N\beta \equiv 1 - B \pmod 4`$, so the weight is $`(-1)^{k/2}`$. Put $`k = 2\kappa`$, so $`\beta = m(j + 2\kappa z)`$. Pairing $`\kappa`$ with $`-\kappa`$, Lipschitz's formula gives, for $`\kappa \gt 0`$,

```math
\sum_{j \equiv 1\ (6)} \Bigl(\frac{1}{j + 2\kappa z} + \frac{1}{j - 2\kappa z}\Bigr) = \frac{\pi}{\sqrt3} \sum_{r \ge 1} \psi(r)\, e^{2\pi i r\kappa z/3}, \qquad \psi(r) = \frac{2}{\sqrt3} \sin\frac{\pi r}{3} = (-1)^{r+1} \chi_{-3}(r).
```

The column $`\kappa = 0`$ gives $`(\pi/6) \cot(\pi/6) = \pi/(2\sqrt3)`$. Hecke's correction vanishes, as the column sums $`(-1)^\kappa`$ are even in $`\kappa`$. So

```math
\frac{2\sqrt3\, m}{\pi}\, E^{(-1)}(\mathfrak b) = \overline{\sum_{N \ge 0} c(N)\, e^{2\pi i N z/3}}, \qquad c(N) = 2 \sum_{r\kappa = N} (-1)^{r+\kappa+1} \chi_{-3}(r), \quad c(0) = 1.
```

Sorting the pairs by the parities of $`r`$ and $`\kappa`$, with $`\chi_{-3}(2) = -1`$, gives $`c(N) = (-1)^N \bigl(2 \sum_{d \mid N} \chi_{-3}(d) + 4 \sum_{d \mid N/4} \chi_{-3}(d)\bigr)`$. That is $`(-1)^N`$ times the number of representations of $`N`$ by $`a^2 + 3c^2`$, by the classical formula. As $`a + c \equiv N \pmod 2`$, it is the coefficient of $`S`$:

```math
\frac{2\sqrt3\, m}{\pi}\, E^{(-1)}(\mathfrak b) = \overline{S(z/3)}.
```

**Poisson.** As in the Poisson step of (19), put $`d = k - l = n't`$ and sum over $`l`$ in its class mod $`m`$, now at $`\tau/2 = (b + \sqrt{-3})/(4n^2)`$. The Gaussian factor gains $`\sqrt2`$:

```math
\sqrt{2\sqrt3}\; T_u = \sqrt2\, \frac{n}{m} \sum_{M, t} e^{\pi i M s/m}\, e^{-\pi N(\alpha)/(4\sqrt3\, m^2)}, \qquad \alpha = t(b + \sqrt{-3}) - 2nM.
```

Here $`s`$ is the class of $`k + l = 2l + n't`$ mod $`2m`$: $`s \equiv t \pmod 2`$, and $`s \equiv -hn't \pmod m`$ with $`h \equiv (1+u)/(1-u)`$ as before.

- $`\alpha = 2\gamma'`$ with $`\gamma' = t(r + \omega) - nM`$ and $`r = (b + 1)/2`$. As $`r^2 - r + 1 = n^2 c`$ and $`r + \omega \equiv 0 \pmod{\bar q}`$, $`\gamma'`$ runs over $`\bar q O_K`$. So $`\gamma' = \bar q \gamma`$ with $`\gamma`$ over $`O_K`$ and $`N(\gamma) = nct^2 - bMt + nM^2`$. As $`\mathrm{Im}\, z = \sqrt3\, n'/(2m)`$, the Gaussian is $`\lvert e^{2\pi i N(\gamma) z/3} \rvert`$.
- $`c`$ is odd, and $`3h \equiv (1 - 2x) b \pmod m`$ as before. Then $`6m`$ divides $`3Ms + (2x - 1) n' N(\gamma) - 3m(t + M)`$. As $`\mathrm{Re}\, z = (2x - 1) n'/(2m)`$, the term of $`(M, t)`$ is $`(-1)^{t+M}\, \overline{e^{2\pi i N(\gamma) z/3}}`$.
- $`(t, M) \equiv (0, 0) \pmod 2`$ exactly when $`\gamma \in 2O_K`$. The other three classes go to the three odd classes mod 2, which the units permute, so each sums to $`A`$. The sign is $`+`$ at $`(0, 0)`$ and one odd class and $`-`$ at the other two, so the sum is $`\overline{\Theta(4z/3) + A - 2A} = \overline{S(z/3)}`$.

So $`\sqrt{2\sqrt3}\, T_u = \sqrt2\, (n/m)\, \overline{S(z/3)}`$, and with the expansion, at every line,

```math
T_u = 48^{1/4}\, \frac{n}{\pi}\, E^{(-1)}(\mathfrak b_u).
```

Summing against $`\varphi`$ gives (181). As $`\theta_{-r} = \theta_r`$, $`T_{-u} = T_u`$, so both sides vanish at odd $`\varphi`$ and $`E^{(-1)}(\mathfrak b_{-u}) = E^{(-1)}(\mathfrak b_u)`$. The proof uses only $`b^2 \equiv -3 \pmod{4n^2}`$ and $`b \equiv 2w + 1 \pmod n`$, so it holds at both classes of $`b`$ mod $`4n^2`$. ∎

With lines cut by $`\gcd(u - 1, N)`$, the same proof gives (181) at every odd conductor $`N`$ built from split primes, prime powers included, as a line of (180) on [power-lines.md](power-lines.md).

**$`\varphi = (\cdot/n)`$.** As above, $`\varphi(\bar\beta/\beta \bmod q) = (N\beta/n)`$. At $`n \equiv 1 \pmod 4`$ this is the character of $`\mathbb Q(\sqrt n)`$, so $`E^{(-1)} \otimes \varphi = E^{(-n)}`$, which is $`y^2 = x^3 - n^3`$. At $`n \equiv 3 \pmod 4`$, $`\varphi`$ is odd, and both sides vanish at $`E^{(-1)} \otimes \varphi`$, which is $`y^2 = x^3 + n^3`$.

[hextwist4.py](../laws/hextwist4.py) checks the line at every $`\varphi`$ of 12 values of $`n`$ against PARI, at both classes of $`b`$. It checks each step at every line of 12 values of $`n`$, among them $`n = 1729`$ and 4123 with 774 mixed lines, and $`\varphi = (\cdot/n)`$ against $`L(1)`$ of $`y^2 = x^3 \mp n^3`$ at the 155 squarefree $`n \lt 1500`$ with every prime $`\equiv 1 \pmod 3`$. Its output is [hextwist4.txt](../results/hextwist4.txt). The finite steps are formalized in [Hex181.lean](../lean/ThetaLaws/Hex181.lean).

## Law (182)

The statement is on [hexagonal.md](../docs/hexagonal.md). Take $`n`$, $`b`$, $`w`$, $`\varphi`$ and the lines as above, and $`b_3`$, $`\tau'`$, $`\vartheta_\varphi`$ and $`j(\beta)`$ as there. Let $`\chi = (\cdot/3)`$, $`B`$ the Borweins' cubic theta of [cubic.md](cubic.md#law-20), $`B_1`$ the same sum over $`\gamma \equiv 1 \pmod 2`$, and

```math
T_u = \sum_{k \equiv ul\ (n)} \omega^{k-l}\, e^{2\pi i (k^2 \tau' - l^2 \bar\tau')}, \qquad X = \overline{B(2z/3)}, \qquad Y = \overline{B_1(z/6)},
```

with $`z`$, $`m`$ and $`\eta`$ of the line. The terms that share a prime with $`n`$ cancel as above, so $`L(E^{(4)} \otimes \varphi, 1) = \sum_u \varphi(u)\, E^{(4)}(\mathfrak b_u)`$ and $`|\vartheta_\varphi(\tau')|^2 = \sum_u \varphi(u)\, T_u`$.

**Cube roots.** Each $`\beta \equiv 1 \pmod{\sqrt{-3}}`$ prime to 2 is $`\equiv \zeta \pmod{2\sqrt{-3}}`$ for one cube root of unity $`\zeta`$. Let $`E_c(\mathfrak b) = \sum \bar\zeta^c\, \omega^{j(\beta)}/\bar\beta`$ over these $`\beta \in \mathfrak b`$, and $`E^{16}_c`$ the same with $`\omega^{2j(\beta)}`$. Then $`E^{(4)} = (E_0 + E_1 + E_2)/3`$, and the same for $`E^{(16)}`$. As $`\omega\mathfrak b_u = \mathfrak b_{uw}`$, and $`\omega\beta`$ moves both $`\zeta`$ and $`j(\beta)`$ by one,

```math
E_c(\mathfrak b_{uw}) = \omega^{2-c}\, E_c(\mathfrak b_u), \qquad E^{16}_c(\mathfrak b_{uw}) = \omega^{-c}\, E^{16}_c(\mathfrak b_u).
```

So $`\sum_u \varphi(u)\, E_c(\mathfrak b_u)`$ vanishes unless $`\varphi(w) = \omega^{c-2}`$: $`E_2`$ serves $`\varphi(w) = 1`$, $`E_1`$ serves $`\omega^2`$ and $`E_0`$ serves $`\omega`$. For $`E^{16}_c`$, only $`E^{16}_0`$ serves $`\varphi(w) = 1`$.

**Expansion.** $`\beta = A + A'\omega`$ with $`A = mj + kn'x`$ and $`A' = kn'`$. As $`m \equiv n' \equiv 1 \pmod 6`$ and $`x \equiv 2 \pmod 3`$, $`\beta \equiv 1 \pmod{\sqrt{-3}}`$ exactly when $`j \equiv 1 \pmod 3`$, and then $`A \equiv 1 + 2k`$ and $`A' \equiv k \pmod 3`$, so $`j(\beta) \equiv k`$. Mod 2, $`\beta \equiv (j + kx) + k\omega`$. So the weight of $`1/(j + kz)`$ depends on $`j \bmod 6`$. With the terms at $`\pm k`$ paired, Lipschitz's formula gives

```math
\frac{2\sqrt3\, m}{\pi}\, E_c(\mathfrak b) = \overline{\sum_{N \ge 0} c(N)\, e^{2\pi i N z/6}}, \qquad c(N) = 2 \sum_{rk = N} h(r, k), \qquad \psi(r) = \frac{2}{\sqrt3} \sin\frac{\pi r}{3} = (-1)^{r+1} \chi(r).
```

At $`c = 1, 2`$, $`h(r, k)`$ is $`\psi(r - 2k)`$ times $`1`$ at even $`k`$, $`-1`$ at even $`r`$ and odd $`k`$, and $`(-1)^{c+x} \sqrt{-3}`$ at odd $`r`$ and $`k`$. At $`c = 0`$ the last two are $`2`$ and $`0`$. For $`E^{16}_c`$ it is the same with $`\psi(r - 4k)`$. These come from a finite table over $`r`$, $`k`$ and $`x`$ mod 6 and 2.

Let $`S(N) = \sum_{ab = N} \chi(a + b)`$, which is $`-r(N)`$ for $`3 \nmid N`$ and $`2r(N/3)`$ for $`3 \mid N`$, by the expansion of $`G_5`$ in the proof of (20). $`B`$ has coefficients $`3S(N)`$. The units permute the three odd classes mod 2 and fix $`\gamma \bmod \sqrt{-3}`$, so $`B_1`$ has coefficients $`S(N)`$ at odd $`N`$ and 0 at even $`N`$.

- The sum of $`\chi(a + b)`$ over $`ab = N`$ with $`b`$ even is 0. The map $`(a, b) \mapsto (2a, b/2)`$ sends the pairs with $`b`$ even to those with $`a`$ even and flips $`\chi(a + b)`$, and $`a \leftrightarrow b`$ swaps them back.
- At odd $`N`$, $`\psi(r - 2k) = \chi(r + k)`$, so $`c(N) = 2(-1)^{c+x} \sqrt{-3}\, S(N)`$.
- At $`N \equiv 2 \pmod 4`$, $`h(r, k) = \chi(r + k)`$, and $`S(N) = 0`$ as $`r(2) = 0`$.
- At $`N = 4M`$, the pairs with $`r`$, $`k`$ both even give $`S(M)`$, and those with $`r`$ odd and with $`k`$ odd give $`S(M)`$ each, by the first bullet. So $`c(N) = 6S(M)`$, twice the coefficient of $`B`$ at $`M`$.
- At $`c = 0`$ the parts are $`S(M)`$, $`S(M)`$ and $`-2S(M)`$, and the odd and $`N \equiv 2`$ parts vanish. For $`E^{16}_1`$ and $`E^{16}_2`$ the terms are multiples of $`\chi(r - k)`$, and $`r \leftrightarrow k`$ cancels them.

The column $`k = 0`$ has weight 1 at $`j \equiv 1 \pmod 6`$ and gives $`(\pi/6) \cot(\pi/6) = \pi/(2\sqrt3)`$, so 1. Hecke's correction comes from the column sums of the weights over $`j \bmod 6`$, odd in $`k`$, summed with Hurwitz's $`\zeta(0, a/6) = 1/2 - a/6`$. It is 1 for $`E_1`$ and $`E_2`$, and $`-1`$ for $`E_0`$, $`E^{16}_1`$ and $`E^{16}_2`$. So $`c(0) = 2`$ for $`E_1`$ and $`E_2`$, and 0 for the rest, and with $`\eta = (-1)^x i`$, $`\bar\eta = -\eta`$:

```math
\frac{2\sqrt3\, m}{\pi}\, E_1 = 2(X + \sqrt3\, \eta Y), \qquad \frac{2\sqrt3\, m}{\pi}\, E_2 = 2(X - \sqrt3\, \eta Y), \qquad E_0 = E^{16}_1 = E^{16}_2 = 0.
```

**Poisson.** Put $`d = k - l = n't`$ and $`b_3 = 3\ell`$, with $`\ell`$ odd and $`3\ell^2 + 1 = 4n^2 C`$. As $`n' \equiv 1 \pmod 3`$, $`\omega^{k - l} = \omega^t`$. Poisson summation over $`l`$ in its class mod $`m`$ gives

```math
T_u = \frac{3^{1/4}}{\sqrt2}\, \frac{n}{m} \sum_{M, t} \omega^t\, e^{\pi i M s/m}\, e^{-\pi N(\alpha)/(2\sqrt3\, m^2)}, \qquad \alpha = -t + (t\ell - nM)\sqrt{-3}.
```

Here $`s`$ is the class of $`k + l`$ mod $`2m`$: $`s \equiv t \pmod 2`$, and $`s \equiv -hn't \pmod m`$ with $`h \equiv (1 + u)/(1 - u)`$, which is $`\equiv (1 - 2x)\ell \pmod m`$ as $`b_3 \equiv b`$.

- As $`b_3 \equiv \sqrt{-3} \pmod q`$, $`\ell\sqrt{-3} \equiv 1 \pmod{\bar q}`$, so $`\alpha = \bar q\gamma`$ with $`N(\gamma) = 4nCt^2 - 6\ell tM + 3nM^2`$. The $`\alpha`$ fill $`\bar q O_K \cap \mathbb Z[\sqrt{-3}]`$, so $`\gamma`$ runs over $`2O_K`$ and one odd class, and $`\gamma \in 2O_K`$ exactly at even $`M`$. The Gaussian is $`\lvert e^{2\pi i N(\gamma) z/6} \rvert`$.
- $`\alpha \equiv -t \pmod{\sqrt{-3}}`$ and $`\bar q \equiv \pm 1`$, so $`\omega^t`$ is the weight of $`B`$ at $`\pm\gamma`$, and $`N(-\gamma) = N(\gamma)`$.
- $`12m`$ divides $`6Ms + (2x - 1)n' N(\gamma) - 3m(2x - 1)M^2`$. As $`\mathrm{Re}\, z = (2x - 1)n'/(2m)`$, the phase is $`i^{(2x-1)M^2}`$ times that of $`\overline{e^{2\pi i N(\gamma) z/6}}`$: 1 at even $`M`$ and $`-\eta`$ at odd $`M`$.

So $`T_u = 3^{1/4} (n/m)(X - \eta Y)/\sqrt2`$, and with the expansion, at every line,

```math
\frac{4}{\sqrt{2\sqrt3}}\, T_u = \frac{n}{\pi} \bigl[(\sqrt3 + 1)\, E_2(\mathfrak b_u) + (\sqrt3 - 1)\, E_1(\mathfrak b_u)\bigr].
```

**Summing against $`\varphi`$.** By the rotation, at $`\varphi(w) = 1`$ only $`E_2`$ survives, and $`\sum_u \varphi(u)\, E_2(\mathfrak b_u) = 3L(E^{(4)} \otimes \varphi, 1)`$. So $`|\vartheta_\varphi(\tau')|^2 = 3\sqrt{2\sqrt3}\, (\sqrt3 + 1)\, nL/(4\pi)`$, and $`3\sqrt{2\sqrt3}\, (\sqrt3 + 1)/4 = \sqrt{27 + 18\sqrt3}/2`$. At $`\varphi(w) = \omega^2`$ only $`E_1`$ survives, with $`\sqrt3 - 1`$. At $`\varphi(w) = \omega`$ neither does, so $`\vartheta_\varphi(\tau') = 0`$, and $`E_0 = 0`$ gives $`L(E^{(4)} \otimes \varphi, 1) = 0`$. $`E^{16}_1 = E^{16}_2 = 0`$ gives $`L(E^{(16)} \otimes \varphi, 1) = 0`$ at $`\varphi(w) \ne 1`$. ∎

At a prime $`p`$, every $`\varphi`$ with $`\varphi(w) = \omega`$ is nontrivial, so $`\vartheta_\varphi(\tau') = 0`$ at all of them, which is the relation $`\vartheta_r + \omega\vartheta_{wr} + \omega^2\vartheta_{w^2 r} = 0`$.

With lines cut by $`\gcd(u - 1, N)`$, the same proof gives (182) at every odd conductor $`N`$ built from split primes, prime powers included, as a line of (180) on [power-lines.md](power-lines.md).

**$`\varphi = (\cdot/n)`$.** As above, $`\varphi(\bar\beta/\beta \bmod q) = (N\beta/n)`$, and $`\varphi(w) = 1`$. At $`n \equiv 1 \pmod 4`$, $`E^{(4)} \otimes \varphi`$ is $`y^2 = x^3 + 4n^3`$, and at $`n \equiv 3 \pmod 4`$ it is $`y^2 = x^3 - 4n^3`$.

[hexcube4.py](../laws/hexcube4.py) checks the line at every $`\varphi`$ of 12 values of $`n`$ against PARI, $`\vartheta_\varphi(\tau') = 0`$ at $`\varphi(w) = \omega`$, $`L(E^{(16)} \otimes \varphi, 1) = 0`$ at $`\varphi(w) \ne 1`$, and the relation at six primes. It checks each step at every line of 12 values of $`n`$, among them $`n = 1729`$ and 4123 with 774 mixed lines, and $`\varphi = (\cdot/n)`$ against $`L(1)`$ of $`y^2 = x^3 \pm 4n^3`$ at the 155 squarefree $`n \lt 1500`$ with every prime $`\equiv 1 \pmod 3`$. Its output is [hexcube4.txt](../results/hexcube4.txt). The finite steps are formalized in [Hex182.lean](../lean/ThetaLaws/Hex182.lean).

## Law (183)

The statement is on [cubes.md](../docs/cubes.md). Take $`n`$, $`\pi_1`$, $`w_1`$, $`b'`$, $`\tau_R`$, $`\theta_r`$, $`\vartheta_r`$ and $`\varphi`$ as there, and the lines above with $`q = \bar\pi_1`$, so $`w = w_1^2`$ and $`\bar\beta/\beta \bmod q`$ is $`\beta/\bar\beta \bmod \pi_1`$. $`G_a`$, $`H`$, $`\kappa`$, $`X_u`$ and $`Y_u`$ are as in the [proof of (20)](cubic.md#law-20), with $`k`$ in $`X_u`$ and $`Y_u`$ running mod $`n`$. The proof is that of (20) with $`n`$ for $`p`$ and these changes. At prime powers the lines are cut by $`\gcd(u - 1, N)`$, with $`A_0`$ for $`n'x`$, on [power-lines.md](power-lines.md).

**Lines.** On the line of $`u`$, $`\beta = m(j + kz)`$ with $`z = n'(x + \omega)/m`$. As $`m \equiv n' \equiv 1`$ and $`x \equiv 2 \pmod 3`$, $`\beta \equiv (j + 2k) + k\omega \pmod 3`$, the class of the prime case. So the rotation $`G_a(\mathfrak b_{uw}) = \omega^{a+1} G_a(\mathfrak b_u)`$, Hecke's table for $`G_5`$ and its constant terms are unchanged, with $`\nu = m`$: $`m\, G_5(\mathfrak b_u) = \frac{4\pi}{3\sqrt3}\, \overline{B(z/3)}`$.

**Expansion of $`H(\mathfrak b_u) - H(\mathfrak b_{-u})`$.** $`\sqrt{-3}\,\mathfrak b_{-u} = \mathfrak b_u \cap \sqrt{-3}\,\mathbb Z[\omega]`$, so the difference is $`\sum \kappa(\beta)/\bar\beta`$. Put $`z_9 = n'(x_9 + \omega)/m`$ with $`x_9 \equiv x \pmod m`$ and $`x_9 \equiv 5 \pmod 9`$, and $`\beta = m(j + kz_9)`$. Now $`\beta \bmod 9`$ depends on $`m`$ and $`n'`$ mod 9. At each of the nine classes, $`\overline{\kappa(\beta)}`$ at $`j \bmod 9`$ is $`\sqrt{-3}\, \chi(k)\, (1 + 2[3 \mid j]\, \omega^{-kj/3})`$ for $`3 \nmid k`$ and $`\sqrt{-3}\, (\omega^{-j} - \omega^{-2j})`$ for $`3 \mid k`$. Its Fourier coefficients over $`j`$ are $`3\sqrt3\, i\, f(k, M)`$, the table of the prime case, so $`m\, [H(\mathfrak b_u) - H(\mathfrak b_{-u})] = \frac{4\pi}{\sqrt3}\, \overline{\Theta_3(z_9/9)}`$.

**Poisson.** In the character sums of (20), with $`M`$ for the summation variable, $`M_1 \equiv u M_2 \pmod n`$ exactly when $`n' \mid M_1 - M_2`$ and $`M_2 \equiv (M_1 - M_2)/(u - 1) \pmod m`$. The weights force $`M_1 - M_2 = 6n'd`$ for $`\theta`$ and $`2n'd`$ for $`\vartheta`$, and an even dual variable $`2t`$. Take $`h`$ odd with $`h \equiv (u + 1)/(u - 1) \pmod m`$, and $`h = 1`$ at $`u = 1`$. Poisson summation over $`M_2`$ in its class mod $`12m`$, or $`4m`$, gives

```math
X_u = 3^{-1/4}\, \frac{n}{m} \sum_{d, t} (-1)^d\, e^{-\pi i t/3}\, e^{\pi i h n' t d/m}\, e^{-\pi |d\tau_R - nt|^2/\sqrt3\, m^2}, \qquad Y_u = 3^{-3/4}\, \frac{n}{m} \sum_{d, t} (-1)^{d + t}\, e^{\pi i h n' t d/m}\, e^{-\pi |3d\tau_R - nt|^2/3\sqrt3\, m^2}.
```

- $`\tau_R \equiv 0 \pmod{\pi_1}`$, as $`b' \equiv 2w_1 + 1 \pmod n`$, so $`\mathbb Z n + \mathbb Z \tau_R = \pi_1 \mathbb Z[\omega]`$. So $`d\tau_R - nt = \pi_1\gamma`$ with $`\gamma \in \mathbb Z[\omega]`$, and $`3d\tau_R - nt = \pi_1\gamma`$ with $`\gamma \in \mathbb Z[3\omega]`$. With $`C = (b'^2 + 3)/4n`$, an odd multiple of $`3n`$, $`N(\gamma) = Cd^2 + b'dt + nt^2`$ or $`9Cd^2 + 3b'dt + nt^2`$. As $`\mathrm{Im}\, z = n'\sqrt3/2m`$, the Gaussians are $`\lvert e^{2\pi i N(\gamma) z/3} \rvert`$ and $`\lvert e^{2\pi i N(\gamma) z_9/9} \rvert`$.
- $`u \equiv (x + w_1)/(x + w_1^2)`$ and $`b' \equiv 2w_1 + 1 \pmod m`$, so $`hb' \equiv 2x - 1 \pmod m`$. Then $`6m`$ divides $`3md - 3mt + 3hn'td - n'(1 - 2x) N(\gamma)`$, and $`2m`$ divides $`m(d + t) + hn'td - n'(1 - 2x_9) N(\gamma)/9`$. As $`\mathrm{Re}\, z = n'(2x - 1)/2m`$, the phases are $`\omega^t`$ times that of $`\overline{e^{2\pi i N(\gamma) z/3}}`$, and exactly that of $`\overline{e^{2\pi i N(\gamma) z_9/9}}`$.
- $`t \equiv -\gamma \pmod{\sqrt{-3}}`$ as in (20), so $`\omega^t`$ is the weight of $`B`$.

So $`X_u = 3^{-1/4} (n/m)\, \overline{B(z/3)}`$ and $`Y_u = 3^{-3/4} (n/m)\, \overline{\Theta_3(z_9/9)}`$, and with the expansions, at every line,

```math
X_u = \frac{3^{5/4}\, n}{4\pi}\, G_5(\mathfrak b_u), \qquad Y_u = \frac{n}{4\pi \cdot 3^{1/4}} \bigl[H(\mathfrak b_u) - H(\mathfrak b_{-u})\bigr].
```

**Summing against $`\varphi`$.** In $`X_u`$ and $`Y_u`$, a $`k`$ with $`g = \gcd(k, n) \gt 1`$ gives a term that depends on $`u`$ only mod $`n/g`$, and $`\varphi`$ is nontrivial on the kernel. So $`|\theta_\varphi|^2 = \sum_u \varphi(u)\, X_u`$ and $`|\vartheta_\varphi|^2 = \sum_u \varphi(u)\, Y_u`$, and the three cases go as in (20). The sign is that of (20): writing $`x = ny + 3z`$, the sum over $`z \bmod n`$ is $`\varphi(-1)\, g(\varphi)\, g(\bar\varphi) = n`$ by CRT, so $`W = -1`$ at $`\varphi(w_1) = \omega^2`$ and $`W = -\varphi(-1)`$ at $`\varphi(w_1) = \omega`$. ∎

**The relation.** It needs $`\vartheta_\varphi = 0`$ at every $`\varphi`$ with $`\varphi(w_1) = \omega^2`$, imprimitive ones included. $`\vartheta_{r(gk)}`$ at level $`n`$ is $`\vartheta_{r(k)}`$ at level $`n/g`$, at the same $`\tau_R`$, as $`b'`$ meets the conditions mod $`(n/g)^2`$. So by Möbius over $`g \mid n`$, $`\sum_{s \in (\mathbb Z/n)^\times} \vartheta_{us}\, \overline{\vartheta_s}`$ is $`\sum_g \mu(g)\, Y_u`$ at level $`n/g`$. Each level has its per-line identity, and its rotation kills the sum against $`\varphi`$ at $`\varphi(w_1) = \omega^2`$. So $`\sum_r \varphi(r)\, (\vartheta_r + \omega^2 \vartheta_{w_1 r} + \omega\, \vartheta_{w_1^2 r})`$, which is $`3\vartheta_\varphi`$ at $`\varphi(w_1) = \omega^2`$ and 0 otherwise, vanishes for every character, and the relation holds at every $`r`$ prime to $`n`$. ∎

**The curves.** For $`\beta \equiv 1 \pmod{2\sqrt{-3}}`$ with $`\beta \equiv \omega^j \pmod 3`$, $`\beta' = \omega^{2j}\beta \equiv 1 \pmod 3`$ and $`\beta'/\bar\beta' \equiv w_1^j\, \beta/\bar\beta \pmod{\pi_1}`$. So at $`\varphi(w_1) = \omega^k`$ the terms of $`F \otimes \varphi`$ of odd norm are $`\beta\, \omega^{(k+2)j}\, \varphi(\beta/\bar\beta)`$: those of $`y^2 = x^3 + 4^{k+2}`$ twisted by $`\varphi`$, which is $`x^3 + 16`$, $`x^3 + 1`$, $`x^3 + 4`$ at $`k = 0, 1, 2`$. At $`k = 1`$ the series of (19) lacks the Euler factor $`1 + 2 \cdot 4^{-s}`$ at 2, so $`L(E \otimes \varphi, 1) = \frac32 L(F \otimes \varphi, 1)`$.

[fermatcomposite.py](../laws/fermatcomposite.py) checks each line at every $`\varphi`$ of $`n = 91`$, 133, 217, 247 and 259 against PARI, with the root numbers and the Hecke step, the three curves at every $`\varphi`$, the case of (19) at $`\varphi(w) = \omega^2`$ by Hecke's step, and the cubic $`\varphi`$ at three $`n`$. It checks each step at every line of five $`n`$, among them $`n = 1729`$ with 360 mixed lines, and the table of $`\kappa`$ at the nine classes of $`(m, n')`$ mod 9. Its output is [fermatcomposite.txt](../results/fermatcomposite.txt). The finite steps are formalized in [Fermat183.lean](../lean/ThetaLaws/Fermat183.lean), which at $`m = n`$ and $`n' = 1`$ covers the proof of (20).
