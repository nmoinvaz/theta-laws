# Proofs: (19) at composite n, a fourth line, and (181)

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

**Expansion.** $`\beta = A + B\omega`$ with $`A = mj + kn'x`$ and $`B = kn'`$. As $`m \equiv n' \equiv 1 \pmod 6`$ and $`x \equiv 2 \pmod 3`$, $`\beta`$ is primary exactly when $`k`$ is even and $`j \equiv 1 \pmod 6`$. Then $`N\beta \equiv 1 - B \pmod 4`$, so the weight is $`(-1)^{k/2}`$. Put $`k = 2\kappa`$, so $`\beta = m(j + 2\kappa z)`$. Pairing $`\kappa`$ with $`-\kappa`$, Lipschitz's formula gives, for $`\kappa > 0`$,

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

[hextwist4.py](../laws/hextwist4.py) checks the line at every $`\varphi`$ of 12 values of $`n`$ against PARI, at both classes of $`b`$. It checks each step at every line of 12 values of $`n`$, among them $`n = 1729`$ and 4123 with 774 mixed lines, and $`\varphi = (\cdot/n)`$ against $`L(1)`$ of $`y^2 = x^3 \mp n^3`$ at the 155 squarefree $`n < 1500`$ with every prime $`\equiv 1 \pmod 3`$. Its output is [hextwist4.txt](../results/hextwist4.txt). The finite steps are formalized in [Hex181.lean](../lean/ThetaLaws/Hex181.lean).
