# Proof: the L line over Q(√−7) at every conductor, law (179)

The statement is on [sqrt-7.md](../docs/sqrt-7.md), and the notation is on [notation.md](../docs/notation.md). The proof is that of (176) on [sqrt-7-lines.md](sqrt-7-lines.md). The lines are cut by $`\gcd(u - 1, N)`$, and the first coordinate $`A_0`$ of the lattice replaces $`n'x`$.

Let $`N`$ be prime to 7 with every odd prime split in $`K = \mathbb Q(\sqrt{-7})`$. As $`-7 \equiv 1 \pmod 8`$, 2 splits too, and $`N`$ may be even. Let $`b^2 \equiv -7 \pmod{16N^2}`$ and $`\tau = (b + \sqrt{-7})/(8N^2)`$. As $`(b^2 + 7)/4 \equiv 0 \pmod N`$, the map $`\iota: \mathcal O_K \to \mathbb Z/N`$ with $`\omega = (1 + \sqrt{-7})/2 \mapsto (1 + b)/2`$ is a ring map. Let $`q`$ be its kernel. Then $`\bar q`$ is the kernel of $`\beta \mapsto \iota(\bar\beta)`$, and as every prime of $`N`$ splits, $`\beta \mapsto (\iota(\beta), \iota(\bar\beta))`$ maps $`\mathcal O_K/N`$ onto $`\mathbb Z/N \times \mathbb Z/N`$.

Let $`\Phi`$ be a primitive character of $`(\mathbb Z/N)^\times`$: at each $`p \mid N`$ it is nontrivial on the $`x \equiv 1 \pmod{N/p}`$. With $`\varepsilon((a + c\sqrt{-7})/2) = (a/7)`$ the character of $`E`$ = 49a1, put

```math
L(E \otimes \Phi, s) = \frac12 \sum_\beta \varepsilon(\beta)\, \Phi(\bar\beta/\beta \bmod q)\, \beta\, N\beta^{-s}
```

over $`\beta`$ prime to $`N`$. With $`\theta_\Phi(\tau) = \sum_k \Phi(k)\, e^{2\pi i k^2 \tau}`$, the claim is

```math
L(E \otimes \Phi, 1) = \frac{\pi\, |\theta_\Phi(\tau)|^2}{28^{1/4}\, N}.
```

At odd squarefree $`N`$, $`\Phi`$ is primitive when it is nontrivial at each prime, and the claim is (176).

**Lines.** For $`u \in (\mathbb Z/N)^\times`$, $`1 \le u \le N`$, let $`n' = \gcd(u - 1, N)`$, $`m = N/n'`$ and $`v = (u - 1)/n'`$. Then $`v`$ is prime to $`m`$: a prime $`p`$ of both would put $`pn'`$ in $`u - 1`$ and in $`N`$. Let $`\mathfrak b_u`$ be the $`\beta`$ with $`\iota(\bar\beta) = u\, \iota(\beta)`$.

- $`\mathfrak b_u`$ is the preimage of the line $`\{(y, uy)\}`$ of $`\mathbb Z/N \times \mathbb Z/N`$. So it has index $`N`$, and it contains $`N\mathcal O_K`$.
- An integer $`j`$ lies in $`\mathfrak b_u`$ exactly when $`j \equiv uj \pmod N`$, that is $`m \mid j`$. So the second coordinates $`c`$ of $`\mathfrak b_u`$ fill $`n'\mathbb Z`$, and $`\mathfrak b_u = m\mathbb Z + \gamma\mathbb Z`$ for any $`\gamma \in \mathfrak b_u`$ with $`c = n'`$.
- $`\gamma = (A_0 + n'\sqrt{-7})/2`$ lies in $`\mathfrak b_u`$ exactly when $`A_0(1 - u) \equiv n'b(1 + u) \pmod{2N}`$, that is $`A_0 v + b(1 + u) \equiv 0 \pmod{2m}`$. Take $`7 \mid A_0`$, and $`A_0 \equiv n' \pmod 2`$, so that $`\gamma \in \mathcal O_K`$. At even $`m`$, $`v`$ is odd and the congruence mod $`2m`$ holds by the choice of $`A_0`$. At odd $`m`$ it is a congruence mod $`m`$, and with $`A_0 \equiv n'`$ and $`b`$ odd the sum is even.

So $`\mathfrak b_u = m\mathbb Z + \tfrac{A_0 + n'\sqrt{-7}}2\mathbb Z`$, and $`z = (A_0 + n'\sqrt{-7})/(2m)`$. Where $`\gcd(m, n') = 1`$, $`A_0`$ can be taken as $`n'x`$, which is (176). Where an odd $`p`$ divides both, $`u \equiv 1 \pmod p`$ gives $`A_0 \equiv -2b/v \not\equiv 0 \pmod p`$, so the lattice is not of that shape.

A $`\beta \in \mathfrak b_u`$ that is not prime to $`N`$ has $`p \mid \iota(\beta)`$ for some $`p \mid N`$. It lies in $`\mathfrak b_{u'}`$ for every $`u' \equiv u \pmod{N/p}`$, and these terms cancel, as $`\Phi`$ is primitive. A $`\beta`$ with $`\iota(\beta)`$ a unit and $`\iota(\bar\beta)`$ not lies in no line. The pairs $`(k, l)`$ with $`p \mid l`$ cancel the same way. So with Hecke's limit at $`s = 1`$ and $`T_u = \sum_{k \equiv ul\ (N)} e^{2\pi i (k^2\tau - l^2\bar\tau)}`$,

```math
L = \frac12 \sum_u \Phi(u)\, E(\mathfrak b_u), \qquad E(\mathfrak b) = \sum_{\beta \in \mathfrak b} \frac{\varepsilon(\beta)}{\bar\beta}, \qquad |\theta_\Phi(\tau)|^2 = \sum_u \Phi(u)\, T_u.
```

**Expansion.** $`\beta = m(j + kz)`$ has $`a = 2mj + kA_0 \equiv 2mj \pmod 7`$, and $`(2m/7) = 1`$, as 2 and every prime of $`m`$ split. So $`\varepsilon(\beta) = (j/7)`$, and the expansion of (176), which uses nothing else about $`z`$, gives

```math
\frac{\sqrt7\, m}{2\pi}\, E(\mathfrak b) = \overline{\Theta(z/7)}, \qquad \Theta(w) = \sum_{\gamma \in \mathcal O_K} e^{2\pi i N(\gamma) w}.
```

**Poisson.** $`k \equiv ul \pmod N`$ exactly when $`n' \mid d = k - l`$, say $`d = n't`$, and $`l \equiv tw \pmod m`$ with $`vw \equiv 1 \pmod m`$. Put $`s = k + l`$, so $`k^2 - l^2 = ds`$, $`k^2 + l^2 = (d^2 + s^2)/2`$ and $`s \equiv s_0 = 2tw + n't \pmod{2m}`$. Poisson summation over $`s`$ in its class, with $`\int e^{-\pi\sqrt7\, s^2/(8N^2)}\, ds = 2\sqrt2\, N/7^{1/4}`$, gives

```math
T_u = \frac{\sqrt2\, N}{7^{1/4}\, m} \sum_{\nu, t} e^{2\pi i \nu s_0/(2m)}\, e^{-\pi N(\alpha)/(8\sqrt7\, m^2)}, \qquad \alpha = t(b + \sqrt{-7}) - 4N\nu.
```

- $`\alpha/2 = t\beta_0 - 2N\nu`$ with $`\beta_0 = (b + \sqrt{-7})/2 = \omega + r`$, $`r = (b - 1)/2`$. With $`b^2 + 7 = 16N^2c`$, $`N(\omega + r) = r^2 + r + 2 = 4N^2c`$. As $`\omega^2 = \omega - 2`$, $`\omega(s + t\omega) = -2t + (s + t)\omega`$, and $`2N\mathbb Z + \beta_0\mathbb Z`$ is closed under $`\omega`$. So it is an ideal of norm $`2N`$, $`\mu\mathcal O_K`$ with $`N\mu = 2N`$, and $`\alpha/2 = \mu\gamma`$ with $`\gamma`$ over $`\mathcal O_K`$ once.
- $`N(\alpha) = (tb - 4N\nu)^2 + 7t^2 = 8N\, N(\gamma)`$ with $`N(\gamma) = 2Nct^2 - b\nu t + 2N\nu^2`$. So the Gaussian is $`e^{-2\pi\, \mathrm{Im}(z/7) N(\gamma)}`$, as $`\mathrm{Im}(z/7) = n'/(2\sqrt7\, m)`$.
- Let $`A_0 = 7A_0'`$, $`A_0v + b(1 + u) = 2mR`$ and $`vw = 1 + mT`$. Then $`7v(A_0'b - 2w - n') = 2m\bigl(Rb - 8n'Nc(1 + u) - 7T\bigr)`$. At even $`m`$, $`v`$ is odd and $`w`$ can be taken mod $`2m`$, so $`2m \mid A_0'b - 2w - n'`$. At odd $`m`$ this holds mod $`m`$, and mod 2 as $`A_0 \equiv n'`$ and $`b`$ is odd.
- So $`2m`$ divides $`\nu s_0 + A_0' N(\gamma)`$, as $`2N \equiv 0 \pmod{2m}`$. The phase $`e^{2\pi i \nu s_0/(2m)}`$ is $`e^{-2\pi i\, \mathrm{Re}(z/7) N(\gamma)}`$, as $`\mathrm{Re}(z/7) = A_0'/(2m)`$, and the sum is $`\overline{\Theta(z/7)}`$.

So $`T_u = (\sqrt2/7^{1/4})(N/m)\, \overline{\Theta(z/7)}`$, and with the expansion, at every line,

```math
T_u = \frac{7^{1/4}}{\sqrt2}\, \frac N\pi\, E(\mathfrak b_u).
```

Summing against $`\Phi`$ gives $`L = \tfrac12 (\sqrt2/7^{1/4})(\pi/N)\, |\theta_\Phi(\tau)|^2`$, the claim. ∎

**Real characters.** Let $`D`$ be a fundamental discriminant with $`|D| = N`$, and $`\Phi = (D/\cdot)`$. As $`\Phi`$ is real and $`\iota(\beta)\iota(\bar\beta) = N\beta \bmod N`$, $`\Phi(\bar\beta/\beta) = (D/N\beta)`$, so $`E \otimes \Phi = E^{(D)}`$. At $`D \gt 0`$ the claim is

```math
L(E^{(D)}, 1) = \frac{\pi\, |\theta_D(\tau)|^2}{28^{1/4}\, D}, \qquad \theta_D(\tau) = \sum_k (D/k)\, e^{2\pi i k^2 \tau},
```

at every $`D`$ built from split primes. At $`D \equiv 1 \pmod 4`$ this is (176) and Theorem 3.2 of [Rodriguez Villegas and Yang](https://people.math.wisc.edu/~tonghaiyang/center.pdf), which needs $`d \equiv 1 \pmod 4`$. At $`D = 4d`$, $`d \equiv 3 \pmod 4`$, and at $`D = 8d'`$, it is new: the twists of 49a1 by $`-4`$, 8 and $`-8`$ times $`(\cdot/n)`$. At $`D \lt 0`$, $`\Phi`$ is odd and both sides vanish.

## Checks

[sqrt7conductors.py](../laws/sqrt7conductors.py), output in [sqrt7conductors.txt](../results/sqrt7conductors.txt):

- The line set against the lattice over a period of $`N\mathcal O_K`$, and the expansion, the Poisson sum and the per-line identity, at all 11,380 lines of 22 $`N`$, at both classes of $`b \bmod 4`$. Of those lines, 6,050 are mixed and 480 have an odd prime in $`\gcd(m, n')`$. The $`N`$ include $`2^3`$ to $`2^6`$, $`11^2`$, $`11^3`$, $`23^2`$, $`29^2`$, $`2^2 \cdot 11^2`$ and $`2024 = 2^3 \cdot 11 \cdot 23`$.
- The line against PARI at all 950 primitive $`\Phi`$ of 13 $`N`$, and the Hecke step at all. Both sides are 0 at 475: the 474 odd $`\Phi`$, where $`\theta_\Phi = 0`$, and one even $`\Phi`$ at $`N = 44`$.
- At $`\Phi = (D/\cdot)`$, against $`L(E^{(D)}, 1)`$ of PARI's twist of 49a1, at all 42 even $`D \lt 1600`$ built from split primes: 42 of 42, 10 of them with $`L = 0`$.

Controls, counted where they predict a different value: $`A_0 + 2m`$ for $`A_0`$ in the expansion, $`\Theta`$ for $`\overline\Theta`$ in the Poisson sum, $`\varepsilon = 1`$ in the per-line identity, $`\theta_{\bar\Phi}`$ for $`\theta_\Phi`$ against PARI, and $`-b`$ for $`b`$ at 2, which changes $`\tau`$ at $`2^4 \mid N`$. Each holds at none. At the 480 lines with an odd prime in $`\gcd(m, n')`$, the lattice of (176), $`m\mathbb Z + n'(x + \sqrt{-7})/2\, \mathbb Z`$, holds at none.

## Lean

[Sqrt7N.lean](../lean/ThetaLaws/Sqrt7N.lean) proves the membership of the lines and their parity at odd $`m`$, the norm $`N(\omega + r) = 4N^2c`$, that $`2N\mathbb Z + \beta_0\mathbb Z`$ is an ideal, and the phase mod $`2m`$ at $`m`$ odd and even. A counterexample shows that the phase at odd $`m`$ needs the parity of $`X`$. By `decide +kernel` it checks that the recipe for $`n'`$, $`m`$, $`v`$, $`A_0`$ and $`w`$ meets every hypothesis at every line of nine $`N`$, the 2-power ones included. It also checks that the line set is the lattice at five $`N`$, and that (176)'s lattice fails at $`N = 121`$, $`u = 12`$. The expansion and the weight are those of (176), proved in [Sqrt7.lean](../lean/ThetaLaws/Sqrt7.lean). [lean_sqrt7n.txt](../results/lean_sqrt7n.txt) has the axioms, the build time and the thirteen mutants.
