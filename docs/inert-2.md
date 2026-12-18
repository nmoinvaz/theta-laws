# Q(√−d) where 2 is inert

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status2.md](status2.md).

(177) carries (176) to the five fields of class number 1 where 2 is inert: $`L(1)`$ of the curve of conductor $`d^2`$, twisted by any ring class character of conductor $`n`$ with $`n`$ odd and built from split primes, is $`|\vartheta|^2`$ at one CM point, with the weights $`(-4/k)`$ of the fourth line of (19).

Let $`d = 11`$, 19, 43, 67 or 163 and $`K = \mathbb Q(\sqrt{-d})`$, so $`d \equiv 3 \pmod 8`$ and 2 is inert in $`K`$. $`E`$ is the curve of conductor $`d^2`$ with complex multiplication by $`\mathcal O_K`$:

| $`d`$ | $`E`$ |
|---|---|
| 11 | $`y^2 + y = x^3 - x^2 - 7x + 10`$ |
| 19 | $`y^2 + y = x^3 - 38x + 90`$ |
| 43 | $`y^2 + y = x^3 - 860x + 9707`$ |
| 67 | $`y^2 + y = x^3 - 7370x + 243528`$ |
| 163 | $`y^2 + y = x^3 - 2174420x + 1234136692`$ |

Its Hecke character is $`\varepsilon(\beta)\, \beta`$ with $`\varepsilon((a + c\sqrt{-d})/2) = (2a/d)`$. Let $`n`$ be odd and squarefree with every prime split in $`K`$, $`b^2 \equiv -d \pmod{4n^2}`$, $`\tau = (b + \sqrt{-d})/(16n^2)`$ and $`q = \prod_{p \mid n} q_p`$ with $`\sqrt{-d} \equiv b \pmod{q_p}`$. For a character $`\varphi`$ of $`(\mathbb Z/n)^\times`$ nontrivial at each prime of $`n`$, let $`L(E \otimes \varphi, s) = \tfrac12 \sum_\beta \varepsilon(\beta)\, \varphi(\bar\beta/\beta \bmod q)\, \beta\, N\beta^{-s}`$ over $`\beta \in \mathcal O_K`$ prime to $`n`$. Then:

```math
\text{(177)}\quad L(E \otimes \varphi, 1) = \frac{\pi\, |\vartheta_\varphi(\tau)|^2}{d^{1/4}\, n}, \qquad \vartheta_\varphi(\tau) = \sum_{k \in \mathbb Z} (-4/k)\, \varphi(k)\, e^{2\pi i k^2 \tau}
```

- At even $`\varphi`$ both sides vanish. At $`\varphi = (\cdot/n)`$, $`L(E \otimes \varphi, 1) = L(E^{(n^*)}, 1)`$ with $`n^* = (-1/n)\, n`$, so (177) gives $`L(E^{(-n)}, 1)`$ at $`n \equiv 3 \pmod 4`$.
- By (180) on [families.md](families.md#1-l1-as-one-theta-square), (177) holds at every odd conductor $`N`$ built from split primes, prime powers included, for $`\Phi`$ primitive mod $`N`$.
- The proof is that of (176), line by line ([inert-2-lines.md](../proofs/inert-2-lines.md)). Where 2 splits, the dual lattice of the Poisson step is an ideal of norm $`2n`$. Here there is none, and the weights $`(-4/k)`$ restrict $`k`$ to odd values. That makes the dual lattice the ideal of norm $`n`$ over $`(b + \sqrt{-d})/2`$, and gives the sign $`(-1)^t`$ that the phase needs mod 2.
- With weight 1, as in (176), $`\pi\, |\theta_\varphi(\tau)|^2/(d^{1/4} n)`$ matches $`L(E \otimes \varphi, 1)`$ at no character. At $`\tau = (b + \sqrt{-d})/(2n^2)`$ the Poisson sum of $`\theta_\varphi`$ runs over a lattice of discriminant $`-4d`$, of class number 3, whose theta series has a cusp form part.
- The constant is $`d^{1/4}`$, as $`28^{1/4}`$ is in (176) and $`12^{1/4}`$ in the fourth line of (19).
- [Rodriguez Villegas and Yang](https://people.math.wisc.edu/~tonghaiyang/center.pdf) need every prime over 2 split, so their Theorem 3.2 stops at $`d = 7`$. [Hopkins](https://arxiv.org/abs/1005.1240) writes $`L(E^{(-N)}, 1)`$ at a split prime $`N \equiv 3 \pmod 4`$, the case $`\varphi = (\cdot/N)`$, as a sum over split-CM points in genus 2. No source found gives (177).
