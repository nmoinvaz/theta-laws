# Proof: the L lines at every conductor, law (180)

The statement is on [families.md](../docs/families.md#1-l1-as-one-theta-square), and the notation is on [notation.md](../docs/notation.md). The proof of each line is that of its squarefree case: (19) and (181) on [composite-19.md](composite-19.md), (158) on [sqrt-2-lines.md](sqrt-2-lines.md), (177) on [inert-2-lines.md](inert-2-lines.md) and (178) on [gaussian-lines.md](gaussian-lines.md). The lines are cut by $`\gcd(u - 1, N)`$, as in (179) on [sqrt-7-conductors.md](sqrt-7-conductors.md), and a first coordinate $`A_0`$ replaces $`n'x`$.

Let $`K`$ be $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(\sqrt{-2})`$, $`\mathbb Q(i)`$ or $`\mathbb Q(\sqrt{-d})`$ with $`d = 11, 19, 43, 67, 163`$, and $`N`$ odd, prime to the discriminant, with every prime split in $`K`$. Take $`b`$ as in each law with $`N`$ for $`n`$, and $`\iota: \mathcal O_K \to \mathbb Z/N`$ the ring map with $`\sqrt{-D} \mapsto b`$; let $`q`$ be its kernel and $`\theta_N = \iota(\theta)`$ for $`\theta = \omega`$, $`\sqrt{-2}`$, $`i`$ or $`\sqrt{-d}`$. Let $`\Phi`$ be a primitive character of $`(\mathbb Z/N)^\times`$. The claim is each line of (19), (158), (177), (178) and (181) with $`N`$ for $`n`$ and $`\Phi`$ for $`\varphi`$; for (19), the first line at $`\Phi(w) \ne \omega^2`$, the third and the fourth.

**Lines.** For $`u \in (\mathbb Z/N)^\times`$ let $`n' = \gcd(u - 1, N)`$, $`m = N/n'`$, $`v = (u - 1)/n'`$, prime to $`m`$, and $`\bar v`$ its inverse mod $`m`$. Let $`\mathfrak b_u`$ be the $`\beta`$ with $`\iota(\bar\beta) = u\, \iota(\beta)`$.

- As every prime of $`N`$ splits, $`\mathfrak b_u`$ is the preimage of a line of $`\mathbb Z/N \times \mathbb Z/N`$. It has index $`N`$, its integers are $`m\mathbb Z`$, and the coordinates of $`\theta`$ in it fill $`n'\mathbb Z`$, as for (179).
- $`\beta = a + c\theta`$ lies in $`\mathfrak b_u`$ exactly when $`a(1 - u) \equiv cB \pmod N`$, $`B = u\theta_N - \bar\theta_N`$: $`b(1 + u)`$ over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$, $`uy - y^2`$ over $`\mathbb Q(\sqrt{-3})`$ with $`y = \omega_N`$. At $`c = n'`$ this reads $`A_0 v + B \equiv 0 \pmod m`$, that is $`v\, \iota(\gamma) \equiv \bar\theta_N - \theta_N \pmod m`$ for $`\gamma = A_0 + n'\theta`$.
- So $`\mathfrak b_u = m\mathbb Z + (A_0 + n'\theta)\mathbb Z`$, or $`m\mathbb Z + \tfrac{A_0 + n'\sqrt{-d}}2\mathbb Z`$ over the inert fields, with $`A_0`$ in the class of $`n'x`$ of the squarefree proof: $`d \mid A_0`$ and $`A_0`$ odd for (177), $`A_0`$ odd for (178), $`8 \mid A_0`$ for (158), and $`A_0 \equiv 2 \pmod 3`$ for (19) and (181). As $`m`$ is prime to that modulus, $`A_0`$ exists.
- Where $`\gcd(m, n') = 1`$, $`A_0`$ can be taken in $`n'\mathbb Z`$, and the lattice is that of the squarefree proof. Where $`p`$ divides both, $`u \equiv 1 \pmod p`$ gives $`A_0 v \equiv \bar\theta_N - \theta_N \not\equiv 0 \pmod p`$, so no $`A_0`$ in $`n'\mathbb Z`$ works.

The $`\beta`$ and the pairs $`(k, l)`$ that share a prime with $`N`$ cancel as for (179), as $`\Phi`$ is primitive.

**Expansion.** Each expansion of the squarefree proofs depends on $`\mathfrak b`$ only through $`z = \gamma/m`$ and the class of $`n'x`$, which now is that of $`A_0`$: $`a = mj + kA_0`$ in place of $`mj + kn'x`$. Over $`\mathbb Q(i)`$, $`\beta = (mj + kA_0) + kn'i`$ is primary exactly at $`k = 2k_1`$ and $`j \equiv 1 \pmod 4`$, as $`A_0`$ and $`n'`$ are odd and $`m \equiv n' \equiv 1 \pmod 4`$. Over $`\mathbb Q(\sqrt{-3})`$, $`n'\beta \equiv (Nj + kn'A_0) + k\omega \pmod{24}`$, the $`\beta`$ of a prime line with $`n'A_0 \equiv 2 \pmod 3`$ for $`x`$, and $`\eta = (-1)^{A_0} i`$. For (181), $`\beta = (mj + kA_0) + kn'\omega`$ is primary exactly at $`k`$ even and $`j \equiv 1 \pmod 6`$, of weight $`(-1)^{k/2}`$, and $`\mathrm{Re}\, z = (2A_0 - n')/(2m)`$.

**Poisson.** $`k \equiv ul \pmod N`$ exactly when $`n' \mid k - l`$ and $`l \equiv \bar v\, (k - l)/n' \pmod m`$: $`k - l \equiv (u - 1)l = n'vl`$. The squarefree proofs write this class with $`h \equiv (1 + u)/(1 - u)`$, and there $`-hn' \equiv 2\bar v + n' \pmod m`$. So $`2\bar v + n'`$ replaces $`-hn'`$ in every phase, which needs no inverse of $`1 - u`$. Multiplying the line condition by $`b`$, with $`b^2 \equiv -D`$ and $`u = 1 + n'v`$, gives the congruence that each phase step uses:

| Law | Squarefree | At every $`N`$, mod $`m`$ |
|---|---|---|
| (177) | $`x'b + h \equiv 0`$, $`x = dx'`$ | $`A_0'b \equiv 2\bar v + n'`$, $`A_0 = dA_0'`$ |
| (178) | $`xb + h \equiv 0`$ | $`A_0 b \equiv 2\bar v + n'`$ |
| (158) | $`xb + 2h \equiv 0`$ | $`A_0 b \equiv 2(2\bar v + n')`$ |
| (19), (181) | $`3h \equiv (1 - 2x)b`$ | $`(n' - 2A_0)b \equiv -3(2\bar v + n')`$ |

For (178): $`v(A_0 b - 2\bar v - n') \equiv b(A_0 v) - 2 - n'v \equiv -b^2(1 + u) - 2 - n'v = (1 + u) - 2 - n'v = 0`$, and $`v`$ is a unit mod $`m`$. The others are the same computation, with $`d`$ prime to $`m`$ for (177), and with $`b = 2y + 1`$, $`y^2 + y + 1 \equiv 0`$ for (19).

The phase steps then hold word for word with $`A_0`$ for $`n'x`$ and $`2\bar v + n'`$ for $`-hn'`$, and with $`N`$ for $`n`$ in the norms $`N(\gamma)`$. Each squarefree step proves its divisibility by $`m`$ from its congruence, and by 2 or 8 from parities that $`A_0`$ shares with $`n'x`$. Over $`\mathbb Q(\sqrt{-3})`$ the odd $`M`$ carry $`e^{-\pi i\, n'(n' - 2A_0)M^2/6} = (-1)^{A_0} i = \eta`$, as $`n' \equiv 1 \pmod 6`$. At (181), $`2A_0 - n'`$ replaces $`(2x - 1)n'`$, and the terms in $`N`$ differ from those in $`m`$ by $`(2A_0 - n')\, m(n' - 1)(ct^2 + M^2)`$, a multiple of $`6m`$, so the sign is $`(-1)^{t+M}`$ as before.

So each per-line identity of the squarefree proofs holds at every line, and summing against $`\Phi`$ gives each line. ∎

## Checks

[powerlines.py](../laws/powerlines.py), output in [powerlines.txt](../results/powerlines.txt):

- The line set against the lattice over a period of $`N\mathcal O_K`$, and the expansion, the Poisson sum and the per-line identity of each line, at every line of 29 pairs of field and $`N`$: 512 lines for (177) at $`d = 11`$ to 67, 788 for (178), 1,560 for the three sums of (158), 1,338 for (19) and 1,338 for (181). Of these, 720 have a prime in $`\gcd(m, n')`$. The $`N`$ include $`3^4`$, $`5^3`$, $`7^3`$, $`17^2`$, $`19^2`$ and $`637 = 7^2 \cdot 13`$.
- Each line against PARI at every primitive $`\Phi`$ of 17 such pairs, and the Hecke step at all: 48 values for (177), 960 for (178) over the four curves, 232 for (158), 480 for (19) and 1,152 for (181), the last at both classes of $`b`$ mod $`4N^2`$. Half have both sides 0. At the 60 $`\Phi`$ with $`\Phi(w) = \omega^2`$, $`\theta_\Phi(\tau) = 0`$.

Controls, counted where they predict a different value: those of the squarefree scripts ($`A_0`$ in the wrong class in the expansion, $`\Theta`$ for $`\overline\Theta`$ or the other line's theta in the Poisson sum, $`\Theta(4v) + A(v)`$ for $`S(v)`$ at (181), the other weight or $`1/u`$ in the per-line identity), and $`\theta_{\bar\Phi}`$ for $`\theta_\Phi`$ against PARI. Each holds at none. At the 720 lines with a prime in $`\gcd(m, n')`$, the squarefree lattice holds at none.

## Lean

[Powers.lean](../lean/ThetaLaws/Powers.lean) proves the membership of the lines, the four congruences of the table, and that the squarefree lattice fails where a prime divides $`m`$ and $`A_0`$. It derives the phase steps from those of [Inert2.lean](../lean/ThetaLaws/Inert2.lean), [Gaussian.lean](../lean/ThetaLaws/Gaussian.lean), [Sqrt2.lean](../lean/ThetaLaws/Sqrt2.lean) and [Composite19.lean](../lean/ThetaLaws/Composite19.lean) and [Hex181.lean](../lean/ThetaLaws/Hex181.lean) at $`n' = 1`$; the terms in $`N`$ differ from those in $`m`$ by $`A_0 m(n' - 1)(\dots)`$, a multiple of $`2m`$, or of $`8m`$ for (158). It proves the primary elements over $`\mathbb Q(i)`$ and of (181). By `decide +kernel` it checks that the recipe for $`n'`$, $`m`$, $`v`$, $`A_0`$ and $`\bar v`$ meets every hypothesis at every line of 19 $`(N, b)`$, and that the line set is the lattice at four $`N`$ and at the six lines of $`N = 49`$ with $`u \equiv 1 \pmod 7`$. [lean_powers.txt](../results/lean_powers.txt) has the axioms, the build time and nineteen mutants, each of which fails.
