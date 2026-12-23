# Statistics of the twists

Notation is on [notation.md](notation.md), and $`E`$, $`g_\pm`$, $`c_\pm`$, $`I`$, $`s`$, $`k`$ and (254) on [inert-2.md](inert-2.md#ш-of-the-twists). What is checked and the scripts are on [status3.md](status3.md).

(254) gives the order of Ш at every imaginary twist of the five curves with $`L \ne 0`$. It is proved at $`d = 11`$, 19 and 43 and rests on (190) at 67 and 163. [inert_sha.py](../laws/inert_sha.py) computes it at every $`m`$ to $`10^7`$ at 11, $`10^6`$ at 19 and 163, $`2 \cdot 10^6`$ at 43 and $`5 \cdot 10^6`$ at 67. This page tests models of $`L`$-values and of Ш against these twists.

## Vanishing

- The share of twists with $`L = 0`$ rises with $`k`$: at $`d = 11`$ and $`m \le 10^7`$ it is 2.1%, 5.0%, 9.0% and 14.5% at $`k = 0`$ to 3. Where $`L \ne 0`$, $`\sqrt{dm}\, L/\Omega \ge 2^{1 + I + 2s}`$. In the model of [Conrey, Keating, Rubinstein and Snaith](https://arxiv.org/abs/math/0012043), $`L`$ vanishes where a continuous value falls below the least nonzero one, with chance about $`\sqrt{\ell}\, m^{-1/4}`$ up to a power of $`\log m`$. So each inert prime should multiply the share by $`\sqrt2`$, and each split prime with $`a_p`$ even by 2. Over the last decade of each range, the share over $`m^{-1/4}`$, against $`(I, s) = (1, 0)`$, with the model's $`\sqrt{\ell/4}`$ for the least nonzero value $`\ell = \max(c_\pm, 2^{1 + I + 2s})`$:

| $`d`$ | (2, 0) | (3, 0) | (4, 0) | (0, 1) | (1, 1) | (2, 1) | (0, 2) | (1, 2) | (0, 0) |
|---|---|---|---|---|---|---|---|---|---|
| model | 1.41 | 2.00 | 2.83 | 1.41 | 2.00 | 2.83 | 2.83 | 4.00 | 0.71, 1.41 |
| 11 | 1.47 | 1.98 | 2.56 | 1.63 | 2.29 | 3.08 | 3.57 | 4.40 | 0 |
| 19 | 1.29 | 1.78 | 2.10 | 1.62 | 2.04 | 2.75 | 2.88 | 3.40 | 0 |
| 43 | 1.93 | 2.33 | 2.75 | 2.62 | 2.77 | 3.61 | 4.44 | 5.20 | 2.01 |
| 67 | 1.83 | 2.33 | 2.98 | 2.01 | 2.81 | 3.85 | 4.60 | 5.12 | 0 |
| 163 | 1.94 | 2.11 | 2.98 | 2.37 | 2.45 | 3.52 | | | 1.75 |

- At $`I + s = 0`$ no twist vanishes at 11, 19 and 67, by the 2-Selmer group on [inert-2.md](inert-2.md#ш-of-the-twists). At 43 and 163 that group is $`(\mathbb Z/2)^2`$, $`\ell = 8`$, and the model gives $`\sqrt 2`$. Over the densities 1/2, 1/6 and 1/3 of the three kinds of primes, the model gives $`N(X) \sim c X^{3/4} (\log X)^b`$ zeros to $`X`$, with $`b = 3/8 + 1/\sqrt2 - 1/3 \approx 0.749`$. The count's local power is 1.323 to 1.328 from $`10^4`$ to $`10^7`$ at $`d = 11`$, so that power is not reached at this range.
- At 11 and 19 the model fits every cell within 26%. At 43, 67 and 163 all but one cell lie above it, by up to 85%. The base cell likely vanishes less there: at $`(1, 0)`$, $`\sqrt{\#Ш}`$ is even at about 0.6 of the rate of odd values at 43 and 67, and 0 is even.

## The size of Ш

- At odd $`m`$, [Radziwiłł and Soundararajan](https://arxiv.org/abs/1403.7067), Conjecture 1, predict $`\log(\#Ш/\sqrt m)`$ Gaussian with mean $`-(1/2 + (5/6)\log 2) \log\log m`$ and variance $`(1 + (7/6)(\log 2)^2) \log\log m`$, as the 2-division field has degree 6. For $`\log L`$, Keating and Snaith predict mean $`-\tfrac12 \log\log m`$ and variance $`\log\log m`$. Their Theorem 3 proves the upper bound in that law assuming BSD; with Burungale and Flach that bound holds here outright. At $`d = 11`$, from decade to decade up to $`10^7`$, the median of $`\log L`$ falls at −0.40, −0.54, −0.54 per unit of $`\log\log m`$, against $`-\tfrac12`$. The median of $`\log(\#Ш/\sqrt m)`$, with zeros as $`-\infty`$, falls at −0.70, −0.99, −1.04, against $`-1.078`$. Over the last decade at the other fields, the median of $`\log L`$ falls at −0.65, −0.47, −0.46 and −0.37 at 19, 43, 67 and 163, and that of $`\log(\#Ш/\sqrt m)`$ at −0.98, −1.14, −0.97 and −0.89.
- Where $`L \ne 0`$, the mean of $`\log L`$ falls at −1.12 to −0.98 instead, and its variance grows at 2.90 to 3.65, from the bottom of the range. Near 0, $`\pm\sqrt{\#Ш}`$ has a flat density, which is $`P(L \le \varepsilon) \propto \varepsilon^{1/2}`$, so the count at 0 is half the others. The least nonzero value sits about $`\tfrac12 \log m`$ below the center of $`\log L`$. The counts of $`\sqrt{\#Ш} = 0`$ to 4 over the count at 1, at $`d = 11`$ and odd $`m \ge 10^6`$:

| $`(I, s)`$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| (1, 0) | 0.57 | 1.00 | 0.92 | 1.03 | 0.86 |
| (2, 0) | 0.57 | 1.00 | 0.91 | 0.99 | 0.80 |
| (3, 0) | 0.63 | 1.00 | 1.02 | 0.94 | 0.84 |
| (0, 1) | 0.61 | 1.00 | 0.95 | 0.98 | 0.85 |
| (1, 1) | 0.68 | 1.00 | 1.05 | 0.93 | 0.88 |
| (0, 0) | 0.00 | 1.00 | 0.00 | 1.03 | 0.00 |
| flat | 0.50 | 1 | 1 | 1 | 1 |

- At $`I + s = 0`$ only odd values occur at 11, 19 and 67, and only even values at 43 and 163, and they stay flat.

## The power of 2

- Over all the twists at $`d = 11`$, Ш is odd at 57.8%, and at 54.6%, 49.8% and 48.2% where $`I + s = 1`$, 2 and 3. At $`I + s = 1`$ it is 51.7%, 61.4%, 63.8% and 57.2% at 19, 43, 67 and 163. Poonen and Rains predict 41.9% at even parity, and [Smith](https://arxiv.org/abs/2207.05143) proves it in the limit for the twists of a curve with no rational 2-torsion, with an error that decays like $`\exp(-c\sqrt{\log\log\log H})`$.
- At $`I + s = 0`$ at 43 and 163, $`Ш[2] = (\mathbb Z/2)^2`$ where $`L \ne 0`$, so $`Ш[2^\infty] = (\mathbb Z/2^a)^2`$ with $`a = v_2(\#Ш)/2`$. [Bhargava, Kane, Lenstra, Poonen and Rains](https://arxiv.org/abs/1304.3971), Theorem 3.11, give $`P(Ш[p^\infty] \cong G) \propto \#G/\#\mathrm{Sp}(G)`$ at rank 0. At $`G = (\mathbb Z/2^a)^2`$, $`\#\mathrm{Sp}(G) = \#\mathrm{SL}_2(\mathbb Z/2^a) = 6 \cdot 8^{a - 1}`$, so $`P(a + 1)/P(a) = 1/2`$. Over the last decade:

| $`d`$ | $`m`$ | $`a = 1`$ | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| 43 | $`10^6`$ to $`2 \cdot 10^6`$ | 14,261 | 7,070 | 3,466 | 1,671 | 652 | 179 |
| 163 | $`10^5`$ to $`10^6`$ | 10,181 | 5,025 | 2,481 | 1,190 | 589 | 229 |

- The ratios are 0.496, 0.490, 0.482, 0.390 and 0.275 at 43, and 0.494, 0.494, 0.480, 0.495 and 0.389 at 163. They fall where $`4^a`$ nears the size of Ш and rise with $`m`$: from $`10^5`$ to $`10^6`$ at 43, $`P(a \ge 4 \mid a \ge 3)`$ is 0.392, against 0.420 above. With the twists where $`L = 0`$ counted as $`g_- = 0`$, $`P(2^t \mid g_-)`$ over the cell at 43 is 0.497, 0.247, 0.123 and 0.066 at $`t = 1`$ to 4.
- (255) on [sha-inert.md](sha-inert.md#twists-in-the-cell) gives the first step: $`a = 1`$ exactly where an even number of primes of $`m`$ lie in $`\mathcal S_d`$. [inert-255.md](../proofs/inert-255.md) proves it, with $`L \ne 0`$ at every such twist.

## Odd primes

- The share of twists with $`p \mid \#Ш`$ does not depend on how $`p`$ splits in $`K`$, though Ш over $`K`$ is a module over $`\mathcal O_K`$. At $`m \le 10^6`$, with the splitting of $`p`$ in $`K`$:

| $`p`$ | $`d = 11`$ | 19 | 43 | 67 | 163 | Delaunay |
|---|---|---|---|---|---|---|
| 3 | 30.6%, split | 31.8%, inert | 32.5%, inert | 33.5%, inert | 34.2%, inert | 36.1% |
| 5 | 15.7%, split | 16.0%, split | 16.7%, inert | 17.9%, inert | 18.8%, inert | 20.7% |
| 7 | 9.4%, inert | 9.9%, split | 10.6%, inert | 11.6%, inert | 12.4%, inert | 14.5% |
| 13 | 3.1%, inert | 3.4%, inert | 3.9%, split | 4.9%, inert | 5.8%, inert | 7.7% |

- The share rises with $`d`$ at every $`p`$, split or inert. All five fields lie below Delaunay's $`1 - \prod_j (1 - p^{1 - 2j})`$ and rise toward it with $`m`$: at $`d = 11`$, 3 divides #Ш at 22.8% of the twists with $`m`$ below $`10^4`$ and 32.9% from $`3 \cdot 10^6`$ to $`10^7`$. [Shu](https://arxiv.org/abs/2504.21274) proves a unitary law at inert $`p`$ for the $`p`$-th twists of CM abelian varieties; for quadratic twists it would give 28.0% at 3, and $`d = 19`$ is at 32.1% from $`10^5`$ to $`10^6`$.
