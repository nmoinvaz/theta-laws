# The 4-part of Ш where 2 is inert

This law gives the Cassels–Tate pairing on the 2-Selmer group of the imaginary twists $`E^{(-m)}`$ of the curves of (190), where that group has rank 2, by one Frobenius condition at each prime of $`m`$. $`E`$, $`g_\pm`$, $`I`$, $`s`$ and (254) are on [inert-2.md](inert-2.md#ш-of-the-twists), and notation is on [notation.md](notation.md). The cell of (255) is the set of primes inert in $`L = \mathbb Q(E[2])`$, which split in $`K`$ with $`a_p`$ odd.

## Twists in the cell

At $`d = 43`$ and 163, at every fundamental $`-m`$ with $`I(m) + s(m) = 0`$, the 2-Selmer group of $`E^{(-m)}`$ is $`(\mathbb Z/2)^2`$, and $`\#Ш = 4 g_-(m)^2`$ by (254) where $`L \ne 0`$. Let

```math
\begin{aligned}
P_{43} &= y^{12} - 4y^{11} + 4y^{10} + 4y^9 + 4y^8 - 98y^7 + 320y^6 - 570y^5 + 662y^4 - 452y^3 + 270y^2 - 368y + 262 \\
P_{163} &= y^{12} - 20y^{10} + 196y^8 - 2224y^6 - 3312y^4 - 688y^2 + 400
\end{aligned}
```

and let $`\mathcal S_d`$ be the primes $`p`$ at which $`P_d`$ is a product of two irreducible sextics mod $`p`$. Then

```math
\text{(255)}\quad g_-(m) \equiv 1 + \#\{p \mid m : p \in \mathcal S_d\} \pmod 2
```

So $`Ш[2^\infty] = Ш[2] = (\mathbb Z/2)^2`$ where the count is even, and $`16 \mid \#Ш`$ or $`L(E^{(-m)}, 1) = 0`$ where it is odd. [inert-255.md](../proofs/inert-255.md) proves this without (190): the Cassels–Tate pairing on the 2-Selmer group is nondegenerate exactly where the count is even. (255) as stated, in $`g_-`$, rests on (190) at 43 and 163, which is checked only.

- So the pairing at every twist of the cell is one Frobenius condition at each prime of $`m`$, added over the primes, as Rédei's symbols give the 4-rank of a class group.
- $`L(E^{(-m)}, 1) \ne 0`$ wherever the count is even, about half of these twists, by [Burungale and Tian](https://arxiv.org/abs/2506.03465): a CM curve whose 2-primary Selmer group is finite has $`L(E, 1) \ne 0`$.
- $`P_d`$ defines $`F(\sqrt{\chi\beta})`$. $`L = \mathbb Q(E[2])`$ is the cubic field of discriminant $`-4d`$. $`\xi \in L^\times/L^{\times 2}`$ is the class of the first point that `ellrank` finds on $`E^{(-m_0)}`$, with $`m_0 = 11`$ at 43 and 43 at 163. One $`P_d`$ serves all four classes of the cell. $`F = L(\sqrt\xi)`$ is a sextic field of discriminant $`2^6 d^4`$, with class group of order 2 at 43 and 4 at 163. $`\beta`$ is in the 2-Selmer group of $`F`$ at $`\{2, 3, d\}`$, with square norm, and $`\chi`$ is 2 at 43 and $`-2`$ at 163. $`N_{F/L}(\chi\beta)`$ is a Selmer class other than $`\xi`$. $`F(\sqrt{\chi\beta})/F`$ is unramified outside 2 and the real places.
- A prime $`p`$ of the cell is inert in $`L`$, as its Frobenius is a 3-cycle. It splits into two primes of degree 3 in $`F`$, and these split or stay prime in $`F(\sqrt{\chi\beta})`$ together, so $`P_d`$ is a product of four cubics or of two sextics. $`\mathcal S_d`$ is half the primes of the cell: 15,886 of 31,779 at 43 and 8,348 of 16,820 at 163.
- [inert_cassels.py](../laws/inert_cassels.py) solves $`\beta`$ over $`\mathbb F_2`$ from $`g_-(p) \bmod 2`$ at the 797 and 800 primes $`p \equiv 3 \pmod 8`$ of the cell below $`10^5`$, among 7 and 8 products with square norm, where the symbols have rank 3. It then checks (255) at every twist with $`I + s = 0`$: all 58,767 with $`m \le 2 \cdot 10^6`$ at 43 and all 22,664 with $`m \le 10^6`$ at 163, held out apart from the fit. That includes composite $`m`$, $`m \equiv 7 \pmod 8`$, $`m = 4n`$ and the range above $`10^5`$. [inert_255_proof.py](../laws/inert_255_proof.py) checks the Cassels–Tate form at the same twists by `ellrank`, with no $`L`$-values: $`s = 2`$ exactly where the count is even.
- Controls: an $`\alpha`$ from `rnfisnorm` with $`N(\alpha)`$ the class of the second point gives Rédei's symbol right at only 405 of 797 primes at 43. That representative differs from $`N(\chi\beta)`$ by a square, and $`F(\sqrt\alpha)/F`$ is then ramified at 3. $`FK`$ is not Galois over $`K`$, as the polynomial of $`F`$ has two roots in $`FK`$. So $`F(\sqrt{\chi\beta})K`$ is not abelian over $`K`$, and $`\mathcal S_d`$ is no class of $`\pi_{\mathfrak p}`$ to any modulus: at $`k \le 6`$, every class of $`(a_p, \pm b) \bmod 2^k`$ holds both values. No symbol of the quartics $`G_d`$ of (64) decides it, as all 3-cycles are conjugate in $`S_4`$. Nor does $`\mathcal S_d`$ decide the open cell of (74) on [cm2.md](cm2.md), twists over $`K`$: at 43 and $`pq`$ below 30,000, $`U(\mathfrak n) \equiv 4 \pmod 8`$ at 152 of 274 $`\mathfrak n`$ where $`p`$ and $`q`$ together have an even count, and at 146 of 344 where it is odd.
- The next step, whether $`64 \mid \#Ш`$ where the count is odd, is no quadratic symbol of $`M = F(\sqrt{\chi\beta})`$ at its primes of degree 6. At the 1,341 primes of $`\mathcal S_{43}`$ in the cell below $`2 \cdot 10^5`$, the symbols of the $`S`$-units of $`M`$, $`S`$ the primes to 19, span at most 7 dimensions, and no sum of them with or without 1 gives $`v_2(g_-) \ge 2`$.
- [Smith](https://arxiv.org/abs/2207.05674) treats the higher Selmer groups of such twist families in general. No source found gives (255) or $`P_d`$.
