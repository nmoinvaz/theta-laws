# The 4-part of Ш where 2 is inert

These laws give the Cassels–Tate pairing on the 2-Selmer group of the imaginary twists $`E^{(-m)}`$ of the curves of (190), where that group has rank 2, by one Frobenius condition at each prime of $`m`$. $`E`$, $`g_\pm`$, $`I`$, $`s`$ and (254) are on [inert-2.md](inert-2.md#ш-of-the-twists), and notation is on [notation.md](notation.md). The cell of (255) is the set of primes inert in $`L = \mathbb Q(E[2])`$, which split in $`K`$ with $`a_p`$ odd.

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

## Twists by one inert prime

Let $`q`$ be a prime inert in $`K`$, and take the fundamental $`-m`$ with $`m = qn`$ or $`4qn`$, $`d \nmid m`$, and every odd prime of $`n`$ in the cell. Then $`I(m) = 1`$ and $`s(m) = 0`$. The 2-Selmer group of $`E^{(-m)}`$ has one rank for all these $`m`$, 0 or 2 as $`q`$ varies. At the five pairs $`(d, q)`$ below it is $`(\mathbb Z/2)^2`$. Let $`\mathcal S_{d,q}`$ be the primes $`p`$ at which $`P_{d,q}`$ is a product of two irreducible sextics mod $`p`$:

```math
\begin{aligned}
P_{11,13} &= y^{12} - 6y^{11} - 3y^{10} + 70y^9 - 17y^8 - 418y^7 + 103y^6 + 1514y^5 + 2512y^4 - 8208y^3 - 13620y^2 + 18072y - 3964 \\
P_{19,13} &= y^{12} - 4y^{11} + 7y^{10} - 18y^9 + 33y^8 - 40y^7 + 81y^6 - 70y^5 + 42y^4 - 92y^3 + 68y^2 + 136y + 104 \\
P_{43,19} &= y^{12} - 4y^{11} + 21y^{10} - 54y^9 + 145y^8 - 252y^7 + 463y^6 - 512y^5 + 850y^4 - 404y^3 + 940y^2 - 48y + 472 \\
P_{67,11} &= y^{12} - 4y^{11} - 2y^{10} - 2y^9 + 9y^8 - 22y^7 + 174y^6 + 552y^5 + 561y^4 + 326y^3 - 46y^2 + 14y + 1 \\
P_{163,5} &= y^{12} - 2y^{11} - 24y^{10} - 2y^9 - 11y^8 + 44y^7 + 2240y^6 - 2668y^5 - 5527y^4 + 5906y^3 + 1586y^2 - 274y + 81
\end{aligned}
```

With $`\kappa = 0`$ at $`d = 163`$ and 1 at the other four:

```math
\text{(256)}\quad \mathrm{rank}\, E^{(-m)}(\mathbb Q) = 0 \text{ and } Ш[2^\infty] = (\mathbb Z/2)^2 \iff \#\{p \mid n : p \in \mathcal S_{d,q}\} \equiv 1 + \kappa \pmod 2
```

Elsewhere $`16 \mid \#Ш`$ or $`L(E^{(-m)}, 1) = 0`$.

- (256) is (255) with $`q`$ added to the places of the 2-Selmer group. As there, the left side says the pairing is nondegenerate. Its proof should carry over with $`S = \{2, d, q, \infty\}`$ and a base case in each of the eight classes of $`m`$ at 2 and of $`-n`$ at $`q`$. That is not done, and (256) is checked only.
- With (254), $`\#Ш = g_+(m)^2`$ where $`L \ne 0`$, as $`(-m/d) = 1`$ and $`c_+ = 4`$. So $`v_2(g_+(m)) = 1`$ exactly where the count is $`1 + \kappa`$ mod 2, and $`\sqrt{dm}\, L/\Omega = 4\,\#Ш`$ has 2-adic valuation 4 there and at least 6 elsewhere.
- The 2-Selmer group has rank 2 at the inert $`q`$ below 60 listed here, and rank 0 at the others: 13, 19, 29 and 41 at $`d = 11`$; 13, 31 and 53 at 19; 19 and 37 at 43; 11 and 41 at 67; 5, 11 and 23 at 163.
- $`P_{d,q}`$ defines a quadratic extension of a sextic field that holds $`L`$, as $`P_d`$ does. It was solved over $`\mathbb F_2`$ from `ellrank`'s $`s`$ at the twists with $`n`$ prime and $`m`$ below $`10^5`$, among the 2-Selmer group of that field at $`\{2, d, q\}`$.
- [inert_256.py](../laws/inert_256.py) checks (256) at every twist of each family with $`m \le 2 \cdot 10^6`$: all 6,597, 6,096, 3,619, 5,494 and 9,507 in the order of the list, 31,313 in all. One $`\kappa`$ serves all eight classes at 2 and $`q`$ at each pair. At $`m \le 10^4`$ it checks Ш against PARI's BSD quotient: $`v_2(\#Ш) = 2`$ where $`s = 2`$, and $`L = 0`$ or $`v_2(\#Ш) \ge 4`$ elsewhere.
- Controls: with the polynomial of another pair, or with $`P_d`$ of (255) at 43 and 163, the count gives $`s`$ at about half the twists.
- Open: why $`\kappa`$ is 0 at 163, and which $`q`$ give rank 2. [Barrera Salazar, Pacetti and Tornaría](https://arxiv.org/abs/2001.02263) show that many twists by primes share one 2-Selmer group; their pairing is not treated there. No source found gives (256).
