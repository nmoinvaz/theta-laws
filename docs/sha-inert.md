# The 4-part of Ш where 2 is inert

These laws give the 2-Selmer group of some families of imaginary twists $`E^{(-m)}`$ of the curves of (190), and the Cassels–Tate pairing on it where it has rank 2, by one Frobenius condition at each prime of $`m`$. $`E`$, $`g_\pm`$, $`I`$, $`s`$ and (254) are on [inert-2.md](inert-2.md#ш-of-the-twists), and notation is on [notation.md](notation.md). The cell of (255) is the set of primes inert in $`L = \mathbb Q(E[2])`$, which split in $`K`$ with $`a_p`$ odd.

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

So $`Ш[2^\infty] = Ш[2] = (\mathbb Z/2)^2`$ where the count is even, and $`16 \mid \#Ш`$ or $`L(E^{(-m)}, 1) = 0`$ where it is odd. [inert-255.md](../proofs/inert-255.md) proves this without (190): the Cassels–Tate pairing on the 2-Selmer group is nondegenerate exactly where the count is even. (255) as stated, in $`g_-`$, is proved at 43, where (190) is proved, and rests on (190) at 163, which is checked only.

- So the pairing at every twist of the cell is one Frobenius condition at each prime of $`m`$, added over the primes, as Rédei's symbols give the 4-rank of a class group.
- $`L(E^{(-m)}, 1) \ne 0`$ wherever the count is even, about half of these twists, by [Burungale and Tian](https://arxiv.org/abs/2506.03465): a CM curve whose 2-primary Selmer group is finite has $`L(E, 1) \ne 0`$.
- $`P_d`$ defines $`F(\sqrt{\chi\beta})`$. $`L = \mathbb Q(E[2])`$ is the cubic field of discriminant $`-4d`$. $`\xi \in L^\times/L^{\times 2}`$ is the class of the first point that `ellrank` finds on $`E^{(-m_0)}`$, with $`m_0 = 11`$ at 43 and 43 at 163. One $`P_d`$ serves all four classes of the cell. $`F = L(\sqrt\xi)`$ is a sextic field of discriminant $`2^6 d^4`$, with class group of order 2 at 43 and 4 at 163. $`\beta`$ is in the 2-Selmer group of $`F`$ at $`\{2, 3, d\}`$, with square norm, and $`\chi`$ is 2 at 43 and $`-2`$ at 163. $`N_{F/L}(\chi\beta)`$ is a Selmer class other than $`\xi`$. $`F(\sqrt{\chi\beta})/F`$ is unramified outside 2 and the real places.
- A prime $`p`$ of the cell is inert in $`L`$, as its Frobenius is a 3-cycle. It splits into two primes of degree 3 in $`F`$, and these split or stay prime in $`F(\sqrt{\chi\beta})`$ together, so $`P_d`$ is a product of four cubics or of two sextics. $`\mathcal S_d`$ is half the primes of the cell: 15,886 of 31,779 at 43 and 8,348 of 16,820 at 163.
- [inert_cassels.py](../laws/inert_cassels.py) solves $`\beta`$ over $`\mathbb F_2`$ from $`g_-(p) \bmod 2`$ at the 797 and 800 primes $`p \equiv 3 \pmod 8`$ of the cell below $`10^5`$, among 7 and 8 products with square norm, where the symbols have rank 3. It then checks (255) at every twist with $`I + s = 0`$: all 58,767 with $`m \le 2 \cdot 10^6`$ at 43 and all 22,664 with $`m \le 10^6`$ at 163, held out apart from the fit. That includes composite $`m`$, $`m \equiv 7 \pmod 8`$, $`m = 4n`$ and the range above $`10^5`$. [inert_255_proof.py](../laws/inert_255_proof.py) checks the Cassels–Tate form at the same twists by `ellrank`, with no $`L`$-values: $`s = 2`$ exactly where the count is even.
- Controls: an $`\alpha`$ from `rnfisnorm` with $`N(\alpha)`$ the class of the second point gives Rédei's symbol right at only 405 of 797 primes at 43. That representative differs from $`N(\chi\beta)`$ by a square, and $`F(\sqrt\alpha)/F`$ is then ramified at 3. $`FK`$ is not Galois over $`K`$, as the polynomial of $`F`$ has two roots in $`FK`$. So $`F(\sqrt{\chi\beta})K`$ is not abelian over $`K`$, and $`\mathcal S_d`$ is no class of $`\pi_{\mathfrak p}`$ to any modulus: at $`k \le 6`$, every class of $`(a_p, \pm b) \bmod 2^k`$ holds both values. No symbol of the quartics $`G_d`$ of (64) decides it, as all 3-cycles are conjugate in $`S_4`$. Nor does $`\mathcal S_d`$ decide the open cell of (74) on [cm2.md](cm2.md), twists over $`K`$: at 43 and $`pq`$ below 30,000, $`U(\mathfrak n) \equiv 4 \pmod 8`$ at 152 of 274 $`\mathfrak n`$ where $`p`$ and $`q`$ together have an even count, and at 146 of 344 where it is odd.
- The next step, whether $`64 \mid \#Ш`$ where the count is odd, is no quadratic symbol of $`M = F(\sqrt{\chi\beta})`$ at its primes of degree 6. At the 1,341 primes of $`\mathcal S_{43}`$ in the cell below $`2 \cdot 10^5`$, the symbols of the $`S`$-units of $`M`$, $`S`$ the primes to 19, span at most 7 dimensions, and no sum of them with or without 1 gives $`v_2(g_-) \ge 2`$.
- [Smith](https://arxiv.org/abs/2207.05674) treats the higher Selmer groups of such twist families in general. No source found gives (255) or $`P_d`$.

## Twists by one inert prime

Let $`q`$ be a prime inert in $`K`$, and take the fundamental $`-m`$ with $`m = qn`$ or $`4qn`$, $`d \nmid m`$, and every odd prime of $`n`$ in the cell. Then $`I(m) = 1`$ and $`s(m) = 0`$. Let $`q^*`$ be $`q`$ or $`4q`$, the $`m`$ with $`n = 1`$, and $`P_E`$ a generator of $`E(\mathbb Q) \cong \mathbb Z`$. The 2-Selmer group is the same at every $`m`$ of the family:

```math
\text{(257)}\quad \mathrm{Sel}_2(E^{(-m)}) \cong (\mathbb Z/2)^2 \text{ if } P_E \in 2E(\mathbb F_q), \text{ and } 0 \text{ otherwise}
```

Where it is $`(\mathbb Z/2)^2`$, let $`\mathcal S_{d,q}`$ be the primes at which a polynomial $`P_{d,q}`$ of degree 12 is a product of two irreducible sextics, and $`s`$ the rank of $`Ш[2]/2Ш[4]`$, as `ellrank` gives it:

```math
\text{(256)}\quad [s(m) = 2] \equiv [s(q^*) = 2] + \#\{p \mid n : p \in \mathcal S_{d,q}\} \pmod 2
```

Where $`s(m) = 2`$, $`E^{(-m)}(\mathbb Q)`$ has rank 0 and $`Ш[2^\infty] = (\mathbb Z/2)^2`$. Elsewhere $`16 \mid \#Ш`$ or $`L(E^{(-m)}, 1) = 0`$. At the first $`q`$ of each $`d`$:

```math
\begin{aligned}
P_{11,13} &= y^{12} - 6y^{11} - 3y^{10} + 70y^9 - 17y^8 - 418y^7 + 103y^6 + 1514y^5 + 2512y^4 - 8208y^3 - 13620y^2 + 18072y - 3964 \\
P_{19,13} &= y^{12} - 4y^{11} + 7y^{10} - 18y^9 + 33y^8 - 40y^7 + 81y^6 - 70y^5 + 42y^4 - 92y^3 + 68y^2 + 136y + 104 \\
P_{43,19} &= y^{12} - 4y^{11} + 21y^{10} - 54y^9 + 145y^8 - 252y^7 + 463y^6 - 512y^5 + 850y^4 - 404y^3 + 940y^2 - 48y + 472 \\
P_{67,11} &= y^{12} - 4y^{11} - 2y^{10} - 2y^9 + 9y^8 - 22y^7 + 174y^6 + 552y^5 + 561y^4 + 326y^3 - 46y^2 + 14y + 1 \\
P_{163,5} &= y^{12} - 2y^{11} - 24y^{10} - 2y^9 - 11y^8 + 44y^7 + 2240y^6 - 2668y^5 - 5527y^4 + 5906y^3 + 1586y^2 - 274y + 81
\end{aligned}
```

- (256) is proved in this form at these five pairs and at ten more, on [inert-256.md](../proofs/inert-256.md): the proof of (255) with $`q`$ in $`S`$, and a base case in each of the eight classes of $`m`$ at 2 and of $`-n`$ at $`q`$. The eight base cases give one bit at each pair, and it is $`[s(q^*) = 2]`$. It is 1 at these pairs but $`(163, 5)`$. At the ten more it is 0 at $`(11, 19)`$, $`(11, 29)`$, $`(43, 71)`$, $`(67, 41)`$, $`(67, 79)`$ and $`(163, 11)`$, and 1 at $`(19, 31)`$, $`(19, 53)`$, $`(43, 37)`$ and $`(163, 23)`$.
- With (254), $`\#Ш = g_+(m)^2`$ where $`L \ne 0`$, as $`(-m/d) = 1`$ and $`c_+ = 4`$. So $`v_2(g_+(m)) = 1`$ exactly where $`s(m) = 2`$, and $`\sqrt{dm}\, L/\Omega = 4\,\#Ш`$ has 2-adic valuation 4 there and at least 6 elsewhere. This form is proved where (254) is, at $`d = 11`$, 19, 43 and 67, and checked at 163.
- (257) is proved for every inert $`q`$ on [inert-257.md](../proofs/inert-257.md), by the comparison of Mazur and Rubin and Kramer's parity theorem: $`E^{(-m)}`$ is the twist of a base twist $`E_0`$ with $`\mathrm{Sel}_2(E_0) = \langle \xi_E \rangle`$ by a field ramified at $`q`$ and split at 2 and $`d`$, so the two Selmer groups differ at $`q`$ alone. With $`N = \mathbb Q(E[2], \tfrac12 P_E)`$, $`\mathrm{Gal}(N/\mathbb Q) \cong S_4`$, and the rank is 2 where $`\mathrm{Frob}_q`$ is a transposition and 0 where it is a 4-cycle. So on a set of inert $`q`$ of density one half, every twist of the family has rank 0 and $`Ш[2] = 0`$, and by Burungale and Tian and the BSD formula of Burungale and Flach, $`L(E^{(-m)}, 1) \ne 0`$ with $`\sqrt{dm}\, L/\Omega = 4\,\#Ш`$ and $`\#Ш`$ odd. [inert_257.py](../laws/inert_257.py) checks this at all 2,546 twists with $`m \le 20{,}000`$ of those families with $`q \le 60`$. [Zhai](https://arxiv.org/abs/1409.0231), Theorem 1.1, gives non-vanishing with a fixed 2-adic valuation for the twists, by products of primes inert in the cubic field, of a curve with $`L(E, 1) \ne 0`$; here $`E`$ has rank 1 and the twists are by $`-qn`$.
- [inert_257.py](../laws/inert_257.py) checks (257) by `ellrank` at all 1,713 inert $`q \le 5000`$ and at 848 twists with $`n`$ one or two primes and $`q \le 100`$. The rule with $`4E(\mathbb F_q)`$ fails at 46, 47, 44, 34 and 52 of the $`q`$.
- $`P_{d,q}`$ defines a quadratic extension of a sextic field $`L(\sqrt{\xi_1})`$, with $`\xi_1`$ a Selmer class. [inert_256_fit.py](../laws/inert_256_fit.py) solves for it over $`\mathbb F_2`$ from `ellrank`'s $`s`$ at the twists with $`n`$ prime and $`qn \le 3 \cdot 10^5`$. The solutions form a coset of 4 or 8 fields that split alike at every cell prime tested. The polynomials of the ten more pairs are in [inert_256_fit.txt](../results/inert_256_fit.txt).
- [inert_256_proof.py](../laws/inert_256_proof.py) checks (256) at every twist of each family with $`m \le 2 \cdot 10^6`$ at the five pairs, 31,313 in all, and with $`m \le 10^6`$ at the ten more, 12,669 in all. [inert_256.py](../laws/inert_256.py) checks Ш against PARI's BSD quotient at the 240 twists with $`m \le 10^4`$: $`v_2(\#Ш) = 2`$ where $`s = 2`$, and $`L = 0`$ or $`v_2(\#Ш) \ge 4`$ elsewhere.
- Controls: with the polynomial of another pair, or with $`P_d`$ of (255) at 43 and 163, the count gives $`s`$ at about half the twists.
- [inert-256.md](../proofs/inert-256.md) proves (256) in a form with one field for all $`q`$, at the 48 pairs with $`q \le 200`$ and $`P_E \in 2E(\mathbb F_q)`$, and checks it at all 21,876 twists with $`m \le 5 \cdot 10^5`$. With $`F = L(\sqrt{\xi_E})`$, $`\mathcal S_{d,q}`$ is the set of cell primes $`p`$ whose prime $`\mathfrak P_p`$ of degree 3 in $`F`$ is inert in $`F(\sqrt{\alpha_q})`$. [inert_256_q.py](../laws/inert_256_q.py) derives $`\alpha_q`$ from $`(d, q)`$ by the norm equation $`N_{F/L}(\alpha) \equiv \xi_2`$, $`\xi_2`$ a second Selmer class, and only the eight base cases use `ellrank`. $`\alpha_q = \pi_q u_q`$, with $`\pi_q`$ a generator of a prime of degree 2 of $`F`$ over $`q`$ and $`u_q`$ in the group $`F(\{2, d\}, 2)`$ of rank 7. With $`u_q`$ alone, with $`\alpha`$ of the next $`q`$, with the other solutions of the norm equation, or with $`\kappa + 1`$, the law fails at all 48 pairs.
- At every admissible $`\alpha`$ the eight $`\kappa_c(\alpha)`$ are an affine function of the class, proved in Step 8 of [inert-256.md](../proofs/inert-256.md) from the CM isogeny $`[\sqrt{-d}]`$, and the coefficient at $`q`$ is the parity of the valuation of $`\alpha`$ at the primes of degree 1 over $`q`$. So three base cases fix all eight ([inert_256_kappa.py](../laws/inert_256_kappa.py)).
- (256) holds at every inert $`q`$ with $`P_E \in 2E(\mathbb F_q)`$, with $`s`$ at three twists as data: an admissible $`\alpha_q`$ exists by [inert-h6.md](../proofs/inert-h6.md), as no Hilbert symbol obstructs it and $`L(\sqrt{\xi_E})`$ has class number 1. [inert-base.md](../proofs/inert-base.md) removes the data: $`\kappa(q)`$ is a sum of Hilbert symbols of $`\alpha_q`$ at 2, $`\infty`$ and $`q`$ and the bit $`[H \notin 2E(\mathbb F_q)]`$ of a half $`H`$ of $`P_E`$, proved in all three types at 2, and checked against `ellrank` at all 206 such $`q \le 1000`$ and at 512 random $`q`$ to $`10^6`$. [inert-kappa.md](../proofs/inert-kappa.md) evaluates it at all 166,358 such $`q \le 10^7`$ at $`d = 11`$: $`\kappa = 1`$ at 49.81% of them.
- Open: a rule for $`[s(q^*) = 2]`$ and for $`u_q`$. $`Ш^1_S = 0`$ for $`S = \{2, d, q, \infty\}`$ holds at every $`q`$, as a class trivial at $`q`$ is unramified there ([inert_sha1.py](../laws/inert_sha1.py)).
- [Barrera Salazar, Pacetti and Tornaría](https://arxiv.org/abs/2001.02263) show that many twists by primes share one 2-Selmer group; their pairing is not treated there. No source found gives (256) or (257).

## Twists by two inert primes

Let $`q_1 \ne q_2`$ be primes inert in $`K`$, and take the fundamental $`-m`$ with $`m = q_1 q_2 n`$ or $`4 q_1 q_2 n`$ and every prime of $`n`$ in the cell. Now $`-m`$ is a nonsquare at $`d`$. Let $`A^-`$ be the classes of $`W = H^1(G_{\{2,d\}}, E[2])`$ in the line of $`E`$ at 2 and the line of $`E^{(-1)}`$ at $`d`$, and $`a = \dim A^-`$: $`a = 0`$ at $`d = 11`$, 19, 67 and $`a = 2`$ at 43, 163. Let $`\varphi_q`$ send a class of $`A^-`$ to its class in $`H^1_{\mathrm{ur}}(\mathbb Q_q, E[2]) \cong \mathbb F_2`$, $`v = \dim \langle \varphi_{q_1}, \varphi_{q_2} \rangle`$, and, where $`v = 0`$, $`c = c(q_1, q_2)`$ the class at $`q_2`$ of a class of $`\mathrm{Sel}_2(E^{(q_1)})`$ outside $`A^-`$. Then the 2-Selmer group is one group for the whole family, and

```math
\text{(258)}\quad \dim \mathrm{Sel}_2(E^{(-m)}) = \begin{cases} a + 2 - 2c & v = 0 \\ a + 2 - 2v & v \gt 0 \end{cases}
```

Where the rank $`r`$ is 2 or 4, let $`M(-m)`$ be the matrix of the Cassels–Tate pairing on a basis of this group, and $`N_p`$ the matrix of the symbols at $`p`$ of [inert-259.md](../proofs/inert-259.md), one per pair of basis classes. Then

```math
\text{(259)}\quad s(m) = \mathrm{rank}\Bigl(M + \sum_{p \mid n} N'_p\Bigr)
```

with one alternating matrix $`M`$ for the pair and $`N'_p`$ the $`N_p`$ corrected by the characters $`(-1/p)`$, $`(2/p)`$, $`(q_1^*/p)`$, $`(q_2^*/p)`$.

- (258) is proved for every pair on [inert-258.md](../proofs/inert-258.md), by the comparison of Mazur and Rubin with $`T = \{q_1, q_2\}`$, and, at $`v = 0`$, by reciprocity, which gives $`c(q_1, q_2) = c(q_2, q_1)`$. At $`a = 2`$, $`\varphi_q(\xi_E) = 0`$ exactly where $`P_E \in 2E(\mathbb F_q)`$, so (257) enters. Rank 4 occurs at 43 and 163, first at the pairs $`(37, 113)`$ and $`(5, 233)`$.
- Where the rank is 0, every twist of the family has rank 0, $`L(E^{(-m)}, 1) \ne 0`$ by Burungale and Tian, and $`\#Ш`$ odd. [inert_258.py](../laws/inert_258.py) checks $`\sqrt{dm}\, L/\Omega = 8\,\#Ш`$ against PARI at all 748 twists with $`m \le 20{,}000`$ of those pairs with $`q_2 \le 60`$, and the control, $`L = 0`$ or $`\#Ш`$ even, at all 629 of the other pairs.
- [inert_258.py](../laws/inert_258.py) checks (258) by `ellrank` at 3,594 pairs at the five $`d`$ and at 3,234 twists with $`n \ne 1`$. With $`c`$ ignored, with $`v`$ computed on $`W`$, or with the line of $`E`$ at $`d`$, the law fails.
- (259) is proved within each of the 16 classes of $`m`$, the class of $`n`$ mod 8 and the signs $`(-n/q_1)`$, $`(-n/q_2)`$: $`M(-m) + \sum_{p \mid n} N_p`$ is constant on a class, by the proof of (255) for each entry. That one $`M`$ serves all 16 classes is proved at the 47 pairs: the CM isogeny $`[\sqrt{-d}]`$ carries the twist by $`D`$ to the twist by $`-dD`$ and makes each entry of $`M_c`$ affine in the class, and two of its coefficients are read from valuations of the symbols, so three classes fix the other thirteen. [inert_259.py](../laws/inert_259.py) and [inert_259_kappa.py](../laws/inert_259_kappa.py) check it at 14,749 twists, 12,024 of them in the thirteen predicted classes. At $`r = 2`$ it is the form of (256), with $`\mathcal S`$ cut out by a polynomial of degree 12. At $`r = 4`$ no set $`\mathcal S`$ serves: neither $`[s = 4]`$ nor $`s/2 \bmod 2`$ is a constant plus a count of primes, at all 10 pairs, and the distribution of $`s`$ is close to that of the rank of a random alternating $`4 \times 4`$ matrix.
- Open: a closed form for $`c(q_1, q_2)`$, and (259) holds at every pair, with three base matrices as data, as the $`\alpha_{ij}`$ exist by [inert-h6.md](../proofs/inert-h6.md). The vanishing of $`Ш^1_S`$ in the hypothesis H5 of [inert-259.md](../proofs/inert-259.md) holds at every pair, by [inert_sha1.py](../laws/inert_sha1.py).
- [Barrera Salazar, Pacetti and Tornaría](https://arxiv.org/abs/2001.02263) treat twists by primes inert in the cubic field, as in the cell. [Klagsbrun, Mazur and Rubin](https://arxiv.org/abs/1303.6507) model how the 2-Selmer rank moves as primes are added, as a Markov chain. No source found gives (258) to (262).

## Twists by $`k`$ inert primes

Let $`T = \{q_1, \dots, q_k\}`$ be primes inert in $`K`$, and take the fundamental $`-m`$ with $`m = q_1 \cdots q_k\, n`$ or $`4 q_1 \cdots q_k\, n`$ and every prime of $`n`$ in the cell. With $`s = (-1)^{k+1}`$, let $`A_s`$ be the classes of $`W`$ in the line of $`E`$ at 2 and the line of $`E^{(s)}`$ at $`d`$, so $`A_+ = \langle \xi_E \rangle`$ and $`A_- = A^-`$, and $`a = \dim A_s`$. Let $`\Phi`$ be the $`a \times k`$ matrix of the $`\varphi_q`$ on a basis of $`A_s`$, and $`C`$ the alternating $`k \times k`$ matrix of the symbols at $`T`$ of the classes ramified at $`T`$, defined on [inert-261.md](../proofs/inert-261.md); where $`\Phi = 0`$ it is the matrix of the symbols $`c(q_i, q_j)`$ of (258). Then the 2-Selmer group is one group for the whole family, and

```math
\text{(261)}\quad \dim \mathrm{Sel}_2(E^{(-m)}) = \mathrm{corank} \begin{pmatrix} 0 & \Phi \\ \Phi^{\mathsf T} & C \end{pmatrix} \equiv a + k \pmod 2
```

- (261) is proved for every $`k`$ and every $`T`$ on [inert-261.md](../proofs/inert-261.md), by the comparison of Mazur and Rubin with $`T`$, and reciprocity, which makes $`C`$ alternating. At $`k = 1`$ it is (257), at $`k = 2`$ (258). The twists by $`+m`$ follow the same law with $`-s`$ in place of $`s`$. Where $`\Phi \ne 0`$, an entry of $`C`$ can need a class ramified at two or three primes of $`T`$, so from $`k = 3`$ on $`C`$ is not a function of the symbols $`c(q_i, q_j)`$.
- Where the 2-Selmer group is 0, $`L(E^{(-m)}, 1) \ne 0`$ by Burungale and Tian, $`\#Ш`$ is odd, and $`\sqrt{dm}\, L/\Omega = 2^{k+1}\,\#Ш`$ by Burungale and Flach. [inert_261.py](../laws/inert_261.py) checks it against PARI's BSD quotient at all 579 such twists with $`k \le 4`$, $`q \le 200`$ and $`m \le 10^5`$, and the control, $`L = 0`$ or $`\#Ш`$ even, at all 213 twists of 2-Selmer rank 2.
- [inert_261.py](../laws/inert_261.py) checks (261) by `ellrank` at 49,324 sets of up to six primes at the five $`d`$, at 144,066 twists with $`n \ne 1`$, and at 14,619 twists by $`+m`$. With one entry of the matrix flipped, its diagonal set to 1, or (258) applied to two of the primes, the law fails.
Where the rank $`r`$ is at least 2, let $`M(-m)`$ be the matrix of the Cassels–Tate pairing on a basis of this group, $`N_p`$ the symbols of [inert-259.md](../proofs/inert-259.md), and $`c`$ the class of $`m`$: the class of $`n`$ mod 8 and the $`k`$ signs $`(-n/q_t)`$, with coordinates $`x \in \mathbb F_2^{k+2}`$. Then $`M_c = M(-m) + \sum_{p \mid n} N_p`$ depends on $`c`$ only, and

```math
\text{(262)}\quad s(m) = \mathrm{rank}\Bigl(M_c + \sum_{p \mid n} N_p\Bigr), \qquad M_c(i, j) = A + b_1 x_1 + b_2 x_2 + \sum_{t=1}^k a_{q_t} x_{2+t}
```

- (262) is proved at $`k = 3`$ on [inert-262.md](../proofs/inert-262.md), and in the same form at every $`k`$, with an element $`\alpha`$ of $`F_\xi(S, 2)`$ of norm $`\xi'`$ for each entry: within a class by the proof of (255), and across the classes by the CM isogeny. The $`a_{q_t}`$ are parities of valuations of $`\alpha`$ at $`q_t`$, and where $`\xi`$ is trivial at 2, $`b_2`$ is the parity of its valuation at 2; for a basis of any type, it is one Hilbert symbol of $`\alpha`$ at 2 ([inert-local2.md](../proofs/inert-local2.md)). So three base matrices fix all $`2^{k+2}`$ classes.
- The element $`\alpha`$ exists at every set, for a basis of each plane with $`\xi`$ trivial at 2, so only $`A`$ and $`b_1`$ remain data. By Kummer theory and Poitou–Tate, with the class group of $`L`$ trivial, $`\alpha`$ exists exactly where the Hilbert symbols $`(\xi, \xi')_w`$ are 1 at the places over $`S`$, and for two Selmer classes they are 1 except at the two places over $`d`$, where both are $`-1`$ if both classes are nonzero at $`d`$ ([inert-h6.md](../proofs/inert-h6.md)). [inert_h6.py](../laws/inert_h6.py) checks the criterion at 663 sets, 6,834 ordered pairs of classes.
- [inert_262.py](../laws/inert_262.py) checks it at 219 sets of three primes, 204 of them all the sets with $`q_t \le 60`$ and $`r \ge 2`$, at 108,691 twists, and at 34 sets of four primes at 64,753 twists. The three base matrices predict the other classes at 98,452 and 61,602 twists, with no failure, and with one base matrix flipped the law fails.
- Where $`s = r`$, the twist has rank 0, $`Ш[2^\infty] \cong (\mathbb Z/2)^r`$, $`L \ne 0`$ by Burungale and Tian, and $`v_2(\sqrt{dm}\, L/\Omega) = k + 1 + r`$ exactly. Where $`s \lt r`$, $`L = 0`$ or $`v_2 \ge k + 1 + 2r - s`$. [inert_262.py](../laws/inert_262.py) checks both against PARI's BSD quotient at 408 twists at $`k = 3`$, 193 with $`s = r`$, and at 7 at $`k = 4`$.
- Open: a closed form for $`C`$ and for $`\alpha`$; $`A`$ and $`b_1`$ from local data.

## Twists by $`-8n`$

Take $`-m = -8n`$ with every prime of $`n`$ in the cell. Then 2 is already a place of the Selmer conditions, and $`-8n`$ is a square at $`d`$, as $`(2/d) = -1`$:

```math
\text{(260)}\quad \mathrm{Sel}_2(E^{(-8n)}) \cong (\mathbb Z/2)^2 \text{ at } d = 19, \text{ and } 0 \text{ at } d = 11, 43, 67, 163
```

- (260) is proved for every $`n`$ on [inert-260.md](../proofs/inert-260.md), from the local images at 2 and $`d`$ alone. [inert_260.py](../laws/inert_260.py) checks it by `ellrank` at all 3,963 twists with $`m \le 10^5`$.
- So at $`d = 11`$, 43, 67 and 163 every $`E^{(-8n)}`$ has rank 0, $`L \ne 0`$ by Burungale and Tian, and $`\#Ш`$ odd. The script checks $`\sqrt{dm}\, L/\Omega = 4\,\#Ш`$ against PARI at all 697 twists with $`m \le 20{,}000`$, and at $`d = 19`$ the control, $`L = 0`$ or $`\#Ш`$ even, at all 207.
- At $`d = 19`$ the 4-part follows (259) with $`S = \{2, d\}`$ and the four classes of $`n`$ mod 8: $`[s = 2] \equiv \#\{p \mid n : p \in \mathcal S\}`$, checked at all 909 twists with $`m \le 10^5`$.
