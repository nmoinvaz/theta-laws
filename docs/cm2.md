# Every CM curve over Q, continued

Notation is on [notation.md](notation.md), and the setting on [cm.md](cm.md): $`K = \mathbb Q(\sqrt{-d})`$, $`E`$, $`f`$ and $`g`$, $`U(p)`$ of (53) and $`W(p)`$ of (58), and $`L`$, $`\sigma`$, $`\mathfrak P`$ and the spin of (65). What is checked, the controls and the scripts are on [status.md](status.md).

(72)–(74) carry (54), (58) and (64) to twists by products of primes.

## Products of primes

Let $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$, with $`\mathfrak p_i`$ a prime of $`K`$ over $`p_i`$, for distinct primes $`p_i \nmid 2d`$ split in $`K`$. Let $`\lambda_i`$ be the generator of $`\mathfrak p_i`$ with $`(\lambda_i/\sqrt{-d}) = 1`$, which is $`\pi_{\mathfrak p_i}`$ of (58), and $`\pi_{\mathfrak n} = \prod_i \lambda_i`$. With $`(\cdot/\mathfrak n) = \prod_i (\cdot/\mathfrak p_i)`$, where an odd number of the $`p_i`$ are $`\equiv 3 \pmod 4`$, $`\varphi((\beta)) = (\beta/\mathfrak n)\, \beta`$ is a Hecke character of conductor $`\mathfrak n`$. Where an even number are, $`\varphi((\beta)) = (\beta/\sqrt{-d})(\beta/\mathfrak n)\, \beta`$ is one of conductor $`\sqrt{-d}\, \mathfrak n`$. In the two cases let

```math
U(\mathfrak n) = \frac{N(\mathfrak n)^{1/4}\, |L(\varphi, 1)|}{\pi\, |\eta(z_d)|^2}, \qquad W(\mathfrak n) = \frac{(d\, N(\mathfrak n))^{1/4}\, |L(\varphi, 1)|}{\pi\, |\eta(z_d)|^2}
```

At one prime they are $`U(p)`$ and $`W(p)`$. Both are integers at every $`\mathfrak n`$ computed. Let $`n`$ be the number of $`p_i`$ mod which $`f`$ has three roots.

## Roots and spins at products of primes

With $`\mathfrak n`$, $`n`$, $`U(\mathfrak n)`$ and $`W(\mathfrak n)`$ as above, at $`d = 11, 19, 67`$,

```math
\begin{aligned}
&\text{(72)}\quad v_2(U(\mathfrak n)) \ge 1 + n, \qquad U(\mathfrak n) \equiv 2 \pmod 4 \iff n = 0 \\
&\text{(73)}\quad v_2(W(\mathfrak n)) \ge 2 + n, \qquad W(\mathfrak n) \equiv 4 \pmod 8 \iff n = 0 \text{ and } \pi_{\mathfrak n}^3 \equiv -1 \pmod 4
\end{aligned}
```

At $`d = 43`$ and 163, let $`g`$ of (64) have no root mod exactly one $`p_i`$ and one root mod the others. Then $`U(\mathfrak n) \equiv 4 \pmod 8`$, and $`W(\mathfrak n) \equiv 8 \pmod{16}`$ where $`\pi_{\mathfrak n}^3 \equiv 1 \pmod 4`$. Let $`g`$ instead have no root mod two or more $`p_i`$, or four mod one. Then

```math
\text{(74)}\quad 8 \mid U(\mathfrak n), \qquad 16 \mid W(\mathfrak n)
```

and $`16 \mid W(\mathfrak n)`$ also wherever $`\pi_{\mathfrak n}^3 \equiv -1`$. At every $`\mathfrak n`$, $`4 \mid U`$ and $`8 \mid W`$.

- At one prime these are (54), (58) and (64). At 11, 19, 67 each three-root prime adds a power of 2. At 43 and 163 a second prime where $`g`$ has no root adds one, and a prime where it has one root adds none. So at 11, 19, 67, $`L(\varphi, 1) \ne 0`$ wherever $`f`$ has no root mod any $`p_i`$, with $`\pi_{\mathfrak n}^3 \equiv -1`$ at even $`\mathfrak n`$: at $`(2/3)^k`$ of the odd $`\mathfrak n`$ over $`k`$ primes, and half that of the even.
- Below $`p_1p_2 < 100{,}000`$, at both $`\mathfrak p_1\mathfrak p_2`$ and $`\mathfrak p_1\bar{\mathfrak p}_2`$, and $`p_1p_2p_3 < 300{,}000`$: (72) at all 3,680, 6,038 and 3,280 $`\mathfrak n`$ at 11, 19, 67, of which 658, 1,744 and 446 are over three primes. $`n = 0`$ at 2,109, 3,435 and 1,882. (73) at all 3,657, 6,063 and 3,287, with $`W \equiv 4 \pmod 8`$ at 1,052, 1,738 and 973.
- (74) at 43 and 163: $`U \equiv 4 \pmod 8`$ at all 1,382 and 380 $`\mathfrak n`$ of the first kind, $`8 \mid U`$ at all 499 and 82 of the second. $`W \equiv 8 \pmod{16}`$ at all 682 and 182, $`16 \mid W`$ at all 2,424 and 724.
- Controls: the cubic of the next field, 11 → 19 → 67 → 11, decides $`U \equiv 2 \pmod 4`$ at 1,909, 3,311 and 1,713 $`\mathfrak n`$, and $`W \equiv 4 \pmod 8`$ at 2,740, 4,683 and 2,481. $`\pi_{\mathfrak n}^3 \equiv 1`$ for $`-1`$ holds at 1,580, 2,609 and 1,388. The quartic of the other field, 43 ↔ 163, gives $`U \equiv 4 \pmod 8`$ at 469 of 780 and 179 of 305, and $`W \equiv 8 \pmod{16}`$ at 206 of 366 and 87 of 161.
- Open: at 43 and 163, $`g`$ with one root mod every $`p_i`$, where the symbols $`(\lambda_i/\mathfrak p_j)`$ decide nothing.

- (72)–(74) came from asking what the laws at one prime become at two. [Cai, Li and Zhai](https://arxiv.org/abs/1712.01271) find $`v_2 = r - 1`$ for twists over $`\mathbb Q`$ by products of $`r`$ primes from a set. Here the twists are over $`K`$, and only the three-root primes add a power of 2. No source found gives (72)–(74).
