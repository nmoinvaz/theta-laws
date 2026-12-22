# A finite graph

Notation is on [notation.md](notation.md), and $`e`$, the lattices of index $`n`$ and (209) and (210) are on [pairs.md](pairs.md#every-n). Status and controls are on [status3.md](status3.md).

(209) and (210) count the lattices of index $`n`$ by the value of $`e`$, and find weight-2 forms. (211) says why: $`e`$ is a function on a finite graph whose edges are the $`p`$-isogenies, and the lattices of index $`n`$ reach its vertices as Eichler's Brandt matrices count ideals.

## The law

Let $`e(L)`$ be the transform of (202) at the lattice $`L`$, that is $`e(L) - e(L_0)`$ of (209) plus $`e(L_0)`$. The cyclic lattices of index $`p^k`$ are the vertices at depth $`k`$ of the $`p`$-isogeny tree, with root $`\mathbb Z^2`$, and $`L \supset L'`$ of index $`p`$ is an edge $`L \sim L'`$. With one sign $`s = \pm 1`$ at each depth:

```math
\text{(211)}\quad \{\, s\, e(L') : L' \sim L \,\} = B(p)_{s\, e(L)} \quad \text{as multisets, at every vertex } L
```

for one matrix $`B(p)`$ over the values of $`e`$, with rows summing to $`p + 1`$. The value at a vertex fixes the values at its $`p`$ children and its parent together.

Across primes: at $`n = pq`$, the values at the $`q + 1`$ lattices $`L \cap L_q`$ inside one $`L`$ of index $`p`$ are the row of $`B(q)`$ at $`e(L)`$, up to a sign at each $`n`$. The $`B(p)`$ commute, and their eigenvalues are $`p + 1`$ and Hecke eigenvalues $`a_p`$ of weight-2 newforms:

| Field | Values of $`e`$ | $`B(p)`$ | Eigenvalues besides $`p + 1`$ |
|---|---|---|---|
| $`\mathbb Q(\sqrt{-3})`$, odd $`\psi`$ | $`-1, 0, 1`$ | $`\frac{p + 1 - a}{3} J + a I`$ | $`a = a_p(f_{27a})`$, twice |
| $`\mathbb Q(i)`$, both $`\psi`$ | $`-1, 0, 1`$ | rows $`(\alpha, \beta, \gamma)`$, $`(\frac{\beta}{2}, \delta, \frac{\beta}{2})`$, $`(\gamma, \beta, \alpha)`$ | $`\mu = a_p(f_{64a})`$, $`\lambda = \pm a_p(g_{-4})`$ |
| $`\mathbb Q(\sqrt{-2})`$, all six lines | $`-2, 0, 2`$ | the same | $`\mu = a_p(f_{64a})`$, $`\lambda = \pm a_p(g_{-8})`$ |
| $`d = 7`$ | $`-1, 1`$ | rows $`(\frac{p + 1 + \lambda}{2}, \frac{p + 1 - \lambda}{2})`$ and its reverse | $`\lambda = \pm a_p(f_{49a})`$ |
| The inert $`d`$ | $`\pm\varphi_d(j)`$ | the supersingular graph mod $`d`$ with the sign of $`e`$, the $`j`$ of one value together | $`a_p`$ at level $`d`$, and at level $`d^2`$ |

Over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$:

```math
\delta = \frac{p + 1 + \mu}{2}, \qquad \beta = \frac{p + 1 - \mu}{2}, \qquad \alpha, \gamma = \frac{p + 1 + \mu \pm 2\lambda}{4}
```

$`J`$ is the all-ones matrix. $`g_{-4}`$ and $`g_{-8}`$ are the rational newforms of level 256 with CM by $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$, with $`a_5 = 4`$ and $`a_3 = 2`$. At $`p = 5`$ over $`\mathbb Q(i)`$ the rows are $`(0, 2, 4)`$, $`(1, 4, 1)`$ and $`(4, 2, 0)`$; at $`p = 7`$ over $`\mathbb Q(\sqrt{-3})`$, $`(2, 3, 3)`$, $`(3, 2, 3)`$ and $`(3, 3, 2)`$.

Where $`e(L_0) \ne 0`$, the values of $`e`$ are an eigenvector of every $`B(n)`$, and the sum over the lattices of index $`n`$ fixes the sign of its eigenvalue:

```math
\sum_{[\mathbb Z^2 : L] = n} e(L) = a_n(g)\, e(L_0), \qquad g = f_{27a},\ g_{-4},\ g_{-8},\ f_{49a}
```

at even $`\psi`$ over $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(i)`$, on the $`\theta`$ line at odd $`b`$ over $`\mathbb Q(\sqrt{-2})`$, and at $`d = 7`$. Elsewhere $`e(L_0) = 0`$ and the sum is 0. With (210), $`N_0(n) - N_{v}(n) = a_n(g)`$ for the largest $`v`$ over $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$ and at $`d = 7`$, where (211) alone gives $`\pm a_n(g)`$.

## What it gives

- With the signs, $`e(pL') = e(L')`$, so $`\mathbb Z^2`$ and $`p\mathbb Z^2`$ are one vertex. The lattices of index $`p^k`$ then reach the vertices as $`T_{p^k}`$, through $`B(p^k) = B(p) B(p^{k-1}) - p B(p^{k-2})`$. The count of lattices of index $`n`$ at each value is a row of $`B(n)`$, a coefficient of a Brandt series: that is (210), and the sum of squares is (209).
- The rows are reversible, with weights 1, 1, 1 over $`\mathbb Q(\sqrt{-3})`$, 1, 2, 1 over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$, and 1, 1 at $`d = 7`$. Brandt matrices are reversible in the same way, with weights the inverse unit counts. At $`d = 11`$ the weights are 1, 3, 1 on $`-2, 0, 2`$: those of $`j = 1728`$ at 0, and of $`j = 0`$ split in two by the sign of $`e`$.
- At the inert $`d`$, (211) refines (204) by the sign, and (207) gives $`e`$ from $`(E_L, \omega_L)`$. At $`d = 11`$ and 19 the eigenvalue on the vector odd in the value is $`\pm u`$, $`4p = u^2 + dt^2`$, that of the CM form of level $`d^2`$. At $`d = 43`$ the odd vectors are two, with $`\pm u`$ and a second eigenvalue. Over $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$, where (204) and (207) have no analog, (211) is the reading by classes.
- The graph alone does not fix the sign of $`\lambda`$: $`s \to -s`$ at depth 1 turns $`B(p)`$ into $`N B(p)`$, with $`N`$ the map $`v \mapsto -v`$, and changes $`\lambda`$ alone. The sum over the lattices of index $`n`$ fixes it.
- Over $`\mathbb Q(\sqrt{-3})`$, $`e(L_0) = \frac23`$, and over $`\mathbb Q(i)`$, $`e(L_0) = \chi_8(n)`$, so there the sum is $`a_n(g_{-4} \otimes \chi_8)`$. $`e(L) - e(L_0)`$ then has the sign of $`-\chi_8(n)`$, and the signed level sets of (210) are forms, with the Eisenstein series $`\chi_8(n)\, \sigma_1(n)`$ that the basis of (210) lacks. On the $`\theta`$ line over $`\mathbb Q(\sqrt{-2})`$, $`e(L_0)`$ at a prime $`p`$ is 2 at $`p \equiv 3 \bmod 8`$ and at $`p = x^2 + 32y^2`$, else $`-2`$. No character of $`p`$ gives that, and the signed level sets fit no form there. (212) on [ramified.md](ramified.md) explains $`e(L_0)`$ in all three fields: the subgroup of $`L_0`$ is $`\ker\lambda`$, so $`e(L_0)`$ is read at $`\lambda`$ itself, and over $`\mathbb Q(\sqrt{-2})`$ it is $`-2`$ exactly when $`\lambda = x + y\sqrt{-2}`$ has $`y \equiv 2 \bmod 4`$.
- Over $`\mathbb Q(\sqrt{-3})`$ at even $`\psi`$, $`e = \frac{2}{3} - e_{\mathrm{odd}}^2`$ at each lattice: the classes 1 and $`-1`$ of the odd graph become one. Over $`\mathbb Q(i)`$ the two parities give the graph of the table, with $`\lambda`$ of either sign. Over $`\mathbb Q(\sqrt{-2})`$ the $`\theta`$ line and the five $`\vartheta`$ settings give the same graph up to $`N`$.
- Over $`\mathbb Q(\sqrt{-3})`$, $`B(n)_{00} = r_Q(n)/6`$ at all 313 $`n \lt 3000`$ built from split primes, with $`Q(\alpha, \beta) = N\alpha + 9 N\beta`$ on $`\mathbb Z[\omega]^2`$. $`Q`$ is the norm form of $`\mathbb Z[\omega] + 3j\mathbb Z[\omega]`$ in the quaternions $`(-3, -1)`$, ramified at 3 and $`\infty`$, and 6 is its number of units. Five other sums of two binary forms of discriminant $`-3s^2`$ fit as well, since the space at these $`n`$ has dimension 2. Over $`\mathbb Q(\sqrt{-3})`$ the classes are those of (212), on [ramified.md](ramified.md): the endomorphisms of the supersingular curve in characteristic 3, mod 3. Over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$, (212) reads $`e`$ itself, sign included, from the classes mod $`\mathfrak P^7`$ and $`\mathfrak P^5`$, $`\mathfrak P`$ the prime over 2: 256 and 16 classes, more than the three vertices.

## Checks

[brandt.py](../laws/brandt.py) runs the four scripts of (197)–(200) at every split $`p \lt 54`$ and every depth with $`p^k \lt 3000`$, every line and every $`b`$:

| Field | Rows by value alone | $`B(p)`$ as the table | $`B(p) B(q) = B(q) B(p)`$ | At $`n = pq \lt 1000`$ |
|---|---|---|---|---|
| $`\mathbb Q(\sqrt{-3})`$ | 12 of 12 | 6 of 6 at odd $`\psi`$ | 30 of 30 | 48 of 48 |
| $`\mathbb Q(i)`$ | 14 of 14 | 14 of 14 | 42 of 42 | 62 of 62 |
| $`\mathbb Q(\sqrt{-2})`$ | 36 of 36 | 36 of 36 | 90 of 90 | 264 of 264 |
| $`d = 7`$ | 24 of 24 | 24 of 24 | 60 of 60 | 88 of 88 |
| $`d = 11`$, 19 | 28 and 28 | eigenvalues at 28 and 28 | 84 and 84 | 400 and 336 |
| $`d = 43`$, 67 | 32 and 24 | eigenvalues at 20 of 32 and 0 of 20 | 112 and 40 | 208 and 88 |
| $`d = 163`$ | 16 of 16 | no row of every value seen | | none below 1000 |

- Every eigenvalue of every complete $`B(p)`$ other than $`p + 1`$ lies within $`2\sqrt p`$. At $`d = 43`$ and 67 the eigenvalues missed are not those of level $`d`$ or of the CM form of level $`d^2`$. At $`d = 43`$ they are $`-7`$, 10 and $`-1`$ at $`p = 17`$, 47 and 53, and $`-7`$, $`-10`$ and $`-1`$ are eigenvalues of $`T_p`$ on the newforms of level 1849, by PARI's `mfinit`. brandt.py does not run level $`d^2`$.
- The sum: $`a_n(g)\, e(L_0)`$ at all 115, 126, 158 and 436 cases with $`e(L_0) \ne 0`$ over $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$ and at $`d = 7`$, at every $`n \lt 1000`$ built from split primes and every $`p^k \lt 3000`$, every line and $`b`$. It is 0 at all 115, 126, 790, 1,076, 860, 584, 468 and 300 cases with $`e(L_0) = 0`$, at $`d = 11`$, 19, 43, 67 and 163 among them. $`e(L_0) = \chi_8(n)`$ at all 126 over $`\mathbb Q(i)`$, and the rule of the $`\theta`$ line at all 81 primes. The signed level sets over $`\mathbb Q(i)`$ fit at 80 primes and hold at all 46 other $`n`$, at each of $`-2`$, $`-1`$, 1 and 2.
- $`e(pL') = e(L')`$ with the signs at 156, 100, 2,976, 48, 2,080, 448 and 104 lattices over $`\mathbb Q(\sqrt{-3})`$, $`\mathbb Q(i)`$, $`\mathbb Q(\sqrt{-2})`$ and $`d = 7`$, 11, 19 and 43, all there are with $`p^k \lt 3000`$.
- Control: at the deepest depth, the value at $`k \equiv 2gl`$ moved to $`k \equiv gl`$. It keeps the values and leaves the tree. The rows then depend on the value alone at 1 of 12 over $`\mathbb Q(\sqrt{-3})`$, and at none of the 202 others. For the sum, $`g \otimes \chi`$ in place of $`g`$, with $`\chi = \chi_8`$ over $`\mathbb Q(i)`$ and $`\chi_{-4}`$ elsewhere, fits only where $`\chi(n) = 1`$: at 58, 63, 78 and 216 of the cases. Without $`\chi_8(n)\, \sigma_1(n)`$ the signed level sets fit no form.

## Sources

No source found gives (211). Eichler's Brandt matrices and Gross's supersingular module are the setting: the classes of a definite quaternion order, with $`B(n)_{ij}`$ counting ideals of norm $`n`$, and $`\sum_n \langle e_D, T_n e_D \rangle q^n`$ for a CM divisor $`e_D`$. (211) is checked only.
