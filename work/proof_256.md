# Proof: the 4-part of Ш on the q-family, law (256) at five pairs $`(d, q)`$

Draft. The finite steps are in [inert_256_proof.py](../laws/inert_256_proof.py), output in [inert_256_proof.txt](../results/inert_256_proof.txt). The field $`P_{d,q}`$ is derived in [inert_256_fit.py](../laws/inert_256_fit.py). The notation is that of [inert-255.md](inert-255.md).

Let $`(d, q)`$ be one of $`(11, 13)`$, $`(19, 13)`$, $`(43, 19)`$, $`(67, 11)`$, $`(163, 5)`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$ with CM by $`\mathcal O_K`$ of [inert_weighted.py](../laws/inert_weighted.py), and $`E^{(D)}: y^2 = x^3 + a_4 D^2 x + a_6 D^3`$. Let $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$ and $`V = E[2]`$. The prime $`q`$ is inert in $`K`$. Let $`\mathcal F_q`$ be the set of fundamental $`D = -m`$ with

```math
m = q n \ \text{or}\ 4 q n, \qquad n \text{ odd and squarefree}, \qquad \text{every } p \mid n \text{ split in } K \text{ with } a_p \text{ odd},\ p \nmid dq .
```

Exactly one of $`qn`$, $`4qn`$ is $`-D`$ for a fundamental $`D`$, so each $`n`$ gives one twist. Let $`S = \{2, d, q, \infty\}`$ and $`\mathcal S`$ the set of primes $`p`$ at which $`P_{d,q} \bmod p`$ is two sextics, $`n_{\mathcal S}(m) = \#\{p \mid n : p \in \mathcal S\}`$.

**Theorem.** For every $`D = -m \in \mathcal F_q`$, $`\mathrm{Sel}_2(E^{(D)}) \cong (\mathbb Z/2)^2`$, and the Cassels–Tate pairing on it is nondegenerate exactly where $`\kappa + n_{\mathcal S}(m)`$ is odd, with $`\kappa = 0`$ at $`(163, 5)`$ and $`\kappa = 1`$ at the other four pairs. With $`s`$ the rank of $`Ш[2]/2Ш[4]`$ of `ellrank`, $`[s = 2] \equiv \kappa + n_{\mathcal S}(m) \pmod 2`$.

This is the Cassels–Tate half of (256) only. I prove nothing about $`L(E^{(-m)}, 1)`$ or $`\#Ш`$.

## What changes from (255)

| Step | (255), $`q`$ absent | here | why |
|---|---|---|---|
| 1 | $`S = \{2, d, \infty\}`$; $`D`$ a nonsquare unit at $`d`$; four classes of $`D`$ | $`S = \{2, d, q, \infty\}`$; $`D`$ a square at $`d`$; eight classes of $`D`$ | $`q \mid D`$ and $`H^1(\mathbb Q_q, V) \ne 0`$; the class at $`q`$ is $`(-n/q)`$ |
| 1 | $`\mathrm{Sel}_2 = H^1(G_S, V)`$ | $`\mathrm{Sel}_2`$ is 3 of the 7 nonzero classes, and is not inside $`H^1(G_{\{2,d\}}, V)`$ | local conditions at $`q`$ |
| 3 | $`D, D_0`$ in the same class at 2 | $`D, D_0`$ in the same class of the eight | $`D' = D/D_0`$ must be a square at $`q`$ as well |
| 6 | $`F(\sqrt\alpha)/F`$ unramified outside 2 and $`\infty`$ | unramified outside $`S`$, ramified at $`d`$ or $`q`$ in each pair | $`\alpha \in F(S, 2)`$ only |
| 7 | four base cases, $`t = 1 + n(m)`$ | eight base cases, $`t = \kappa + n_{\mathcal S}(m)`$ | eight classes; $`\kappa`$ is read off them |

Steps 2, 4 and 5 are unchanged. The family has $`8 \nmid m`$ and $`n`$ odd, so the class of $`D`$ at 2 is one of the same four.

## Step 1: the Selmer group

$`E(\mathbb Q)[2] = 0`$ and $`\mathrm{Gal}(\bar{\mathbb Q}/\mathbb Q)`$ acts on $`V`$ through $`S_3`$. Twisting keeps $`V`$. As in (255), every odd $`p \mid n`$ is inert in $`L`$, so $`H^1(\mathbb Q_p, V) = 0`$ and every Selmer class is trivial at $`p`$. The script checks that every prime of the cell to $`1.5 \cdot 10^5`$ is inert in $`L`$ (by `idealprimedec`, not by factoring the cubic, which fails at primes dividing its index).

The class of $`D`$ at each place of $`S`$:

- At $`d`$: $`(-m/d) = (-1/d)(q/d)(n/d)`$. With $`d \equiv 3 \pmod 4`$, $`(p/d) = (-d/p)`$ for every prime $`p`$. So $`(-1/d) = -1`$, $`(q/d) = (-d/q) = -1`$ and $`(n/d) = 1`$. $`D`$ is a square at $`d`$, and $`E^{(D)} \cong E`$ over $`\mathbb Q_d`$. The script checks $`(-m/d) = 1`$ at every twist.
- At 2: the four classes $`m \equiv 3, 7 \pmod 8`$ and $`m = 4n'`$ with $`n' = qn \equiv 1, 5 \pmod 8`$.
- At $`q`$: $`q \parallel m`$, so $`D = q \cdot (-n)`$ up to a square, and its class is $`(-n/q) = \pm 1`$.
- At $`\infty`$: $`D < 0`$.

$`q`$ is inert in $`K`$, so $`\mathrm{Frob}_q`$ is a transposition on $`V`$, and $`q = \mathfrak q_1 \mathfrak q_2`$ in $`L`$ with degrees 1 and 2. Then $`L \otimes \mathbb Q_q = \mathbb Q_q \times \mathbb Q_{q^2}`$, and $`H^1(\mathbb Q_q, V)`$, the kernel of the norm on its square classes, has dimension 2. The image of $`E^{(D)}(\mathbb Q_q)/2`$ has dimension $`\dim E^{(D)}(\mathbb Q_q)[2] = 1`$. This is the new place: $`\mathrm{Sel}_2(E^{(D)})`$ lies in $`H^1(G_S, V)`$, the classes of $`L(S, 2)`$ with square norm, which now has 7 nonzero classes.

The script finds, at each pair, that $`L(S, 2)`$ has rank 7 with the class group of $`L`$ trivial and certified. In each of the eight classes it samples the local images at 2, $`d`$ and $`q`$ to their full dimension $`\dim E(\mathbb Q_v)[2] + [v = 2]`$, 1 at each place. The classes of $`L(S, 2)`$ with square norm that lie in all three, and are positive at $`\infty`$ where $`H^1(\mathbb R, V) = 0`$, are three nonzero classes, the same three in all eight classes. So $`\mathrm{Sel}_2(E^{(D)}) \cong (\mathbb Z/2)^2`$ for every $`D \in \mathcal F_q`$, the same subgroup $`\langle \xi_1, \xi_2 \rangle`$ of $`L^\times / L^{\times 2}`$.

**Control.** $`\mathrm{Sel}_2`$ is not inside $`H^1(G_{\{2,d\}}, V)`$, which has 3 nonzero classes: only one of the three Selmer classes is among them at every pair. So the proof of (255) with $`S = \{2, d\}`$ does not apply, and $`q`$ must be in $`S`$.

The script also finds that no nonzero class of $`L(S, 2)`$ with square norm is trivial at 2, $`d`$, $`q`$ and $`\infty`$, and that no $`u \ne 1`$ in $`\langle -1, 2, d, q \rangle`$ has $`\mathbb Q(\sqrt u)`$ split at all four. So $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, and by Poitou–Tate duality, with $`V`$ and $`\mathbb Z/2`$ self-dual, so are the $`Ш^2`$. The same holds with any primes inert in $`L`$ added to $`S`$.

## Step 2: the pairing is one bit

Unchanged. $`t(D) = \langle \xi_1, \xi_2 \rangle_D \in \mathbb F_2`$, nondegenerate exactly where $`t(D) = 1`$.

## Step 3: twisting

Take $`D, D_0 \in \mathcal F_q`$ in the **same class of the eight**: the same class at 2 and $`(-n/q) = (-n_0/q)`$. Then $`D' = D/D_0`$ is, up to squares, $`n n_0`$, a unit at $`q`$ with $`(n n_0/q) = (-n/q)(-n_0/q) = 1`$. So $`D'`$ is a square at 2, $`d`$ ($`D`$ and $`D_0`$ are both squares), $`q`$ and $`\infty`$. This is the only change to the argument of (255), with $`S`$ now holding $`q`$ and $`\psi`$ the character of $`\mathbb Q(\sqrt{D'})`$:

- $`\psi \cup \xi_1`$ is trivial at every place. $`\psi = 0`$ on $`S`$, including $`q`$. At $`p \mid D'`$, $`\xi_1 = 0`$. Elsewhere both are unramified.
- At $`v \in S`$, $`\psi_v = 0`$ and $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, including $`q`$ where both are the twist by the same class.
- $`\xi_1 \cup \xi_2`$ is trivial at every place of $`S`$: $`\xi_1, \xi_2`$ lie in the local image at $`q`$ too, and the local image is isotropic for the Weil pairing, being the image of $`E^{(D)}(\mathbb Q_q)/2`$ of dimension 1 in 2. By Step 1, $`\xi_1 \cup \xi_2 = db`$ with $`b \in C^1(G_S, \mathbb F_2)`$.

So $`t(D) + t(D_0) = \sum_{p \mid D'} \mathrm{inv}_p M`$ as in (255), with $`q`$ not among the $`p`$: it divides $`D`$ and $`D_0`$ once each and cancels in $`D'`$.

## Steps 4 and 5

Unchanged. They use only the odd primes $`p \mid D'`$, all inert in $`L`$ and different from $`q`$, and the transfer identity on $`\Gamma_0 = (V \oplus V) \rtimes S_3`$, which does not see $`q`$. The script checks the identity at all 9,216 pairs and that $`\xi_1 \cup \xi_2`$ is no coboundary on $`\Gamma_0`$. In Step 5, $`b = \mathrm{Cor}\, b'_L`$ is unramified outside $`S`$ because $`F(\sqrt\alpha, \sqrt{\xi_2})`$ is, and now $`S`$ holds $`q`$. So

```math
t(D) + t(D_0) \equiv \#\{p \mid D' : \mathfrak P_p \text{ is inert in } F(\sqrt\alpha)\} \pmod 2 .
```

## Step 6: the field of $`P_{d,q}`$

Take for $`\xi_1`$ the Selmer class with $`L(\sqrt{\xi_1}) \subset \mathbb Q[y]/(P_{d,q})`$. The script finds exactly one of the three at every pair. The fit chose it as the class of a point of a twist of the family, the first in the order of the generators of $`L(S, 2)`$ that is one, but the proof does not use that. Let $`F = L(\sqrt{\xi_1})`$. Over $`F`$, $`P_{d,q}`$ factors as degrees 2, 2, 8. Take a quadratic factor $`y^2 + a y + b`$ and $`\alpha = a^2 - 4b`$. Then $`\mathbb Q[y]/(P_{d,q}) \cong F(\sqrt\alpha)`$. The script finds:

| $`(d, q)`$ | conductor of $`F(\sqrt\alpha)/F`$ | real places | $`N_{F/L}(\alpha)`$, index in the list | primes ramified in $`\mathbb Q[y]/(P)`$ | index primes inert in $`L`$ |
|---|---|---|---|---|---|
| (11, 13) | $`3455881 = 11^2 13^2`$ | unramified | class 2 | 2, 11, 13 | none |
| (19, 13) | $`2704 = 2^4 13^2`$ | both ramified | class 4 | 2, 13, 19 | none |
| (43, 19) | $`667489 = 19^2 43^2`$ | both ramified | class 5 | 2, 19, 43 | none |
| (67, 11) | $`1936 = 2^4 11^2`$ | unramified | class 4 | 2, 11, 67 | none |
| (163, 5) | $`27206656 = 2^{10} 163^2`$ | unramified | class 1 | 2, 5, 163 | none |

In each pair $`N_{F/L}(\alpha)`$ is a Selmer class other than $`\xi_1`$, so it serves as $`\xi_2`$, and every prime ramified in $`F(\sqrt\alpha)`$ lies in $`\{2, d, q\}`$. So at an odd $`p \nmid 2dq`$ inert in $`L`$, $`P_{d,q} \bmod p`$ is squarefree and factors as $`p`$ does in $`F(\sqrt\alpha)`$: four cubics or two sextics, and $`\mathfrak P_p`$ is inert in $`F(\sqrt\alpha)`$ exactly when $`p \in \mathcal S`$, as in (255).

**$`P_{d,q}`$ is not canonical.** The symbols of $`\alpha`$ at the primes of the cell fix it only up to the kernel of the symbol map, of dimension 3 or 4 at the five pairs. The fit has 8 or 16 solutions and 4 or 8 distinct fields $`F(\sqrt\alpha)`$ among them, with different conductors, and all of them split alike at the first 300 primes of the cell. For each of $`\chi = \pm 1, \pm 2`$ the solutions of "$`\chi\beta`$ has the right symbols" are the same set, as $`\chi \in F(S, 2)`$ has square norm. The stored $`P_{d,q}`$ is one of them. It has the least conductor norm among them at $`(19, 13)`$, $`(43, 19)`$ and $`(67, 11)`$, and not at $`(11, 13)`$ ($`1936`$ is least) or $`(163, 5)`$ ($`1024`$ is least). The system has two equations per prime $`p`$, one for each prime of $`F`$ over $`p`$: for an element of the kernel whose norm to $`L`$ is not a Selmer class the two symbols differ. The proof needs only that the pattern is that of some field $`F(\sqrt\alpha)`$ with the properties above.

## Step 7: eight base cases

For $`D, D_0 \in \mathcal F_q`$ in the same class of the eight, $`D'`$ is $`n n_0`$ up to squares. Primes dividing both cancel, $`q`$ and 2 do not appear. So by Steps 3–6

```math
t(-m) + t(-m_0) \equiv n_{\mathcal S}(m) + n_{\mathcal S}(m_0) \pmod 2 .
```

With $`t = [s = 2]`$, the least $`m_c`$ of each class $`c`$ gives $`\kappa_c = t(-m_c) + n_{\mathcal S}(m_c)`$ and $`t(-m) \equiv \kappa_c + n_{\mathcal S}(m)`$ on the class. The base cases, $`m\ (t,\ n_{\mathcal S})`$:

BASE_TABLE

In all 40 cases $`\kappa_c`$ is the same within a pair, and $`\mathrm{ellrank}`$ gives $`r_2 + s = 2`$. So $`t(-m) \equiv \kappa + n_{\mathcal S}(m)`$ on the whole of $`\mathcal F_q`$ and the theorem follows.

**Where $`\kappa`$ comes from.** $`\kappa`$ is not a fit: it is $`\kappa_c`$, read off each class. The eight values agree in every pair, which is a finite check and the only place where the eight classes meet. Since $`n = 1`$ is in the family, $`\kappa = t(-m_1)`$ with $`m_1 = q`$ or $`4q`$ and $`n_{\mathcal S} = 0`$. So $`\kappa = 1`$ where $`E^{(-m_1)}`$ has $`Ш[2] \cong (\mathbb Z/2)^2`$ with the pairing nondegenerate, and $`\kappa = 0`$ where it does not. At $`(163, 5)`$, $`m_1 = 20`$ and `ellrank` gives $`[2, 2, 0]`$: two independent points, so the points alone put the classes in the kernel and $`t = 0`$. At the other four pairs $`m_1`$ gives $`[0, 0, 2]`$. I have no reason why the eight classes agree, nor why $`E^{(-m_1)}`$ has rank 2 at $`(163, 5)`$ and rank 0 at the others.

## The check

The script runs `ellrank` at every twist of $`\mathcal F_q`$ with $`m \le X`$ and checks $`r_2 + s = 2`$, which is the Selmer rank of Step 1 at that twist, and $`[s = 2] \equiv \kappa + n_{\mathcal S}(m)`$. CHECK_TABLE

## What the proof rests on

- The Weil pairing definition of the Cassels–Tate pairing and its alternation, from Poonen and Stoll, Poitou–Tate duality and Hilbert reciprocity.
- PARI, in exact steps: the class group and units of $`L`$, certified by `bnfcertify`; local squares by `nfislocalpower`; the factorization of $`P_{d,q}`$ over $`F`$, the conductor and `nfisisom`.
- `ellrank`'s $`s`$ at the base cases, which is computed unconditionally.
- The local images at $`v \in S`$: the points found give independent classes up to the dimension $`\dim E(\mathbb Q_v)[2] + [v = 2]`$ of $`E^{(D)}(\mathbb Q_v)/2`$, which is the upper bound, so the spans are the images.
- Not covered by the script: $`8 \mid m`$, where $`n`$ is even. It is a different family ($`q = 2`$) with a different class at 2.
