# Proof: the 4-part of Ш on twists by one inert prime, law (256)

The statement is on [sha-inert.md](../docs/sha-inert.md#twists-by-one-inert-prime), and the notation is that of [inert-255.md](inert-255.md). The finite steps are in [inert_256_proof.py](../laws/inert_256_proof.py), with output in [inert_256_proof.txt](../results/inert_256_proof.txt), and $`P_{d,q}`$ is derived in [inert_256_fit.py](../laws/inert_256_fit.py).

Let $`(d, q)`$ be one of the 15 pairs of Step 7, the first three $`q`$ inert in $`K`$ with 2-Selmer rank 2 at each $`d`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$ with CM by $`\mathcal O_K`$ of [inert_weighted.py](../laws/inert_weighted.py), and $`E^{(D)}: y^2 = x^3 + a_4 D^2 x + a_6 D^3`$. Let $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$ and $`V = E[2]`$. The prime $`q`$ is inert in $`K`$. Let $`\mathcal F_q`$ be the set of fundamental $`D = -m`$ with

```math
m = q n \ \text{or}\ 4 q n, \qquad n \text{ odd and squarefree}, \qquad \text{every } p \mid n \text{ split in } K \text{ with } a_p \text{ odd},\ p \nmid dq .
```

Exactly one of $`qn`$, $`4qn`$ is $`-D`$ for a fundamental $`D`$, so each $`n`$ gives one twist. Let $`S = \{2, d, q, \infty\}`$ and $`\mathcal S`$ the set of primes $`p`$ at which $`P_{d,q} \bmod p`$ is two sextics, $`n_{\mathcal S}(m) = \#\{p \mid n : p \in \mathcal S\}`$.

Let $`q^*`$ be $`q`$ or $`4q`$, the $`m`$ with $`n = 1`$, and $`\kappa = [s(q^*) = 2]`$.

**Theorem.** For every $`D = -m \in \mathcal F_q`$, $`\mathrm{Sel}_2(E^{(D)}) \cong (\mathbb Z/2)^2`$, the same group for all $`D`$, and the Cassels–Tate pairing on it is nondegenerate exactly where $`\kappa + n_{\mathcal S}(m)`$ is odd. With $`s`$ the rank of $`Ш[2]/2Ш[4]`$ of `ellrank`, $`[s = 2] \equiv \kappa + n_{\mathcal S}(m) \pmod 2`$.

**Corollary.** Where $`s(m) = 2`$, $`E^{(-m)}`$ has rank 0, $`Ш(E^{(-m)})[2^\infty] \cong (\mathbb Z/2)^2`$ and $`L(E^{(-m)}, 1) \ne 0`$. Elsewhere $`L(E^{(-m)}, 1) = 0`$ or $`16 \mid \#Ш`$. With $`\Omega`$ the real period of $`E`$, for every $`-m \in \mathcal F_q`$:

```math
\frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega} = 4\, \#Ш(E^{(-m)}) = 16u \text{ with } u \text{ odd where } s(m) = 2, \text{ and } 0 \text{ or } 64u \text{ elsewhere.}
```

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

$`E(\mathbb Q)[2] = 0`$ and $`\mathrm{Gal}(\bar{\mathbb Q}/\mathbb Q)`$ acts on $`V`$ through $`S_3`$. Twisting keeps $`V`$. As in (255), every odd $`p \mid n`$ is inert in $`L`$, so $`H^1(\mathbb Q_p, V) = 0`$ and every Selmer class is trivial at $`p`$. The script checks that every prime of the cell to $`X/q`$ is inert in $`L`$, by its prime ideals in $`L`$.

The class of $`D`$ at each place of $`S`$:

- At $`d`$: $`(-m/d) = (-1/d)(q/d)(n/d)`$. With $`d \equiv 3 \pmod 4`$, $`(p/d) = (-d/p)`$ for every prime $`p`$. So $`(-1/d) = -1`$, $`(q/d) = (-d/q) = -1`$ and $`(n/d) = 1`$. $`D`$ is a square at $`d`$, and $`E^{(D)} \cong E`$ over $`\mathbb Q_d`$. The script checks $`(-m/d) = 1`$ at every twist.
- At 2: the four classes $`m \equiv 3, 7 \pmod 8`$ and $`m = 4n'`$ with $`n' = qn \equiv 1, 5 \pmod 8`$.
- At $`q`$: $`q \parallel m`$, so $`D = q \cdot (-n)`$ up to a square, and its class is $`(-n/q) = \pm 1`$.
- At $`\infty`$: $`D`$ is negative.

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

| $`(d, q)`$ | $`m \equiv 3`$, $`(-n/q) = -1`$ | $`m \equiv 3`$, $`(-n/q) = +1`$ | $`m \equiv 7`$, $`(-n/q) = -1`$ | $`m \equiv 7`$, $`(-n/q) = +1`$ | $`n' \equiv 1`$, $`(-n/q) = -1`$ | $`n' \equiv 1`$, $`(-n/q) = +1`$ | $`n' \equiv 5`$, $`(-n/q) = -1`$ | $`n' \equiv 5`$, $`(-n/q) = +1`$ | $`\kappa`$ |
|---|---|---|---|---|---|---|---|---|---|
| (11, 13) | 195 (1, 2) | 299 (1, 0) | 767 (1, 0) | 39 (0, 1) | 260 (0, 1) | 3588 (0, 1) | 4628 (0, 1) | 52 (1, 0) | 1 |
| (19, 13) | 91 (1, 0) | 715 (0, 1) | 143 (0, 1) | 455 (1, 0) | 260 (1, 0) | 3172 (0, 1) | 3796 (0, 1) | 52 (1, 0) | 1 |
| (43, 19) | 19 (1, 0) | 779 (0, 1) | 1919 (1, 0) | 247 (0, 1) | 836 (0, 1) | 5092 (1, 0) | 1748 (0, 1) | 2356 (1, 0) | 1 |
| (67, 11) | 11 (1, 0) | 187 (1, 0) | 407 (0, 1) | 319 (0, 1) | 2596 (1, 0) | 836 (1, 0) | 1012 (0, 1) | 5588 (1, 0) | 1 |
| (163, 5) | 235 (1, 1) | 355 (0, 0) | 215 (1, 1) | 655 (0, 0) | 1060 (0, 0) | 1220 (1, 1) | 1940 (0, 0) | 20 (0, 0) | 0 |
| (11, 19) | 19 (0, 0) | 1691 (0, 0) | 95 (1, 1) | 703 (0, 0) | 8740 (1, 1) | 228 (1, 1) | 1748 (0, 0) | 1140 (0, 2) | 0 |
| (11, 29) | 435 (0, 2) | 667 (1, 1) | 87 (1, 1) | 1711 (1, 1) | 4292 (1, 1) | 580 (1, 1) | 10324 (1, 1) | 116 (0, 0) | 0 |
| (19, 31) | 155 (0, 1) | 1891 (0, 1) | 31 (1, 0) | 527 (1, 0) | 868 (0, 1) | 6820 (0, 1) | 4340 (1, 2) | 1364 (1, 0) | 1 |
| (19, 53) | 2915 (1, 0) | 371 (1, 0) | 1855 (1, 0) | 583 (1, 0) | 1060 (1, 0) | 16324 (1, 0) | 15476 (0, 1) | 212 (1, 0) | 1 |
| (43, 37) | 851 (0, 1) | 4699 (0, 1) | 6919 (1, 0) | 407 (1, 0) | 1924 (0, 1) | 7844 (0, 1) | 2516 (1, 0) | 148 (1, 0) | 1 |
| (43, 71) | 7171 (0, 0) | 923 (0, 0) | 71 (0, 0) | 1207 (0, 0) | 29252 (0, 0) | 6532 (0, 0) | 23572 (1, 1) | 3124 (1, 1) | 0 |
| (67, 41) | 779 (0, 0) | 2419 (0, 0) | 1927 (0, 0) | 943 (1, 1) | 2788 (1, 1) | 164 (0, 0) | 4756 (1, 1) | 6068 (1, 1) | 0 |
| (67, 79) | 14299 (0, 0) | 2291 (0, 0) | 79 (0, 0) | 1343 (0, 0) | 7268 (1, 1) | 14852 (0, 0) | 6004 (0, 0) | 18644 (1, 1) | 0 |
| (163, 11) | 11 (0, 0) | 451 (0, 0) | 583 (1, 1) | 671 (1, 1) | 11044 (1, 1) | 1892 (0, 0) | 2068 (0, 0) | 6644 (1, 1) | 0 |
| (163, 23) | 3979 (0, 1) | 1219 (1, 0) | 23 (1, 0) | 2231 (1, 0) | 4324 (1, 0) | 33764 (1, 0) | 12052 (1, 0) | 3956 (0, 1) | 1 |

In all 40 cases of the first five rows, and in the other ten rows, $`\kappa_c`$ is the same within a pair, and $`\mathrm{ellrank}`$ gives $`r_2 + s = 2`$. So $`t(-m) \equiv \kappa + n_{\mathcal S}(m)`$ on the whole of $`\mathcal F_q`$ and the theorem follows.

**Where $`\kappa`$ comes from.** $`\kappa`$ is not a fit: it is $`\kappa_c`$, read off each class. The eight values agree in every pair, which is a finite check and the only place where the eight classes meet. Since $`n = 1`$ is in the family, $`\kappa = t(-m_1)`$ with $`m_1 = q`$ or $`4q`$ and $`n_{\mathcal S} = 0`$. So $`\kappa = 1`$ exactly where `ellrank` gives $`s = 2`$ at $`m_1`$, which is $`[0, 0, 2]`$ at all five pairs but $`(163, 5)`$: rank 0 and $`Ш[2] \cong (\mathbb Z/2)^2`$ with a nondegenerate pairing. At $`(163, 5)`$, $`m_1 = 20`$ gives $`[2, 2, 0]`$: two independent points, which put the classes in the kernel, so $`t = 0`$ and $`\kappa = 0`$. In the ten other pairs $`\kappa = 0`$ has the same two sources: $`[2, 2, 0]`$ at $`m_1 = 19, 116, 71, 79`$ and $`[0, 2, 0]`$ at $`m_1 = 164, 11`$, which is $`Ш[2] \subset 2Ш[4]`$ with no point found. Why the eight classes agree, and which $`q`$ give $`\kappa = 0`$, is open.

## The corollary

Where $`s(m) = 2`$ the pairing is nondegenerate, and the argument of [inert-255.md](inert-255.md#the-corollary) gives rank 0, $`Ш[2^\infty] \cong (\mathbb Z/2)^2`$ and, by Burungale and Tian, $`L(E^{(-m)}, 1) \ne 0`$. Where $`s(m) = 0`$ and $`L \ne 0`$, the same argument gives $`Ш[2] \subset 2Ш[4]`$, so $`16 \mid \#Ш`$.

For the BSD side, Steps 1–4 of [inert-254.md](inert-254.md) apply with $`I = 1`$ and $`s = 0`$. The local terms, checked by [inert_sha.py](../laws/inert_sha.py) in all 16 classes, are $`R = \sqrt{dm}\, \Omega(E^{(-m)})/\Omega = 1`$, $`c_2 = 1`$, $`c_d = 2`$, $`c_q = 2`$ and $`c_p = 1`$ at the primes of $`n`$, with no torsion. So $`\sqrt{dm}\, L/\Omega = 4\,\#Ш`$, and $`\#Ш[2^\infty]`$ is 4 where $`s(m) = 2`$ and a square of at least 16 elsewhere. At the least 14 twists of each of the five first families, $`\sqrt{dm}\, L/\Omega`$ equals 4 times PARI's BSD quotient, with 2-adic valuation 4, 6 or 8, or $`L = 0`$.

## The check

The script runs `ellrank` at every twist of $`\mathcal F_q`$ with $`m \le X`$ and checks $`r_2 + s = 2`$, which is the Selmer rank of Step 1 at that twist, and $`[s = 2] \equiv \kappa + n_{\mathcal S}(m)`$. 

| $`(d, q)`$ | twists | $`m \le`$ | $`s = 2`$ at | $`s = 0`$ at |
|---|---|---|---|---|
| (11, 13) | 6597 | 2000000 | 3309 | 3288 |
| (19, 13) | 6096 | 2000000 | 3108 | 2988 |
| (43, 19) | 3619 | 2000000 | 1803 | 1816 |
| (67, 11) | 5494 | 2000000 | 2801 | 2693 |
| (163, 5) | 9507 | 2000000 | 4766 | 4741 |
| (11, 19) | 2427 | 1000000 | 1203 | 1224 |
| (11, 29) | 1627 | 1000000 | 829 | 798 |
| (19, 31) | 1407 | 1000000 | 714 | 693 |
| (19, 53) | 861 | 1000000 | 414 | 447 |
| (43, 37) | 1013 | 1000000 | 502 | 511 |
| (43, 71) | 547 | 1000000 | 298 | 249 |
| (67, 41) | 850 | 1000000 | 439 | 411 |
| (67, 79) | 455 | 1000000 | 231 | 224 |
| (163, 11) | 2326 | 1000000 | 1167 | 1159 |
| (163, 23) | 1156 | 1000000 | 591 | 565 |

The first five rows are the five pairs of the theorem, to $`m \le 2 \cdot 10^6`$. The other ten, to $`m \le 10^6`$, have $`P_{d,q}`$ derived by the fit script, the field of least conductor among those that pass, and $`\kappa`$ from the base cases. The same finite checks pass at them.

## What the proof rests on

- The Weil pairing definition of the Cassels–Tate pairing (Poonen and Stoll, §12.2), its alternation (Cassels), Poitou–Tate duality and Hilbert reciprocity.
- For the corollary, Theorem 1.1 of [Burungale and Tian](https://arxiv.org/abs/2506.03465), Coates and Wiles, Rubin's finiteness of Ш, and the BSD formula of Burungale and Flach.
- PARI, in exact steps: the class group and units of $`L`$, certified by `bnfcertify`; local squares by `nfislocalpower`; the factorization of $`P_{d,q}`$ over $`F`$, the conductor and `nfisisom`.
- `ellrank`'s $`s`$ at the base cases, which PARI computes unconditionally.
- The local images at $`v \in S`$: the points found give independent classes up to the dimension $`\dim E(\mathbb Q_v)[2] + [v = 2]`$ of $`E^{(D)}(\mathbb Q_v)/2`$, which is the upper bound, so the spans are the images.
- The identity $`\xi_1 \cup \xi_2 = \mathrm{Cor}(y_1 \cup y_2)`$ on $`\Gamma_0`$, which does not see $`q`$, is checked in core Lean in [Inert255.lean](../lean/ThetaLaws/Ternary/Inert255.lean). The eight classes, $`(nn_0)^{(q-1)/2} \equiv 1`$ within a class, and the assembly of Step 7 at all 15 pairs are checked in [Inert256.lean](../lean/ThetaLaws/Ternary/Inert256.lean).
- Not covered: $`8 \mid m`$, the family of $`q = 2`$, with a different class at 2.
