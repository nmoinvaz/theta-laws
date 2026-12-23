# Proof: the 4-part of Ш on twists by one inert prime, law (256)

The statement is on [sha-inert.md](../docs/sha-inert.md#twists-by-one-inert-prime), and the notation is that of [inert-255.md](inert-255.md). The finite steps are in [inert_256_q.py](../laws/inert_256_q.py), with output in [inert_256_q.txt](../results/inert_256_q.txt). [inert_256_kappa.py](../laws/inert_256_kappa.py) ([output](../results/inert_256_kappa.txt)) checks Step 8, which explains the constant $`\kappa`$ of Step 7. The earlier form of the proof, with $`\mathcal S`$ cut out by a fitted polynomial $`P_{d,q}`$ at 15 pairs, is in [inert_256_proof.py](../laws/inert_256_proof.py) and [inert_256_fit.py](../laws/inert_256_fit.py) and is kept as a remark at the end of Step 7.

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$ with CM by $`\mathcal O_K`$ of [inert_weighted.py](../laws/inert_weighted.py), $`E^{(D)}: y^2 = x^3 + a_4 D^2 x + a_6 D^3`$, $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$ and $`V = E[2]`$. Let $`q \le 200`$ be a prime inert in $`K`$ with $`P_E \in 2E(\mathbb F_q)`$, where $`P_E`$ generates $`E(\mathbb Q)/2E(\mathbb Q)`$. By [(257)](inert-257.md) these are the inert $`q`$ with $`\mathrm{Sel}_2(E^{(D)})`$ of rank 2 on the $`q`$-family below. The 48 pairs $`(d, q)`$ are:

| $`d`$ | $`q`$ |
|---|---|
| 11 | 13, 19, 29, 41, 61, 73, 127, 167, 193 |
| 19 | 13, 31, 53, 67, 79, 89, 97, 109, 193 |
| 43 | 19, 37, 71, 113, 131, 137, 149, 157, 191, 199 |
| 67 | 11, 41, 79, 97, 113, 137, 179 |
| 163 | 5, 11, 23, 67, 79, 89, 103, 107, 127, 139, 149, 157, 181 |

The first three $`q`$ at each $`d`$ are the 15 pairs of the earlier form. Let $`\mathcal F_q`$ be the set of fundamental $`D = -m`$ with

```math
m = q n \ \text{or}\ 4 q n, \qquad n \text{ odd and squarefree}, \qquad \text{every } p \mid n \text{ split in } K \text{ with } a_p \text{ odd},\ p \nmid dq .
```

Exactly one of $`qn`$, $`4qn`$ is $`-D`$ for a fundamental $`D`$, so each $`n`$ gives one twist. Let $`S = \{2, d, q, \infty\}`$, $`\xi_E`$ the Kummer class of $`P_E`$ in $`H^1(\mathbb Q, V)`$ and $`F = L(\sqrt{\xi_E})`$, which does not depend on $`q`$. Let $`G_q \subset H^1(G_S, V)`$ be the group of Step 1, $`\xi_1 = \xi_E`$ and $`\xi_2 \in G_q`$ a class other than $`0`$ and $`\xi_E`$. For $`p`$ a cell prime and $`\mathfrak P_p`$ a prime of $`F`$ of degree 3 over $`p`$, call $`\alpha \in F^\times`$ **admissible** if

1. $`(\alpha)`$ is supported on the primes over 2, $`d`$, $`q`$, so that $`F(\sqrt\alpha)/F`$ is unramified outside $`S`$;
2. $`N_{F/L}(\alpha) \equiv \xi_2 \bmod L^{\times 2}`$.

For admissible $`\alpha`$ let $`\mathcal S(\alpha)`$ be the set of cell primes $`p \nmid 2dq`$ at which $`\alpha`$ is a nonsquare mod $`\mathfrak P_p`$, $`n_{\mathcal S}(m) = \#\{p \mid n : p \in \mathcal S(\alpha)\}`$, $`q^*`$ the $`m`$ with $`n = 1`$ ($`q`$ or $`4q`$) and $`\kappa = [s(q^*) = 2]`$, with $`s`$ the rank of $`Ш[2]/2Ш[4]`$ of `ellrank`. Let $`\kappa_c(\alpha) = [s(m) = 2] + n_{\mathcal S}(m)`$ for the least $`m`$ of the class $`c`$ of Step 1.

**Theorem.** At each of the 48 pairs there is an admissible $`\alpha_q`$ with $`\kappa_c(\alpha_q) = \kappa`$ in all eight classes $`c`$. For every $`D = -m \in \mathcal F_q`$, $`\mathrm{Sel}_2(E^{(D)}) = G_q \cong (\mathbb Z/2)^2`$, and the Cassels–Tate pairing on it is nondegenerate exactly where $`\kappa + n_{\mathcal S}(m)`$ is odd, with $`\mathcal S = \mathcal S(\alpha_q)`$. That is, $`[s = 2] \equiv \kappa + n_{\mathcal S}(m) \pmod 2`$. By Step 8 the $`\kappa_c(\alpha)`$ are affine in the class for every admissible $`\alpha`$, so $`\alpha_q`$ exists, and it is fixed by $`s`$ at three twists. By [inert-h6.md](inert-h6.md) an admissible $`\alpha`$ exists at every inert $`q`$ with $`P_E \in 2E(\mathbb F_q)`$, the facts of Step 1 hold there by (257), the rank of $`L(S, 2)`$ and [inert_sha1.py](../laws/inert_sha1.py), and H1 to H4 hold at every inert $`q`$. So the theorem holds at every such $`q`$, with $`s`$ at three twists as its data. The checks below are at the 48 pairs.

**Corollary.** Where $`s(m) = 2`$, $`E^{(-m)}`$ has rank 0, $`Ш(E^{(-m)})[2^\infty] \cong (\mathbb Z/2)^2`$ and $`L(E^{(-m)}, 1) \ne 0`$. Elsewhere $`L(E^{(-m)}, 1) = 0`$ or $`16 \mid \#Ш`$. With $`\Omega`$ the real period of $`E`$, for every $`-m \in \mathcal F_q`$:

```math
\frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega} = 4\, \#Ш(E^{(-m)}) = 16u \text{ with } u \text{ odd where } s(m) = 2, \text{ and } 0 \text{ or } 64u \text{ elsewhere.}
```

## What changes from (255) and from the earlier form

| Step | (255), $`q`$ absent | earlier form, 15 pairs | here, 48 pairs |
|---|---|---|---|
| 1 | $`S = \{2, d, \infty\}`$; four classes of $`D`$, nonsquare at $`d`$ | $`S = \{2, d, q, \infty\}`$; eight classes, $`D`$ a square at $`d`$ | same, at all 48; with (257), the group is the same for every $`D`$ and every inert $`q`$ |
| 3 | $`D, D_0`$ in one class at 2 | one class of the eight | same |
| 6 | $`\alpha`$ from a factor of $`P_d`$, ramified only at 2 | $`\alpha`$ from a quadratic factor of a fitted $`P_{d,q}`$ over $`F`$; $`\xi_1`$ the class with $`L(\sqrt{\xi_1}) \subset \mathbb Q[y]/(P)`$; $`P`$ not canonical; no index prime inert in $`L`$ to check | $`\xi_1 = \xi_E`$; $`\alpha_q`$ solves the norm equation in $`F(S, 2)`$; no polynomial, so no index primes; the two primes of $`F`$ over $`p`$ are checked to agree |
| 7 | four base cases, $`t = 1 + n(m)`$ | eight base cases, $`\kappa`$ read off | $`\kappa`$ is the value at $`n = 1`$; the eight $`\kappa_c`$ of $`\alpha_q`$ agree |
| 8 | | | the $`\kappa_c(\alpha)`$ are affine in the class for every admissible $`\alpha`$; three base cases select $`\alpha_q`$ |

Steps 2, 4 and 5 are unchanged, and Step 3 is as in the earlier form. The family has $`8 \nmid m`$ and $`n`$ odd, so the class of $`D`$ at 2 is one of four.

## Step 1: the Selmer group

$`E(\mathbb Q)[2] = 0`$ and $`\mathrm{Gal}(\bar{\mathbb Q}/\mathbb Q)`$ acts on $`V`$ through $`S_3`$. Twisting keeps $`V`$. As in (255), every odd $`p \mid n`$ is inert in $`L`$, so $`H^1(\mathbb Q_p, V) = 0`$ and every Selmer class is trivial at $`p`$. The script checks that each of the first 3000 cell primes (to about $`10^5`$) is inert in $`L`$, by its prime ideals in $`L`$.

The class of $`D`$ at each place of $`S`$:

- At $`d`$: $`(-m/d) = (-1/d)(q/d)(n/d)`$. With $`d \equiv 3 \pmod 4`$, $`(p/d) = (-d/p)`$ for every odd prime $`p`$. So $`(-1/d) = -1`$, $`(q/d) = (-d/q) = -1`$ and $`(n/d) = 1`$. $`D`$ is a square at $`d`$, and $`E^{(D)} \cong E`$ over $`\mathbb Q_d`$. The script checks $`(-m/d) = 1`$ at every twist.
- At 2: the four classes $`m \equiv 3, 7 \pmod 8`$ and $`m = 4n'`$ with $`n' = qn \equiv 1, 5 \pmod 8`$.
- At $`q`$: $`q \parallel m`$, so $`D = q \cdot (-n)`$ up to a square, and its class is $`(-n/q) = \pm 1`$.
- At $`\infty`$: $`D`$ is negative.

$`q`$ is inert in $`K`$, so $`\mathrm{Frob}_q`$ is a transposition on $`V`$, and $`q = \mathfrak q_1 \mathfrak q_2`$ in $`L`$ with degrees 1 and 2. Then $`L \otimes \mathbb Q_q = \mathbb Q_q \times \mathbb Q_{q^2}`$, and $`H^1(\mathbb Q_q, V)`$, the kernel of the norm on its square classes, has dimension 2. The image of $`E^{(D)}(\mathbb Q_q)/2`$ has dimension $`\dim E^{(D)}(\mathbb Q_q)[2] = 1`$. So $`\mathrm{Sel}_2(E^{(D)})`$ lies in $`H^1(G_S, V)`$, the classes of $`L(S, 2)`$ with square norm.

At each of the 48 pairs the script finds that $`L(S, 2)`$ has rank 7, with the class group of $`L`$ trivial and certified by `bnfcertify`, so that $`H^1(G_S, V)`$ has 7 nonzero classes. In each of the eight classes it samples the local images at 2, $`d`$ and $`q`$ to their full dimension $`\dim E(\mathbb Q_v)[2] + [v = 2]`$, 1 at each place. The classes with square norm that lie in all three, and are positive at $`\infty`$ where $`H^1(\mathbb R, V) = 0`$, are three nonzero classes, the same three in all eight classes. They hold $`\xi_E`$. So $`\mathrm{Sel}_2(E^{(D)}) = G_q \cong (\mathbb Z/2)^2`$ for every $`D \in \mathcal F_q`$. This agrees with (257), whose Steps 1 to 4 prove for every inert $`q`$ that the group is the same for all $`D`$ and has rank 2 exactly when $`P_E \in 2E(\mathbb F_q)`$.

**Control.** $`G_q`$ is not inside $`H^1(G_{\{2,d\}}, V)`$, which has 3 nonzero classes. So the proof of (255) with $`S = \{2, d\}`$ does not apply, and $`q`$ must be in $`S`$.

The script also finds that no nonzero class of $`L(S, 2)`$ with square norm is trivial at 2, $`d`$, $`q`$ and $`\infty`$, and that no $`u \ne 1`$ in $`\langle -1, 2, d, q \rangle`$ has $`\mathbb Q(\sqrt u)`$ split at all four. So $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$, and by Poitou–Tate duality, with $`V`$ and $`\mathbb Z/2`$ self-dual, so are the $`Ш^2`$. The same holds at every $`q`$, and with any finite set of primes added to $`S`$. A class trivial at $`q`$ is unramified there, and $`V`$ is unramified at $`q`$, so by inflation and restriction it comes from $`H^1(G_{\{2, d\}}, V)`$ and lies in $`Ш^1_{\{2, d\}}(V)`$, which is 0 at all five $`d`$ ([inert_sha1.py](../laws/inert_sha1.py)). The same argument gives $`Ш^1_S(\mathbb Z/2) = 0`$. The check at the 48 pairs agrees.

## Step 2: the pairing is one bit

Unchanged. $`t(D) = \langle \xi_1, \xi_2 \rangle_D \in \mathbb F_2`$, nondegenerate exactly where $`t(D) = 1`$.

## Step 3: twisting

Take $`D, D_0 \in \mathcal F_q`$ in the **same class of the eight**: the same class at 2 and $`(-n/q) = (-n_0/q)`$. Then $`D' = D/D_0`$ is, up to squares, $`n n_0`$, a unit at $`q`$ with $`(n n_0/q) = (-n/q)(-n_0/q) = 1`$. So $`D'`$ is a square at 2, $`d`$ ($`D`$ and $`D_0`$ are both squares), $`q`$ and $`\infty`$. This is the only change to the argument of (255), with $`S`$ now holding $`q`$ and $`\psi`$ the character of $`\mathbb Q(\sqrt{D'})`$:

- $`\psi \cup \xi_1`$ is trivial at every place. $`\psi = 0`$ on $`S`$, including $`q`$. At $`p \mid D'`$, $`\xi_1 = 0`$. Elsewhere both are unramified.
- At $`v \in S`$, $`\psi_v = 0`$ and $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, including $`q`$ where both are the twist by the same class.
- $`\xi_1 \cup \xi_2`$ is trivial at every place of $`S`$: $`\xi_1, \xi_2`$ lie in the local image at $`q`$ too, and the local image is isotropic for the Weil pairing, being the image of $`E^{(D)}(\mathbb Q_q)/2`$ of dimension 1 in 2. By Step 1, $`\xi_1 \cup \xi_2 = db`$ with $`b \in C^1(G_S, \mathbb F_2)`$.

So $`t(D) + t(D_0) = \sum_{p \mid D'} \mathrm{inv}_p M`$ as in (255), with $`q`$ not among the $`p`$: it divides $`D`$ and $`D_0`$ once each and cancels in $`D'`$.

## Steps 4 and 5

Unchanged. They use only the odd primes $`p \mid D'`$, all inert in $`L`$ and different from $`q`$, and the transfer identity on $`\Gamma_0 = (V \oplus V) \rtimes S_3`$, which does not see $`q`$. The script checks the identity at all 9,216 pairs and that $`\xi_1 \cup \xi_2`$ is no coboundary on $`\Gamma_0`$. In Step 5, $`b = \mathrm{Cor}\, b'_L`$ is unramified outside $`S`$ because $`F(\sqrt\alpha, \sqrt{\xi_2})`$ is, which holds for admissible $`\alpha`$. The two primes of $`F`$ of degree 3 over $`p`$ give the same symbol, as their symbols multiply to that of $`N_{F/L}(\alpha) \equiv \xi_2`$, trivial at $`p`$. The script checks this at the first 200 cell primes for $`\alpha_q`$. So for every admissible $`\alpha`$

```math
t(D) + t(D_0) \equiv \#\{p \mid D' : \mathfrak P_p \text{ is inert in } F(\sqrt\alpha)\} \pmod 2 .
```

## Step 6: the admissible $`\alpha`$

$`\xi_1 = \xi_E`$ is in $`G_q`$, and $`F`$ does not depend on $`q`$. At each pair the 128 elements of $`F(S, 2)`$ with square norm to $`\mathbb Q`$ split into 64 with $`N_{F/L} \equiv \xi_2`$ and 64 with $`N_{F/L}`$ a square, so the admissible $`\alpha`$ in $`F(S, 2)`$ are 64 classes, a coset of a group of rank 6. The script solves it with the $`S`$-units of $`F`$ (PARI's class group and units of $`F`$, not certified: only the elements found are used, and their properties are checked exactly). For its chosen $`\alpha_q`$ it checks at each pair:

- $`(\alpha_q)`$ is supported on the primes over 2, $`d`$ and $`q`$ (`idealfactor`), and the conductor of $`F(\sqrt{\alpha_q})/F`$ has prime factors in $`\{2, d, q\}`$. The conductors, norm and primes, are in the output; $$`q`$ divides it at all 48 pairs.
- $`N_{F/L}(\alpha_q)`$ is a class of $`G_q`$ other than $`\xi_E`$, by `nffactor` on $`y^2 - uw`$ for $`u`$ the norm and $`w`$ each class.
- The primes of degree 3 over a cell prime give the same symbol.

The script takes $`\alpha_q`$ with even valuation at the two primes of degree 1 of $`F`$ over $`q`$, which leaves 32 of the 64 solutions, in 4 symbol vectors at the first 300 cell primes. This condition is $`b_3 = 0`$ of Step 8, which proves it is the parity of a valuation. The proof does not use it. $`\alpha_q`$ is the element of least conductor in the vector that passes Step 7. The symbol vectors differ by the characters $`(-1/p)`$, $`(2/p)`$ and $`(q/p)`$: $`\alpha \mapsto \alpha u`$ with $`u \in \langle -1, 2, q \rangle \subset F(S, 2)`$ keeps $`N_{F/L}(\alpha) = \xi_2 u^2`$ and multiplies the symbol at $`\mathfrak P_p`$ by $`(u/p)`$.

**Controls.** $`\alpha_q`$ times a rational prime outside $`S`$ is supported outside $`S`$. $`\alpha_q`$ times a generator of a prime of $`F`$ outside $`S`$ gives different symbols at the two primes over $`p`$. An $`\alpha`$ with $`N_{F/L}(\alpha)`$ a square, in place of $`\xi_2`$, has no class of $`G_q`$ as its norm.

## Step 7: eight base cases

For $`D, D_0 \in \mathcal F_q`$ in the same class of the eight, $`D'`$ is $`n n_0`$ up to squares. Primes dividing both cancel, $`q`$ and 2 do not appear. So by Steps 3–6, for every admissible $`\alpha`$

```math
t(-m) + t(-m_0) \equiv n_{\mathcal S}(m) + n_{\mathcal S}(m_0) \pmod 2 .
```

The script checks this at every twist: $`[s = 2] + n_{\mathcal S}(m)`$ takes one value in each class, at all 21,876 twists with $`m \le 5 \cdot 10^5`$. With $`t = [s = 2]`$, the least $`m_c`$ of each class $`c`$ gives $`\kappa_c = t(-m_c) + n_{\mathcal S}(m_c)`$ and $`t(-m) \equiv \kappa_c + n_{\mathcal S}(m)`$ on the class. **The eight $`\kappa_c`$ of $`\alpha_q`$ are equal at all 48 pairs**, by `ellrank` at the eight base cases, and they equal $`\kappa = [s(q^*) = 2]`$, since $`m = q^*`$ ($`n = 1`$, count 0) is the least $`m`$ of its class. So $`t(-m) \equiv \kappa + n_{\mathcal S}(m)`$ on the whole of $`\mathcal F_q`$, and the theorem follows. The base cases at the 15 pairs of the earlier form, $`m\ (t,\ n_{\mathcal S})`$, with $`\mathcal S`$ as in the remark below:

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

The other 33 pairs have the same form in the [output](../results/inert_256_q.txt), which lists the eight $`m`$ and $`s`$ at each pair. $`\kappa`$ at the 48 pairs:

| $`d`$ | $`q : \kappa`$ |
|---|---|
| 11 | 13:1, 19:0, 29:0, 41:1, 61:1, 73:1, 127:1, 167:0, 193:0 |
| 19 | 13:1, 31:1, 53:1, 67:0, 79:0, 89:1, 97:0, 109:0, 193:0 |
| 43 | 19:1, 37:1, 71:0, 113:1, 131:1, 137:1, 149:1, 157:1, 191:1, 199:0 |
| 67 | 11:1, 41:0, 79:0, 97:0, 113:1, 137:1, 179:1 |
| 163 | 5:0, 11:0, 23:1, 67:1, 79:0, 89:1, 103:1, 107:0, 127:1, 139:0, 149:1, 157:0, 181:0 |

**What the eight base cases cover.** $`\kappa = [s(q^*) = 2]`$ is the value of `ellrank` at $`n = 1`$: $`[0, 0, 2]`$ where $`\kappa = 1`$, and $`s = 0`$, $`r_2 = 2`$ where $`\kappa = 0`$. Step 8 proves that the eight $`\kappa_c(\alpha)`$ are an affine function of the class for every admissible $`\alpha`$, so that $`\alpha_q = \alpha u^*`$ exists and three base cases select it. The other five are then predictions, checked against `ellrank` at all 48 pairs. [inert-base.md](inert-base.md) gives $`\kappa`$ itself from $`\alpha_q`$ and $`P_E`$, with no `ellrank`, and [inert-kappa.md](inert-kappa.md) evaluates it at every eligible $`q \le 10^7`$ at $`d = 11`$.

**The earlier form.** At the 15 pairs of the earlier form, with $`P_{d,q}`$ of degree 12 stored or fitted by [inert_256_fit.py](../laws/inert_256_fit.py), the primes at which $`P_{d,q} \bmod p`$ is two sextics are exactly the cell primes at which $`\alpha_q`$ is a nonsquare mod $`\mathfrak P_p`$, at every cell prime to $`20000`$, with the same $`\kappa`$. The two sets are equal on that range, so the base case table above and the law are those of the earlier form. The fields $`F(\sqrt{\alpha_q})`$ and $`\mathbb Q[y]/(P_{d,q})`$ can differ (conductors differ at some pairs), as $`P_{d,q}`$ was fixed only up to the symbols at the cell primes. The earlier form needs a fit, the check that no index prime of $`P`$ is inert in $`L`$, and $`\xi_1`$ chosen from $`P`$; none of them is used here. Its theorem is the case $`\mathcal S = \{p : P_{d,q} \bmod p \text{ is two sextics}\}`$, proved at 15 pairs by the same steps.

## Step 8: why the eight $`\kappa_c`$ agree

Fix a pair $`(d, q)`$ and an admissible $`\alpha`$, with $`\xi = \xi_E`$, $`\xi' = \xi_2`$ and $`b`$ the cochain of Step 5, $`db = \xi \cup \xi'`$. Write $`x(c) = (x_1, x_2, x_3) = ([n \equiv 3 \bmod 4], [n \equiv \pm 3 \bmod 8], [(n/q) = -1])`$ for the class $`c`$ of the eight, and $`\bar q = \pm q \equiv 1 \pmod 4`$. $`\xi_E`$ is a square at the prime $`\mathfrak q_1`$ of $`L`$ of degree 1 over $`q`$, so $`F`$ splits there. Let $`\mathfrak Q`$ be a prime of $`F`$ over $`\mathfrak q_1`$. The two have the same parity of $`v_{\mathfrak Q}(\alpha)`$: the valuations add to that of $`N_{F/L}(\alpha) \equiv \xi'`$ at $`\mathfrak q_1`$, which is even, since a class with square norm has even valuation at $`\mathfrak q_1`$ ($`v_q(N x) = v_{\mathfrak q_1}(x) + 2 v_{\mathfrak q_2}(x)`$).

**Theorem K.** At each of the 48 pairs, for every admissible $`\alpha`$:

1. $`\kappa_c(\alpha) = A + b_1 x_1 + b_2 x_2 + b_3 x_3`$ at the eight classes, with $`A = \kappa = [s(q^*) = 2]`$.
2. $`b_3 = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$.
3. For $`u \in \langle -1, 2, \bar q \rangle`$, $`\alpha u`$ is admissible, and $`b`$ changes by the coordinates of the character of $`u`$: $`b_1, b_2, b_3`$ for $`u = -1, 2, \bar q`$. So $`\alpha^* = \alpha u^*`$ with $`u^* = (-1)^{b_1} 2^{b_2} \bar q^{\,b_3}`$ has $`\kappa_c(\alpha^*) = \kappa`$ at all eight classes.
4. $`A, b_1, b_2`$ are the values of $`\kappa_c(\alpha)`$ at $`x = 0, e_1, e_2`$, that is $`(n \bmod 8, (n/q)) = (1, +), (7, +), (5, +)`$. Three base cases fix $`\kappa_c(\alpha)`$ at all eight classes, for every $`\alpha`$.

The proof uses the facts of Step 1 and these four, each checked at the 48 pairs by [inert_256_kappa.py](../laws/inert_256_kappa.py). Let $`V = E[2]`$.

- **H1.** The cubic of $`L`$ has no root in $`\mathbb Q_2`$, so $`V^{G_2} = 0`$, and $`H^2(\mathbb Q_2, V) = 0`$ by local duality, $`V`$ being self-dual. $`L`$ has one real place, so complex conjugation $`c`$ is a transposition on $`V`$. Then $`V^c`$ has order 2 and $`H^2(\mathbb R, V) = \hat H^0(\mathbb R, V) = V^c/(1 + c)V = 0`$. (It is not that $`V^{G_\infty} = 0`$: $`E(\mathbb R)[2]`$ has order 2.) At a cell prime $`p`$, $`\mathrm{Frob}_p`$ is a 3-cycle, so $`H^i(\mathbb Q_p, V) = 0`$ for all $`i`$.
- **H2.** $`d \equiv 3 \pmod 8`$. So 2 is inert in $`K`$, $`\mathcal O_K/2 = \mathbb F_4`$, $`V`$ is an $`\mathbb F_4`$-line and $`-d \equiv 5 \pmod 8`$. Let $`\omega = (1 + \sqrt{-d})/2`$, so $`\omega + \bar\omega = 1`$ in $`\mathbb F_4`$.
- **H3.** $`q`$ is inert in $`K`$: $`(-d/q) = -1`$.
- **H4.** $`n \mapsto -dn`$ adds $`(0, 1, 1)`$ to $`x`$: $`-d \equiv 1 \pmod 4`$, $`-d \equiv 5 \pmod 8`$ and $`(-d/q) = -1`$.

**(a) The identity for two classes.** Let $`D_0, D \in \mathcal F_q`$ be in any two classes, $`D' = D/D_0`$, $`\psi`$ its character and $`S' = S \cup \{p \mid D'\}`$. $`D'`$ is a unit at $`q`$ and a square at $`d`$ and $`\infty`$.

- A global cocycle $`\rho_0`$ with $`2\rho_0 = \xi`$ exactly exists for $`E^{(D_0)}`$. Its obstruction, the Bockstein of $`\xi`$ in $`H^2(G_{S_0}, V)`$ with $`S_0 = S \cup \{p \mid D_0\}`$, is zero at every $`v \in S_0`$, as $`\xi_v`$ is the Kummer class of a point. So it lies in $`Ш^2_{S_0}(V) \cong Ш^1_{S_0}(V)^\vee = 0`$, by Step 1 and Poitou–Tate duality as recalled in the proof of Lemma 3.2 of [Mazur and Rubin](https://arxiv.org/abs/0904.3709).
- As in Step 3, $`\rho_0 + c`$ is an exact lift for $`E^{(D)}`$ exactly when $`c \in C^1(G_{S'}, V)`$ has $`dc = \psi \cup \xi`$. The class of $`\psi \cup \xi`$ in $`H^2(\mathbb Q_v, V)`$ is zero at 2, $`\infty`$ and $`p \mid D'`$ by H1, and at $`d`$ as $`\psi_d = 0`$. At $`q`$, $`H^2(\mathbb Q_q, V) \cong \mathbb Z/2`$ is dual to $`V^{G_q} = \{0, e_1\}`$. Write $`H^1(\mathbb Q_q, V) = \{(a, b') : a \equiv N(b')\}`$ with $`a \in \mathbb Q_q^\times/\square`$ and $`b' \in \mathbb Q_{q^2}^\times/\square`$. Then $`v_q(a)`$ is even, and the pairing of $`\psi \cup \xi`$ with $`e_1`$ is $`(D', a)_q = 1`$, as $`D'`$ is a unit. So $`\psi \cup \xi`$ lies in $`Ш^2_{S'}(V) = 0`$ and $`c`$ exists.
- $`M = \psi \cup b + c \cup \xi'`$ is a 2-cocycle on $`G_{S'}`$: $`d(\psi \cup b) = \psi \cup \xi \cup \xi' = d(c) \cup \xi'`$, as $`e`$ is Galois invariant.
- By the Weil pairing definition of Poonen and Stoll (§12.2, equal to the Cassels–Tate pairing by Proposition 34), with $`\rho = \rho_0 + c`$, $`t(D) = \sum_v T_v(D)`$ with $`T_v = \langle \tau_v, \xi' \rangle_v`$, $`\iota(\tau_v) = \rho_v - \delta_4(P_v)`$ and $`\delta_2(P_v) = \xi_v`$. $`\tau_v`$ is fixed up to the local image, which is isotropic and holds $`\xi'`$. $`T_p = 0`$ at $`p \mid DD_0`$ as $`H^1(\mathbb Q_p, V) = 0`$, and at the other places outside $`S`$, where every class is unramified. At $`v = d, \infty`$, $`\psi_v = 0`$ and $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, so with the same $`P_v`$, $`T_v(D) + T_v(D_0) = \langle c_v, \xi' \rangle_v = \mathrm{inv}_v M_v`$. At $`v = 2, q`$ put $`\Phi_v(D_0, D) = T_v(D) + T_v(D_0) + \mathrm{inv}_v M_v`$.
- At $`p \mid D'`$, $`\mathrm{inv}_p M = S(p) = [\mathfrak P_p \text{ inert in } F(\sqrt\alpha)]`$ by Steps 4 and 5, which use only that $`\psi`$ is ramified at $`p`$. Reciprocity for $`M`$ gives

```math
t(D) + t(D_0) = \sum_{p \mid D'} S(p) + \Phi_2(D_0, D) + \Phi_q(D_0, D) .
```

**(b) $`\Phi_v`$ depends on the classes of $`D_0, D`$ at $`v`$ only, and on $`\alpha`$.** Two local choices $`(\rho_{0,v}, c_v)`$ and $`(\rho'_{0,v}, c'_v)`$ for the same modules, both exact, differ by $`\rho'_{0,v} = \rho_{0,v} + \iota(z')`$ and $`c'_v = c_v + z`$ with $`z, z' \in Z^1(G_v, V)`$. Then $`T_v(D_0)`$ changes by $`\langle z', \xi' \rangle_v`$, $`T_v(D)`$ by $`\langle z' + z, \xi' \rangle_v`$ and $`\mathrm{inv}_v M_v`$ by $`\langle z, \xi' \rangle_v`$, so $`\Phi_v`$ does not change. $`E^{(D)}[4]`$ is $`E[4]`$ with the action $`\sigma \cdot_D x = \psi_D(\sigma) \sigma x`$. If $`D`$ and $`\tilde D = D w^2`$ have the same class at $`v`$, these modules over $`G_v`$ are equal, and $`(x, y) \mapsto (w^2 x, w^3 y)`$ is an isomorphism $`E^{(D)} \to E^{(\tilde D)}`$ over $`\mathbb Q_v`$ that induces the identity on them. It commutes with $`2`$, $`\iota`$ and $`e`$. The global $`\xi`$, $`\xi'`$ and $`b`$, and $`\psi_v`$, are the same for two pairs with the same classes at $`v`$. So $`\Phi_v`$ is the same. If the two classes are equal, $`\psi_v = 0`$, $`T_v(D) = T_v(D_0) + \langle c_v, \xi' \rangle_v`$ and $`\Phi_v = 0`$.

By (a) and (b), for $`D_0, D`$ in classes $`c_0, c`$ the primes dividing both $`n`$ and $`n_0`$ cancel, and

```math
\kappa_{c_0}(\alpha) + \kappa_c(\alpha) = \Phi_2(c_{0,2}, c_2) + \Phi_q(c_{0,q}, c_q) .
```

Every class of the eight contains a twist. The cell primes are those with Frobenius a 3-cycle in the $`S_3`$-extension of $`\mathbb Q`$ cut out by $`L`$, whose only quadratic subfield is $`K`$, ramified at $`d \nmid 8q`$. It is linearly disjoint from $`\mathbb Q(\zeta_{8q})`$, so a prime $`n = p`$ of the cell lies in each class mod $`8q`$. Changing one of $`c_2, c_q`$ at a time shows that $`\Phi_2`$ and $`\Phi_q`$ are additive, and $`\kappa_c(\alpha) = f(c_2) + g(c_q) + \mathrm{const}`$.

**(c) The isogeny.** $`\sigma [\sqrt{-d}] \sigma^{-1} = \psi_K(\sigma) [\sqrt{-d}]`$, so $`\varphi : E^{(D)} \to E^{(D^*)}`$, $`D^* = -dD`$, is defined over $`\mathbb Q`$, of odd degree $`d`$. It is the identity on $`V`$, as $`[\sqrt{-d}] = 2\omega - 1`$, and $`\varphi(\sigma \cdot_D x) = \sigma \cdot_{D^*} \varphi(x)`$ on the set $`E[4]`$, as $`\psi_{D^*} = \psi_D \psi_K`$. For $`y \in E[4]`$, $`\varphi(y) = y + (1 + \omega)\, 2y`$. So $`\varphi \rho = \rho + c^*`$ with $`c^* = (1 + \omega)\xi`$ is an exact lift for $`D^*`$, and $`\varphi(P_v)`$ has the class $`\xi_v`$. Then $`T_v(D^*) = T_v(D)`$ for every $`v`$. $`dc^* = \psi_K \cup \xi`$ exactly, as $`G_{\mathbb Q}`$ acts on the $`\mathbb F_4`$-line $`V`$ semilinearly through $`\psi_K`$ and $`\omega + \bar\omega = 1`$. So (a) holds for $`(D, D^*)`$ with $`c = c^*`$ and the same $`b`$; $`D^*`$ need not be in the family. $`M^* = \psi_K \cup b + c^* \cup \xi'`$ does not depend on $`D`$. With $`a_v = \mathrm{inv}_v M^*_v`$, for every $`v \in S`$

```math
\Phi_v(D, D^*) = T_v(D) + T_v(D^*) + \mathrm{inv}_v M^*_v = a_v .
```

By (b) and H2 to H4, $`\Phi_2(u, 5u) = a_2`$ for every class $`u`$ at 2, and $`\Phi_q(e, \varepsilon e) = a_q`$ for both classes $`e`$ at $`q`$. Replacing $`\omega`$ by $`\bar\omega`$ changes $`c^*`$ by $`\xi`$ and $`M^*`$ by $`\xi \cup \xi' = db`$, which does not change its class.

**(d) Affine.** Multiplying $`n`$ by 5 mod 8 flips $`x_2`$ and fixes $`x_1`$, and $`\varepsilon`$ flips $`x_3`$. By (b) and (c), $`f(5u) + f(u) = a_2`$ for the four $`u`$, so $`f(1) + f(5) = f(3) + f(7)`$ and $`f`$ is affine on $`\{1, 3, 5, 7\} \cong (\mathbb Z/2)^2`$. Also $`g(\varepsilon e) + g(e) = a_q`$. So $`\kappa_c(\alpha) = A + b_1 x_1 + b_2 x_2 + b_3 x_3`$ with $`b_2 = a_2`$ and $`b_3 = a_q`$. At $`x = 0`$ the least $`m`$ is $`q^*`$, with $`n = 1`$ and no prime to count, so $`A = [s(q^*) = 2]`$. This is part 1.

**(e) The valuation at $`q`$.** Take representatives of $`G_{\mathbb Q}/G_L`$ adapted to $`q`$: $`\tilde\varphi \in G_q`$ a Frobenius, $`t \in G_q`$ a generator of tame inertia, $`s_1`$ in the coset fixed by $`G_q`$ (that of $`\mathfrak q_1`$), $`s_2`$ in one of the two swapped and $`s_3 = \tilde\varphi s_2`$. Steps 4 and 5 hold for any representatives, and $`b_3`$ is a difference of values of $`\kappa_c(\alpha)`$, so it does not depend on the choice. In $`\xi(g)_j = y(s_j^{-1} g s_{g^{-1}(j)})`$ the arguments of $`y`$, for $`g \in G_q`$, lie in the decomposition groups of the primes of $`L`$ over $`q`$, where $`y`$ is trivial as $`\xi_E`$ is a square at both. So $`\xi|_{G_q} = 0`$ as a cochain, $`c^*|_{G_q} = 0`$, and $`db|_{G_q} = 0`$ makes $`b_q = b|_{G_q}`$ a character with $`M^*_q = \psi_K \cup b_q`$. $`\psi_K|_{G_q}`$ is the unramified nontrivial character, so $`a_q = (\psi_K, b_q)_q = b_q(t)`$. As $`t`$ fixes every coset, $`b_q(t) = \sum_{j=1}^3 b'_L(s_j^{-1} t s_j)`$, with $`b'_L = b_L`$ there, as $`y_1`$ vanishes.

- $`j = 1`$: $`s_1^{-1} t s_1`$ is inertia at a prime of $`F`$ over $`\mathfrak q_1`$, where $`b_L`$ is the Kummer character of $`\alpha`$, which on inertia is $`[v_{\mathfrak Q}(\alpha) \text{ odd}]`$ as $`q`$ is odd.
- $`j = 2, 3`$: $`s_3^{-1} t s_3 = s_2^{-1}(\tilde\varphi^{-1} t \tilde\varphi) s_2`$ and $`\tilde\varphi^{-1} t \tilde\varphi = t^{q^{-1}} w`$ with $`w`$ wild. $`b_L`$ is a character on the decomposition group at $`\mathfrak q_2`$, trivial on $`w`$, and $`q`$ is odd, so the two terms are equal and cancel.

So $`a_q = [v_{\mathfrak Q}(\alpha) \text{ odd}]`$. This is part 2.

**(f) The rest.** For $`u \in \langle -1, 2, \bar q \rangle`$, $`N_{F/L}(u) = u^2`$ and $`(u)`$ is supported over 2 and $`q`$, so $`\alpha u`$ is admissible. $`\mathbb F_{p^3}/\mathbb F_p`$ has odd degree, so the symbol of $`u`$ at $`\mathfrak P_p`$ is $`(u/p)`$, and $`\kappa_c`$ changes by $`\sum_{p \mid n} (u/p) = [(u/n) = -1]`$, which is $`x_1, x_2, x_3`$ for $`u = -1, 2, \bar q`$. With part 1 this gives $`\kappa_c(\alpha^*) = A`$ at all eight classes, which is part 3. Parts 1 and 2 leave $`A, b_1, b_2`$ unknown, and these are the values at $`x = 0, e_1, e_2`$, which is part 4. $`\square`$

**Local check at 2.** Where $`\xi_E`$ is a square in $`L_w`$, $`w \mid 2`$, the constant $`a_2 = b_2`$ is computed from local cochains. $`G_2`$ is transitive on the three cosets, as the cubic is irreducible over $`\mathbb Q_2`$, so take all $`s_j \in G_2`$. As in (e), $`\xi|_{G_2} = 0`$ and $`c^*|_{G_2} = 0`$, and $`b_2 = b|_{G_2}`$ is a character: the transfer of $`b_L|_{G_{L_w}}`$, which is the Kummer character of $`\alpha_{\mathfrak P} \in F_{\mathfrak P} = L_w`$ at a prime $`\mathfrak P \mid 2`$ of $`F`$. The transfer of a Kummer character is the Kummer character of the norm, so by the projection formula

```math
a_2 = (-d, N_{L_w/\mathbb Q_2}\, \alpha_{\mathfrak P})_{\mathbb Q_2} = (-d, \alpha_{\mathfrak P})_{L_w} .
```

The two primes of $`F`$ over 2 give the same symbol: $`(-d, N_{F/L}\alpha)_{L_w} = (-d, \xi')_{L_w} = (-d, N_{L_w/\mathbb Q_2}\xi')_{\mathbb Q_2} = 1`$. The script computes the symbol with `nfhilbert` at both primes and compares it with the $`b_2`$ of the base cases at all 64 $`\alpha`$, at every pair where $`\xi_E`$ is trivial at 2. The right side is local arithmetic and the left side is the isogeny constant, so this tests (a) to (c) at the place 2. The projection formula for Hilbert symbols is used without a reference. Where $`\xi_E`$ is not trivial at 2, $`c^*|_{G_2} \ne 0`$, $`a_2`$ is not computed, and $`b_2`$ comes from the base case. [inert-local2.md](inert-local2.md) proves the formula (Step 3), and gives $`b_2`$ where the other class of the basis is trivial at 2 and $`\xi_E`$ is not (Step 4), and where neither is (Steps 5 to 7).

**What is data.** `ellrank`'s $`s`$ at three twists per pair, the finite checks of Steps 1 and 6, and H1 to H4 at the 48 pairs. At other $`q`$, Step 6 is [inert-h6.md](inert-h6.md) and Step 1 is (257) and [inert_sha1.py](../laws/inert_sha1.py), so the three values of $`s`$ are the only data. Parts 1 to 4 are proved from these. The check that the three base cases predict the other five classes, at all 64 solutions at every pair, tests the proof and is not an input.

## The corollary

Where $`s(m) = 2`$ the pairing is nondegenerate, and the argument of [inert-255.md](inert-255.md#the-corollary) gives rank 0, $`Ш[2^\infty] \cong (\mathbb Z/2)^2`$ and, by Burungale and Tian, $`L(E^{(-m)}, 1) \ne 0`$. Where $`s(m) = 0`$ and $`L \ne 0`$, the same argument gives $`Ш[2] \subset 2Ш[4]`$, so $`16 \mid \#Ш`$.

For the BSD side, Steps 1–4 of [inert-254.md](inert-254.md) apply with $`I = 1`$ and $`s = 0`$. The local terms, checked by [inert_sha.py](../laws/inert_sha.py) in all 16 classes, are $`R = \sqrt{dm}\, \Omega(E^{(-m)})/\Omega = 1`$, $`c_2 = 1`$, $`c_d = 2`$ and $`c_p = 1`$ at the primes of $`n`$, with no torsion. At $`q`$ the fiber of $`E^{(D)}`$ is $`\mathrm{I}_0^*`$ and $`c_q = 2`$ for every inert $`q`$, as the cubic has one root mod $`q`$ ($`\mathrm{Frob}_q`$ is a transposition). So $`\sqrt{dm}\, L/\Omega = 4\,\#Ш`$, and $`\#Ш[2^\infty]`$ is 4 where $`s(m) = 2`$ and a square of at least 16 elsewhere.

## The check

The script runs `ellrank` at every twist of $`\mathcal F_q`$ with $`m \le 5 \cdot 10^5`$ at the 48 pairs, with `ellrankinit(E)` and, where PARI 2.19.1 raises "bug in ellrank", directly on the twist (no twist needed it). It checks $`r_2 + s = 2`$, which is the Selmer rank of Step 1 at that twist, and $`[s = 2] \equiv \kappa + n_{\mathcal S}(m)`$.

| $`d`$ | pairs | twists | $`s = 2`$ at | $`s = 0`$ at |
|---|---|---|---|---|
| 11 | 9 | 5907 | 2971 | 2936 |
| 19 | 9 | 4418 | 2212 | 2206 |
| 43 | 10 | 2875 | 1481 | 1394 |
| 67 | 7 | 2871 | 1496 | 1375 |
| 163 | 13 | 5805 | 2907 | 2898 |
| all | 48 | 21876 | 11067 | 10809 |

Step 8 is checked by [inert_256_kappa.py](../laws/inert_256_kappa.py) at every pair, for each of the 64 solutions $`\alpha`$ of the norm condition: $`\kappa_c(\alpha)`$ is a sum $`f(c_2) + g(c_q)`$ (part of (b)), is affine (d), has $`b_3`$ equal to the parity of $`v_{\mathfrak Q}(\alpha)`$ (e), and the three base cases $`x = 0, e_1, e_2`$ with that $`b_3`$ predict the other five classes (part 4). Then $`\alpha^* = \alpha u^*`$ has $`\kappa_c = \kappa`$ at all eight and satisfies the law at every twist. At the 9 pairs with $`d = 19`$, $`\xi_E`$ is a square at 2, and $`b_2 = [(-d, \alpha)_{\mathfrak P} = -1]`$ for all 64 $`\alpha`$. At the other 39 pairs $`\xi_E`$ is not trivial at 2.

| $`d`$ | pairs | $`\alpha`$ tested | sum | affine | $`b_3`$ = parity | five predicted from three | $`b_2`$ = Hilbert symbol | law failures |
|---|---|---|---|---|---|---|---|---|
| 11 | 9 | 576 | 576 | 576 | 576 | 576 | not trivial at 2 | 0 of 5907 |
| 19 | 9 | 576 | 576 | 576 | 576 | 576 | 576 of 576 | 0 of 4418 |
| 43 | 10 | 640 | 640 | 640 | 640 | 640 | not trivial at 2 | 0 of 2875 |
| 67 | 7 | 448 | 448 | 448 | 448 | 448 | not trivial at 2 | 0 of 2871 |
| 163 | 13 | 832 | 832 | 832 | 832 | 832 | not trivial at 2 | 0 of 5805 |
| all | 48 | 3072 | 3072 | 3072 | 3072 | 3072 | 576 of 576 at 9 pairs | 0 of 21876 |

Each step of Step 8 has a changed input that fails it, at all 48 pairs: a cubic with a root in $`\mathbb Q_2`$, a cubic with three real roots, $`d = 7`$, $`q`$ split in $`K`$, $`n \mapsto dn`$ in place of $`n \mapsto -dn`$ (H1 to H4); one $`\kappa_c`$ flipped (not a sum); $`f(1)`$ flipped, which stays a sum (not affine); the parity at the primes of degree 2 in place of degree 1; one base case changed (the other five fail); $`A + 1`$ and $`\alpha^* q`$ in the law. At the 9 pairs of the local check, $`(-1, \alpha)_{\mathfrak P}`$ in place of $`(-d, \alpha)_{\mathfrak P}`$ fails at 32 of 64.

The earlier form was checked to $`m \le 2 \cdot 10^6`$ at the first five pairs and to $`m \le 10^6`$ at the other ten, with the same law. Each step has a changed input that fails it, at all 48 pairs: a twist that is a nonsquare at $`d`$; a prime of $`n`$ not inert in $`L`$; a local image sampled to one dimension above its bound; $`S = \{2, d\}`$; $`D`$ a nonsquare at $`d`$; the unramified line of $`E`$ at $`q`$; classes trivial at $`q`$ and $`\infty`$ only; quadratic fields split at $`q`$ only; $`\alpha_q`$ times a rational prime outside $`S`$; $`\alpha_q`$ times a generator of a prime of $`F`$; an $`\alpha`$ of square norm in place of $`\xi_2`$; $`\alpha_q`$ divided by its odd prime of degree 2 over $`q`$, in the identity; $`\alpha_q`$ times $`-1`$, 2 or $`q`$, at the eight base cases; $`\kappa + 1`$ at the base cases and in the law; $`\omega`$ without the action of $`g`$ on $`\Gamma_0`$; $`P_{d,q} + 1`$ in the comparison with the earlier form.

## What the proof rests on

- The Weil pairing definition of the Cassels–Tate pairing (Poonen and Stoll, §12.2), its alternation (Cassels), Poitou–Tate duality and Hilbert reciprocity.
- For the corollary, Theorem 1.1 of [Burungale and Tian](https://arxiv.org/abs/2506.03465), Coates and Wiles, Rubin's finiteness of Ш, and the BSD formula of Burungale and Flach.
- PARI, in exact steps: the class group and units of $`L`$, certified by `bnfcertify`; local squares by `nfislocalpower`; the support of $`(\alpha_q)`$, the norm class, the symbols and `nfisisom`. The conductor of $`F(\sqrt{\alpha_q})/F`$ uses the class group of $`F`$, which is not certified, and is not needed given the support.
- `ellrank`'s $`s`$ at the base cases, which PARI computes unconditionally.
- Step 8: H1 to H4 and the facts of Step 1; the Weil pairing definition (Poonen and Stoll, §12.2 and Proposition 34); Poitou–Tate duality; the CM isogeny $`[\sqrt{-d}]`$ of degree $`d`$; the projection formula for Hilbert symbols in the local check at 2, used without a reference. The three base cases are data. The independent check of the two local constants is $`a_q`$ by the valuation, proved, and $`a_2`$ by the Hilbert symbol at the 9 pairs with $`d = 19`$.
- The local images at $`v \in S`$: the points found give independent classes up to the dimension $`\dim E(\mathbb Q_v)[2] + [v = 2]`$ of $`E^{(D)}(\mathbb Q_v)/2`$, which is the upper bound, so the spans are the images.
- The identity $`\xi_1 \cup \xi_2 = \mathrm{Cor}(y_1 \cup y_2)`$ on $`\Gamma_0`$, which does not see $`q`$, is checked in core Lean in [Inert255.lean](../lean/ThetaLaws/Ternary/Inert255.lean). The eight classes, $`(nn_0)^{(q-1)/2} \equiv 1`$ within a class, and the assembly of Step 7 at the 15 pairs of the earlier form are checked in [Inert256.lean](../lean/ThetaLaws/Ternary/Inert256.lean). The algebra of Step 8 (the function on $`\{1, 3, 5, 7\}`$, the affine form on the eight classes, and that three base cases with $`b_3`$ fix all eight) and the assembly of Step 7 from three base cases and $`b_3`$ at all 48 pairs, with the base cases as data, are checked in [Inert256K.lean](../lean/ThetaLaws/Ternary/Inert256K.lean) and [Inert256Data.lean](../lean/ThetaLaws/Ternary/Inert256Data.lean). The identity between two classes, the constants of the isogeny, $`b_3`$ and $`\alpha u^*`$ enter as hypotheses.
- Not covered: $`8 \mid m`$, the family of $`q = 2`$, with a different class at 2; the inert $`q`$ with $`P_E \notin 2E(\mathbb F_q)`$, where $`\mathrm{Sel}_2 = 0`$ by (257). At $`q \gt 200`$ the theorem is not checked here. It holds at every eligible $`q`$, with $`\kappa`$ and $`\mathcal S`$ from local formulas and no `ellrank`, on [inert-256-q.md](inert-256-q.md).
