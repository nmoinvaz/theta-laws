# Proof: the norm equation of (256), (259) and (262) at every set of primes (H6)

The finite steps are in [inert_h6.py](../laws/inert_h6.py), output in [inert_h6.txt](../results/inert_h6.txt). Notation of [inert-255.md](inert-255.md), [inert-256.md](inert-256.md), [inert-259.md](inert-259.md) and [inert-262.md](inert-262.md). MR is Mazur and Rubin, [arXiv:0904.3709](https://arxiv.org/abs/0904.3709). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$, $`L = \mathbb Q(E[2])`$, $`V = E[2]`$, $`T`$ a finite set of odd primes inert in $`K`$ (empty for (255)), $`S = \{2, d\} \cup T`$, and $`G_T = \mathrm{Sel}_2(E^{(D)})`$, one group for the whole family of $`T`$. For $`\xi \in L(S, 2)`$ let $`F_\xi = L(\sqrt\xi)`$. $`H^1(G_S, V)`$ is the group of classes of $`L(S, 2)`$ with square norm, and $`G_T`$ lies in it.

**H6.** For every plane of $`G_T`$ there is a basis $`(\xi, \xi')`$ and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ in $`L^\times / L^{\times 2}`$.

H6 holds at every set, by a statement about Hilbert symbols. The class group of $`F_\xi`$ plays no part, and neither does Hasse's norm theorem for $`F_\xi/L`$.

## Statement

**Theorem.**

1. For $`\xi, \xi' \in L(S, 2)`$ there is $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ exactly where the Hilbert symbols $`(\xi, \xi')_w`$ are 1 at the places $`w`$ of $`L`$ over $`2`$, $`d`$, $`T`$ and $`\infty`$. The class group of $`L`$ is trivial at the five $`d`$.
2. For $`\xi, \xi' \in G_T`$ the symbols are 1 at every place except the two over $`d`$. There they are both $`-1`$ if $`\xi`$ and $`\xi'`$ are both nonzero at $`d`$, and both 1 otherwise. So $`\alpha`$ exists exactly where $`\xi`$ and $`\xi'`$ are not both of odd valuation at the unramified prime $`w_b`$ of degree 1 of $`L`$ over $`d`$.
3. Every plane of $`G_T`$ has a basis $`(\xi, \xi')`$ with $`\alpha`$: H6 holds at every $`T`$.

The map $`\nu : G_T \to \mathbb F_2`$, $`\nu(\xi) = [\xi \text{ nonzero at } d] = [v_{w_b}(\xi) \text{ odd}]`$, is linear. $`\alpha`$ exists for $`(\xi, \xi')`$ exactly where $`\nu(\xi)\nu(\xi') = 0`$. Where $`\nu = 0`$ on $`G_T`$ every ordered pair works. Where $`\nu \ne 0`$, a pair works exactly if one of its classes is in $`\ker \nu`$, and $`\ker\nu \cap P \ne 0`$ in every plane $`P`$.

| $`d`$ | 11 | 19 | 43 | 67 | 163 |
|---|---|---|---|---|---|
| $`\nu(\xi_E)`$ | 1 | 1 | 0 | 1 | 0 |

So in (256), where $`G_q = \{0, \xi_E, \xi_2, \xi_E\xi_2\}`$, take $`\xi = \xi_E`$ and $`\xi'`$ the class of $`G_q \setminus \langle\xi_E\rangle`$ with $`\nu(\xi') = 0`$ at $`d = 11, 19, 67`$ (it is unique), and any class at $`d = 43, 163`$. The field $`F_{\xi_E}`$ does not depend on $`q`$.

## Step 1: the sequence

$`F_\xi/L`$ is unramified outside $`S`$, as the relative discriminant of $`x^2 - \xi`$ has no prime outside $`S`$ (the script checks it for every $`\xi`$ below). Let $`G = G_{L,S}`$, the Galois group of the maximal extension of $`L`$ unramified outside the places over $`S`$, and $`H = G_{F_\xi,S}`$, of index 2. $`S`$ holds the primes over 2 and $`\infty`$, so Kummer theory gives $`H^1(G, \mu_2) = L(S, 2)`$ and $`H^1(H, \mu_2) = F_\xi(S, 2)`$, and corestriction is the norm.

The sequence of $`G`$-modules

```math
0 \to \mathbb Z/2 \to \mathbb Z/2[G/H] \to \mathbb Z/2 \to 0
```

has $`H^n(G, \mathbb Z/2[G/H]) = H^n(H, \mathbb Z/2)`$ by Shapiro's lemma, with the first map restriction and the second corestriction. Its extension class in $`H^1(G, \mathbb Z/2)`$ is the character $`\xi`$ of $`G/H`$, so the connecting map is the cup product with $`\xi`$. The long exact sequence gives

```math
F_\xi(S, 2) \xrightarrow{\ N\ } L(S, 2) \xrightarrow{\ \cup \xi\ } H^2(G, \mu_2), \qquad \xi' \in N\, F_\xi(S, 2) \iff \xi \cup \xi' = 0 .
```

The first map is the norm on classes, and the equivalence is exactness at $`L(S, 2)`$. A solution $`\alpha`$ has even valuation at every prime of $`F_\xi`$ outside $`S`$, so $`F_\xi(\sqrt\alpha)/F_\xi`$ is unramified outside $`S`$, as H6 needs.

## Step 2: no global obstruction

The localization of $`H^2(G, \mu_2)`$ at the places of $`S`$ has kernel $`Ш^2_S(\mu_2)`$, which is dual to $`Ш^1_S(\mathbb Z/2)`$ by Poitou–Tate duality, as recalled in the proof of Lemma 3.2 of MR (which cites Theorem I.4.10 of Milne's *Arithmetic Duality Theorems*); $`S`$ holds the primes over 2 and $`\infty`$, and $`\mu_2`$ and $`\mathbb Z/2`$ are dual. A class of $`Ш^1_S(\mathbb Z/2)`$ is a quadratic extension of $`L`$ unramified outside $`S`$ and split at every place of $`S`$, so it is unramified everywhere, real places included, and lies in the Hilbert class field. The class group of $`L`$ is trivial and certified at the five $`d`$ (the script; the narrow class group is trivial too, which is more than this needs). So $`Ш^1_S(\mathbb Z/2) = 0`$ and $`Ш^2_S(\mu_2) = 0`$, for every $`S`$.

So $`\xi \cup \xi' = 0`$ exactly where its images in $`H^2(L_w, \mu_2)`$ vanish at the places $`w`$ over $`S`$. That image is the Hilbert symbol $`(\xi, \xi')_w`$. At the complex place $`H^2 = 0`$. This proves part 1. The symbols at places outside $`S`$ are 1 for classes of $`L(S, 2)`$ ($`w \nmid 2`$, units up to squares), so the global symbol is 1 as well, which the script checks with `nfhilbert` at every pair.

**Control.** For $`L = \mathbb Q(\sqrt{-21})`$ and $`\mathbb Q(\sqrt{-14})`$, with class groups $`(2, 2)`$ and $`(4)`$ and $`S = \{2, \infty\}`$, the script finds pairs of $`L(S, 2)`$ with every symbol 1 and no $`\alpha`$: 24 of 49 and 28 of 49.

## Step 3: the symbols of Selmer classes

Let $`\xi, \xi' \in G_T`$. At each $`v \in \{2, d, \infty\} \cup T`$ the image of $`E^{(D)}(\mathbb Q_v)/2`$ in $`H^1(\mathbb Q_v, V)`$ has order at most 2: it is 1 at $`\infty`$, as the cubic has one real root and $`E(\mathbb R)`$ is connected, and 2 at $`2`$, $`d`$ and each $`q \in T`$ (dimension $`\dim E(\mathbb Q_v)[2] + [v = 2] = 1`$, Step 1 of (256)). So $`\xi_v, \xi'_v \in \{0, \lambda_v\}`$. If one is 0 the symbol is 1. If both are $`\lambda_v`$, the symbol at $`w \mid v`$ is $`(\lambda_v, \lambda_v)_w = (\lambda_v, -1)_w`$.

- $`v = \infty`$: the image is 0, so the symbol is 1.
- $`v = q \in T`$: $`q`$ is inert in $`K`$, so $`\mathrm{Frob}_q`$ is a transposition and $`q = \mathfrak q_1 \mathfrak q_2`$ with degrees 1 and 2. A class of $`H^1(\mathbb Q_q, V)`$ has square norm, and $`v_q(Nx) = v_{\mathfrak q_1}(x) + 2 v_{\mathfrak q_2}(x)`$, so it has even valuation at $`\mathfrak q_1`$. At $`\mathfrak q_1`$ the symbol of two units at an odd prime is 1. At $`\mathfrak q_2`$, $`L_{\mathfrak q_2} = \mathbb Q_{q^2}`$ holds $`\sqrt{-1}`$, so $`(\lambda, -1) = 1`$.
- $`v = 2`$: 2 is one place $`w_2`$ of $`L`$, with $`e = 3`$. The script computes $`(\lambda_2, \lambda_2)_{w_2} = 1`$ for the four lines (the four classes of $`D`$ at 2) at each $`d`$.
- $`v = d`$: $`d = w_a w_b`$, with $`(e, f) = (2, 1)`$ and $`(1, 1)`$. The script computes the line at $`d`$ for $`D`$ a square (the families of (256) and (262)) and a nonsquare unit (those of (255) and (259)). In both, $`\lambda_d`$ has odd valuation at $`w_a`$ and at $`w_b`$, and $`(\lambda_d, \lambda_d)_{w_a} = (\lambda_d, \lambda_d)_{w_b} = -1`$. At $`w_b`$, $`L_{w_b} = \mathbb Q_d`$ and $`(\lambda, -1)_d = (-1/d)^{v(\lambda)} = -1`$ as $`d \equiv 3 \pmod 4`$.

So the symbols at the places over $`T`$, $`2`$ and $`\infty`$ are 1, and at $`w_a`$ and $`w_b`$ both are $`-1`$ if $`\xi_d = \xi'_d = \lambda_d`$ and 1 otherwise. $`\xi_d \ne 0`$ exactly where $`v_{w_b}(\xi)`$ is odd, as $`\lambda_d`$ has odd valuation there and 0 has even. With Step 2 this is part 2.

The sum rule of the proof of (255), $`\sum_{w \mid v} (\xi, \xi')_w = 0`$, holds at every $`v`$ and agrees with this: at $`d`$ the two symbols are equal. It fixes the symbol at one place from the others at $`2`$, $`\infty`$ and, given the unit argument, at $`\mathfrak q_2`$. At $`d`$ it cannot, as there are two places and both symbols are $`-1`$ when both classes are nonzero. That is why H6 is false for an ordered pair of two classes nonzero at $`d`$.

## Step 4: the planes

$`\xi \mapsto \xi_d \in \{0, \lambda_d\} \cong \mathbb F_2`$ is linear on $`G_T`$. On a plane $`P`$ its kernel has dimension at least 1. Take $`\xi \in P \cap \ker\nu`$ nonzero and $`\xi' \in P \setminus \langle\xi\rangle`$. Then $`(\xi, \xi')_w = 1`$ at every place, and $`\alpha`$ exists by part 1. This is part 3.

**A basis with $`\xi`$ trivial at 2.** The localization at 2 is linear on $`G_T`$ too, with image in a line. On a plane $`P`$ let $`A`$ and $`B`$ be the kernels of the localizations at 2 and at $`d`$, both nonzero. If they meet, take $`\xi \ne 0`$ in $`A \cap B`$ and any $`\xi' \in P \setminus \langle\xi\rangle`$. Otherwise they are two lines, and $`\xi`$ spans $`A`$, $`\xi'`$ spans $`B`$. In both cases $`\xi`$ is trivial at 2 and $`\nu(\xi)\nu(\xi') = 0`$, so $`\alpha`$ exists. With such a basis the coefficient at 2 is $`a_2 = [v_{\mathfrak P}(\alpha) \text{ odd}]`$, by Step 3 of [inert-local2.md](inert-local2.md), at every entry of every set. [inert_local2.py](../laws/inert_local2.py) finds such a basis and $`\alpha`$ at all 439 entries it checks.

The Cassels–Tate pairing is alternating, so on a plane its value is the same on every basis, and $`\langle \xi, \xi' \rangle = \langle \xi, \xi\xi' \rangle`$. The choice of basis in H6 is therefore free, as in (259) and (262). The two entries of (259) that had $`\alpha`$ only for $`\xi_i\xi_j`$ are the planes with $`\nu(\xi_i) = \nu(\xi_j) = 1`$.

## The class group of $`F_\xi`$

$`F_\xi(S, 2)`$ holds $`\mathcal O_{F_\xi, S}^\times / 2`$ and maps onto $`\mathrm{Cl}_S(F_\xi)[2]`$: the elements with $`(\alpha) = I^2`$ times primes of $`S`$ and $`I`$ not principal. The theorem does not depend on $`\mathrm{Cl}_S(F_\xi)`$, but the representative of $`\alpha`$ does: the script finds $`\alpha`$ in $`F_\xi(S, 2)`$ and in the $`S`$-units alone, and records the pairs whose only $`\alpha`$ need elements outside them. The same for the units: without the units of $`F_\xi`$ and $`-1`$, $`\alpha`$ is lost at many pairs. $`\mathrm{Cl}_S(F_\xi)`$ is certified by `bnfcertify` where it ends in the time given, and is otherwise PARI's result under GRH; the proof does not use it.

## The data

Each run in [inert_h6.txt](../results/inert_h6.txt) is headed by its command and ends with its time: about 20 minutes on 4 processes. At every ordered pair of distinct nonzero classes of every set below, the script asserts that these agree: all symbols at the places over $`2`$, $`d`$, $`T`$ and $`\infty`$ are 1; the global symbol is 1; $`\alpha`$ exists, found by linear algebra and checked by `nffactor` and `idealfactor`; $`\nu(\xi)\nu(\xi') = 0`$. Where they fail, the symbols are $`-1`$ at exactly the two places over $`d`$. At every plane some ordered pair has $`\alpha`$. The sets are every inert $`q \le 2000`$ with $`r = 2`$ for (256) (377 sets), $`T = \emptyset`$ at $`d = 43, 163`$ for (255), every pair and triple of inert $`q \le 60`$ with $`r \ge 2`$ for (259) and (262) (66 and 204 sets), and the first two sets with $`r = 4`$ among the inert $`q \le 400`$ (`259r4`, `262r4`; none exists for pairs at $`d = 11, 19, 67`$). An $`r = 4`$ set has 15 nonzero classes, 420 ordered pairs and 35 planes, and $`\nu`$ is 1 on 8 of its classes.

All sets together: 663 sets, 6834 ordered pairs, 4958 with $`\alpha`$ and 1876 without (all with $`\nu(\xi) = \nu(\xi') = 1`$), and 1139 planes, all with a basis.

| family | $`d`$ | sets with $`r \ge 2`$ | ordered pairs | $`\alpha`$ | none ($`\nu = \nu' = 1`$) | planes, all with a basis |
|---|---|---|---|---|---|---|
| 255 | 43 | 1 | 6 | 4 | 2 | 1 |
| 255 | 163 | 1 | 6 | 4 | 2 | 1 |
| 256 | 11 | 81 | 486 | 324 | 162 | 81 |
| 256 | 19 | 74 | 444 | 296 | 148 | 74 |
| 256 | 43 | 73 | 438 | 366 | 72 | 73 |
| 256 | 67 | 68 | 408 | 272 | 136 | 68 |
| 256 | 163 | 81 | 486 | 398 | 88 | 81 |
| 259 | 11 | 7 | 42 | 32 | 10 | 7 |
| 259 | 19 | 10 | 60 | 42 | 18 | 10 |
| 259 | 43 | 7 | 42 | 30 | 12 | 7 |
| 259 | 67 | 14 | 84 | 56 | 28 | 14 |
| 259 | 163 | 28 | 168 | 116 | 52 | 28 |
| 262 | 11 | 17 | 102 | 70 | 32 | 17 |
| 262 | 19 | 26 | 156 | 106 | 50 | 26 |
| 262 | 43 | 10 | 60 | 40 | 20 | 10 |
| 262 | 67 | 42 | 252 | 176 | 76 | 42 |
| 262 | 163 | 109 | 654 | 470 | 184 | 109 |
| 259r4 | 43 | 2 | 420 | 308 | 112 | 70 |
| 259r4 | 163 | 2 | 420 | 308 | 112 | 70 |
| 262r4 | 11 | 2 | 420 | 308 | 112 | 70 |
| 262r4 | 19 | 2 | 420 | 308 | 112 | 70 |
| 262r4 | 43 | 2 | 420 | 308 | 112 | 70 |
| 262r4 | 67 | 2 | 420 | 308 | 112 | 70 |
| 262r4 | 163 | 2 | 420 | 308 | 112 | 70 |

| family | $`d`$ | fields $`F_\xi`$ | with $`\mathrm{Cl}_S[2] \ne 0`$ | largest 2-rank | certified of attempted | timed out | $`\alpha`$ needs class part | $`\alpha`$ needs units | place over $`q`$ mispredicts |
|---|---|---|---|---|---|---|---|---|---|
| 255 | 43 | 3 | 1 | 1 | 3 of 3 | 0 | 1 of 4 | 2 of 4 | 0 of 6 |
| 255 | 163 | 3 | 1 | 1 | 3 of 3 | 0 | 0 of 4 | 3 of 4 | 0 of 6 |
| 256 | 11 | 243 | 39 | 1 | 126 of 126 | 0 | 24 of 324 | 99 of 324 | 324 of 486 |
| 256 | 19 | 222 | 74 | 1 | 126 of 126 | 0 | 41 of 296 | 131 of 296 | 296 of 444 |
| 256 | 43 | 219 | 73 | 1 | 108 of 108 | 0 | 60 of 366 | 247 of 366 | 74 of 438 |
| 256 | 67 | 204 | 32 | 1 | 108 of 108 | 0 | 18 of 272 | 82 of 272 | 272 of 408 |
| 256 | 163 | 243 | 81 | 1 | 110 of 126 | 16 | 63 of 398 | 260 of 398 | 74 of 486 |
| 259 | 11 | 21 | 3 | 1 | 21 of 21 | 0 | 3 of 32 | 9 of 32 | 16 of 42 |
| 259 | 19 | 30 | 3 | 1 | 30 of 30 | 0 | 2 of 42 | 14 of 42 | 30 of 60 |
| 259 | 43 | 21 | 5 | 1 | 21 of 21 | 0 | 3 of 30 | 11 of 30 | 16 of 42 |
| 259 | 67 | 42 | 2 | 1 | 42 of 42 | 0 | 2 of 56 | 9 of 56 | 44 of 84 |
| 259 | 163 | 84 | 21 | 1 | 74 of 84 | 10 | 13 of 116 | 36 of 116 | 102 of 168 |
| 262 | 11 | 51 | 4 | 1 | 51 of 51 | 0 | 1 of 70 | 12 of 70 | 44 of 102 |
| 262 | 19 | 78 | 10 | 1 | 75 of 78 | 3 | 7 of 106 | 21 of 106 | 76 of 156 |
| 262 | 43 | 30 | 3 | 1 | 29 of 30 | 1 | 1 of 40 | 10 of 40 | 18 of 60 |
| 262 | 67 | 126 | 10 | 1 | 113 of 126 | 13 | 5 of 176 | 26 of 176 | 136 of 252 |
| 262 | 163 | 327 | 25 | 1 | 240 of 327 | 87 | 13 of 470 | 69 of 470 | 330 of 654 |
| 259r4 | 43 | 30 | 22 | 3 | 28 of 30 | 2 | 131 of 308 | 123 of 308 | 176 of 420 |
| 259r4 | 163 | 30 | 22 | 3 | 24 of 30 | 6 | 127 of 308 | 95 of 308 | 176 of 420 |
| 262r4 | 11 | 30 | 10 | 2 | 28 of 30 | 2 | 65 of 308 | 77 of 308 | 176 of 420 |
| 262r4 | 19 | 30 | 22 | 3 | 27 of 30 | 3 | 137 of 308 | 89 of 308 | 176 of 420 |
| 262r4 | 43 | 30 | 22 | 3 | 26 of 30 | 4 | 130 of 308 | 116 of 308 | 0 of 420 |
| 262r4 | 67 | 30 | 13 | 3 | 22 of 30 | 8 | 71 of 308 | 67 of 308 | 176 of 420 |
| 262r4 | 163 | 30 | 20 | 2 | 25 of 30 | 5 | 104 of 308 | 58 of 308 | 176 of 420 |

The second table is the class group of $`F_\xi`$ and the controls of the sweep. $`\mathrm{Cl}_S(F_\xi)[2]`$ has rank up to 3 and is nonzero at 518 of the 2157 fields, yet $`\alpha`$ exists at every pair the symbols allow: the class group does not matter for existence. It matters for the form of $`\alpha`$: 1022 of the 4958 solutions need a class outside the $`S`$-units, and 1666 need the units of $`F_\xi`$ or $`-1`$. `bnfcertify` certified 1460 of the 1620 fields it was tried on, with 10 s for the sets with $`q \le 60`$ and 30 s for the (256) sets with $`q \le 1000`$; 160 timed out. It was not tried for (256) with $`q \gt 1000`$. The other class groups are PARI's, under GRH, and the proof does not use them. As each certification has a time limit, the certified counts depend on the machine: a rerun on a faster one certified up to 11 more fields per block, with every other count the same.

| Control | Result |
|---|---|
| ordered pair with $`\nu(\xi) = \nu(\xi') = 1`$ | symbols $`-1`$ at both places over $`d`$ and no $`\alpha`$: 1876 of 6834 pairs |
| $`\xi'' \in H^1(G_S, V)`$ not Selmer, with $`\xi \in G_T`$, at 30 sets (6 at each $`d`$) | 1320 pairs: 226 with all symbols 1 and $`\alpha`$, 1094 with some symbol $`-1`$ and no $`\alpha`$; $`\alpha`$ exists exactly where all symbols are 1 |
| the place over $`q`$ in place of $`w_b`$ in the criterion | wrong at 2908 of 6822 pairs (all sweeps with $`T \ne \emptyset`$) |
| $`F_\xi(S, 2)`$ without the units of $`F_\xi`$ and $`-1`$ | $`\alpha`$ lost at 1666 of 4958 pairs |
| $`F_\xi(S, 2)`$ without the classes outside the $`S`$-units | $`\alpha`$ lost at 1022 of 4958 pairs |
| $`L = \mathbb Q(\sqrt{-21})`$, class group $`(2, 2)`$, $`S = \{2, \infty\}`$ | 49 pairs with every symbol 1, 24 without $`\alpha`$ |
| $`L = \mathbb Q(\sqrt{-14})`$, class group $`(4)`$, $`S = \{2, \infty\}`$ | 49 pairs with every symbol 1, 28 without $`\alpha`$ |
| $`\xi`$ times a prime outside $`S`$ | $`F_\xi/L`$ ramified there, at all five $`d`$ |

## What this does to the laws

H6 is the one hypothesis of (256), (259) and (262) that those pages check at each set: Step 6 of [inert-256.md](inert-256.md) and H6 of [inert-262.md](inert-262.md). The others are proved on their pages for every set: H1 to H4 by arithmetic, H5 as Lemma 1 of (262), and the group $`G_T`$ by (257), (258) and (261). With the theorem above:

| law | holds at every | data per set |
|---|---|---|
| (256) | inert $`q`$ with $`P_E \in 2E(\mathbb F_q)`$ | $`\alpha`$; $`s`$ at three twists |
| (259) | pair of inert $`q_1, q_2`$ with $`r \ge 2`$ | $`\alpha_{ij}`$; three base matrices |
| (262) | triple of inert $`q_1, q_2, q_3`$ with $`r \ge 2`$ | $`\alpha_{ij}`$; three base matrices |

- **(256).** By (257) $`\mathrm{Sel}_2(E^{(D)}) = G_q`$ has rank 2 for every $`D`$ of the family exactly where $`P_E \in 2E(\mathbb F_q)`$, at every inert $`q`$. An admissible $`\alpha`$ exists with $`\xi = \xi_E`$ and $`\xi'`$ as in the table above. Steps 2 to 5 and Step 8 of (256) use H1 to H4, H5, the facts of Step 1 and an admissible $`\alpha`$. So Theorem K holds at every such $`q`$: the values of $`s`$ at the three twists $`(n \bmod 8, (n/q)) = (1, +), (7, +), (5, +)`$ give $`A = \kappa`$, $`b_1`$, $`b_2`$, the parity of $`v_{\mathfrak Q}(\alpha)`$ gives $`b_3`$, and with $`\alpha^* = \alpha u^*`$ the law $`[s = 2] \equiv \kappa + n_{\mathcal S}(m)`$ holds on the whole family.
- **(259), (262).** H6 holds at every entry of every such set. By the statements of Theorems A and B and Proposition C on those pages, $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + \sum_t a_{q_t} x_{2+t}`$ with $`a_{q_t} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau_t`$, and $`s(n) = \mathrm{rank}(M + \sum_{p \mid n} N'_p)`$. The same holds for every $`k \ge 1`$ by the Theorem ($`k`$) of (262), at every set with $`r \ge 2`$.

An admissible $`\alpha`$ is an element of $`F_\xi(S, 2)`$, with even valuation outside $`S`$, which is all that Step 5 of (255) needs: $`F_\xi(\sqrt\alpha)/F_\xi`$ unramified outside $`S`$. Where $`\mathrm{Cl}_S(F_\xi)[2] \ne 0`$ it may not be supported on $`S`$ (the column "needs class part" above). (256) takes $`\xi = \xi_E`$, and $`F_{\xi_E}`$ has class number 1 at the five $`d`$ (certified, step `base`), so there $`F_{\xi_E}(S, 2)`$ is the $`S`$-units mod squares and $`\alpha`$ is supported on $`S`$, as the definition of admissible on [inert-256.md](inert-256.md) asks.

**The data still needed per set, and nothing else.**

- $`G_T`$ and $`r`$, from the local data of (261). No `ellrank`.
- For each plane, $`\xi \in \ker\nu`$ and $`\alpha`$: linear algebra over $`\mathbb F_2`$ on the norms of a basis of $`F_\xi(S, 2)`$, checked exactly. Its existence is the theorem. A closed form in $`T`$ is not known.
- The three base matrices $`M_c`$ at $`x = 0, e_1, e_2`$, from `ellrank`. Of their entries, $`A`$ and $`b_1`$ are not computed from local data. $`a_2`$ is, with the basis of Step 4 that is trivial at 2.

## What the proof rests on

- Kummer theory, Shapiro's lemma, the long exact sequence of Step 1 with the connecting map the cup product with the extension class (used without a reference), and Poitou–Tate duality as recalled in the proof of Lemma 3.2 of MR.
- PARI, in exact steps: the class group of $`L`$ certified by `bnfcertify`; the Hilbert symbols by `nfhilbert`; the lines at 2 and $`d`$ (random points on the curve, as in [inert_256_fit.py](../laws/inert_256_fit.py), to the dimension that bounds the image) and the valuations of their classes; the norm map and $`\alpha`$ by linear algebra, checked by `nffactor` and `idealfactor`.
- The orders of the local images at $`2`$, $`d`$, $`q`$ and $`\infty`$ (Step 1 of (256), (257)), the group $`G_T`$ ((257), (258), (261)), and the Engine of [inert_261.py](../laws/inert_261.py) that lists $`G_T`$ at each set.
- Lean, core only ([lean-ternary.md](../docs/lean-ternary.md)): [InertH6.lean](../lean/ThetaLaws/Ternary/InertH6.lean) proves part 2 from the local facts of Step 3 as hypotheses (symbols bimultiplicative with $`(x, x)_w = (x, -1)_w`$, local images of order at most 2, the values of $`(\lambda_v, \lambda_v)_w`$ and $`(\lambda, -1)_w`$, with the script values at 2 and $`d`$ entered), and [InertH6Planes.lean](../lean/ThetaLaws/Ternary/InertH6Planes.lean) proves Step 4 over every $`\mathbb F_2`$-space. Part 1 stays a hypothesis there.
- Not covered: $`T`$ with a prime split in $`K`$ or $`q = 2`$; $`d`$ outside the five; the base matrices and the closed form of $`\alpha`$.
