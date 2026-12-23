# Proof: the norm equation of (256), (259) and (262) at every set of primes (H6)

The finite steps are in [inert_h6.py](../laws/inert_h6.py), output in [inert_h6.txt](../results/inert_h6.txt). Notation of [inert-255.md](inert-255.md), [inert-256.md](inert-256.md), [inert-259.md](inert-259.md) and [inert-262.md](inert-262.md). MR is Mazur and Rubin, [arXiv:0904.3709](https://arxiv.org/abs/0904.3709). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve of conductor $`d^2`$, $`L = \mathbb Q(E[2])`$, $`V = E[2]`$, $`T`$ a finite set of odd primes inert in $`K`$ (empty for (255)), $`S = \{2, d\} \cup T`$, and $`G_T = \mathrm{Sel}_2(E^{(D)})`$, one group for the whole family of $`T`$. For $`\xi \in L(S, 2)`$ let $`F_\xi = L(\sqrt\xi)`$. $`H^1(G_S, V)`$ is the group of classes of $`L(S, 2)`$ with square norm, and $`G_T`$ lies in it.

**H6.** For every plane of $`G_T`$ there is a basis $`(\xi, \xi')`$ and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ in $`L^\times / L^{\times 2}`$.

H6 was a finite check at each set. It holds at every set, by a statement about Hilbert symbols. The class group of $`F_\xi`$ plays no part, and neither does Hasse's norm theorem for $`F_\xi/L`$.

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

The localization of $`H^2(G, \mu_2)`$ at the places of $`S`$ has kernel $`Ш^2_S(\mu_2)`$, which is dual to $`Ш^1_S(\mathbb Z/2)`$ by Poitou–Tate duality, as recalled in the proof of Lemma 3.2 of MR (which cites [Mi, Theorem I.4.10]); $`S`$ holds the primes over 2 and $`\infty`$, and $`\mu_2`$ and $`\mathbb Z/2`$ are dual. A class of $`Ш^1_S(\mathbb Z/2)`$ is a quadratic extension of $`L`$ unramified outside $`S`$ and split at every place of $`S`$, so it is unramified everywhere, real places included, and lies in the Hilbert class field. The class group of $`L`$ is trivial and certified at the five $`d`$ (the script; the narrow class group is trivial too, which is more than this needs). So $`Ш^1_S(\mathbb Z/2) = 0`$ and $`Ш^2_S(\mu_2) = 0`$, for every $`S`$.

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

The Cassels–Tate pairing is alternating, so on a plane its value is the same on every basis, and $`\langle \xi, \xi' \rangle = \langle \xi, \xi\xi' \rangle`$. The choice of basis in H6 is therefore free, as in (259) and (262). The two entries of (259) that had $`\alpha`$ only for $`\xi_i\xi_j`$ are the planes with $`\nu(\xi_i) = \nu(\xi_j) = 1`$.

## The class group of $`F_\xi`$

$`F_\xi(S, 2)`$ holds $`\mathcal O_{F_\xi, S}^\times / 2`$ and maps onto $`\mathrm{Cl}_S(F_\xi)[2]`$: the elements with $`(\alpha) = I^2`$ times primes of $`S`$ and $`I`$ not principal. The theorem does not depend on $`\mathrm{Cl}_S(F_\xi)`$, but the representative of $`\alpha`$ does: the script finds $`\alpha`$ in $`F_\xi(S, 2)`$ and in the $`S`$-units alone, and records the pairs whose only $`\alpha`$ need elements outside them. The same for the units: without the units of $`F_\xi`$ and $`-1`$, $`\alpha`$ is lost at many pairs. $`\mathrm{Cl}_S(F_\xi)`$ is certified by `bnfcertify` where it ends in the time given, and is otherwise PARI's result under GRH; the proof does not use it.

## The data

DATA

## What this does to the laws

CONSEQUENCE

## What the proof rests on

- Kummer theory, Shapiro's lemma, the long exact sequence of Step 1 with the connecting map the cup product with the extension class (used without a reference), and Poitou–Tate duality as recalled in the proof of Lemma 3.2 of MR.
- PARI, in exact steps: the class group of $`L`$ certified by `bnfcertify`; the Hilbert symbols by `nfhilbert`; the lines at 2 and $`d`$ (random points on the curve, as in [inert_256_fit.py](../laws/inert_256_fit.py), to the dimension that bounds the image) and the valuations of their classes; the norm map and $`\alpha`$ by linear algebra, checked by `nffactor` and `idealfactor`.
- The orders of the local images at $`2`$, $`d`$, $`q`$ and $`\infty`$ (Step 1 of (256), (257)), the group $`G_T`$ ((257), (258), (261)), and the Engine of [inert_261.py](../laws/inert_261.py) that lists $`G_T`$ at each set.
- Not covered: $`T`$ with a prime split in $`K`$ or $`q = 2`$; $`d`$ outside the five; the base matrices and the closed form of $`\alpha`$.
