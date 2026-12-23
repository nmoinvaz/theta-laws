# Proof: the 4-part of Ш where 2 is inert, law (255) at d = 43 and 163

The statement is on [sha-inert.md](../docs/sha-inert.md#twists-in-the-cell), and the notation is on [notation.md](../docs/notation.md). The finite steps are in [inert_255_proof.py](../laws/inert_255_proof.py), output in [inert_255_proof.txt](../results/inert_255_proof.txt).

Let $`d = 43`$ or 163, $`K = \mathbb Q(\sqrt{-d})`$, and $`E: y^2 = x^3 + a_4 x + a_6`$ the curve of (190), of conductor $`d^2`$ with CM by $`\mathcal O_K`$. Let $`\theta`$ be a root of the cubic and $`L = \mathbb Q(\theta) = \mathbb Q(E[2])`$, of discriminant $`-4d`$. For a fundamental $`D`$ let $`E^{(D)}: y^2 = x^3 + a_4 D^2 x + a_6 D^3`$. Let $`\mathcal F`$ be the set of fundamental $`D = -m`$ with $`d \nmid m`$ and $`I(m) + s(m) = 0`$. Then $`8 \nmid m`$, and every odd $`p \mid m`$ splits in $`K`$ with $`a_p`$ odd, so $`\mathrm{Frob}_p`$ is a 3-cycle on $`E[2]`$ and $`p`$ is inert in $`L`$. Let $`S = \{2, d, \infty\}`$, $`n(m) = \#\{p \mid m : p \in \mathcal S_d\}`$, and $`\langle\ ,\ \rangle_D`$ the Cassels–Tate pairing on $`\mathrm{Sel}_2(E^{(D)})`$.

**Theorem.** For every $`D = -m \in \mathcal F`$, $`\mathrm{Sel}_2(E^{(D)}) \cong (\mathbb Z/2)^2`$, and $`\langle\ ,\ \rangle_D`$ is nondegenerate exactly where $`n(m)`$ is even.

**Corollary.** Where $`n(m)`$ is even, $`E^{(-m)}`$ has rank 0, $`Ш(E^{(-m)})[2^\infty] \cong (\mathbb Z/2)^2`$ and $`L(E^{(-m)}, 1) \ne 0`$. Where it is odd, $`L(E^{(-m)}, 1) = 0`$ or $`16 \mid \#Ш`$. With $`\Omega`$ the real period of $`E`$, for every $`-m \in \mathcal F`$:

```math
v_2\Bigl(\frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega}\Bigr) \begin{cases} = 3 & n(m) \text{ even} \\ \ge 5 & n(m) \text{ odd} \end{cases}
```

with $`v_2(0) = \infty`$. (190) gives the left side as $`8 g_-(m)^2`$, so with (190) this is (255). (190) is proved at 43 on [inert-190.md](inert-190.md) and checked only at 163, so (255) as stated, with $`g_-`$, is proved at 43 and rests on (190) at 163; the form above does not.

## Step 1: the Selmer group

$`E(\mathbb Q)[2] = 0`$, and $`\mathrm{Gal}(\bar{\mathbb Q}/\mathbb Q)`$ acts on $`E[2]`$ through $`S_3`$, as in Step 2 of [inert-254.md](inert-254.md). Twisting keeps $`E[2]`$. At odd $`p \mid m`$, $`L \otimes \mathbb Q_p`$ is the unramified cubic extension, on whose square classes the norm to $`\mathbb Q_p`$ is an isomorphism. So $`H^1(\mathbb Q_p, E[2])`$, the kernel of the norm, is 0, and every class is trivial at $`p`$.

So $`\mathrm{Sel}_2(E^{(D)})`$ lies in $`H^1(G_S, E[2])`$, the classes of $`L(S, 2)`$ with square norm, and is cut out there by the local images at 2, $`d`$ and $`\infty`$. These depend on $`D`$ only through its classes there. On $`\mathcal F`$, $`D`$ is negative and a nonsquare unit at $`d`$, and it takes four classes at 2: $`m \equiv 3, 7 \pmod 8`$ and $`m = 4n`$ with $`n \equiv 1, 5 \pmod 8`$.

The script finds that $`L(S, 2)`$ with square norm has three nonzero classes, $`\xi_1`$, $`\xi_2`$ and $`\xi_1\xi_2`$, with the class group of $`L`$ certified. In each of the four classes, the local images at 2 and $`d`$, sampled to their full dimension $`\dim E(\mathbb Q_v)[2] + [v = 2]`$, hold all three. All three are positive at the real place, where the local image is 0 as $`E(\mathbb R)`$ is connected. So $`\mathrm{Sel}_2(E^{(D)}) = \langle \xi_1, \xi_2 \rangle`$ for every $`D \in \mathcal F`$.

It also finds no nonzero class trivial at 2, $`d`$ and $`\infty`$, and no $`u \ne 1`$ in $`\langle -1, 2, d \rangle`$ with $`\mathbb Q(\sqrt u)`$ split there. So $`Ш^1_S(E[2]) = Ш^1_S(\mathbb Z/2) = 0`$, and by Poitou–Tate duality so are the $`Ш^2`$, both modules being self-dual. The same holds with any primes inert in $`L`$ added to $`S`$, as classes are unramified there.

## Step 2: the pairing is one bit

The Cassels–Tate pairing of an elliptic curve is alternating, by Cassels, as the introduction of [Poonen and Stoll](https://doi.org/10.2307/121064) recalls: the polarization comes from a rational divisor. On $`\mathrm{Sel}_2`$ it is pulled back from $`Ш[2]`$. On a space of dimension 2 an alternating pairing is 0 or nondegenerate, so it is given by

```math
t(D) = \langle \xi_1, \xi_2 \rangle_D \in \mathbb F_2,
```

and it is nondegenerate exactly where $`t(D) = 1`$.

## Step 3: twisting

We use the Weil pairing definition of Poonen and Stoll, §12.2, with the global lift a cocycle, so that their $`\bar\epsilon`$ is 0. Lift $`\xi_1`$ to $`\rho \in H^1(\mathbb Q, E^{(D)}[4])`$. At each place take $`P_v \in E^{(D)}(\mathbb Q_v)`$ with Kummer class $`\xi_1`$, and $`\tau_v \in H^1(\mathbb Q_v, E[2])`$ with $`\iota(\tau_v) = \rho_v - \delta_4(P_v)`$, where $`\iota`$ comes from $`E[2] \subset E[4]`$. Then $`t(D) = \sum_v \langle \tau_v, \xi_2 \rangle_v`$, with $`\langle\ ,\ \rangle_v`$ the local pairing through the Weil pairing $`e`$.

Take $`D, D_0 \in \mathcal F`$ in the same class at 2. Then $`D' = D/D_0`$ is a square at 2, $`d`$ and $`\infty`$. Let $`\psi`$ be the $`\mathbb F_2`$-valued character of $`\mathbb Q(\sqrt{D'})`$. As sets $`E^{(D)}[4] = E^{(D_0)}[4] = E[4]`$, and the actions differ by $`\sigma \cdot_D x = \sigma \cdot_{D_0} x + \psi(\sigma)\, \sigma(2x)`$. So for a cochain $`c`$ with values in $`E[2]`$, $`\rho_0 + c`$ is a cocycle for $`E^{(D)}[4]`$ lifting $`\xi_1`$ exactly when

```math
dc = \psi \cup \xi_1 .
```

$`\psi \cup \xi_1`$ is trivial at every place: $`\psi = 0`$ at 2, $`d`$ and $`\infty`$, $`\xi_1 = 0`$ at $`p \mid D'`$, and both are unramified elsewhere. So by Step 1 such a $`c`$ exists unramified outside $`S' = S \cup \{p \mid D'\}`$, and $`\rho_0`$ exists unramified outside $`S \cup \{p \mid D_0\}`$.

At $`v \in S`$, $`\psi_v = 0`$ and $`E^{(D)} \cong E^{(D_0)}`$ over $`\mathbb Q_v`$, so keeping $`P_v`$, $`\tau_v`$ grows by $`c_v`$. At $`p \mid DD_0`$ the local groups are 0, and at the other places every class is unramified and the terms are 0. So

```math
t(D) + t(D_0) = \sum_{v \in S} \langle c_v, \xi_2 \rangle_v .
```

$`\xi_1 \cup \xi_2`$, through $`e`$, is trivial at every place, as both classes lie in the isotropic local images. By Step 1, $`\xi_1 \cup \xi_2 = db`$ with $`b \in C^1(G_S, \mathbb F_2)`$. Then $`M = \psi \cup b + c \cup \xi_2`$ has $`dM = \psi \cup \xi_1 \cup \xi_2 + \psi \cup \xi_1 \cup \xi_2 = 0`$, a 2-cocycle on $`G_{S'}`$ with values in $`\mu_2`$, whose invariants add to 0. At $`v \in S`$ it is $`c_v \cup \xi_2`$, and outside $`S'`$ it is unramified. So

```math
t(D) + t(D_0) = \sum_{p \mid D'} \mathrm{inv}_p M .
```

## Step 4: the term at p

Let $`p \mid D'`$ and $`\varphi`$ a Frobenius at $`p`$. It acts on $`E[2]`$ as a 3-cycle, without fixed points. So on $`G_p`$, $`\xi_i = de_i`$ for one $`e_i \in E[2]`$. Then $`\sigma \mapsto c(\sigma) + \psi(\sigma)\, \sigma e_1`$ is a cocycle on $`G_p`$, so a coboundary, as $`H^1(\mathbb Q_p, E[2]) = 0`$. Substituting it, $`M`$ differs on $`G_p`$ by a coboundary from $`\psi \cup \beta_p`$, with

```math
\beta_p = b + h, \qquad h(\sigma) = e\bigl(e_1, \xi_2(\sigma)\bigr), \qquad d\beta_p = \xi_1 \cup \xi_2 + dh = 0 \text{ on } G_p .
```

So $`\beta_p`$ is an unramified character of $`G_p`$, and $`\psi`$ is ramified there, as $`v_p(D')`$ is odd. So $`\mathrm{inv}_p M = \beta_p(\varphi) = \beta_p(\varphi^3)`$. $`\varphi^3`$ fixes $`E[2]`$, so $`h(\varphi^3) = e(e_1, (\varphi^3 - 1)e_2) = 0`$, and $`\mathrm{inv}_p M = b(\varphi^3)`$.

## Step 5: the term is a Rédei symbol

Embed $`E[2]`$ in $`\mathbb F_2^{\{\theta, \theta', \theta''\}}`$ by $`T \mapsto (e(T, T_\theta), e(T, T_{\theta'}), e(T, T_{\theta''}))`$, so that $`e`$ is the dot product. The $`\theta`$-coordinate of $`\xi_i`$ on $`G_L`$ is the character $`y_i`$ of $`L(\sqrt{\xi_i})/L`$. Let $`F = L(\sqrt{\xi_1})`$, and take $`\alpha \in F`$ with $`N_{F/L}(\alpha) = \xi_2`$ and $`F(\sqrt\alpha)/F`$ unramified outside $`S`$, as in Step 6. For $`g \in G_L`$, $`g\sqrt\alpha = (-1)^{b_L(g)} \sqrt{\alpha}`$ if $`y_1(g) = 0`$, and $`(-1)^{b_L(g)} \sqrt{\xi_2}/\sqrt{\alpha}`$ if $`y_1(g) = 1`$. This gives $`db_L = y_2 \cup y_1`$, so $`b'_L = b_L + y_1 y_2`$ has $`db'_L = y_1 \cup y_2`$.

$`g \mapsto (\xi_1(g), \xi_2(g), g\vert_{E[2]})`$ maps $`G_{\mathbb Q}`$ onto $`\Gamma_0 = (V \oplus V) \rtimes S_3`$, $`V = E[2]`$. On $`G_{\mathbb Q(E[2])}`$ the image is a submodule of $`V \oplus V`$. A proper one is $`V \otimes W`$ for a line $`W`$, as $`V`$ is irreducible with endomorphisms $`\mathbb F_2`$. Then a combination of $`\xi_1, \xi_2`$ would vanish there and so come from $`H^1(S_3, V) = 0`$, which it does not.

Take coset representatives $`s_i`$ of $`G_L`$ over the permutations $`(0, 0, \sigma_i)`$ of $`\Gamma_0`$, write $`g s_i = s_{g(i)} h_i(g)`$, and transfer cochains by

```math
\mathrm{Cor}\, f(g) = \sum_i f\bigl(h_i(g)\bigr), \qquad \mathrm{Cor}\, \omega(g, g') = \sum_i \omega\bigl(h_{g'(i)}(g), h_i(g')\bigr),
```

which commute with $`d`$, as $`h_i(gg') = h_{g'(i)}(g)\, h_i(g')`$. As $`\xi_k(s_i) = 0`$, $`y_k(h_i(g)) = \xi_k(g)_{g(i)}`$, and with $`k = g'(i)`$

```math
\mathrm{Cor}(y_1 \cup y_2)(g, g') = \sum_k \xi_1(g)_{g(k)}\, \xi_2(g')_k = e\bigl(\xi_1(g), g\,\xi_2(g')\bigr) = (\xi_1 \cup \xi_2)(g, g') .
```

The script checks this on $`\Gamma_0`$, of order 96, at all 9,216 pairs, and that $`\xi_1 \cup \xi_2`$ is no coboundary on $`\Gamma_0`$ alone, so $`b`$ needs $`\alpha`$. So $`b = \mathrm{Cor}\, b'_L`$ has $`db = \xi_1 \cup \xi_2`$, and it is unramified outside $`S`$, as $`F(\sqrt\alpha, \sqrt{\xi_2})`$ is. Steps 3 and 4 hold for any such $`b`$.

$`\varphi^3`$ fixes $`E[2]`$, so it fixes every coset, and $`h_i(\varphi^3) = s_i^{-1} \varphi^3 s_i`$ has $`y_k = \xi_k(\varphi^3)_i = 0`$. It is a Frobenius at $`\mathfrak p = p\mathcal O_L`$, prime as $`p`$ is inert in $`L`$. $`\mathfrak p`$ splits in $`F`$, as $`y_1(\mathrm{Frob}_{\mathfrak p}) = 0`$, and $`h_i(\varphi^3)`$ is a Frobenius at one of its primes $`\mathfrak P`$, where $`b_L`$ is 1 exactly when $`\mathfrak P`$ is inert in $`F(\sqrt\alpha)`$. The two primes over $`\mathfrak p`$ behave alike, as their Frobenius values multiply to that of $`N_{F/L}(\alpha) = \xi_2`$ at $`\mathfrak p`$, which is trivial. So, with $`\mathfrak P_p`$ either prime,

```math
b(\varphi^3) = \sum_{i=0}^{2} b_L\bigl(s_i^{-1} \varphi^3 s_i\bigr) = \bigl[\mathfrak P_p \text{ is inert in } F(\sqrt\alpha)\bigr], \qquad t(D) + t(D_0) \equiv \#\bigl\{p \mid D' : \mathfrak P_p \text{ is inert in } F(\sqrt\alpha)\bigr\} \pmod 2 .
```

## Step 6: the field of P_d

Let $`\xi_1`$ be the class of the point of $`E^{(-m_0)}`$, with $`m_0 = 11`$ at 43 and 43 at 163, and $`\alpha = \chi\beta`$ with $`\beta`$ and $`\chi`$ of (255). The script finds:

- $`N_{F/L}(\alpha)`$ is a nonzero Selmer class other than $`\xi_1`$, so it serves as $`\xi_2`$;
- the ideal $`(\alpha)`$ is a square, and the conductor of $`F(\sqrt\alpha)/F`$ is a power of 2, of norm 16 at 43 and 1024 at 163, so $`F(\sqrt\alpha)/F`$ is unramified outside 2 and $`\infty`$;
- $`\mathbb Q[y]/(P_d) \cong F(\sqrt\alpha)`$;
- no prime of the index of $`P_d`$ is inert in $`L`$.

So at an odd $`p`$ inert in $`L`$, $`P_d \bmod p`$ factors as $`p`$ does in $`F(\sqrt\alpha)`$. There $`\mathfrak p = \mathfrak P \mathfrak P'`$ with both primes of degree 3, both split or both inert. So $`P_d`$ is four cubics or two sextics, and $`\mathfrak P_p`$ is inert in $`F(\sqrt\alpha)`$ exactly when $`p \in \mathcal S_d`$.

## Step 7: four base cases

$`D'`$ is $`mm_0`$ up to squares. Primes dividing both cancel, and 2 does not appear, as $`m`$ and $`m_0`$ share their class at 2. So by Steps 3–6, for $`-m, -m_0 \in \mathcal F`$ in the same class at 2:

```math
t(-m) + t(-m_0) \equiv n(m) + n(m_0) \pmod 2 .
```

`ellrank`'s $`s`$, the rank of $`Ш[2]/2Ш[4]`$, gives $`t = [s = 2]`$. At the least $`m`$ of each class:

| $`d`$ | class | $`m`$ | `ellrank` $`[r_1, r_2, s]`$ | $`n(m)`$ | $`t`$ |
|---|---|---|---|---|---|
| 43 | $`m \equiv 3 \pmod 8`$ | 11 | [2, 2, 0] | 1 | 0 |
| 43 | $`m \equiv 7 \pmod 8`$ | 23 | [0, 0, 2] | 0 | 1 |
| 43 | $`n \equiv 1 \pmod 8`$ | 4 | [0, 0, 2] | 0 | 1 |
| 43 | $`n \equiv 5 \pmod 8`$ | 52 | [2, 2, 0] | 1 | 0 |
| 163 | $`m \equiv 3 \pmod 8`$ | 43 | [2, 2, 0] | 1 | 0 |
| 163 | $`m \equiv 7 \pmod 8`$ | 47 | [0, 2, 0] | 1 | 0 |
| 163 | $`n \equiv 1 \pmod 8`$ | 4 | [0, 0, 2] | 0 | 1 |
| 163 | $`n \equiv 5 \pmod 8`$ | 212 | [0, 0, 2] | 0 | 1 |

Where $`r_1 = 2`$, $`t = 0`$ follows from the points alone, as their classes lie in the kernel of the pairing. In all eight, $`t = 1 + n(m)`$. So $`t(-m) \equiv 1 + n(m)`$ at every $`-m \in \mathcal F`$, which proves the theorem.

## The corollary

Where $`n(m)`$ is even, the pairing is nondegenerate. The classes of points lie in its kernel, so $`E^{(-m)}(\mathbb Q)/2 = 0`$ and the rank is 0. Then $`Ш[2] = \mathrm{Sel}_2`$. $`2Ш[4]`$ lies in the kernel, as $`\langle 2y, z \rangle = \langle y, 2z \rangle = 0`$ for $`z \in Ш[2]`$, so it is 0. So $`Ш[4] = Ш[2]`$ and $`Ш[2^\infty] = Ш[2] \cong (\mathbb Z/2)^2`$. So $`\mathrm{Sel}_{2^\infty}(E^{(-m)})`$ is finite, and [Burungale and Tian](https://arxiv.org/abs/2506.03465), Theorem 1.1 in its form for curves over $`\mathbb Q`$, give $`L(E^{(-m)}, 1) \ne 0`$: for a CM curve and any prime $`p`$, corank 0 of $`\mathrm{Sel}_{p^\infty}`$ gives analytic rank 0.

Steps 1–4 of [inert-254.md](inert-254.md) then give the BSD side of (254) at 43 and 163 as at 11 and 19: they rest on the BSD formula of Burungale and Flach and on local terms that [inert_sha.py](../laws/inert_sha.py) checks on all 16 classes at all five fields. With $`I = s = 0`$:

```math
\frac{\sqrt{dm}\, L(E^{(-m)}, 1)}{\Omega} = 2\, \#Ш(E^{(-m)}) = 8u, \qquad u \text{ odd}.
```

Where $`n(m)`$ is odd, the pairing is 0. If $`L(E^{(-m)}, 1) \ne 0`$, then $`E^{(-m)}(\mathbb Q)`$ is finite by Coates and Wiles and $`Ш`$ is finite by Rubin, so $`\mathrm{Sel}_2 = Ш[2]`$. The pairing is nondegenerate on the finite $`Ш`$, so the orthogonal of $`Ш[2]`$ is $`2Ш`$, and $`Ш[2] \subset 2Ш[4]`$. So $`2 : Ш[4] \to Ш[2]`$ is onto and $`\#Ш[4] = 16`$. $`\#Ш[2^\infty]`$ is a square, as the pairing is alternating and nondegenerate on it, and at least 16, so $`32 \mid 2\,\#Ш`$.

## The check

The script runs `ellrank` at every twist with $`I + s = 0`$: all 58,767 with $`m \le 2 \cdot 10^6`$ at 43 and all 22,664 with $`m \le 10^6`$ at 163. $`s = 2`$ exactly where $`n(m)`$ is even, at 29,541 and 11,447 twists. This checks the theorem with no use of $`L`$-values or $`g_-`$, and proves rank 0 at each of those twists by itself.

It also explains a control of [inert_cassels.py](../laws/inert_cassels.py). An $`\alpha'`$ with $`N(\alpha') = \xi_2`$ exactly, from `rnfisnorm`, depends on the representative of $`\xi_2`$:

- for $`N(\chi\beta)`$, $`F(\sqrt{\alpha'})/F`$ is unramified outside $`S`$, and the symbol of $`\alpha'`$ is that of $`\alpha`$ times $`(\chi/p)`$. Its $`b`$ differs from that of $`\alpha`$ by the character of $`\mathbb Q(\sqrt\chi)`$, which adds 0 to the sum over $`p \mid D'`$ by Hilbert reciprocity, as $`D'`$ is a square at 2, $`d`$ and $`\infty`$;
- for the class of the second point of $`E^{(-11)}`$ at 43, $`F(\sqrt{\alpha'})/F`$ is ramified at 3, outside $`S`$, and the symbol agrees with $`\mathcal S_{43}`$ at about half the primes of each class mod 8: 405 of 797 at $`p \equiv 3`$.

## What the proof rests on

- The Weil pairing definition of the Cassels–Tate pairing (Poonen and Stoll, §12.2), its alternation (Cassels), Poitou–Tate duality and Hilbert reciprocity.
- For the corollary, Theorem 1.1 of Burungale and Tian, Coates and Wiles, Rubin's finiteness of Ш, and the BSD formula of Burungale and Flach.
- PARI, in exact steps: the class group and units of $`L`$, certified by `bnfcertify`; local squares by `nfislocalpower`; the norm and the valuations of $`\alpha`$, and `nfisisom`.
- `ellrank`'s $`s`$ at the base cases with $`r_1 = 0`$: $`m = 4`$ and 23 at 43, and 4, 47 and 212 at 163. PARI computes $`s`$ unconditionally.
- The identity $`\xi_1 \cup \xi_2 = \mathrm{Cor}(y_1 \cup y_2)`$ on $`\Gamma_0`$, and the assembly of Step 7, checked in core Lean in [Inert255.lean](../lean/ThetaLaws/Ternary/Inert255.lean).
