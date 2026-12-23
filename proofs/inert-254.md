# Proof: Ш of the imaginary twists where 2 is inert, law (254) at d = 11, 19, 43 and 67

The statement is on [inert-2.md](../docs/inert-2.md), and the notation is on [notation.md](../docs/notation.md). The finite checks are in [inert_sha.py](../laws/inert_sha.py), output in [inert_sha.txt](../results/inert_sha.txt).

Let $`d = 11`$, 19, 43 or 67, $`K = \mathbb Q(\sqrt{-d})`$, $`E`$ the curve $`[0, -1, 1, -7, 10]`$ at $`d = 11`$, $`[0, 0, 1, -38, 90]`$ at 19, $`[0, 0, 1, -860, 9707]`$ at 43 and $`[0, 0, 1, -7370, 243528]`$ at 67, with CM by $`\mathcal O_K`$, and $`\Omega`$ its real period. Let $`-m`$ be a fundamental discriminant with $`d \nmid m`$, $`E' = E^{(-m)}`$ in its minimal model, and $`\Omega(E')`$ its real period. Let $`I(m)`$ be the number of odd primes of $`m`$ inert in $`K`$, plus 1 if $`8 \mid m`$, and $`s(m)`$ the number of primes of $`m`$ split in $`K`$ with $`a_p(E)`$ even. The claim: if $`L(E', 1) \ne 0`$, then

```math
\frac{\sqrt{dm}\, L(E', 1)}{\Omega} = 2^{1 + I(m) + 2s(m)}\, \#Ш(E'), \qquad \#Ш(E') = \Bigl(\frac{g_\pm(m)}{2^{\lfloor I(m)/2 \rfloor + s(m)}}\Bigr)^2
```

## Step 1: BSD for $`E'`$

$`E'`$ has CM by $`\mathcal O_K`$. [Burungale and Flach](https://arxiv.org/abs/2206.09874), Corollary 2, give the BSD formula over $`\mathbb Q`$ at every prime, 2 included, and note after it that every CM elliptic curve over $`\mathbb Q`$ with $`L(E, 1) \ne 0`$ meets its hypotheses, with $`F = K`$ and $`F^+ = \mathbb Q`$. Their proof passes from $`E'/K`$ to $`\mathrm{Res}_{K/\mathbb Q}\, E'_K`$, isogenous to $`E' \times E'^{(-d)}`$, and uses the invariance of the BSD quotient under Weil restriction and isogeny. So where $`L(E', 1) \ne 0`$:

```math
\frac{L(E', 1)}{\Omega(E')} = \frac{\#Ш(E')}{\#E'(\mathbb Q)^2} \prod_p c_p(E')
```

## Step 2: no torsion

$`E[2]`$ is a module over $`\mathcal O_K/2 = \mathbb F_4`$, free of rank 1, as 2 is inert. $`\mathrm{Gal}(\bar{\mathbb Q}/K)`$ acts $`\mathbb F_4`$-linearly, through $`\mathbb F_4^\times \cong \mathbb Z/3`$, and complex conjugation acts semilinearly, so not trivially. So the image in $`S_3`$ holds a transposition. An image of order 2 would fix a point of $`E[2]`$, and $`E(\mathbb Q)[2] = 0`$, as PARI's `elltors` gives, so the image is all of $`S_3`$. So the 2-division field is an $`S_3`$ field holding $`K`$, the fixed field of $`A_3`$. Twisting keeps it, so $`E'(\mathbb Q)[2] = 0`$.

For an odd prime $`\ell`$, take a prime $`p \nmid 2d\ell m`$ with $`(p/d) = -1`$ and $`p \not\equiv -1 \pmod \ell`$, as Dirichlet allows. $`p`$ is inert in $`K`$, so $`\#E'(\mathbb F_p) = p + 1`$, which $`\ell`$ does not divide. Torsion prime to $`p`$ injects into $`E'(\mathbb F_p)`$, so $`E'(\mathbb Q)[\ell] = 0`$.

## Step 3: the Tamagawa numbers at odd $`p \mid m`$

$`E`$ has good reduction at $`p`$, and $`E'`$ is its twist by a character ramified at $`p`$, of type $`I_0^*`$. By Tate's algorithm, $`c_p(E')`$ is 1 plus the number of roots in $`\mathbb F_p`$ of the 2-division cubic of $`E`$. By Step 2, $`\mathrm{Frob}_p`$ is a transposition where $`p`$ is inert in $`K`$, and in $`A_3`$ where $`p`$ splits. So:

- at inert $`p`$, the cubic has one root and $`c_p = 2`$;
- at split $`p`$, it has three roots or none, so $`c_p = 4`$ or 1. It has a root exactly when $`\#E(\mathbb F_p) = p + 1 - a_p`$ is even, so $`c_p = 4`$ exactly where $`a_p`$ is even.

So $`\prod_{p \mid m,\ p \text{ odd}} c_p = 2^{I(m) - [8 \mid m]}\, 4^{s(m)}`$.

## Step 4: the terms at 2 and d

Let $`R(m) = \sqrt{dm}\, \Omega(E')/\Omega`$. Then $`R(m) = 2`$ if $`8 \mid m`$ and 1 otherwise, $`c_2(E') = 1`$ and $`c_d(E') = 2`$.

These depend only on the class of $`-m`$ in $`\mathbb Q_2^\times/\square`$ and in $`\mathbb Q_d^\times/\square`$. $`c_2`$ and $`c_d`$ depend only on $`E'`$ over $`\mathbb Q_2`$ and $`\mathbb Q_d`$, so on these classes. For $`R`$, let $`W`$ be a model of $`E`$ with $`a_1 = a_3 = 0`$, reached by a change of variables of 2-power scale, and $`W^{(D)}`$ its twist $`y^2 = x^3 + a_2 D x^2 + a_4 D^2 x + a_6 D^3`$ at $`D = -m`$. The real period of $`W^{(D)}`$ is a fixed period of $`W`$ over $`\sqrt{\lvert D \rvert}`$, as $`W^{(D)}(\mathbb R)`$ is connected. At odd $`p \mid D`$, $`v_p(\Delta)`$ is 6, and at $`d`$ it is that of $`E`$, so $`W^{(D)}`$ is minimal at every odd prime. So $`R(m)`$ is a fixed number times the 2-power scale that makes $`W^{(D)}`$ minimal at 2. That depends only on $`D`$ up to the square of a 2-adic unit, and for fundamental $`D`$ of fixed $`v_2(D)`$ that is the class in $`\mathbb Q_2^\times/\square`$.

Negative fundamental discriminants fill 8 classes at 2 and 2 at $`d`$. inert_sha.py checks all three terms at every fundamental $`-m`$ with $`m \le 20{,}000`$ at $`d = 11`$ and $`m \le 7{,}500`$ at 19, which covers the 16 classes. It does the same at 43, 67 and 163, to 2,000, 2,000 and 6,000, again in all 16 classes. Steps 1–5 use no more of $`d`$ than $`d \equiv 3 \pmod 8`$, so they hold at all five fields, and only Step 6 needs (190). [inert-255.md](inert-255.md) uses them at 43 and 163.

## Step 5: the parity

$`(-m/d) = 1`$ exactly when $`I(m)`$ is odd. By reciprocity $`(-d/p) = (p/d)`$ at odd $`p \ne d`$, so $`p`$ is inert exactly when $`(p/d) = -1`$. With $`(-1/d) = (2/d) = -1`$, as $`d \equiv 3 \pmod 8`$:

- at odd $`m`$ and at $`m = 4n`$ with $`n`$ odd, $`(-m/d) = -(-1)^{I(m)}`$;
- at $`m = 8n'`$, $`(-m/d) = (-1)(-1)^3 (n'/d) = (-1)^{I(m) - 1}`$.

## Step 6: the law

By Steps 1–4, $`\sqrt{dm}\, L(E', 1)/\Omega = R(m) \cdot \#Ш \cdot 1 \cdot 2 \cdot 2^{I(m) - [8 \mid m]}\, 4^{s(m)} = 2^{1 + I(m) + 2s(m)}\, \#Ш`$. By (190), proved at $`d = 11`$, 19 and 67 on [inert-190.md](inert-190.md) with $`(c_+, c_-) = (4, 2)`$, the left side is $`4 g_+(m)^2`$ where $`(-m/d) = 1`$, and $`I(m)`$ is then odd by Step 5, so $`\#Ш = (g_+(m)/2^{(I(m) - 1)/2 + s(m)})^2`$. It is $`2 g_-(m)^2`$ where $`(-m/d) = -1`$, with $`I(m)`$ even, so $`\#Ш = (g_-(m)/2^{I(m)/2 + s(m)})^2`$. This proves (254) at $`d = 11`$, 19 and 67. At $`d = 43`$, (190) is proved on [inert-190.md](inert-190.md) with $`c_+ = 4`$ and $`c_- = 8`$, so the left side is $`4 g_+(m)^2`$ or $`8 g_-(m)^2`$ and $`\#Ш = c_\pm\, g_\pm(m)^2 / 2^{1 + I(m) + 2s(m)}`$, which is (254) at 43.

## What the proof rests on

- The BSD formula of Burungale and Flach over $`\mathbb Q`$ and Tate's algorithm, both published.
- (190) at $`d = 11`$, 19, 43 and 67.
- PARI's minimal models, periods, Tamagawa numbers and torsion at one $`m`$ in each of the 16 classes, and the absence of rational 2-torsion on $`E`$.
- Steps 5 and 6 in core Lean, with the BSD formula, the torsion, the Tamagawa numbers, the terms at 2 and $`d`$ and (190) as named hypotheses ([Inert254.lean](../lean/ThetaLaws/Ternary/Inert254.lean)): $`\prod_{p \mid m \text{ odd}} c_p = 2^{\#\text{inert}}\, 4^{s}`$, $`\sqrt{dm}\, L(E', 1)/\Omega = 2^{1 + I + 2s}\, \#Ш`$, the parity step ($`(-m/d) = 1`$ exactly when $`I(m)`$ is odd, from the multiplicativity of $`(\cdot/d)`$, $`(-1/d) = (2/d) = -1`$ and reciprocity at the primes of $`m`$), $`2^{1 + I + 2s}\, \#Ш = c_\pm\, g_\pm(m)^2`$, and, for $`c_+ = 4`$ and $`c_- = 2`$, $`g_\pm(m) = 2^{\lfloor I/2 \rfloor + s} h`$ with $`\#Ш = h^2`$. At $`d = 43`$ only the form with $`c_\pm`$ is stated. The hypotheses hold together at $`d = 11`$, $`m = 3`$ and $`m = 7896`$.
