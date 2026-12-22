# Every CM curve over Q

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status.md](status.md).

(48) puts the squares of the laws on the other pages in one form, for every elliptic curve over $`\mathbb Q`$ with complex multiplication: mod $`p`$, $`\sqrt p\, L(E^{(p^*)}, 1)/\Omega`$ is a central value of $`\psi^p`$, with no constant and no sign, at split and inert primes alike. (49) extends it to every weight at split primes, and (50) gives the $`p`$-adic logarithm of a rational point where that central value vanishes by its sign. (53) does the same for Hopkins's characters of conductor a prime over $`p`$, over the six fields $`\mathbb Q(\sqrt{-d})`$ of class number 1 with $`d \equiv 3 \pmod 4`$ prime, and (55) over $`\mathbb Q(\sqrt{-2})`$. Mod $`p`$ it gives Ш of a twist of the curve, as Ônishi and Goto have it over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$. (56) carries it to every weight, (57) and (60) to characters of every order, and (59) to the inert primes, and (61)–(63) give its sign. (54), (64) and (65) give its power of 2: from the 2-division cubic, from an $`S_4`$ quartic at $`d = 43`$ and 163, and at $`d = 11`$, 19 and 67 from the spin of a prime of $`K(E[2])`$, which is no Frobenius class.

$`E`$ is an elliptic curve over $`\mathbb Q`$ of conductor $`N`$ with complex multiplication by an order of discriminant $`D`$, $`\psi`$ is its Hecke character, and $`\Omega^+`$ and $`\Omega^-`$ are its real and imaginary periods. For a prime $`p \nmid 6N`$ let $`p^* = (-1)^{(p-1)/2}\, p`$, and let $`\Omega = \Omega^+`$ at $`p \equiv 1`$ and $`\Omega = \Omega^-`$ at $`p \equiv 3 \pmod 4`$. Then

```math
\text{(48)}\quad V(k) = \frac{(k-1)!\, \pi^{k-1}\, L(\psi^{2k-1}, k)}{\Omega^{2k-1}}, \qquad V\bigl(\tfrac{p+1}{2}\bigr) \equiv \frac{\sqrt p\, L(E^{(p^*)}, 1)}{\Omega} \pmod p
```

- Both sides are rational. $`\psi^p`$ has weight $`p + 1`$ and level $`N`$. Its coefficient at a prime $`q \nmid N`$ is $`\alpha^p + \bar\alpha^p`$, with $`\alpha + \bar\alpha = a_q(E)`$ and $`\alpha \bar\alpha = q`$, at split and inert $`q`$ alike. A rational factor in $`\Omega`$ changes both sides alike mod $`p`$, by Fermat, so (48) depends only on the isogeny class of $`E`$.
- (48) has no constant and no sign. The laws above carry powers such as $`3^{-t}`$ in (39) and $`(4/7)^m`$ in (17), as they take $`\pi/\sqrt3`$ or $`2\pi/\sqrt7`$ for $`\pi`$: $`(2\pi/\sqrt{|D|})^{k-1} = (4/|D|)^{(p-1)/4}\, \pi^{k-1}`$ at $`p \equiv 1 \pmod 4`$. Squared, (17) is (48) for 49a1 at $`p \equiv 1 \pmod 4`$, and (39) is (48) for 36a1 and its twists by $`-1`$ and $`\pm 2`$.
- $`(\Omega^-/\Omega^+)^2`$ is $`|D|`$ times a rational square at all 91 curves checked. So with $`\Omega^+`$ at $`p \equiv 3 \pmod 4`$ the right side gains $`(|D|/p)`$, which is $`-1`$ exactly at split $`p`$ there.
- Formally, mod a prime over $`p`$, $`\alpha^{p-1} \equiv 1`$ at split $`p`$ and $`\alpha^p \equiv \bar\alpha`$ at inert $`p`$. So $`\psi^p\, N^{-(p+1)/2}`$ agrees mod $`p`$ with $`\psi\, (N(\cdot)/p)\, N^{-1}`$ or its conjugate, whose $`L`$-series is that of $`E^{(p^*)}`$ at $`s = 1`$. At split $`p`$, Katz's $`p`$-adic $`L`$-function gives congruences of this kind, and Nomoto (§2.1) derives one for $`y^2 = x^3 + px`$, with a quartic character. At inert $`p`$, Andreatta and Iovita build a Katz type $`p`$-adic $`L`$-function, but it interpolates only characters whose conductor is divisible by $`p^2`$. That excludes $`\psi^p`$, which is unramified at $`p`$, and $`\psi \otimes (\cdot/p)`$. They cite Fujiwara and Bannai–Kobayashi for lower bounds on the valuations of these values at inert $`p`$, not for their residues. No source found gives (48).
- The check takes, for each of the 13 orders of class number 1, the curve of least conductor among its quadratic twists, and its twists by $`-4`$, $`\pm 8`$, $`-3`$, $`5`$ and $`-7`$: 91 curves. $`L(\psi^p, k)`$ is PARI's, from these coefficients.
- (48) came from the squares of (17) and (39): their powers of 7 and 3 are those of $`2\pi/\sqrt{|D|}`$.

At split $`p`$, (48) holds at every weight. For $`j \ge 0`$ let $`\Omega_j = \Omega^+`$ when $`j + (p-1)/2`$ is even and $`\Omega_j = \Omega^-`$ when it is odd, and let $`V(k + j)`$ take $`\Omega_j`$ for $`\Omega`$. With $`a_p = a_p(E)`$,

```math
\text{(49)}\quad V\bigl(\tfrac{p+1}{2} + j\bigr) \equiv \Bigl(\frac{-1}{p}\Bigr)^{j} a_p^{-2j}\, \frac{j!\, \pi^j\, p^{\,j+1/2}\, L\bigl(\psi^{2j+1} \otimes (\cdot/p),\, j+1\bigr)}{\Omega_j^{2j+1}} \pmod p, \qquad p \text{ split}
```

- $`j = 0`$ is (48). $`\psi^{2j+1} \otimes (\cdot/p)`$ has weight $`2j + 2`$ and level $`Np^2`$, and both values are central. Both sides are rational.
- $`a_p^{-2j}`$ is $`\rho^{-2j}`$ mod $`p`$, with $`\rho`$ the unit root of the (18) line of (48). Katz's $`p`$-adic $`L`$-function gives congruences of this shape at split $`p`$.
- At inert $`p`$, $`\alpha^p \equiv \bar\alpha`$ pairs $`\psi^{p+2j}`$ with $`\psi^{2j-1} \otimes (\cdot/p)`$ in place of $`\psi^{2j+1} \otimes (\cdot/p)`$. (50) is the case $`j = 1`$ where $`E^{(p^*)}`$ has root number $`-1`$.

At inert $`p`$ where $`E^{(p^*)}`$ has root number $`-1`$, $`L(E^{(p^*)}, 1) = 0`$, but $`V(k + 1)`$ is not, and it gives the $`p`$-adic logarithm of a rational point. Let $`\Omega`$ be the period of (48) and $`\Omega'`$ the other one, $`c_4`$ and $`c_6`$ those of a minimal model of $`E`$, and $`E^{(p^*)} : y^2 = x^3 - 27 c_4 p^{*2} x - 54 c_6 p^{*3}`$. $`P \in E^{(p^*)}(\mathbb Q)`$ has infinite order and canonical height $`\hat h(P)`$, and $`\log_p`$ is the $`p`$-adic logarithm of $`dx/2y`$. $`E_{p+1}(c_4, c_6)`$ is the Eisenstein series of weight $`p + 1`$, written in $`E_4`$ and $`E_6`$, at $`E_4 = c_4`$ and $`E_6 = c_6`$. Then, with $`k = (p+1)/2`$,

```math
\text{(50)}\quad \frac{k!\, \pi^k\, L(\psi^{p+2}, k+1)}{\Omega'^{\,p+2}} \equiv -\frac{1}{16} \Bigl(\frac{-1}{p}\Bigr) \Bigl(\frac{\Omega}{\Omega'}\Bigr)^{2} E_{p+1}(c_4, c_6)^2\, \frac{\sqrt p\, L'(E^{(p^*)}, 1)}{\Omega\, \hat h(P)}\, \log_p(P)^2 \pmod p
```

- All factors but $`\log_p(P)`$ are rational, and the right side does not depend on $`P`$. $`\hat h`$ is PARI's `ellheight`, and $`P`$ comes from `ellheegner`.
- $`E_{p+1}(c_4, c_6)`$ plays the part of the $`p`$-adic period. $`E_{p-1}(c_4, c_6) \equiv 0`$ at every case, as $`E`$ is supersingular at $`p`$. A change of model by a rational scale multiplies both sides mod $`p`$ by the same fourth power of it, which is why $`E_{p+1}`$ enters squared.
- Where $`p \mid \log_p(P)`$, and where $`E^{(p^*)}`$ has analytic rank 3, the right side is 0 mod $`p`$; so is the left at every such case checked.
- Formally, at inert $`p`$, $`\psi^{p+2} N^{-(k+1)} \equiv \psi\, (N(\cdot)/p)\, N^{-1}`$ mod $`p`$, so $`V(k + 1)`$ stands at the character of $`E^{(p^*)}`$, where the complex value vanishes. Burungale, Kobayashi and Ota prove that Rubin's $`p`$-adic $`L`$-function, at such characters, gives the logarithm of a rational point, for curves with good supersingular reduction at $`p`$ and root number $`-1`$. Here the curve of rank 1 is $`E^{(p^*)}`$, whose reduction at $`p`$ is additive, and both sides are classical values. No source found gives (50).

Over the six fields $`K = \mathbb Q(\sqrt{-d})`$ of class number 1 with $`d \equiv 3 \pmod 4`$ prime, $`d = 7, 11, 19, 43, 67, 163`$, let $`E`$ be the curve of conductor $`d^2`$ with complex multiplication by $`\mathcal O_K`$, 49a1 at $`d = 7`$. At a prime $`p \gt 3`$, $`p \equiv 3 \pmod 4`$, split in $`K`$, let $`\mathfrak p`$ be a prime over $`p`$ and $`\varphi((\beta)) = (\beta/\mathfrak p)\, \beta`$, Hopkins's character of conductor $`\mathfrak p`$, as in (52). Let $`k = (p+1)/2`$, $`e_k = \sum'_{\lambda \in \Lambda} \lambda^{-k}`$ over the period lattice $`\Lambda`$ of a minimal model of $`E`$, $`E_k(c_4, c_6)`$ as in (50), and $`z_d = (1 + \sqrt{-d})/2`$. Then

```math
\text{(53)}\quad U(p) = \frac{p^{1/4}\, |L(\varphi, 1)|}{\pi\, |\eta(z_d)|^2} \in \mathbb Z, \qquad U(p)^2 \equiv (-d)^{-k/2}\, e_k^2 \equiv (-d)^{-k/2}\, h(-p)^2\, E_k(c_4, c_6)^2 \pmod p
```

- $`U(p)`$ is $`H(p)`$ of (52) at $`d = 7`$, and odd there. At the other five it is even. [(214)](inert-2.md#hopkinss-sum) gives the terms of Hopkins's sum that vanish there, and (215) counts them as Gross points. It is divisible by 4 at every prime for $`d = 43`$ and 163, and for 11, 19 and 67 exactly at the primes that [(216)](inert-2.md#hopkinss-sum) names, about a third. $`|U(p)| \lt p/2`$ at all but four cases, all below 1,500, so (53) gives $`U(p)`$. An explicit bound gives $`|U(p)| \lt p`$ from 1,261 on, so $`p \mid U(p)`$ only where $`U(p) = 0`$: Lemma U of [congruences-4.md](../proofs/congruences-4.md). At $`p = 3`$, $`U(3) = 2/3`$ at $`d = 11`$, and $`n(3) = 1/3`$ in (55).
- $`L(\varphi, 1) = 0`$ exactly where $`p \mid e_k`$: at 169 of the 7,736 cases, never at $`d = 7`$, and 75 at $`d = 11`$.
- $`|L(\varphi, 1)|^2`$ is $`L(1)`$ of the twist $`E_\gamma`$ of $`E`$ over $`K`$ by $`\gamma = \pm\sqrt{-d}\, \pi_{\mathfrak p}`$, for $`\pi_{\mathfrak p}`$ a generator of $`\mathfrak p`$, with the sign that makes the conductor odd; it is then $`\mathfrak p^2`$. By PARI, $`U(p)^2 = 4\, t_{\mathfrak p}\, Ш / |E_\gamma(K)_{\mathrm{tors}}|^2`$ at all 152 primes below 500, with Ш the analytic order and $`t_{\mathfrak p} \in \{1, 4\}`$ the Tamagawa number at $`\mathfrak p`$. So (53) gives Ш mod $`p`$ by a Hurwitz-type number in each of the six fields, as Ônishi and Goto do over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$. At $`d = 43`$ and 163, Ш is even wherever $`t_{\mathfrak p} = 1`$.
- At $`d \ne 7`$, [cm-twists-mod-8](https://github.com/nmoinvaz/cm-twists-mod-8) proves this line wherever $`U(p) \ne 0`$, with $`E_\gamma(K) = 0`$ and Ш the true order, from the BSD formula of [Burungale and Flach](https://arxiv.org/abs/2206.09874). Its own lemmas give the Hecke character, the torsion and the period $`4\pi^2|\eta(z_d)|^4/\sqrt p`$. As Ш has square order, $`U(p) \in \mathbb Z`$ there. The congruence is proved in [congruences.md](../proofs/congruences.md) and [congruences-4.md](../proofs/congruences-4.md).
- The second form follows from the first by $`e_k = (-1)^{k/2+1} (B_k/k!)\, E_k(c_4, c_6)`$, $`h(-p) \equiv -2B_k \pmod p`$ and Mordell's $`((p-1)/2)! \equiv \pm 1`$. With the sign, $`e_k \equiv (-1)^{(p-3)/4}\, h^*(-p)\, E_k(c_4, c_6)`$, for $`h^* = \pm h(-p) \equiv 1 \pmod 4`$. This holds exactly at all 118 cases below 400.
- Formally, mod $`\mathfrak p`$, $`\beta^{(p-1)/2} \equiv (\beta/\mathfrak p)`$, so $`\varphi`$ agrees with $`\beta \mapsto \beta^k`$, whose Eisenstein sum over $`\Lambda`$ is $`e_k`$. (48) pairs $`\psi^p`$ with $`\psi\, (N(\cdot)/p)\, N^{-1}`$ in the same way, through both primes over $`p`$. Katz's $`p`$-adic $`L`$-function gives congruences of this kind at split $`p`$. (53) fixes the constant, $`(-d)^{-k/2}`$, which takes the same form in all six fields.
- (53) is the square of $`U(p) \equiv \pm (\sqrt{-d})^{-k/2}\, e_k \pmod{\mathfrak p}`$. (52) gives the sign at $`d = 7`$, where 2 splits; there it depends on $`\pi_{\mathfrak p} \bmod 8`$ alone. [(223)](inert-2.md#hopkinss-sum) gives it at the other five fields for the sum normalized by its principal term, from the generator of the prime mod 8 and the class number mod 4, and so for U(p) itself where U(p) is 2 mod 4.
- At the other five fields, where 2 is inert, the sign against the root $`\sqrt{-d}`$ that is a square mod $`p`$ is $`+`$ at 3,093 of the 6,279 cases with $`U \ne 0`$. Below 6,000 at $`d = 11`$ and 19, it is not a function of $`\pi_{\mathfrak p} \bmod 16`$ and $`U(p) \bmod 8`$. Multiplying by up to two Legendre symbols of $`a + b\, z_d`$, with $`|a| \le 6`$ and $`0 \le b \le 3`$, or of 2, 3, 5, 7, 11 and 13 does not help. At $`d = 11`$, nor does multiplying by $`h(-qp) \bmod 8`$ for $`q \mid 6d`$, or by up to three parities of the counts of non-residues below $`jp/n`$, for $`n = 4, 8, 11, 22, 44`$.
- (53) came from asking whether (52) holds beyond $`d = 7`$. Its fourth power held at all 1,181 primes below 6,000 in the six fields, then (53) at all 7,736 below 50,000. No source found gives (53). Ônishi and Asai treat $`\mathbb Q(i)`$ and Goto $`\mathbb Q(\sqrt{-3})`$. Hopkins writes $`L(\varphi, 1)`$ as a theta sum, with no congruence.

In the setting of (53), let $`f(u) = u^3 - 27c_4 u - 54c_6`$, the 2-division cubic of $`E`$. Mod $`p`$ it has no root or three, and $`t_{\mathfrak p} = 1 + \#\{\text{roots}\}`$. Then

```math
\text{(54)}\quad U(p) \equiv 2 \pmod 4 \ \text{ if } f \text{ has no root mod } p, \qquad 4 \mid U(p) \ \text{ if it has three}, \qquad d = 11, 19, 67
```

- At $`d = 43`$ and 163, $`4 \mid U(p)`$ at every $`p`$. At $`d = 7`$, $`f`$ has three roots and $`U(p)`$ is odd, as in (52).
- So at $`d = 11, 19, 67`$, $`L(\varphi, 1) \ne 0`$ wherever $`f`$ has no root mod $`p`$, and all 128 zeros below 50,000 lie where it has three. $`f`$ has three roots exactly where $`\pi_{\mathfrak p} = a + b\, z_d`$ has $`b`$ even, so $`\pi_{\mathfrak p} \equiv \pm 1 \pmod 2`$. That is where $`\mathfrak p`$ splits in $`K(E[2])`$, the ray class field of $`K`$ mod 2, of degree 3 over $`K`$.
- By the BSD line of (53), Ш is odd where $`t_{\mathfrak p} = 1`$ at $`d = 11, 19, 67`$, and even there at $`d = 43, 163`$. The two groups differ 2-adically: $`v_2(c_4) = 5`$ at 11, 19, 67 and 6 at 43, 163, so $`v_2(j) = 15`$ against 18.
- [cm-twists-mod-8](https://github.com/nmoinvaz/cm-twists-mod-8) proves (54), and $`4 \mid U(p)`$ at every prime at $`d = 43`$ and 163. A 2-descent over $`K`$ gives $`\mathrm{Sel}_2(E_\gamma/K) = 0`$ where $`f`$ has no root at 11, 19, 67, and $`\ne 0`$ at 43, 163. The BSD formula of Burungale and Flach makes that $`v_2(U) = 1`$ or $`\ge 2`$, and the 2-converse of [Burungale and Tian](https://arxiv.org/abs/2506.03465) covers $`U = 0`$.
- Where $`f`$ has three roots, whether $`8 \mid U(p)`$ is no function of $`\pi_{\mathfrak p} \bmod 8`$.
- $`U(p)/2 \le h(-p)`$ at $`d = 11`$ and 19, and $`U(p)/4 \le h(-p)`$ at 43, with equality at some $`p`$, as $`|H(p)| \le h(-p)`$ at $`d = 7`$. No such bound holds at 67 and 163.

Over $`K = \mathbb Q(\sqrt{-2})`$, let $`p \gt 3`$ with $`p \equiv 3 \pmod 8`$, $`\mathfrak p = (A + B\sqrt{-2})`$ a prime over $`p`$, $`\varphi`$ as in (53), and $`E: y^2 = x^3 + x^2 - 3x + 1`$, the minimal model of $`y^2 = x^3 + 4x^2 + 2x`$, of conductor 256. Let $`k`$ and $`e_k`$ be as in (53), $`s \equiv \sqrt{-2} \pmod{\mathfrak p}`$, $`\chi_{-4}(A) = (-1)^{(A-1)/2}`$, and $`\chi_{-8}(B) = 1`$ at $`B \equiv 1, 3`$ and $`-1`$ at $`B \equiv 5, 7 \pmod 8`$. Then

```math
\text{(55)}\quad n(p) = \frac{p^{1/4}\, |L(\varphi, 1)|}{\sqrt 2\, \pi\, |\eta(\sqrt{-2})|^2} \text{ is an odd integer}, \qquad 2n^* \equiv -\chi_{-4}(A)\, \chi_{-8}(B)\, s^{-k/2}\, e_k \pmod{\mathfrak p}, \qquad n^* = \pm n(p) \equiv 1 \ (\mathrm{mod}\ 4)
```

- $`A`$ and $`B`$ are odd, and the sign does not change with $`\pm(A + B\sqrt{-2})`$. Squared, (55) is (53) with $`d = 2`$ and $`U = 2n`$.
- As at $`d = 7`$, $`n(p)`$ is odd, so $`L(\varphi, 1) \ne 0`$. The twist of $`E`$ over $`K`$ by $`\pm\sqrt{-2}\, \pi_{\mathfrak p}`$ of conductor $`\mathfrak p^2`$ has analytic Ш $`= n(p)^2`$ at all 43 primes below 1,000, by PARI. So (55) gives $`\sqrt{Ш}`$ with its sign.
- The sign depends on $`\pi_{\mathfrak p} \bmod 8`$ alone, as in (52), where 2 splits. Here 2 ramifies, and no quadratic symbol at $`\mathfrak p`$ of $`1 \pm \sqrt{-2}`$ or $`2 + \sqrt{-2}`$ gives it.
- With the twist of $`E`$ by 2 the constant of (53) becomes $`-1/2`$, as its lattice is $`\sqrt 2`$ times the other.
- (55) came from asking whether (53) holds over the last field of class number 1 with units $`\pm 1`$, and the sign from the classes of $`\pi_{\mathfrak p} \bmod 8`$ below 50,000. No source found gives (54) or (55).

In the setting of (53), and of (55) at $`d = 2`$ with $`z_2 = \sqrt{-2}`$, let $`\varphi_j((\beta)) = (\beta/\mathfrak p)\, \beta^{2j+1}`$, of conductor $`\mathfrak p`$ and weight $`2j + 2`$, so that $`\varphi_0 = \varphi`$. Let $`\pi_{\mathfrak p}`$ be the generator of $`\mathfrak p`$ of trace $`a_p`$, and

```math
X_j(p) = \frac{j!\, p^{(2j+1)/4}\, |L(\varphi_j, j+1)|}{\pi^{j+1}\, |\eta(z_d)|^{4j+2}}, \qquad Q_j(p) = \frac{j!\, \bar\pi_{\mathfrak p}^{\,j}\, L(\varphi_j, j+1)}{\pi^j\, |\eta(z_d)|^{4j}\, L(\varphi, 1)}
```

Let $`\delta`$ be the derivation of $`\mathbb Q[G_2^*, G_4, G_6]`$ with $`\delta G_2^* = G_2^{*2}/4 - 5G_4/4`$, $`\delta G_4 = G_2^* G_4 - 7G_6/2`$ and $`\delta G_6 = 3G_2^* G_6/2 - 15G_4^2/7`$, Ramanujan's equations for the Maass–Shimura derivative. Take the values at the lattice of $`E`$: $`G_4 = c_4/720`$, $`G_6 = c_6/30240`$ and $`G_2^* = \kappa_d\, G_6/G_4`$, with $`G_2^*`$ the nonholomorphic Eisenstein series of weight 2. Then $`X_j(p) \in \mathbb Z`$ at $`d \ne 2`$, $`Q_j(p) \in \mathbb Q`$, and

```math
\text{(56)}\quad Q_j(p)\, G_k \equiv (-8\varepsilon\, a_p)^j\, \delta^j G_k \pmod p, \qquad \varepsilon = \mathrm{sgn}\, c_6
```

| $`d`$ | 2 | 7 | 11 | 19 | 43 | 67 | 163 |
|---|---|---|---|---|---|---|---|
| $`\kappa_d`$ | 5/4 | 5/6 | 16/11 | 112/57 | 320/129 | 16720/6231 | 38632640/12979527 |

- $`\varepsilon = 1`$ at $`d = 7`$ only. At $`d = 2`$, $`X_j/\sqrt 2`$ is the integer, as $`n(p)`$ is in (55).
- $`Q_j = \pm X_j/U`$, and $`\pm\sqrt 2\, X_j/U`$ at $`d = 2`$. With (53) it gives $`c\, X_j^2 \equiv 64^j a_p^{2j} (-d)^{-k/2} (\delta^j G_k)^2 \pmod p`$, with $`c = 2`$ at $`d = 2`$ and 1 otherwise. That line also holds where $`U = 0`$. So $`L(\varphi_j, j+1) = 0`$ forces $`p \mid \delta^j G_k`$. At $`d = 7`$, $`L(\varphi_1, 2) = 0`$ at $`p = 1471`$, the one zero below 8,000, and there $`U`$ is odd by (52).
- On the lattice, $`\delta^j G_k = (k)_j\, (-4A)^{-j} \sum' \bar\lambda^j \lambda^{-k-j}`$, with $`A`$ the area over $`\pi`$. That sum is the Eisenstein–Kronecker number of the character $`\beta^{k+2j}`$, to which $`\varphi_j`$ is congruent mod $`\mathfrak p`$, as $`(\beta/\mathfrak p) \equiv \beta^{(p-1)/2}`$. Mod $`\mathfrak p`$, $`\bar\pi_{\mathfrak p} \equiv a_p`$. So $`j!\, L(\varphi_j, j+1)/\bigl((-8\varepsilon \pi |\eta(z_d)|^4)^j L(\varphi, 1)\bigr) \equiv \delta^j G_k/G_k`$: the ratio of central values is a ratio of Maass–Shimura derivatives at the CM point.
- The central point is outside the range of Katz's interpolation, as at $`j = 0`$. $`\kappa_d = 7E_2^*(z_d) E_4(z_d)/(2E_6(z_d))`$ is rational, as values of $`E_2^*`$ at CM points are algebraic. The table is from PARI to 60 digits.
- The root number of $`\varphi_j`$ is that of $`\varphi`$ times $`(\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^j`$, so $`Q_j`$ is real. That fixes the sign of $`X_j/U`$, which the squared line leaves open.
- (56) came from asking for (53) at weight 4. $`e_{k+2j}`$ fails. $`X_1 = 0`$ and $`\delta G_k \equiv 0`$ at the same prime, 1471, led to $`\delta^j G_k`$. No source found gives (56): not Hopkins, nor Rodriguez Villegas and Yang, whose twists go through the norm, nor Tanaka (2026), whose conductors are prime to $`p`$.

At $`p \equiv 1 \pmod 4`$, $`(\beta/\mathfrak p)\, \beta`$ is not a character, as $`(-1/\mathfrak p) = 1`$. Let $`2^v \,\|\, p - 1`$, and $`\chi`$ a character of $`(\mathcal O_K/\mathfrak p)^\times = \mathbb F_p^\times`$ of order $`2^v`$. It is odd, so for each odd $`e \lt 2^v`$, $`\varphi_e((\beta)) = \chi(\beta)^e\, \beta`$ is a Hecke character of conductor $`\mathfrak p`$. Mod $`\mathfrak p`$ it is $`\beta^{k_e}`$, with $`k_e = e(p-1)/2^v + 1`$ even. Let $`U_e(p) = p^{1/4}\, |L(\varphi_e, 1)|/(\pi\, |\eta(z_d)|^2)`$, $`\sqrt 2`$ times this at $`d = 2`$, and $`N(p) = \prod_e U_e(p)`$. Then $`N(p) \in \mathbb Z`$, and

```math
\text{(57)}\quad N(p)^2 \equiv \prod_e (-d)^{-k_e/2}\, e_{k_e}^2 \equiv 4^{2^{v-1} - 1}\, h^-(F_v)^2 \prod_e (-d)^{-k_e/2}\, E_{k_e}(c_4, c_6)^2 \pmod p
```

with $`F_v`$ the imaginary subfield of $`\mathbb Q(\zeta_p)`$ of degree $`2^v`$, and $`h^-`$ its relative class number.

- At $`v = 1`$, (57) is (53): $`N = U`$ and $`h^- = h(-p)`$. With it, (57) covers every split $`p`$, and the 2-part of $`p - 1`$ picks the field $`F_v`$.
- $`N`$ is a norm. $`U_e`$ alone is not rational: $`U_1^2 = 6.3013\ldots`$ at $`d = 7`$, $`p = 29`$, where $`N = 2`$.
- The second form follows from the first. $`e_k = \pm (B_k/k!)\, E_k(c_4, c_6)`$, as in (53). The odd characters of $`F_v`$ are the $`2^{v-1}`$ characters $`\chi^e`$, so $`h^- = 2 \prod_e (-B_{1, \chi^e}/2)`$. Then $`B_{1, \omega^{k-1}} \equiv B_k/k`$, and Wilson's theorem gives $`\prod_e (k_e - 1)! \equiv 1`$, as $`e`$ and $`2^v - e`$ pair.
- $`v_2(N) \ge 2^{v-1} + c`$, with $`c = -1`$ at $`d = 7`$, 0 at $`d = 11, 19, 67`$, 1 at $`d = 43, 163`$ and $`2^{v-2}`$ at $`d = 2`$, as at $`v = 1`$ by (52) and (54). At $`d = 7`$ it is equal at every $`p`$. At $`d = 11, 19, 67`$ it is equal exactly where $`f`$ of (54) has no root mod $`p`$. So there $`L(\varphi_e, 1) \ne 0`$ for every $`e`$, and at $`d = 7`$ for every split $`p`$, as (52) gives at $`p \equiv 3 \pmod 4`$.
- Zeros come in orbits of $`\mathrm{Gal}(K(\zeta_{2^v})/K)`$. At $`d = 2`$, $`K \subset \mathbb Q(\zeta_8)`$, and one of the pairs $`e = 1, 3`$ and $`e = 5, 7`$ vanishes at a quarter of the primes $`p \equiv 9 \pmod{16}`$.
- (57) came from asking for (53) at $`p \equiv 1 \pmod 4`$. $`|U_\chi|^2`$ was not rational, and the norm was. No source found gives (57). Asai treats the quartic twists of $`y^2 = x^3 - x`$ over $`\mathbb Q(i)`$, where $`\chi`$ is a twist of $`E`$ itself.

In the setting of (53), let $`p \equiv 1 \pmod 4`$ split in $`K`$, now with $`d = 7, 11, 19, 43, 67, 163`$. The Hecke character of $`E`$ is $`\psi((\beta)) = (\beta/\sqrt{-d})\, \beta`$, of conductor $`\sqrt{-d}`$, with $`(\cdot/\sqrt{-d})`$ the quadratic symbol mod $`\sqrt{-d}`$. As $`(-1/\mathfrak p) = 1`$, $`\varphi = \psi\, (\cdot/\mathfrak p)`$ is a Hecke character of conductor $`\sqrt{-d}\, \mathfrak p`$. Let $`\Lambda = \omega\, \mathcal O_K`$, $`k = (p+1)/2`$, which is now odd, and $`S_k = \sum'_{\beta \in \mathcal O_K} (\beta/\sqrt{-d})\, (\omega\beta)^{-k}`$. Then

```math
\text{(58)}\quad W(p) = \frac{(dp)^{1/4}\, |L(\varphi, 1)|}{\pi\, |\eta(z_d)|^2} \in \mathbb Z, \qquad W(p)^2 \equiv -(-d)^{(k-1)/2}\, S_k^2 \pmod p
```

- Mod $`\mathfrak p`$, $`\varphi`$ agrees with $`\beta \mapsto (\beta/\sqrt{-d})\, \beta^k`$, whose Eisenstein sum over $`\Lambda`$ is $`S_k`$, as $`e_k`$ is in (53). As $`(-d/p) = 1`$, $`(-d)^{(k-1)/2} = (-d)^{(p-1)/4} = \pm 1`$.
- $`S_k`$ is a sum over torsion. With $`P_s = s\omega/\sqrt{-d}`$ for the squares $`s`$ mod $`d`$, $`S_k = \mp 2\, (\sqrt{-d})^{-k} \sum_s \wp^{(k-2)}(P_s)/(k-1)!`$, and $`\wp^{(k-2)} = \wp'\, A(\wp)`$ for a polynomial $`A`$. The $`\wp(P_s)`$ are the roots of a polynomial over $`\mathbb Q`$ of degree $`(d-1)/2`$, and $`\wp'(P_s)`$ is a polynomial over $`K`$ in $`\wp(P_s)`$. So the sum is a trace. The script finds both polynomials from the periods and checks them exactly.
- $`L(\varphi, 1) = 0`$ exactly where $`p \mid S_k`$: at 76 of the 1,449 cases below 8,000, 12 of them at $`d = 7`$. Among these are 277 and 421, the zeros of the open question of (52), where $`e_{(p-1)/2}`$ does not vanish.
- $`|L(\varphi, 1)|^2`$ is $`L(1)`$ of the twist $`E_\gamma`$ of $`E`$ over $`K`$ by the $`\gamma = \pm\pi_{\mathfrak p}`$ that makes the conductor $`d^2 \mathfrak p^2`$. By PARI, $`W(p)^2 = 4\, t\, Ш / |E_\gamma(K)_{\mathrm{tors}}|^2`$, with $`t`$ the Tamagawa product, at all 66 primes below 400 at $`d = 7, 11, 19, 43`$, as for $`U(p)`$ in (53). So (58) gives Ш mod $`p`$.
- $`v_2(W) \ge 2 + c`$, with $`c`$ as in (57). Let $`\pi_{\mathfrak p}`$ be the generator of $`\mathfrak p`$ of trace $`a_p`$. Then $`v_2(W) = 2 + c`$ exactly where $`\pi_{\mathfrak p}^3 \equiv -1 \pmod 4`$ at $`d = 7`$, and where also $`\pi_{\mathfrak p} \not\equiv \pm 1 \pmod 2`$, so where $`f`$ of (54) has no root, at $`d = 11, 19, 67`$. So $`L(\varphi, 1) \ne 0`$ there. At $`d = 7`$, $`\pi_{\mathfrak p} \equiv \pm 1 \pmod 4`$, and the condition is $`\pi_{\mathfrak p} \equiv -1`$. No class of $`\pi_{\mathfrak p}`$ mod 32 decides it at $`d = 43`$ and 163, or decides the next level anywhere.
- [(219)](inert-2.md#discriminant-dp) writes this L-value, phase included, as a theta sum over the classes of discriminant −dp at a Heegner point of level dp. (220) and (222) give the first two 2-adic levels of W from it at d = 7, (221) its sign there, and (224) its sign at the inert d.
- (58) came from the open question of (52) at $`p \equiv 1 \pmod 4`$. The weight $`k`$ is odd there, so $`e_k = 0`$, and the character of $`\psi`$ mod $`\sqrt{-d}`$ supplies the parity. No source found gives (58). Hsieh, and Burungale, He, Tian and Ye, study non-vanishing mod $`\ell`$ of such values through Eisenstein series at CM points, with no explicit congruence of this kind.

In the setting of (57), now with $`d = 2`$ again, let $`p \ge 11`$ be inert in $`K`$, so that $`\mathcal O_K/p = \mathbb F_{p^2}`$ and $`E`$ is supersingular at $`p`$. Let $`2^w \,\|\, p^2 - 1`$, so $`w \ge 3`$, and let $`\chi`$ be a character of $`\mathbb F_{p^2}^*`$ of order $`2^w`$. It is odd, so $`\varphi_e = \chi^e \beta`$ has conductor $`(p)`$ for each odd $`e \lt 2^w`$, and mod $`p`$ it is $`\beta^{k_e}`$, $`k_e = e(p^2-1)/2^w + 1`$. Let $`U_e = p^{1/2} |L(\varphi_e, 1)|/(\pi |\eta(z_d)|^2)`$, $`\sqrt 2`$ times this at $`d = 2`$, and $`N(p) = \prod_e U_e`$. Then $`N(p)`$ is an integer, $`e_{k_e}`$ is $`p`$-integral, and

```math
\text{(59)}\quad N(p) \equiv \pm (-d)^{-\sum_e k_e/4} \prod_e e_{k_e} \pmod p, \qquad - \text{ at } w = 3, \quad + \text{ at } w \ge 4
```

- Squared, (59) is (57) with $`N\mathfrak p - 1 = p^2 - 1`$ in place of $`p - 1`$. So (53), (57) and (59) are one law at every prime $`\mathfrak p`$ of $`K`$ prime to $`2d`$: the norm of the $`L`$-values of the characters of 2-power order mod $`\mathfrak p`$, against $`e_k`$ at $`k = e(N\mathfrak p - 1)/2^v + 1`$.
- The weights run up to $`p^2`$. The $`\wp`$ recursion divides by $`p`$ above weight $`p`$, so the script runs it in $`\mathbb Q_p`$. Katz's $`p`$-adic $`L`$-function, which gives congruences of this kind at split $`p`$, does not exist at supersingular $`p`$.
- The sign is fixed at inert $`p`$ only. $`\sum_e k_e \equiv 0 \pmod 4`$ also at split $`p \equiv 1 \pmod 8`$, but there the sign of (57) is $`+`$ at 230 and $`-`$ at 227 of the 457 cases below 6,000 with $`2^3`$ or $`2^4 \,\|\, p - 1`$.
- $`N(p) = 2M(p)^2`$ for an integer $`M(p)`$, at all 144 cases with $`N \ne 0`$.
- $`v_2(N) = 2^{w-1} - 1`$ at every $`p`$ at $`d = 7`$, so $`L(\varphi_e, 1) \ne 0`$ there, as at split $`p`$ by (52) and (57). $`v_2(N) \ge 2^{w-1} + 1`$ at $`d = 11, 19, 43, 67, 163`$. At $`d = 2`$, $`N = 0`$ at 7 of the 13 primes $`p \equiv 5 \pmod 8`$, where one of the pairs $`e = 1, 3`$ and $`e = 5, 7`$ vanishes.
- $`p \mid N`$ with $`N \ne 0`$ at 8 cases, all with $`p \mid e_{k_e}`$ for some $`e`$.
- (59) came from asking whether (57) holds at inert $`p`$, from the reduction $`\chi(\beta) \equiv \beta^{(p^2-1)/2^w}`$ on $`\mathbb F_{p^2}^*`$. No source found gives (59). Bannai and Kobayashi, and Burungale, He, Kobayashi and Ota, study the $`p`$-divisibility of Hecke $`L`$-values at inert $`p`$, and Guerzhoy Kummer congruences at supersingular primes, not congruences of this kind.

In the setting of (57) and (59), let $`\mathfrak p`$ be a prime of $`K`$ prime to $`2d`$, of norm $`q`$, and $`\chi`$ a character of $`(\mathcal O_K/\mathfrak p)^\times = \mathbb F_q^\times`$ of order $`n`$ with $`(q-1)/n`$ odd. Then $`\chi`$ is odd, so $`\varphi_e = \chi^e \beta`$ is a Hecke character of conductor $`\mathfrak p`$ for each $`e`$ prime to $`n`$, and mod $`\mathfrak p`$ it is $`\beta^{k_e}`$, $`k_e = e(q-1)/n + 1`$. Let $`U_e = q^{1/4} |L(\varphi_e, 1)|/(\pi |\eta(z_d)|^2)`$, $`\sqrt 2`$ times this at $`d = 2`$, and $`N = \prod_e U_e`$ over the $`\varphi(n)`$ residues $`e`$ prime to $`n`$. Then $`N`$ is an integer, and

```math
\text{(60)}\quad N^2 \equiv \prod_e (-d)^{-k_e/2}\, e_{k_e}^2 \pmod p
```

- At $`n = 2^v`$ this is (57) and (59). The odd part of $`n`$ is free: the 2-part of $`q - 1`$ is all that $`\chi(-1) = -1`$ needs.
- At inert $`p`$, with $`p \nmid N`$, $`N \equiv \varepsilon\, (-d)^{-\sum_e k_e/4} \prod_e e_{k_e}`$ with $`\varepsilon = (-1)^{\varphi(n)/4}`$. This is (59)'s sign: $`-1`$ only at $`n = 8`$.
- $`v_2(N) \ge \varphi(n)`$ at every case, $`d = 7`$ included, where (57) and (59) have $`v_2(N) = \varphi(2^v) - 1`$. $`v_2(N) - \varphi(n)`$ is a multiple of the residue degree of 2 in $`\mathbb Q(\zeta_m)^+`$, $`m`$ the odd part of $`n`$: steps of 3 at $`m = 7`$, 5 at $`m = 11`$, 4 at $`m = 15`$.
- The script skips $`n = q - 1`$, where $`\chi`$ is the Teichmüller character and $`k_e = p - 1`$ at $`e = n - 1`$. There $`e_{p-1}`$ has $`p`$ in its denominator, as $`B_{p-1}`$ does.
- Controls: a factor $`-d`$ matches at 26 of the 1,415 cases, the 13 with $`N = 0`$ and the 13 with $`p \mid N`$, where both sides vanish. $`e_{k_e + 2}`$ for $`e_{k_e}`$ matches at 12.
- (60) came from asking whether (57) needs $`n`$ to be a power of 2. No source found gives it. Tanaka (2026) and Kundu and Lei assume $`p`$ split and twist by characters of $`\ell`$-power conductor.

In the setting of (60), keep the phase of each $`L`$-value: $`V_e = q^{1/4} L(\varphi_e, 1)/(\pi |\eta(z_d)|^2)`$, $`\sqrt 2`$ times this at $`d = 2`$, so that $`|V_e| = U_e`$. Let $`\pi_{\mathfrak p}`$ generate $`\mathfrak p`$. Where $`4 \mid \varphi(n)`$,

```math
\text{(61)}\quad \tilde N = (-1)^{\varphi(n)/4} \Bigl(\frac{\bar\pi_{\mathfrak p}}{\pi_{\mathfrak p}}\Bigr)^{\varphi(n)/4} \prod_e V_e \in \mathbb Z, \qquad \tilde N \equiv (-d)^{-\sum_e k_e/4} \prod_e e_{k_e} \pmod p
```

- $`\tilde N = \pm N`$, and it does not depend on the generator. So (61) is (60) with its sign. $`4 \mid \varphi(n)`$ at every $`n = 2^v \ge 8`$, so (61) covers (57) where $`8 \mid p - 1`$, and all of (59).
- At inert $`p`$, $`\bar\pi_{\mathfrak p}/\pi_{\mathfrak p} = 1`$, and $`\prod_e V_e \gt 0`$ at every case with $`N \ne 0`$. That is the fixed sign $`(-1)^{\varphi(n)/4}`$ of (59) and (60). [inert-p.md](../proofs/inert-p.md) proves $`\prod_e V_e \ge 0`$ at every inert $`p`$, as $`\overline{V_e} = V_{-pe}`$.
- At split $`p`$, both signs occur: $`\tilde N \gt 0`$ at 428 of the 778 cases. The sign of (57) there is decided by no class of $`\pi_{\mathfrak p}`$ mod 32 or of $`p`$ mod 128, by no 2-, 4- or 8-th power residue symbol of $`2, -1, \pm d, 3, 5, 7, 11`$, and by no class number mod 16 of eight quadratic fields built from $`p`$ and $`d`$, at the 457 primes below 6,000. (61) gives it: it is the sign of the real number $`(\bar\pi_{\mathfrak p}/\pi_{\mathfrak p})^{\varphi(n)/4} \prod_e L(\varphi_e, 1)`$.
- That number is real because $`L(\varphi_e, 1) = W_e\, \overline{L(\varphi_e, 1)}`$ and $`\prod_e W_e = (\pi_{\mathfrak p}/\bar\pi_{\mathfrak p})^{\varphi(n)/2}`$, which holds numerically to $`10^{-12}`$. So $`\arg \prod_e L(\varphi_e, 1) \equiv \tfrac{\varphi(n)}{2} \arg \pi_{\mathfrak p} \pmod \pi`$, and the content of (61) is the sign.
- Where $`\varphi(n) \equiv 2 \pmod 4`$, the power $`\varphi(n)/4`$ is not an integer, and (61) does not apply.
- Controls: $`-R`$ for $`R`$ matches only where both sides vanish, at 19 split and 22 inert cases. The power $`\varphi(n)/4 + 1`$ leaves $`\tilde N`$ off the real line at 763 of the 778 split cases.
- (61) came from asking what decides the sign of (57) at split $`p`$, after the local invariants above failed. No source found gives it. Nomoto and Vatsal fix the sign of an algebraic part through $`\chi(-1)`$ and Gauss sums, not through $`\bar\pi_{\mathfrak p}/\pi_{\mathfrak p}`$.

Where $`\varphi(n) \equiv 2 \pmod 4`$, $`n = 4`$ or $`n = 2\ell^a`$ with $`\ell \equiv 3 \pmod 4`$ prime, and $`\mathfrak p`$ is split, with $`p \equiv 5 \pmod 8`$ at $`n = 4`$ and $`p \equiv 3 \pmod 4`$ otherwise. Let $`\pi = \pi_{\mathfrak p} = A + B z_d`$. At $`d \ne 2`$, $`\pi^3 \equiv \pm 1 \pmod 4`$ at $`p \equiv 1 \pmod 4`$ and $`\pi^3 \equiv \pm\sqrt{-d} \pmod 4`$ at $`p \equiv 3 \pmod 4`$. Let

```math
\mu(\pi) \equiv -\Bigl(\frac{-d}{2}\Bigr) \pi^3 \quad (p \equiv 1 \bmod 4), \qquad \mu(\pi) \equiv \Bigl(\frac{-d}{2}\Bigr) \frac{\pi^3}{\sqrt{-d}} \quad (p \equiv 3 \bmod 4) \pmod 4
```

with $`(-d/2)`$ the Kronecker symbol, and $`\mu(A + B\sqrt{-2}) = (-1)^{(B-1)/2}`$ at $`d = 2`$. With $`V_e`$ as in (61),

```math
\text{(62)}\quad \tilde N = \mu(\pi) \Bigl(\frac{i \bar\pi}{\sqrt p}\Bigr)^{\varphi(n)/2} \prod_e V_e \in \mathbb Z, \qquad \tilde N \equiv (\sqrt{-d})^{-\sum_e k_e/2} \prod_e e_{k_e} \pmod{\mathfrak p}
```

with $`\sqrt{-d} \equiv 2r - 1 \pmod{\mathfrak p}`$ where $`z_d \equiv r`$, and $`\sqrt{-2} \equiv r`$.

- $`\mu(-\pi) = -\mu(\pi)`$, so $`\tilde N`$ does not depend on the generator. Where $`4 \mid \varphi(n)`$, (61) is the same formula with $`\mu = 1`$, as $`(i\bar\pi/\sqrt q)^{\varphi(n)/2} = (-1)^{\varphi(n)/4} (\bar\pi/\pi)^{\varphi(n)/4}`$. So (61) and (62) give the sign of (57), (59) and (60) at every $`n \ge 3`$. Only $`n = 2`$, which is (53), is left, where the power would be $`1/2`$.
- $`\sum_e k_e \equiv 0 \pmod 4`$ at $`p \equiv 3 \pmod 4`$, where the right side is $`(-d)^{-\sum_e k_e/4} \prod_e e_{k_e}`$ as in (61). At $`n = 4`$ it is $`\equiv 2 \pmod 4`$, and the orientation of $`\sqrt{-d}`$ mod $`\mathfrak p`$ enters.
- $`\mu`$ is read from $`\pi^3`$ mod 4, the class that decides the 2-adic level in (58). $`(-d/2) = +1`$ at $`d = 7`$, where 2 splits, and $`-1`$ at the five fields where 2 is inert.
- At split $`p`$ both signs occur: $`\tilde N \gt 0`$ at 611 of the 1,271 cases.
- Controls: $`-R`$ for $`R`$ matches only where both sides vanish, at 16 cases. $`\mu`$ without the factor $`(-d/2)`$ is the same at $`d = 2`$ and 7, and in the five fields where 2 is inert it matches only at the 10 of 916 cases where both sides vanish. $`\mu = 1`$, with the generator of $`B \gt 0`$, matches at 592 of 1,271.
- (62) came from the phase of the product, which is $`\pi/2`$ off (61)'s where $`\varphi(n) \equiv 2 \pmod 4`$. The sign of the rest was a function of $`\pi \bmod 4`$ in each field. No source found gives it.

In the setting of (58), let $`p`$ be split in $`K`$, $`\mathfrak p = (\pi_{\mathfrak p})`$, and $`\chi`$ a character of $`\mathbb F_p^\times`$ of order $`n \ge 3`$ with $`(p-1)/n`$ even, so that $`\chi(-1) = 1`$. Then $`\varphi_e = \psi \chi^e`$ is a Hecke character of conductor $`\sqrt{-d}\, \mathfrak p`$ for each $`e`$ prime to $`n`$, and mod $`\mathfrak p`$ it is $`(\beta/\sqrt{-d})\, \beta^{k_e}`$, $`k_e = 1 + e(p-1)/n`$, which is odd. Let $`V_e = (dp)^{1/4} L(\varphi_e, 1)/(\pi |\eta(z_d)|^2)`$, $`N = \prod_e |V_e|`$, and $`T_k = 2 \sum_s \wp^{(k-2)}(P_s)/(k-1)!`$ with $`P_s`$ as in (58), so that $`S_k = \pm(\sqrt{-d})^{-k} T_k`$. With $`\mu`$ of (62) where $`\varphi(n) \equiv 2 \pmod 4`$, and $`\mu = 1`$ where $`4 \mid \varphi(n)`$,

```math
\text{(63)}\quad \tilde N = \mu(\pi_{\mathfrak p}) \Bigl(\frac{\bar\pi_{\mathfrak p}}{\sqrt p}\Bigr)^{\varphi(n)/2} \prod_e V_e \in \mathbb Z, \qquad \tilde N \equiv (\sqrt{-d})^{-\sum_e (k_e+1)/2} \prod_e T_{k_e} \pmod{\mathfrak p}
```

- Squared, $`N^2 \equiv \prod_e -(-d)^{(k_e-1)/2} S_{k_e}^2 \pmod p`$, which at $`n = 2`$ is (58). So (58) holds for every even character mod $`\mathfrak p`$, as (57) does for every odd one by (60).
- (63) is (61) and (62) with $`\bar\pi_{\mathfrak p}`$ for $`i \bar\pi_{\mathfrak p}`$: the same $`\mu`$, read from $`\pi_{\mathfrak p}^3`$ mod 4, and no $`(-1)^{\varphi(n)/4}`$. Both cases were fitted at $`\varphi(n) = 2`$ and 4 below 1,200 in four fields. $`\varphi(n) = 6`$ and 8 were then predicted, and held at all 491 cases below 2,500.
- As in (61), $`\arg \prod_e L(\varphi_e, 1) \equiv \tfrac{\varphi(n)}{2} \arg \pi_{\mathfrak p} \pmod \pi`$ comes from the root numbers, and the content of (63) is the sign.
- Below 3,000 in the six fields, with $`\varphi(n) \le 8`$, $`\tilde N \equiv +R`$ at all 2,448 $`(d, p, n)`$ resolved. $`\tilde N`$ is within 0.01 of an integer at 2,425, and its rounding satisfies (63) at all 2,448. $`N = 0`$ at 28, and $`p \mid N \ne 0`$ at 17.
- Controls: $`-R`$ for $`R`$, and a factor $`-d`$ in the square where $`p \nmid d + 1`$, match only at the 45 cases where both sides vanish. $`i\bar\pi_{\mathfrak p}`$ for $`\bar\pi_{\mathfrak p}`$, where $`8 \nmid \varphi(n)`$, can match only there, and does at 34 of 2,275. $`\mu = 1`$ where $`\varphi(n) \equiv 2 \pmod 4`$, with the generator of $`B \gt 0`$, matches at 776 of 1,609. $`S_{k_e+2}`$ for $`S_{k_e}`$ matches at 16.
- (63) came from asking whether (58), like (57), holds for characters of every order. Katz's measure gives congruences of this kind at split $`p`$, as for (53); (63) fixes the constant and the sign. No source found gives it. Bouganis twists by characters of $`p`$-power conductor.

At $`d = 43`$ and 163, with $`E`$, $`p`$, $`\mathfrak p`$ and $`U(p)`$ as in (53), $`W(p)`$ as in (58) and $`f`$ as in (54), let $`F`$ be the cubic field of $`f`$, of discriminant $`-4d`$, and $`\upsilon`$ the unit of $`F`$ of norm 1 that generates its units up to sign. Let $`g`$ be the minimal polynomial of $`\sqrt{\upsilon_1} + \sqrt{\upsilon_2} + \sqrt{\upsilon_3}`$ over the conjugates of $`\upsilon`$, with signs of product 1. Reduced,

```math
g = x^4 - 2x - 1 \quad (d = 43), \qquad g = x^4 - 2x^2 - 2x - 2 \quad (d = 163)
```

an $`S_4`$ quartic of discriminant $`-2^4 d`$, with cubic resolvent $`F`$ and quadratic subfield $`K`$. At $`p`$ split in $`K`$ it has 0, 1 or 4 roots mod $`p`$. With $`\pi_{\mathfrak p}`$ the generator of $`\mathfrak p`$ of trace $`a_p`$,

```math
\text{(64)}\quad \begin{aligned}
& U(p) \equiv 4 \pmod 8 \text{ if } g \text{ has no root mod } p, \qquad 8 \mid U(p) \text{ if it has four}, && p \equiv 3 \pmod 4 \\
& W(p) \equiv 8 \pmod{16} \text{ if } g \text{ has no root and } \pi_{\mathfrak p}^3 \equiv 1 \pmod 4, \qquad 16 \mid W(p) \text{ if } \pi_{\mathfrak p}^3 \equiv -1 \text{ or } g \text{ has four}, && p \equiv 1 \pmod 4
\end{aligned}
```

- So $`L(\varphi, 1) \ne 0`$ wherever $`g`$ has no root mod $`p`$, a quarter of the primes $`p \equiv 3 \pmod 4`$, and where also $`\pi_{\mathfrak p}^3 \equiv 1 \pmod 4`$, an eighth of those $`\equiv 1 \pmod 4`$. The test counts the roots of $`g`$ mod $`p`$, about $`2 \log_2 p`$ products of cubics mod $`p`$, where $`L(\varphi, 1)`$ takes about $`12\sqrt{dp}`$ terms: at a 100-digit $`p`$, 5 ms against $`10^{52}`$ terms. By Rubin, $`L(\varphi, 1) \ne 0`$ makes $`E_\gamma(K)`$ and Ш finite. Such tests now cover every prime at $`d = 7`$ by (52) and at $`d = 2`$ by (55), where the value is odd, two thirds at 11, 19, 67 by (54), and a quarter at 43 and 163.
- $`g`$ has four roots exactly where $`\mathfrak p`$ splits completely in $`M = K(E[2], \sqrt{\upsilon_1}, \sqrt{\upsilon_2}, \sqrt{\upsilon_3})`$, of group $`A_4`$ over $`K`$. That is where $`f`$ has three roots $`e_i`$ mod $`p`$ and $`\upsilon(e_i)`$ is a square mod $`p`$ at each. With one root, $`f`$ has none. $`M`$ is not abelian over $`K`$, so no class of $`\pi_{\mathfrak p}`$ mod a power of 2 gives (64). (54) found none for the next power of 2 at 11, 19, 67 either.
- By the BSD line of (53), with $`t_{\mathfrak p} = 4`$ where $`f`$ has three roots, $`U(p) \equiv 4 \pmod 8`$ says that Ш of $`E_\gamma`$ is odd. $`8 \mid U(p)`$ says that it is even or that $`E_\gamma`$ has positive rank. All the zeros of $`L(\varphi, 1)`$ at three-root primes lie where $`g`$ has four roots.
- [cm-twists-mod-8](https://github.com/nmoinvaz/cm-twists-mod-8) proves the line at $`p \equiv 3 \pmod 4`$. Hilbert reciprocity and a finite check show that $`g`$ has no root exactly where $`\mathrm{Sel}_2(E_\gamma/K) = 0`$, and the BSD formula of Burungale and Flach, with the 2-converse of Burungale and Tian, makes that $`U(p) \equiv 4 \pmod 8`$. The line at $`p \equiv 1 \pmod 4`$ is open.
- Below 300,000, at $`p \equiv 3 \pmod 4`$: $`g`$ has no root at 1,663 primes at 43 and 1,596 at 163, and $`U \equiv 4 \pmod 8`$ at all; it has four at 541 and 551, and $`8 \mid U`$ at all, with 38 and 1 zeros. At $`p \equiv 1 \pmod 4`$: $`W \equiv 8 \pmod{16}`$ at all 819 and 817 primes of the first kind, and $`16 \mid W`$ at all 3,485 and 3,533 of the second. $`g`$ has four roots exactly where $`\upsilon`$ is a square at the three roots of $`f`$, at all 13,058 primes $`\equiv 3 \pmod 4`$.
- Where $`g`$ has one root, $`v_2(U) = 2`$ at 2,180 of 4,336 primes at 43 and 2,211 of 4,371 at 163, and $`v_2(W) = 3`$ at 1,102 of 2,165 and 1,077 of 2,149 of those with $`\pi_{\mathfrak p}^3 \equiv 1 \pmod 4`$. No symbol tried decides it: not those of the $`\{2, d\}`$-units of $`F(\sqrt\upsilon)`$ at the primes over $`p`$, alone or with $`\pi_{\mathfrak p}`$ mod 8.
- At 11, 19, 67 the same construction gives quartics of discriminant $`-2^8 d`$, and they say nothing. Where $`f`$ has three roots, $`U \equiv 4 \pmod 8`$ at 827 of 1,633, 820 of 1,647 and 800 of 1,630 primes where $`g`$ has no root, and $`8 \mid U`$ at 269 of 529, 253 of 529 and 267 of 525 where it has four. No Legendre symbol of the $`\{2, d\}`$-units of $`F`$ at the roots of $`f`$, alone or in pairs and triples, decides it.
- Controls: the quartic of the other field, 43 ↔ 163. With no root, $`U \equiv 4 \pmod 8`$ at 1,404 of 2,420 and 1,444 of 2,413 primes; with four, $`8 \mid U`$ at 119 of 280 and 111 of 262; at $`p \equiv 1 \pmod 4`$, $`W \equiv 8 \pmod{16}`$ at 756 of 1,234 and 733 of 1,262.
- (64) came from (54), where $`4 \mid U(p)`$ at every prime at $`d = 43`$ and 163. Legendre symbols of the $`\{2, d\}`$-units of $`F`$ at the roots of $`f`$, below 30,000, picked out $`\upsilon`$. The line then held at all 3,803 three-root primes from 30,000 to 300,000, which the search never saw. Coates and Li, and Kezuka and Li, prove non-vanishing for twists of Gross's curve at $`d \equiv 7 \pmod 8`$, by rational primes inert in $`K`$. Zhao's method, as Nomoto extends it, gives lower bounds for $`v_2`$. No source found gives (64), or ties $`L`$-values to these quartics, which LMFDB lists only as fields.

At $`d = 11, 19, 67`$, with $`E`$, $`p`$, $`\mathfrak p`$ and $`U(p)`$ as in (53) and $`f`$ as in (54), let $`f`$ have three roots mod $`p`$, so that $`4 \mid U(p)`$ by (54). Let $`L = K(E[2])`$, the cyclic cubic extension of $`K`$ cut out by $`f`$, $`\sigma`$ a generator of $`\mathrm{Gal}(L/K)`$, and $`\mathfrak P`$ a prime of $`L`$ over $`\mathfrak p`$. $`L`$ has class number 1. For a generator $`\varpi`$ of $`\mathfrak P`$, the spin of Friedlander, Iwaniec, Mazur and Rubin is the quadratic residue symbol $`(\sigma\varpi/\mathfrak P)`$. There is a sign $`\nu_d(\varpi)`$ that depends only on $`\varpi \bmod 4`$, such that for every generator $`\varpi`$ of $`\mathfrak P`$

```math
\text{(65)}\quad U(p) \equiv 4 \pmod 8 \quad \Longleftrightarrow \quad \Bigl(\frac{\sigma\varpi}{\mathfrak P}\Bigr) = \nu_d(\varpi)
```

- So at 11, 19, 67, whether $`U(p) \equiv 4 \pmod 8`$ is settled at every prime: by the roots of $`f`$ at two thirds (54), and by a spin at the rest. Where the spin equals $`\nu_d`$, $`L(\varphi, 1) \ne 0`$. That is about half the three-root primes, so (54) and (65) show $`L(\varphi, 1) \ne 0`$ at about five sixths of the primes, the half being observed, not proved. At a 100-digit $`p`$ the spin takes 10 ms: a generator of $`\mathfrak P`$ by PARI, and one Legendre symbol.
- Spins are not Frobenius classes. Friedlander, Iwaniec, Mazur and Rubin show that in cyclic cubic fields over $`\mathbb Q`$ they oscillate with $`p`$. They use them for the 2-Selmer ranks of quadratic twists of a curve whose 2-division field is cyclic cubic. Here the same happens over $`K`$, for the $`L`$-value itself. At 43 and 163, (64) gives this power of 2 by a Frobenius class, the roots of a quartic.
- A unit $`u`$ changes both sides alike: by quadratic reciprocity, $`(\sigma u/\mathfrak P) = (\sigma u, \varpi)_2`$. By the product formula, $`(\sigma\varpi/\mathfrak P)(\sigma^2\varpi/\mathfrak P) = (\varpi, \sigma\varpi)_2`$, so one spin carries the global part. $`\nu_d`$ is not affine in the class of $`\varpi`$ mod 4, nor is $`\nu_d \cdot (\varpi, \sigma\varpi)_2`$. 2 ramifies in $`L`$, with $`e = 3`$. There is no closed form for $`\nu_d`$ yet; the script fits it.
- [cm-twists-mod-8](https://github.com/nmoinvaz/cm-twists-mod-8) proves (65). Hilbert reciprocity and a finite check over the classes of $`\varpi`$ at 2 show that the spin decides whether $`\mathrm{Sel}_2(E_\gamma/K) = 0`$, and give $`\nu_d`$ with no fit. The BSD formula of Burungale and Flach, with the 2-converse of Burungale and Tian, makes $`\mathrm{Sel}_2 = 0`$ the same as $`U(p) \equiv 4 \pmod 8`$.
- $`\nu_d`$ was fitted at the 812 three-root primes below 30,000, over all eight generators of each $`\mathfrak P`$ up to squares of units, with none against: 32 classes mod 4 at each $`d`$. It then predicted every prime from 30,000 to 300,000: 1,651 of 1,651, 1,755 of 1,755 and 1,867 of 1,867 at 11, 19, 67, with $`U \equiv 4 \pmod 8`$ at 941, 959 and 935. The 408 zeros of $`L(\varphi, 1)`$ there all lie where the spin differs from $`\nu_d`$.
- Controls: the quadratic symbol at $`\mathfrak P`$ of a unit of $`L`$, fitted the same way, matches at 925, 906 and 919 primes, and its fit already has 72, 86 and 96 primes against. The spin alone matches at 827, 866 and 922.
- (65) came from (54)'s open line, whether $`8 \mid U(p)`$ where $`f`$ has three roots. No symbol of the $`\{2, d\}`$-units of $`F`$ at the roots of $`f`$ decided it, alone or in pairs and triples, and neither did the quartics of (64). Selmer classes built from the primes of $`L`$ over $`\mathfrak p`$ pointed to spins. [Friedlander, Iwaniec, Mazur and Rubin](https://arxiv.org/abs/1110.6331) treat totally real cyclic fields over $`\mathbb Q`$ and Selmer ranks, not $`L`$-values. [Koymans and Milovic](https://arxiv.org/abs/1611.10337) carry spins to the negative Pell equation. No source found gives (65).

At $`d = 43`$ and 163, with $`U(p)`$ as in (53), $`g`$ as in (64), and $`L`$, $`\sigma`$, $`\mathfrak P`$ and the spin as in (65), let $`g`$ have four roots mod $`p`$, so that $`8 \mid U(p)`$ by (64). There is a sign $`\mu_d(\varpi)`$ that depends only on $`\varpi \bmod 4`$, such that for every generator $`\varpi`$ of $`\mathfrak P`$

```math
\text{(66)}\quad 16 \mid U(p) \quad \text{wherever} \quad \Bigl(\frac{\sigma\varpi}{\mathfrak P}\Bigr) = \mu_d(\varpi)
```

- That is about half the four-root primes, a 24th of all. Where the spin differs from $`\mu_d`$, $`U(p) \equiv 8 \pmod{16}`$ at about half, and no rule is known.
- [cm-twists-mod-8](https://github.com/nmoinvaz/cm-twists-mod-8) gives (66) with no fit. By its Lemma 3, $`\dim \mathrm{Sel}_2(E_\gamma/K)`$ is a function of the class of $`\varpi`$ at 2 and the spin, and its finite check finds, in each of the 16 classes where $`\mathrm{Sel}_2 \ne 0`$, dimension 4 at one spin and 2 at the other. Where it is 4, part 1 of its Theorem B, from the BSD formula of Burungale and Flach, gives $`U(p)^2 = 16\,\lvert Ш\rvert`$ with $`\lvert Ш\rvert`$ a square divisible by 16, so $`16 \mid U(p)`$. The $`\mu_d`$ the script fits is the one this gives, at all 8 classes mod 4 at each $`d`$.
- $`\mu_d`$ was fitted at the 135 four-root primes below 30,000. Each of the 35 with $`U \equiv 8 \pmod{16}`$ forces $`\mu_d`$ to be minus the spin, at all eight generators, and none was against. From 30,000 to 300,000 the spin equals $`\mu_d`$ at 246 and 233 primes at 43 and 163, and $`16 \mid U`$ at all, with 24 and 1 zeros. Where it differs, $`U \equiv 8 \pmod{16}`$ at 116 of 227 and 120 of 251.
- Where $`\mathrm{Sel}_2`$ has dimension 2, the next power of 2 is open at all five fields. Below 300,000, $`v_2(U) = 3`$ at 135 of 251 and 136 of 281 such primes at 43 and 163, and at 488 of 790, 514 of 902 and 535 of 1,064 where the spin differs from $`\nu_d`$ at 11, 19, 67. There it says that the Cassels–Tate pairing on $`\mathrm{Sel}_2`$ is nondegenerate. No symbol tried decides it: not the roots of the quartics of (64); not the Legendre symbols at $`\mathfrak P`$ of $`\sigma\varpi`$, $`\sigma^2\varpi`$ and the conjugates of the units, $`\theta`$ and $`\upsilon`$, with any function of the class of $`\varpi`$ at 2; nor $`((\sqrt x + \sqrt y)/\mathfrak P)`$ over pairs of them, with $`\sqrt x`$ the root that is a square.
- Controls: $`(\theta/\mathfrak P)`$ for a root $`\theta`$ of $`f`$ in $`L`$, fitted the same way, has 6 and 5 primes against in the fit, and gives $`16 \mid U`$ at 177 of 236 and 134 of 190. The spin alone gives it at 169 of 231 and 175 of 250. A unit's symbol is no control: by reciprocity it is a function of $`\varpi \bmod 4`$.
- (66) came from the search for $`U \bmod 16`$. [Xu](https://arxiv.org/abs/2609.03238) writes the Cassels pairings of congruent number curves with quartic and Rédei symbols, and [Wang and Zhang](https://arxiv.org/abs/2303.05058) characterize twists whose 2-primary Ш is $`(\mathbb Z/2)^2`$, for curves with full 2-torsion. No source found gives (66).
