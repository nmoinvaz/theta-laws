# Q(√−7)

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status.md](status.md).

Over $`\mathbb{Q}(\sqrt{-7})`$, Rodriguez Villegas's square roots of the twisted L-values are, mod $`p`$, Rodriguez Villegas and Zagier's untwisted square roots. These are Taylor coefficients of the same theta at the same CM point. (37) splits his theta sum in two parts, as (35) and (36) do over $`\mathbb Q(\sqrt{-3})`$. One part gives his square root again, and a weighting of both gives the square root for the twist by $`2p`$. (41) gives Rodriguez Villegas and Zagier's square roots for the twist of $`\psi`$ by $`(8/\cdot)`$, from $`\theta_3`$ at $`\sqrt{-7}`$. Mod $`p`$ they give the square root for $`2p`$ with its sign, as (17) does for his: that is (38). (44) gives those for the twists by $`(-4/\cdot)`$ and $`(-8/\cdot)`$, from $`\eta^3`$, so each of the four twists has them, as over $`\mathbb Q(\sqrt{-3})`$ in (42). Mod $`p`$, (45) turns those of (44) into $`L(E^{(p)}, 1)`$ and $`L(E^{(2p)}, 1)`$ at $`p \equiv 3 \pmod 4`$, with signs at split and inert $`p`$, from Dombrowsky's ternary forms. (51) gives his square root $`B(1, p)`$ itself at $`p \equiv 1 \pmod 4`$, sign included, as a difference of the same counts. That answers RVZ, who found no form of weight 3/2 with these coefficients: $`|B(1, p)|`$ is one, and the sign is a residue symbol of $`\sqrt{-7}`$ at the prime over $`p`$, of order 4 at split $`p`$ and 8 at inert $`p`$. (52) turns to the twists of 49a1 over $`\mathbb Q(\sqrt{-7})`$ itself, by $`\sqrt{-7}`$ times a prime over $`p \equiv 3 \pmod 4`$: $`\sqrt{Ш}`$ is Hopkins's signed class number, and mod $`p`$ it is an Eisenstein value of the lattice of 49a1 of weight $`(p+1)/2`$, as $`h(-p) \equiv -2B_{(p+1)/2}`$ is for the class number. Hopkins asks for such a formula, and Goto leaves this field open. (213) gives each term of Hopkins's sum, sign included, as a Jacobi symbol of the Lagrangian of its class in $`\mathcal O_K^2`$. (186) gives the products of the $`\lambda`$-division values of 49a1 at its three 2-torsion points, with the sign $`\chi_{-4}(x + y)`$, as (160) does over $`\mathbb Q(\sqrt{-2})`$. (189) gives the square of the theta value of (176) with the same sign, so their product has none.

$`\psi`$ is the grössencharacter of $`\mathbb{Q}(\sqrt{-7})`$ with $`\psi((\alpha)) = (a/7)\, \alpha`$ for $`\alpha = (a + b\sqrt{-7})/2`$. $`L(\psi, s)`$ is the L-function of $`y^2 + xy = x^3 - x^2 - 2x - 1`$. Rodriguez Villegas and Zagier (RVZ) proved

```math
L(\psi^{2k-1}, k) = \frac{2\, (2\pi/\sqrt7)^k\, \Omega^{2k-1}}{(k-1)!}\, B(k)^2, \qquad \Omega = \frac{\Gamma(\tfrac17)\, \Gamma(\tfrac27)\, \Gamma(\tfrac47)}{4\pi^2},
```

with $`B(2m+1) = \tfrac12, 1, -1, -3, 7, -315, -609, \ldots`$ from their recursion. For $`p \equiv 1 \pmod 4`$ and each quartic character $`\chi`$ mod $`p`$, Rodriguez Villegas's formula gives an integer $`B(1, p)`$:

```math
B(1, p) = \frac{\sum_n \chi(n^2+7)\, \theta_{1/2}\bigl(\tfrac{n + \sqrt{-7}}{2p}\bigr) + \sqrt p\, \theta_{1/2}(p z_7)}{S(\chi)\, G(\chi)\, \theta_{1/2}(z_7)}, \qquad n \equiv 1 \ (\mathrm{mod}\ 16), \quad 0 \lt n \lt 16p.
```

Here $`\theta_{1/2}(z) = \sum_{n \ge 1 \text{ odd}} e^{\pi i n^2 z/4}`$, $`z_7 = (1 + \sqrt{-7})/2`$, $`G(\chi)`$ is the Gauss sum, and $`S(\chi) = 2,\ 1-i,\ 2i,\ 1+i`$ as $`\chi(7) = 1,\ i,\ -1,\ -i`$. RVZ found no weight 3/2 form with these coefficients; (51) below gives $`B(1, p)`$ as one, with a sign. Let $`\chi(k) \equiv k^m \pmod p`$ once $`i \mapsto r`$. Then:

```math
\text{(17)}\quad (-2)^m\, S(\chi)(r)\, B(1, p) \equiv 2\, B(2m+1) \pmod p, \qquad m = \tfrac{p-1}{4}
```

- $`B(1, p)`$ is the square root of the twist: $`L(\psi \otimes (\cdot/p), 1) = \tfrac{3 + (p/7)}{2} \cdot \tfrac{2\pi}{\sqrt7} \cdot \tfrac{\Omega}{\sqrt p} \cdot B(1, p)^2`$, checked with PARI. RVZ (§8) give the formula for $`B(1, p)`$ as found by Rodriguez Villegas and leave its discussion to a later publication; no source found proves it. At split $`p`$, (176) below makes it equivalent to $`|\theta_p(\tau)|^2 = (4 \cdot 28^{1/4}/\sqrt7)\, \Omega\, \sqrt p\, B(1, p)^2`$.
- RVZ (§7) get $`B(2m+1)`$ from $`\partial^m \theta_{1/2}(z_7)`$: $`B(2m+1) = 2^{m-1}\, 7^m\, T^{(7)}_m`$, where $`T^{(7)}_m = \partial^m\theta_{1/2}(z_7) / \bigl(\theta_{1/2}(z_7)\, \Omega^{2m}\bigr)`$. So (17) reads $`S(\chi)(r)\, B(1, p) \equiv (-7)^m\, T^{(7)}_m`$, the analog of (5).
- (17) holds at split and inert $`p`$ alike, for both $`\chi`$. $`|B(1, p)| \le 7`$ below 1,000, so (17) fixes $`B(1, p)`$.

With $`\zeta_8 = e^{\pi i/4}`$ and the sums over $`n \equiv 1 \pmod 8`$, $`0 \lt n \lt 8p`$:

```math
\begin{aligned}
\text{(37)}\quad & \sum_n \chi(n^2+7)\, \theta_{1/2}\bigl(\tfrac{n + \sqrt{-7}}{p}\bigr) + \zeta_8 \sqrt p\, \theta_{1/2}(p\sqrt{-7}) = U\, c\, \theta_{1/2}(\sqrt{-7})\, B(1, p) \\
& \sum_n \chi(n^2+7) \Bigl(\theta_{1/2}\bigl(\tfrac{n + \sqrt{-7}}{p}\bigr) - (1+i)\, w\, \theta_{1/2}\bigl(\tfrac{4(n + \sqrt{-7})}{p}\bigr)\Bigr) + \sqrt p\, \bigl(\zeta_8\, \theta_{1/2}(p\sqrt{-7}) - (1+i)\, w\, \theta_{1/2}(4p\sqrt{-7})\bigr) = U\, w\, |\theta_{1/2}(z_7)|\, B_2(p) \\[6pt]
& U = \chi(2)\, \zeta_8^{2 - (2/p)}\, S(\chi)\, G(\chi), \qquad w = \frac{\sqrt7 - 1}{\sqrt7 + 2\,(2/p)}, \qquad c = 1 \text{ at } p \equiv 1 \ (\mathrm{mod}\ 8), \quad c = 2 + \sqrt7 \text{ at } p \equiv 5 \ (\mathrm{mod}\ 8)
\end{aligned}
```

- $`B_2(p)`$ is an integer, and $`L(E^{(2p)}, 1) = (3 + (p/7)) \cdot \tfrac{2\pi}{\sqrt7} \cdot \tfrac{\Omega}{\sqrt{2p}} \cdot B_2(p)^2`$ for $`E: y^2 + xy = x^3 - x^2 - 2x - 1`$, checked with PARI. The twists by $`-p`$ and $`-2p`$ have root number $`-1`$, so $`B(1, p)`$ and $`B_2(p)`$ cover the prime twists with $`L(1) \ne 0`$. $`(2/p) = \pm 1`$, and $`|\theta_{1/2}(z_7)| = \theta_3(\sqrt{-7})/(2\sqrt2)`$.
- The first line gives RVZ's $`B(1, p)`$ from $`\theta_{1/2}`$ at $`(n + \sqrt{-7})/p`$ in place of $`(n + \sqrt{-7})/(2p)`$. Where $`B(1, p) = 0`$, the sum with $`4(n + \sqrt{-7})/p`$ alone gives $`B_2(p)`$.
- Each left side $`V`$ has $`V(\bar\chi) = i\, \overline{V(\chi)}`$, while $`U(\bar\chi) = \pm i\, \overline{U(\chi)}`$ with $`-`$ exactly when $`\chi(7) = -1`$. So $`B(1, p)`$ and $`B_2(p)`$ change sign from $`\chi`$ to $`\bar\chi`$ exactly there.
- (37) came from the rank test of (36), with $`L`$ by PARI. Below 3,000, the sparsest parts that vanish at the zeros of $`L(E^{(p)}, 1)`$ are the odd parts at $`N = 2, 4, 8`$; $`N = 8`$ is RVZ's sum. At the zeros of $`L(E^{(2p)}, 1)`$ it is the weighting of the second line, whose $`w`$ matched $`(\sqrt7 - 1)/(\sqrt7 \pm 2)`$ to 30 digits. The $`\sqrt p`$ terms are below $`10^{-11}`$ from $`p = 13`$ on, and the one with $`\theta_{1/2}(4p\sqrt{-7})`$ is below $`10^{-35}`$ past $`p = 5`$.
- RVZ (§8) twist only by $`(\cdot/p)`$. Pacetti and Hopkins twist $`\psi`$ by characters of $`\mathbb Q(\sqrt{-7})`$ of conductor $`\sqrt{-7}\, \mathfrak D`$, not by $`(8p/\cdot)`$. No source found gives (37).

With $`T_{\theta_3}(\sqrt{-7})`$ as in the notation, at any $`m \ge 0`$:

```math
\begin{aligned}
\text{(41)}\quad & L(\psi^{2k-1} \otimes (8/\cdot), k) = \frac{(2\pi/\sqrt7)^k\, \Omega^{2k-1}}{\sqrt2\, (k-1)!}\, C(k)^2, \qquad C(2m+1) = (16\sqrt7)^m\, T_{\theta_3}(\sqrt{-7}) \\[6pt]
\text{(44)}\quad & L(\psi^{2k-1} \otimes (-4/\cdot), k) = \frac{(2\pi/\sqrt7)^k\, \Omega^{2k-1}}{(k-1)!}\, \frac{\sqrt7\, Z_4(m)^2}{4 \cdot 16^m}, \qquad L(\psi^{2k-1} \otimes (-8/\cdot), k) = \frac{(2\pi/\sqrt7)^k\, \Omega^{2k-1}}{(k-1)!}\, \frac{\sqrt{14}\, Z_8(m)^2}{16 \cdot 64^m}, \qquad k = 2m + 2 \\[6pt]
\text{(45)}\quad & \frac{\sqrt{7p}\, L(E^{(p)}, 1)}{2\pi\Omega} = \tfrac{3 - (p/7)}{2}\, \Theta(p)^2, \qquad \frac{\sqrt{14p}\, L(E^{(2p)}, 1)}{2\pi\Omega} = \tfrac{3 - (p/7)}{2}\, \Theta(2p)^2, \qquad p \equiv 3 \pmod 4, \quad m = \tfrac{p-3}{4} \\
& Z_4(m)^2 \equiv (p/7)\, (-7)^m\, \frac{\sqrt{7p}\, L(E^{(p)}, 1)}{2\pi\Omega}, \qquad Z_8(m)^2 \equiv (p/7)\, (-7)^m\, \frac{\sqrt{14p}\, L(E^{(2p)}, 1)}{2\pi\Omega} \pmod p \\
& Z_4(m) \equiv -(-1)^{\Theta(p)/2}\, \sigma\, \Theta(p), \qquad Z_8(m) \equiv -(-1)^{\Theta(2p)/2}\, \sigma\, \Theta(2p) \pmod p \ \text{ at } (p/7) = 1 \\
& Z_4(m) \equiv -\sigma\, \Theta(p), \qquad Z_8(m) \equiv (-1)^m\, \sigma\, \Theta(2p) \pmod p \ \text{ at } (p/7) = -1, \qquad Z_4(m)\, \Theta(2p) \equiv (-1)^{m+1}\, Z_8(m)\, \Theta(p) \pmod p \\
& \sigma = (-7)^{m/2} \text{ at even } m, \qquad \sigma = (-7)^{(m-1)/2}\, (x/7)\, x/y \text{ at odd } m, \quad p = x^2 + 7y^2, \quad y \equiv 1 \pmod 4, \quad \text{at } (p/7) = 1 \\
& \sigma = \Bigl(\frac{7 + 3\sqrt{-7}}{14}\Bigr)^{(p+1)/4} \in \mathbb F_p[\sqrt{-7}] \quad \text{at } (p/7) = -1 \\[6pt]
\text{(38)}\quad & S(\chi)(r)\, B_2(p) \equiv \varepsilon\, C(2m+1) \pmod p, \qquad m = \tfrac{p-1}{4}, \quad \varepsilon = 1 \text{ at } p \equiv 1, 5, \quad \varepsilon = -1 \text{ at } p \equiv 9, 13 \pmod{16}
\end{aligned}
```

- At $`\sqrt{-7}`$, $`\theta_2^4/\theta_3^4 = \tfrac12 - \tfrac{3\sqrt7}{16}`$ and $`E_2^*/\theta_3^4 = \tfrac{27\sqrt7}{112}`$. So $`8^m C(2m+1)`$ is an integer: $`1, -5, 89, -573, 204785, 5902155, \ldots`$. (41) is RVZ's formula for $`L(\psi^{2k-1}, k)`$ with $`\theta_3`$ at $`\sqrt{-7}`$ in place of $`\theta_{1/2}`$ at $`z_7`$: their factor 2 becomes $`1/\sqrt2`$, and $`2^{m-1} 7^m`$ becomes $`(16\sqrt7)^m`$.
- (41) came from the zeros of (38). Of $`\theta_2`$, $`\theta_3`$ and $`\theta_4`$ at five CM points of $`\mathbb Q(\sqrt{-7})`$, only $`\theta_3`$ at $`\sqrt{-7}`$ and $`\theta_2`$ at $`(1 + \sqrt{-7})/8`$ have $`p \mid T`$ exactly where $`B_2(p) = 0`$. All the others have it exactly where $`B(1, p) = 0`$. The first matches $`C(k)^2`$ from PARI exactly.
- Rodriguez Villegas's square roots take characters of conductor $`\sqrt{-d}`$; $`\psi \otimes (8/\cdot)`$ has conductor $`8\sqrt{-7}`$. No source found gives (41).
- In (44), $`Z_4(m) = (8\sqrt{-7})^m\, T_{\eta^3}\bigl(\tfrac{3 + \sqrt{-7}}{4}\bigr)`$ and $`Z_8(m) = (128\sqrt7)^m\, T_{\eta^3}(\sqrt{-7})`$, with $`\eta^3`$ of weight 3/2 as in $`u(m)`$. Both are integers: $`1, -3, -55, -987, 15057, \ldots`$ and $`1, 27, 25, -14301, 456561, \ldots`$. At $`(3 + \sqrt{-7})/4`$, $`\theta_2^4/\theta_3^4 = \tfrac12 + \tfrac32 \sqrt{-7}`$ and $`E_2^*/\theta_3^4 = \tfrac37 \sqrt{-7}`$. At odd $`k`$ both twists have root number $`-1`$, and at even $`k`$ so do the twists by 1 and $`(8/\cdot)`$. So RVZ, (41) and (44) give every central value of the four.
- (44) came from (42), where $`\eta^3`$ gives the twist by $`(8/\cdot)`$ at even $`k`$. Of the ten products of three of $`\theta_2, \theta_3, \theta_4`$ at five CM points of $`\mathbb Q(\sqrt{-7})`$, only $`\eta^3`$ has squares in a geometric ratio to these L-values: at $`(3 + \sqrt{-7})/4`$, $`z_7`$ and $`(1 + \sqrt{-7})/4`$ for $`(-4/\cdot)`$, and at $`\sqrt{-7}`$ and $`(1 + \sqrt{-7})/8`$ for $`(-8/\cdot)`$. The first of each has a rational ratio.
- In (45), $`E`$ is 49a1 as in (37), and $`p \ge 11`$ is prime. $`\Theta(d)`$ is half the difference of the numbers of representations of $`d`$ by Dombrowsky's ternary forms $`28x^2 + y^2 + 14z^2 + 14xz`$ and $`49x^2 + 2y^2 + 4z^2 + 2yz`$ at $`(p/7) = 1`$, and $`12x^2 + 3y^2 + 12z^2 + 2xy + 10xz + 2yz`$ and $`17x^2 + 5y^2 + 5z^2 + 2xy - 2xz + 4yz`$ at $`(p/7) = -1`$. Through Waldspurger, Dombrowsky gives the first line up to its constant, which was fitted here. [twists-45.md](../proofs/twists-45.md) fixes the constant on every class: the first line also holds at $`p = 3`$, its second equality at $`2p`$ for $`p \equiv 1 \pmod 4`$, and at every squarefree $`d \gt 0`$ prime to 7 the value is $`\tfrac12 (3 - (d/7))\, \Theta(d)^2`$ times 1, $`\tfrac12`$ or $`\tfrac18`$ as $`d`$ is $`\equiv 3 \pmod 4`$ or even, $`\equiv 1 \pmod 8`$, or $`\equiv 5 \pmod 8`$.
- With (44) at $`k = (p+1)/2`$, the second line says that mod $`p`$ the central values of $`\psi^p \otimes (-4/\cdot)`$ and $`\psi^p \otimes (-8/\cdot)`$ are those of $`E^{(p)}`$ and $`E^{(2p)}`$, as (38) does for $`(8/\cdot)`$ at $`p \equiv 1 \pmod 4`$. Each twist $`\chi`$ pairs with the twist by $`\chi \cdot (-p/\cdot)`$, as in (39). The second line's constant came from a fit over $`c\, g^m`$, as in (39), in each class of $`p`$ by $`(p/7)`$.
- (45) holds at split and inert $`p`$, and $`p \mid Z(m)`$ exactly where the L-value vanishes. $`\Theta(d)`$ is even at $`(p/7) = 1`$, so the sign there is the 2-adic level of $`\Theta(d)`$, as in the second line of (40). $`(x/7)\, x/y`$ is a square root of $`-7`$ mod $`p`$ that does not depend on the sign of $`x`$. These signs came from searches over products of bits and Legendre symbols at the primes below 3,000.
- At $`(p/7) = -1`$, $`p`$ is inert in $`\mathbb Q(\sqrt{-7})`$, and $`\mathbb F_p[\sqrt{-7}]`$ is the field of $`p^2`$ elements. $`(7 + 3\sqrt{-7})/14`$ is $`\bigl((1 + \sqrt{-7})/2\bigr)^2/\sqrt{-7}`$, of norm $`4/7`$. Its power $`\sigma`$ lies in $`\mathbb F_p`$, does not change with the sign of $`\sqrt{-7}`$, and has $`\sigma^2 = -2(-7)^m`$. No 2-adic level enters, and $`\Theta(d)`$ may be odd. Against the square root of $`-2(-7)^m`$ that is a square mod $`p`$, $`\sigma`$ differs by a quartic symbol over $`\mathbb F_{p^2}`$. So earlier searches over Legendre symbols and bits of $`p`$, of its coordinates as a norm from $`\mathbb Q(\sqrt{-2})`$, and of $`\Theta(d)`$ missed it. $`\sigma`$ came from the square roots in $`\mathbb F_p`$ built from $`(1 + \sqrt{-7})/2`$ and $`\sqrt{-7}`$, at the primes below 6,000.
- As $`S(\chi)(r)^2 \equiv (3 + (p/7))\, 7^{-m}`$, (38) reads $`C(2m+1)^2 \equiv (3 + (p/7))\, 7^{-m}\, B_2(p)^2`$, which does not depend on $`\chi`$. By (37) its right side is $`7^{-m} \sqrt{14p}\, L(E^{(2p)}, 1)/(2\pi\Omega)`$. So mod $`p`$ the central value of weight $`p + 1`$ is that of weight 2, up to $`7^{-m}`$.
- (38) holds at split and inert $`p`$, and $`p \mid C(2m+1)`$ exactly where $`B_2(p) = 0`$: at 5, 61, 113, …. Where (17) has $`(-2)^m`$, (38) has $`\varepsilon`$, which depends only on $`p \bmod 16`$.
- RVZ (§8) relate $`B(1, p)`$ to $`B(2m+1)`$; Nomoto and Goto do the same for other curves. No source found gives (38).

With Dombrowsky's forms of (45), let $`D(p) = r_{Q_4}(p) - r_{Q_7}(p)`$ at $`(p/7) = 1`$ and $`r_{Q_{12}}(p) - r_{Q_{13}}(p)`$ at $`(p/7) = -1`$, for $`Q_4 = 28x^2 + y^2 + 14z^2 + 14xz`$, $`Q_7 = 49x^2 + 2y^2 + 4z^2 + 2yz`$, $`Q_{12} = 12x^2 + 3y^2 + 12z^2 + 2xy + 10xz + 2yz`$ and $`Q_{13} = 17x^2 + 5y^2 + 5z^2 + 2xy - 2xz + 4yz`$. Then, at every prime $`p \equiv 1 \pmod 4`$:

```math
\begin{aligned}
\text{(51)}\quad & B(1, p) = \varepsilon\, \frac{D(p)}{k}, \qquad k = \tfrac12\, \bigl(3 + (p/7)\bigr) \bigl(3 - (2/p)\bigr), \qquad \varepsilon = \pm 1 \\
& \varepsilon\, S(\chi)(r) \equiv 2\, (2/p)\, \chi(2)\, \chi(s)^{-1}\, \lambda^{(p-1)/2} \pmod p, \qquad s^2 \equiv -7, \quad \lambda = \tfrac{1 + s}{2}, \qquad (p/7) = 1 \\
& \varepsilon\, S(\chi)(r) = (-1)^{\lfloor (p-1)/8 \rfloor}\, \chi(7)^{[p \equiv 5 \ (8)]}\, \chi(2)\, \lambda^{(p+1)/2}\, \Psi_8(\sqrt{-7})^{-1} \ \text{ in } \mathbb F_p[\sqrt{-7}], \qquad \lambda = \tfrac{1 + \sqrt{-7}}{2}, \qquad (p/7) = -1
\end{aligned}
```

- $`\chi(x) \equiv x^m \pmod p`$ once $`i \mapsto r`$, as in (17), and $`S(\chi)(r)`$ is $`S(\chi)`$ with $`i \mapsto r`$. $`\Psi_8(x) = x^{(p^2-1)/8}`$ is the character of order 8 of $`\mathbb F_{p^2}^*`$; on $`\mathbb F_p^*`$ it is $`\chi^{(p+1)/2}`$. $`[p \equiv 5 \ (8)]`$ is 1 or 0. Either root $`s`$, and either sign of $`\sqrt{-7}`$, gives the same line.
- $`D(p) = 2\,\Theta(p)`$ in the notation of (45). Dombrowsky's case (ii) excludes $`p \equiv 5 \pmod 8`$, but its forms give $`|B(1, p)|`$ there too. His case (iii), for $`d \equiv 1 \pmod 4`$, prints $`13x^2 + 12y^2 + 12z^2 + 8xy - 8xz - 4yz`$, whose determinant differs from that of its partner $`17x^2 + 5y^2 + 17z^2 + 2xy + 6xz + 2yz`$. With $`+4yz`$ the two are in one genus, and their difference is $`\pm 2\, B(1, p)`$ at every inert $`p`$ below 2,500.
- RVZ found no weight 3/2 form with coefficients $`B(1, p)`$. By (51), $`|B(1, p)|`$ is one, and the sign is not a congruence on $`p`$. $`\chi(s)`$ and $`\Psi_8(\sqrt{-7})`$ are residue symbols of $`\sqrt{-7}`$ at the prime over $`p`$ of $`\mathbb Q(\sqrt{-7})`$, of order 4 at split $`p`$ and 8 at inert $`p`$, and $`\lambda^{(p \mp 1)/2}`$ carries the prime over 2. Unlike the sign of (32) over $`\mathbb Q(\sqrt{-3})`$, $`\varepsilon`$ is not a function of the Gaussian prime $`\mu`$ with $`\chi = (\cdot/\mu)_4`$ through $`\mu \bmod 7`$: with $`p \bmod 16`$, $`\chi(7)`$ and $`(p/7)`$, 191 of the 192 classes that occur below 20,000 hold both signs.
- At $`(p/7) = 1`$, with $`p = A^2 + 7B^2`$, $`A, B \gt 0`$ and $`s \equiv -A/B`$, the line reads $`\varepsilon = (2/p)\, \chi(A^2 + 3AB)\, S(\chi)/2`$, as $`A(A + 3B) \equiv 2B^2 s \lambda^2`$ and $`(B/p) = (2/p)^{v_2(B)}`$. $`\bigl((A + 3B)/p\bigr) = 1`$ and $`(A/p) = \chi(7)`$.
- (51) came from the 49a1 eigenspace of $`S_{3/2}(196, (28/\cdot))`$ in PARI, whose coefficients at $`p`$ are $`\pm B(1, p)`$ or $`\pm 2B(1, p)`$, and from searches at the primes below 2,500: over $`\chi(A + jB)`$ at split $`p`$, and over $`\Psi_8`$ of small elements of $`\mathbb Z[\lambda]`$ at inert $`p`$, with a unit per class of $`p \bmod 16`$ and $`\chi(7)`$. It then held at all primes from 2,500 to 50,000, which the searches never saw. No source found gives (51).

At $`p \equiv 3 \pmod 4`$ with $`(p/7) = 1`$, let $`\mathfrak p`$ be a prime of $`K = \mathbb Q(\sqrt{-7})`$ over $`p`$, and $`\varphi((\alpha)) = (\alpha/\mathfrak p)\, \alpha`$, Hopkins's character of conductor $`\mathfrak p`$. Let $`e_j = \sum'_{\omega \in \Lambda} \omega^{-j}`$ over the period lattice $`\Lambda`$ of $`E`$, so that $`e_4 = c_4/720`$ and $`e_6 = c_6/30240`$ with $`c_4 = 105`$, $`c_6 = 1323`$. Then:

```math
\begin{aligned}
\text{(52)}\quad & H(p) = \frac{(7p)^{1/4}\, |L(\varphi, 1)|}{\pi\, \Omega} \text{ is an odd integer}, \qquad H^* \equiv \Bigl(\frac{\lambda}{\mathfrak p}\Bigr)\, s^{-(m+1)}\, e_{2m+2} \pmod{\mathfrak p}, \qquad m = \tfrac{p-3}{4} \\
& H^* = \pm H(p) \equiv 1 \ (\mathrm{mod}\ 4), \qquad s \equiv \sqrt{-7}, \quad \lambda = \tfrac{1 + s}{2} \ (\mathrm{mod}\ \mathfrak p), \qquad \Bigl(\frac{\lambda}{\mathfrak p}\Bigr) = \lambda^{(p-1)/2}
\end{aligned}
```

- $`H(p) = |h^\varepsilon(-p)|`$ in Hopkins's Corollary 3.9. There $`L(\varphi, 1)`$ is $`\pi/\sqrt p`$ times the sum, over the classes of discriminant $`-p`$, of their weight 1 theta series at a Heegner point of level $`p`$, and the terms are $`\pm`$ one value, of modulus $`|\eta(z_7)|^2 p^{1/4}`$. $`|\eta(z_7)|^2 = 7^{-1/4}\, \Omega`$. So $`H(p)`$ is odd, and $`L(\varphi, 1) \ne 0`$.
- $`|L(\varphi, 1)|^2`$ is $`L(1)`$ of the twist $`E_\gamma`$ of $`E`$ over $`K`$ by the $`\gamma = \pm\sqrt{-7}\, \pi_{\mathfrak p} \equiv 1 \pmod 4`$, for $`\pi_{\mathfrak p}`$ a generator of $`\mathfrak p`$. Its analytic Ш is $`H(p)^2`$ at all 56 $`p`$ below 1,400, by PARI, up to 81 at 1,367. So $`H(p)`$ is $`\sqrt{Ш}`$, and (52) is a congruence of Ônishi's kind. Ônishi and Goto tie Ш of twists over $`\mathbb Q(i)`$ and $`\mathbb Q(\omega)`$ to Bernoulli–Hurwitz numbers mod $`p`$, and Goto leaves $`\mathbb Q(\sqrt{-p})`$ open.
- $`|H(p)| \le h(-p) \lt p/2`$, so (52) gives $`H(p)`$, as $`h(-p) \equiv -2B_{(p+1)/2} \pmod p`$ gives the class number. Both take the index $`(p+1)/2 = 2m + 2`$.
- In the notation of (53), $`e_{2m+2} \equiv (-1)^m\, h^*(-p)\, E_{2m+2}(c_4, c_6)`$ with $`h^* = \pm h(-p) \equiv 1 \pmod 4`$. So (52) reads $`H^* \equiv (-1)^m (\lambda/\mathfrak p)\, s^{-(m+1)}\, h^*(-p)\, E_{2m+2}(c_4, c_6)`$: Hopkins's signed class number over the class number is an Eisenstein value at the CM point, mod $`\mathfrak p`$. [(53)](cm.md) gives $`H(p)^2`$ in the same way over five more fields, without the sign.
- The fourth power of (52), $`7H(p)^4 \equiv -e_{2m+2}^4 \pmod p`$, carries no sign. $`(\lambda/\mathfrak p)`$ is the quadratic symbol of the prime over 2, as $`\lambda^{(p-1)/2}`$ is in (51). The line holds at $`\mathfrak p`$ and $`\bar{\mathfrak p}`$: $`s^{-(m+1)}`$ and $`(\lambda/\mathfrak p)`$ change sign together.
- Hopkins's own signs follow her normalization of $`\eta(\bar{\mathfrak p})\,\eta(\mathcal O_K)`$. Normalized by the principal class instead, the sum is $`(h(-p)/h^*(-p))\, H^*`$, by (217). $`H^*`$ is the normalization the congruence picks.
- (52) came from $`(H/e_{2m+2})^2 \equiv \pm 1/\sqrt{-7}`$ at the primes below 4,000, and its sign from a search over Legendre symbols below 6,000. It then held at all primes from 6,000 to 50,000, which the search never saw. Hopkins (Remark 3.7) asks for an arithmetic formula for $`h^\varepsilon`$. No source found gives (52).

At the same $`p`$, (213) gives each term of Hopkins's sum, sign included. Let $`t`$ be odd with $`t^2 \equiv -7 \pmod{4p}`$, $`\tau = (-t + \sqrt{-7})/(2p)`$, $`\mathfrak p = (p, (t + \sqrt{-7})/2)`$ and $`\omega = (1 + \sqrt{-7})/2`$. For a form $`Q = [a, b, c]`$ of discriminant $`-p`$ let $`\theta_Q(\tau) = \sum_{x, y} e^{2\pi i \tau Q(x, y)}`$. Each class has exactly eight pairs $`u, v \in \mathcal O_K^2`$ with $`|u|^2 = 2c`$, $`|v|^2 = 2a`$, $`u_1 \bar v_1 + u_2 \bar v_2 = -b`$ and $`u_1 v_2 - u_2 v_1`$ a generator of $`\mathfrak p`$: one Lagrangian, up to $`\pm 1`$ and $`(z_1, z_2) \mapsto (-z_2, z_1)`$. Write $`(u\ v) = P + \omega R`$ with $`P, R`$ integral, $`F(X, Y) = \det(XP + YR) = AX^2 + BXY + CY^2`$, $`s = P_{11} R_{12} - P_{12} R_{11}`$, $`A_k = F(1, -k)`$ and $`B_k = B - 2kC`$. Then at every $`k \in \mathbb Z`$ with $`\gcd(A_k, B_k - 2s) = 1`$:

```math
\text{(213)}\quad \theta_Q(\tau) = \varepsilon(A_k) \Bigl(\frac{-2(B_k - 2s)}{|A_k|}\Bigr) \sqrt{|A_k|}\, \sqrt{\frac{F(1, \omega)}{A_k}}\; \theta_2(\omega + k)^2, \qquad \theta_2(z) = \sum_{n \in \mathbb Z} e^{\pi i (n + 1/2)^2 z}
```

- The symbol is Jacobi's. $`\varepsilon(A) = 1`$ at $`|A| \equiv 1 \pmod 4`$ and $`i\, \mathrm{sgn}(A)`$ at $`|A| \equiv 3 \pmod 4`$. The root is continued in $`z`$ from $`-k`$, where it is 1, to $`\omega`$ in the upper half-plane. It exists because $`F(1, z)`$ has real roots: $`B^2 - 4AC = (m - n)^2 + 4s^2`$ for the two mixed minors $`m + n = B`$ of $`P`$ and $`R`$. The principal branch fails at 71,400 of the 532,224 cases below 12,000.
- So $`|\theta_Q(\tau)| = p^{1/4} |\theta_2(\omega)|^2 = p^{1/4} |\eta(\omega)|^2`$ at every class, the common modulus of (52). [(215)](inert-2.md#hopkinss-sum) proves this modulus at every class with a Lagrangian, without the sign. The sign of $`Q`$, normalized by the principal class $`Q_0`$ as in (52), is $`\theta_Q(\tau)/\theta_{Q_0}(\tau)`$. So $`h^\varepsilon(-p)`$ is a sum of Jacobi symbols times fourth roots of 1, which answers Hopkins's Remark 3.7 class by class. (217) gives the sign of the sum against $`H^*`$: it is $`h(-p)/h^*(-p)`$.
- The route: $`\Lambda_Q = \mathbb Z^2 + \tau M_Q \mathbb Z^2`$, with $`M_Q`$ the matrix of $`2Q`$, is an $`\mathcal O_K`$-module, and $`x^{\mathsf T} \mathrm{adj}(M_Q)\, \bar y`$ is a unimodular hermitian form on it. So $`(u\ v)`$ maps it onto $`\mathcal O_K^2`$ with the standard form, and $`\mathbb Z^2`$ onto the span of $`u`$ and $`v`$. Mod 2 the norm of that form is $`x \cdot y`$, the zero characteristic of $`\tau M_Q`$, so every class lands on the same characteristic of $`\omega I_2`$. $`\theta_Q(\tau)`$ is then $`\theta_2(\omega)^2`$ times the theta multiplier of the matrix of $`\mathrm{Sp}_4(\mathbb Z)`$ that $`(u\ v)`$ defines. Its Gauss sum mod $`\det P = A`$ gives the symbol and $`\varepsilon(A)`$, and $`\det(CZ + D)^{1/2}`$ gives the root. These steps are checked, not proved.
- $`k = 0`$ serves at 1,429 of the 1,688 classes below 3,000. Where a prime divides $`A`$, both mixed minors and $`s`$, $`P \equiv 0`$ mod that prime and the Gauss sum degenerates; a shift moves the base point to $`\omega + k`$, where $`\theta_2(\omega + k)^2 = i^k \theta_2(\omega)^2`$.
- Checked as complex numbers at every pair and every valid $`|k| \le 3`$: all 532,224 cases at the 11,623 classes below 12,000. The symbol and the root were fit below 3,000; the 454,780 cases at the 9,935 classes from 3,000 to 12,000 were never seen by the fit. Controls: the symbol without $`-2`$ holds at 273,584 of the 532,224, $`\varepsilon = 1`$ at 268,600, $`s = 0`$ at 313,144 of 579,064, and the pairs for $`\bar{\mathfrak p}`$ at none of 532,300.
- (213) came from asking why Hopkins's terms are equal in modulus. The embedding vectors of the maximal order of $`(-1, -7)`$ mod 16, the coordinates of the Lagrangian mod 8, and Legendre symbols of small elements gave nothing; the theta characteristic did. No source found gives (213).

Normalized by its principal term, Hopkins's sum is the class number mod 4. With $`Q_0`$ the principal class of discriminant $`-p`$:

```math
\text{(217)}\quad \sum_Q \theta_Q(\tau) = h^\varepsilon(-p)\, \theta_{Q_0}(\tau), \qquad h^\varepsilon(-p) \equiv h(-p) \pmod 4, \qquad h^\varepsilon(-p) = \frac{h(-p)}{h^*(-p)}\, H^*
```

- $`\theta_{[a,-b,c]} = \theta_{[a,b,c]}`$, by $`y \mapsto -y`$. So the sum is $`\theta_{Q_0}(\tau)`$ plus twice a sum over the pairs $`Q, Q^{-1}`$, and each $`\theta_Q/\theta_{Q_0}`$ is $`\pm 1`$ by Hopkins's Corollary 3.9. That gives $`h^\varepsilon \equiv 1 + 2 \cdot \tfrac{h-1}{2} = h \pmod 4`$, and as $`H^* \equiv 1 \pmod 4`$ the second form follows. (217) is proved.
- So the overall sign that (52) and (213) left open is the class number mod 4: the units of (213) sum to $`(h/h^*)\, H^*`$ times the unit of the principal class.
- With (52), $`h^\varepsilon(-p) \equiv (-1)^m (\lambda/\mathfrak p)\, s^{-(m+1)}\, h(-p)\, E_{2m+2}(c_4, c_6) \pmod{\mathfrak p}`$: Hopkins's signed class number over the class number is the Eisenstein value at the CM point, with no sign left.
- Where 2 is inert and $`\theta_{Q_0} \ne 0`$, the pairing gives $`U^\varepsilon \equiv \sum_Q c_Q \pmod 8`$ for $`U^\varepsilon = c(\Lambda_{Q_0}) \sum_Q \theta_Q/\theta_{Q_0}`$, with the $`c_Q`$ of [(215)](inert-2.md#hopkinss-sum). At $`d = 11`$ and 19 that is $`2h(-p) - r(p)/2`$. It fixes the sign of $`U^\varepsilon`$ where $`U(p) \equiv 2 \pmod 4`$. Products of up to three bits of $`h`$, the count of (215), $`U`$, $`p`$, $`t`$, $`(2/p)`$, $`(\lambda/\mathfrak p)`$ and $`(s/p)`$ give its sign against $`e_k`$ mod $`p`$ at most 70% of the time. [(223)](inert-2.md#hopkinss-sum) gives it from $`\pi_{\mathfrak p} \bmod 8`$ and $`h(-p) \bmod 4`$.
- [hopkins_principal.py](../laws/hopkins_principal.py) checks (217) and the congruence at every prime below 20,000, 573 primes, with $`H(p)`$ from the $`L`$-values. With 1 in place of $`h(-p)`$, the control, it holds at 266. The inert line holds at all 133, 130, 128, 133 and 134 primes below 6,000 with $`\theta_{Q_0} \ne 0`$ at $`d = 11`$, 19, 43, 67 and 163. With $`-U^\varepsilon`$, the control, it holds at none of them at 11, 19 and 67.
- At $`p \equiv 1 \pmod 4`$, [(221)](inert-2.md#discriminant-dp) gives the sign of (58) the same way, over the classes of discriminant $`-7p`$.
- (217) came from the pairing behind [(216)](inert-2.md#hopkinss-sum). [Pacetti](https://arxiv.org/abs/math/0309023) (Theorem 61) uses the same pairing to get the sum odd, so $`L(\varphi, 1) \ne 0`$. No source found gives it mod 4; Hopkins (Remark 3.7) asks for the signs.

Let $`n`$ be odd and squarefree with every prime split in $`K`$, $`b^2 \equiv -7 \pmod{16n^2}`$, $`\tau = (b + \sqrt{-7})/(8n^2)`$ and $`q = \prod_{p \mid n} q_p`$ with $`\sqrt{-7} \equiv b \pmod{q_p}`$. For a character $`\varphi`$ of $`(\mathbb Z/n)^\times`$ nontrivial at each prime of $`n`$, let $`L(E \otimes \varphi, s) = \tfrac12 \sum_\beta \varepsilon(\beta)\, \varphi(\bar\beta/\beta \bmod q)\, \beta\, N\beta^{-s}`$ over $`\beta \in \mathcal O_K`$ prime to $`n`$, with $`\varepsilon((a + c\sqrt{-7})/2) = (a/7)`$ the character of $`E`$. Then:

```math
\text{(176)}\quad L(E \otimes \varphi, 1) = \frac{\pi\, |\theta_\varphi(\tau)|^2}{28^{1/4}\, n}, \qquad \theta_\varphi(\tau) = \sum_{k \in \mathbb Z} \varphi(k)\, e^{2\pi i k^2 \tau}
```

- At $`\varphi = (\cdot/n)`$ with $`n \equiv 1 \pmod 4`$, $`\varphi(\bar\beta/\beta) = (N\beta/n)`$, so $`L(E \otimes \varphi, 1) = L(E^{(n)}, 1)`$, and (176) is Theorem 3.2 of [Rodriguez Villegas and Yang](https://people.math.wisc.edu/~tonghaiyang/center.pdf) at $`k = 0`$, $`D = 7`$. The other characters, of order above 2, are not there. At odd $`\varphi`$ both sides vanish.
- (176) is (19) and the $`L`$ line of (158) over $`\mathbb Q(\sqrt{-7})`$, with the same proof by lines ([sqrt-7-lines.md](../proofs/sqrt-7-lines.md)). There is no sign weight, as 2 splits. Where 2 is inert, the weights $`(-4/k)`$ give (177) on [inert-2.md](inert-2.md).
- With (176) at $`\varphi = (\cdot/p)`$, the square-root identity for $`B(1, p)`$ at split $`p \equiv 1 \pmod 4`$ reads $`|\theta_p(\tau)|^2 = (4 \cdot 28^{1/4}/\sqrt7)\, \Omega\, \sqrt p\, B(1, p)^2`$, with $`\Omega`$ as in RVZ: an identity between $`\theta_p`$ at one point of discriminant $`-7`$ and level $`16p^2`$ and Rodriguez Villegas's quartic sum over the points of discriminant $`-7p^2`$. It holds at the 16 such $`p`$ below 400. Each term of his sum is a twisted Kloosterman sum, and $`\theta_p(\tau)`$ has the phase of (158), not that of $`\theta_{1/2}(z_7)`$, which is $`\pi/8`$; so the two are not proportional as values, only in modulus.

(176) holds word for word at every conductor. Let $`N`$ be prime to 7 with every odd prime split in $`K`$; 2 splits too, so $`N`$ may be even. Let $`b^2 \equiv -7 \pmod{16N^2}`$, $`\tau = (b + \sqrt{-7})/(8N^2)`$, and $`q`$ the kernel of $`\mathcal O_K \to \mathbb Z/N`$, $`(1 + \sqrt{-7})/2 \mapsto (1 + b)/2`$. For $`\Phi`$ a primitive character of $`(\mathbb Z/N)^\times`$, with $`L(E \otimes \Phi, s)`$ as in (176) over $`\beta`$ prime to $`N`$:

```math
\text{(179)}\quad L(E \otimes \Phi, 1) = \frac{\pi\, |\theta_\Phi(\tau)|^2}{28^{1/4}\, N}, \qquad L(E^{(D)}, 1) = \frac{\pi\, |\theta_D(\tau)|^2}{28^{1/4}\, D} \quad (D \gt 0)
```

- The second form is the first at $`\Phi = (D/\cdot)`$, for every fundamental $`D \gt 0`$ built from split primes. At $`D = 4d`$ with $`d \equiv 3 \pmod 4`$ and at $`D = 8d'`$ it is new: the twists of 49a1 by $`-4`$, 8 and $`-8`$, which Theorem 3.2 of Rodriguez Villegas and Yang does not reach, as it needs $`d \equiv 1 \pmod 4`$. At $`D \lt 0`$ both sides vanish.
- The lines are cut by $`n' = \gcd(u - 1, N)`$, and the lattice is $`m\mathbb Z + (A_0 + n'\sqrt{-7})/2\, \mathbb Z`$ with $`A_0 v \equiv -b(1 + u)`$, $`v = (u - 1)/n'`$. Where an odd prime divides $`\gcd(m, n')`$, $`A_0`$ is not a multiple of $`n'`$, so (176)'s lattice fails there. The rest of the proof is that of (176) ([sqrt-7-conductors.md](../proofs/sqrt-7-conductors.md)).
- Checked at all 11,380 lines of 22 $`N`$ up to $`2^6`$, $`11^3`$ and $`2^3 \cdot 11 \cdot 23`$, at all 950 primitive $`\Phi`$ of 13 $`N`$ against PARI, and at the 42 even $`D \lt 1600`$ against $`L(E^{(D)}, 1)`$.

## Division values

Let $`E: y^2 = x^3 - 35x - 98`$, a model of 49a1 with period lattice $`\Omega\, \mathcal O_K`$, $`\theta = (1 + \sqrt{-7})/2`$, and 2-torsion points $`(7, 0)`$, $`(e, 0)`$ and $`(\bar e, 0)`$ with $`e = \sqrt{-7}\,\theta`$. Let $`\lambda = x + y\sqrt{-7}`$ be primitive of odd squarefree norm $`n`$ with $`(x/7) = 1`$, $`m = (n - 1)/2`$, and let $`P`$ run over the $`m`$ classes of $`(E[\lambda] \setminus 0)/\pm`$. Then

```math
\begin{aligned}
\text{(186)}\quad & \lambda \prod_P \bigl(x(P) - 7\bigr) = \chi_{-4}(x + y)\, (4\sqrt{-7})^m \\
& \lambda \prod_P \bigl(x(P) - e\bigr) = \chi_{-4}(x + y)\, (\bar\theta^2\sqrt{-7})^m, \qquad \lambda \prod_P \bigl(x(P) - \bar e\bigr) = \chi_{-4}(x + y)\, (\theta^2\sqrt{-7})^m
\end{aligned}
```

- (186) is (160) over $`\mathbb Q(\sqrt{-7})`$, proved by its steps on [sqrt-7-division.md](../proofs/sqrt-7-division.md). The sign is $`(xy/n)`$, which is $`\chi_{-4}(x + y)`$ at $`(x/7) = 1`$. For either sign of $`\lambda`$ it is $`(x/7)\, (xy/n)`$, as $`\psi((\lambda)) = (x/7)\, \lambda`$.
- Read as $`\prod_P 4\sqrt{-7}/(x(P) - 7) = \chi_{-4}(x + y)\, \lambda`$, the product of the division values is the prime itself, as the square of (1)'s product is.
- The three right sides differ only where $`4 = \theta^2\bar\theta^2`$ splits between $`e`$ and $`\bar e`$. No unit enters, unlike (161): $`\lambda \equiv 1`$ modulo both primes over 2 fixes every 2-torsion point, and $`K`$ has no units beyond $`\pm 1`$.
- Checked at all 1,024 pairs $`(n, \lambda)`$ below 5,000, 326 prime $`n`$ and 93 composite, at all three points to 40 digits. $`\bar\lambda`$ for $`\lambda`$, the sign dropped and $`\theta^2`$ for $`\bar\theta^2`$ each hold nowhere.
- [Matthews](https://geodesic.mathdoc.fr/item/IM_1979__52_142647) and [Asai](https://arxiv.org/abs/0707.3711) give these products over $`\mathbb Q(\sqrt{-3})`$ and $`\mathbb Q(i)`$, and (160) over $`\mathbb Q(\sqrt{-2})`$. No source found gives (186).

With the $`\tau`$ of (176) at $`\varphi = (\cdot/n)`$, $`n \equiv 1 \pmod 4`$, and $`\theta_n = \theta_\varphi`$, let $`\lambda = x + y\sqrt{-7}`$ be the divisor of $`b - \sqrt{-7}`$ of norm $`n`$, $`\varpi`$ the prime over 2 dividing $`(b - \sqrt{-7})/2`$, $`\omega`$ the real period of 49a1, and $`B = Ш \prod c_\ell/\lvert E_{\mathrm{tors}} \rvert^2`$ for its twist $`E^{(n)}`$. Then

```math
\text{(189)}\quad \theta_n(\tau)^2 = \chi_{-4}(x + y)\, \zeta_8^{\chi_{-4}(b)}\, \varpi\, \frac{7^{1/4}\, \omega}{\pi}\, B\, \lambda, \qquad \theta_n(\tau)^2 \prod_P \bigl(x(P) - 7\bigr) = \zeta_8^{\chi_{-4}(b)}\, \varpi\, \frac{7^{1/4}\, \omega}{\pi}\, B\, (4\sqrt{-7})^m
```

- The sign is that of (186), so the product of the theta square and the division values of (186) has none. (189) is (158) over $`\mathbb Q(\sqrt{-7})`$, with $`\omega`$ for the theta constant.
- $`\varpi = \theta`$ at $`b \equiv 3 \pmod 8`$ and $`\bar\theta`$ at $`b \equiv 5 \pmod 8`$. $`\theta_n(\tau)^2`$ alone has the irrational argument of $`\lambda`$; divided by $`\lambda`$ it is a root of unity times a real number.
- At characters of higher order, (199) on [inert-2.md](inert-2.md#division-values) gives the product of the $`\theta_{\varphi^h}(\tau)`$ over all $`h \in (\mathbb Z/m)^\times`$ as an integer times a power of the number that (189) multiplies by $`B`$.
- At $`n \equiv 3 \pmod 4`$, $`\theta_n = 0`$. [inert-2.md](inert-2.md#division-values) gives (189) at the five fields where 2 is inert.
- [theta_square.py](../laws/theta_square.py) checks it at 232 $`n`$ below 12,000, every $`b`$: $`B`$ an integer at all 1,448 $`(n, b)`$, the law at all 1,196 nonzero, and $`B`$ by PARI at 408. $`\bar\lambda`$, $`-1`$, $`\bar\varpi`$ and $`\zeta_8^{-\chi_{-4}(b)}`$ hold nowhere.
- $`\lvert \theta_n(\tau) \rvert^2`$ is (176); the phase is checked only. No source found gives it.
