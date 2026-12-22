# Status of the p-adic and Taylor laws not proved here

The proofs are on [weights-p-adic.md](weights-p-adic.md). This page records, for each other law in that scope, why no proof was found. "No route found" means no argument was carried out; it does not mean the law is doubted.

| Law | Status | Reason |
|---|---|---|
| sign in (3), so (5), (6), (16) | no route found | Waldspurger and Tunnell give the square of the theta value; nothing found gives the sign of its square root against Tunnell's ternary forms |
| (17) squared, at split $`p`$ | proved assuming the square-root identity for $`B(1, p)`$ of [sqrt-7.md](../docs/sqrt-7.md), citing Rodriguez Villegas–Zagier | it is (48) for 49a1, proved at split $`p`$ in [weights-p-adic.md](weights-p-adic.md); see the last section |
| (17) with its sign, and at inert $`p`$ | no route found | the sign of a square root, as in (3); (48) is proved only at split $`p`$ |
| (22)–(25), past the proved $`T`$, $`U`$, $`W`$ lines | no route found | exact sixth-power and fourth-power identities of theta values at points of conductor $`p`$; Katz's comparison gives them only mod $`p`$ |
| (28), (30), (31) | no route found | signed square roots of central values, as in (3) |
| (29) | proved, citing Waldspurger in Purkait's form and Rohrlich | see [twists-29.md](twists-29.md), the line at even $`\lvert d \rvert`$ included |
| (32)–(38), (51) | no route found | character sums at CM points with quartic or octic characters mod $`p`$; no comparison theorem covers them |
| (39), (40), (46) | in part at split $`p`$ | see [hexagonal-congruences.md](hexagonal-congruences.md): (39), the first line of (40) and the squares of (46) at split $`p`$; at inert $`p`$ they wait on (48), and the signs and (46)'s third line have no route |
| (41)–(44) | proved, citing Rodriguez Villegas–Zagier and Chowla–Selberg | see [rvz-twists.md](rvz-twists.md) |
| (45) | first line proved, second at split $`p`$ | see [twists-45.md](twists-45.md): Waldspurger in Purkait's form on Dombrowsky's forms; at inert $`p`$ the second line waits on (48) |
| (50) | no route found | Burungale–Kobayashi–Ota treat good supersingular reduction; here the rank-1 curve has additive reduction at $`p`$ |
| (52), (53), (55)–(63) | see [congruences.md](congruences.md), [congruences-4.md](congruences-4.md) and [congruences-5.md](congruences-5.md) | the congruences at split $`p`$ are proved, with the signs of (56) and (61)–(63), and (63) where an Euler factor vanishes; $`N, \tilde N \in \mathbb Z`$ at split $`p`$, (63) included; the signs of (52) and (55) have no route, and the inert lines (59)–(61) are proved where $`p \gt 2n`$ in [inert-p.md](inert-p.md), with $`N, \tilde N \in \mathbb Z`$ there |
| (137), (152) | proved, citing Hida–Tilouine | see [weights-2-adic.md](weights-2-adic.md): Hida–Tilouine's measure at $`p = 2`$ with tame quadratic twists gives (137), (134), (135); for (152) a class of sequences closed under products gives even $`\ell`$, and the odd-$`\ell`$ bound depends only on the class, checked at one $`\mathfrak n`$ per class; that the bound is reached at every $`\ell`$ is Proposition S |
| (140), (141), (145), (150), (151) | no route found | inert $`p`$: [Andreatta–Iovita](https://arxiv.org/abs/1905.00792) ask $`p \gt 3`$, which leaves out (140) and (145) at $`p = 3`$ and (141) at $`p = 2`$, and they and Kriz interpolate only characters ramified at $`p`$, while every $`X_j`$ here is unramified at $`p`$; Larson–Smith give floors of the same growth as (150) but not its value, and nothing gives the digit of (151) |
| (143), (144), (146), (147), (149) | no route found | ramified $`p = d`$: [Burungale–Kobayashi–Nakamura–Ota](https://arxiv.org/abs/2608.06879) build an anticyclotomic $`p`$-adic $`L`$-function at ramified $`p \ge 5`$, and the $`X_j`$ lie on its anticyclotomic line, but in their Theorem 1.5 (Theorem 4.12) each value carries a $`p`$-adic period $`\delta_{v_\varepsilon}^{\omega_E}(\chi)`$, a dual exponential that depends on $`\chi`$ and is not made explicit, and only twists with $`\varepsilon(\varphi\chi) = +1`$ are covered; so no congruence between weights follows, and nothing gives $`\gamma_d`$, $`G_d`$ or the functional equation (147) |
| (153), (154) | no route found | $`p = 2`$ over $`\mathbb Q(i)`$, where 2 ramifies: Hida–Tilouine and Katz need $`p`$ split, Burungale–Kobayashi–Nakamura–Ota need odd $`p`$ ($`p \ge 5`$ in Theorems 1.3–1.8), and $`y^2 = x^3 - x`$ has additive reduction at 2; Qiu–Zhang and Nomoto give the floor at weight 2 only |
| (139) at $`a = 2`$ | no route found | see [weights-p-adic.md](weights-p-adic.md#139) |

## (17) squared

Let $`p \equiv 1 \pmod 4`$ split in $`\mathbb Q(\sqrt{-7})`$, $`m = (p-1)/4`$ and $`k = 2m + 1`$, and let $`\Omega_7 = \Gamma(\tfrac17)\Gamma(\tfrac27)\Gamma(\tfrac47)/(4\pi^2)`$ be the $`\Omega`$ of [sqrt-7.md](../docs/sqrt-7.md). Then $`(7/p) = (p/7) = 1`$, so $`\chi(7) = \pm 1`$, $`S(\chi) = 2`$ or $`2i`$, and $`S(\chi)(r)^2 = 4\chi(7) \equiv 4 \cdot 7^m`$. Squared, (17) reads

```math
B(2m+1)^2 \equiv 4^m\, 7^m\, B(1, p)^2 \pmod p.
```

Rodriguez Villegas and Zagier prove $`L(\psi^{2k-1}, k) = 2 (2\pi/\sqrt7)^k \Omega_7^{2k-1} B(k)^2/(k-1)!`$, with $`B(1) = 1/2`$. At $`k = 1`$ this is $`L(E, 1) = \pi\Omega_7/\sqrt7`$ for $`E`$ = 49a1, and $`L(E, 1)/\Omega^+ = 1/2`$ from modular symbols (Cremona's tables), so $`\Omega^+ = 2\pi\Omega_7/\sqrt7`$. PARI's period agrees to 60 digits. The square-root identity of sqrt-7.md, checked there with PARI but not proved, is $`L(\psi \otimes (\cdot/p), 1) = 2 (2\pi/\sqrt7)(\Omega_7/\sqrt p) B(1, p)^2`$ at split $`p`$. RVZ (§8) state the formula for $`B(1, p)`$ without proof. Law (176), proved in [sqrt-7-lines.md](sqrt-7-lines.md), makes the identity equivalent to $`|\theta_p(\tau)|^2 = (4 \cdot 28^{1/4}/\sqrt7)\, \Omega\, \sqrt p\, B(1, p)^2`$.

With these, the two sides of (48) at $`p`$ are

```math
V(k) = \frac{(k-1)!\, \pi^{k-1} L(\psi^{2k-1}, k)}{(\Omega^+)^{2k-1}} = 2^{1-2m}\, 7^m\, B(2m+1)^2, \qquad \frac{\sqrt p\, L(E^{(p)}, 1)}{\Omega^+} = 2 B(1, p)^2 .
```

So (48) reads $`7^m B(2m+1)^2 \equiv 4^m B(1, p)^2`$. Times $`7^m`$, with $`7^{2m} \equiv (7/p) = 1`$, this is (17) squared. The step uses that $`B(2m+1)^2`$ is $`p`$-integral, which holds as $`V(k)`$ is $`p`$-integral in the proof of (48), and $`B(1, p)`$ is an integer.

