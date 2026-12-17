# Status of the p-adic and Taylor laws not proved here

The proofs are on [weights-p-adic.md](weights-p-adic.md). This page records, for each other law in that scope, why no proof was found. "No route found" means no argument was carried out; it does not mean the law is doubted.

| Law | Status | Reason |
|---|---|---|
| sign in (3), so (5), (6), (16) | no route found | Waldspurger and Tunnell give the square of the theta value; nothing found gives the sign of its square root against Tunnell's ternary forms |
| (17) squared, at split $`p`$ | proved assuming the square-root identity for $`B(1, p)`$ of [sqrt-7.md](../docs/sqrt-7.md), citing Rodriguez Villegas–Zagier | it is (48) for 49a1, proved at split $`p`$ in [weights-p-adic.md](weights-p-adic.md); see the last section |
| (17) with its sign, and at inert $`p`$ | no route found | the sign of a square root, as in (3); (48) is proved only at split $`p`$ |
| (22)–(25), past the proved $`T`$, $`U`$, $`W`$ lines | no route found | exact sixth-power and fourth-power identities of theta values at points of conductor $`p`$; Katz's comparison gives them only mod $`p`$ |
| (28), (30), (31) | no route found | signed square roots of central values, as in (3) |
| (29) | no route found | the first line has the shape of Purkait's Waldspurger formula, but the identification of $`\sum (J - 2K) q^n`$ with her weight-3/2 form was not done; the line at even $`\lvert d \rvert`$ has no source |
| (32)–(38), (51) | no route found | character sums at CM points with quartic or octic characters mod $`p`$; no comparison theorem covers them |
| (39), (40), (46) | no route found | they combine the square of (48) with count formulas of the kind of (29), which are open |
| (41)–(44) | no route found | the Factorization Formula (23) of Rodriguez Villegas and Zagier has the right shape, but the derivation was not carried out |
| (45) | no route found | needs an explicit Waldspurger formula for the theta series $`\Theta`$ |
| (50) | no route found | Burungale–Kobayashi–Ota treat good supersingular reduction; here the rank-1 curve has additive reduction at $`p`$ |
| (56) | no route found | not attempted; at split $`p`$ Katz's Theorem 8.0.9, $`\theta^j = \delta^j`$ at ordinary CM points, is the candidate |
| (57)–(63) | no route found | not carried out; at split $`p`$ they pair a character ramified at $`\mathfrak p`$ with the Eisenstein values $`e_k`$, which is the shape of the measure argument for (48), with the same open sign in the signed lines (59), (61)–(63) |
| (137), (152) | no route found | $`p = 2`$: in Step 6 of the proof of (148) the square root can be ramified, and (152) at odd $`\ell`$ claims one power more than the measure gives |
| (140), (141), (145), (150), (151) | no route found | inert $`p`$: the Katz-type measures of Andreatta–Iovita and Kriz interpolate only characters ramified at $`p`$; Larson–Smith give floors of the same growth as (150) but not its value, and nothing gives the digit of (151) |
| (143), (144), (146), (147), (149) | no route found | ramified $`p = d`$: no measure; the constant $`\gamma_d`$ suggests $`E_2^*`$ at the CM point in Zagier's expansion of $`\partial^j`$, which was not worked out |
| (139) at $`a = 2`$ | no route found | see [weights-p-adic.md](weights-p-adic.md#139) |

## (17) squared

Let $`p \equiv 1 \pmod 4`$ split in $`\mathbb Q(\sqrt{-7})`$, $`m = (p-1)/4`$ and $`k = 2m + 1`$, and let $`\Omega_7 = \Gamma(\tfrac17)\Gamma(\tfrac27)\Gamma(\tfrac47)/(4\pi^2)`$ be the $`\Omega`$ of [sqrt-7.md](../docs/sqrt-7.md). Then $`(7/p) = (p/7) = 1`$, so $`\chi(7) = \pm 1`$, $`S(\chi) = 2`$ or $`2i`$, and $`S(\chi)(r)^2 = 4\chi(7) \equiv 4 \cdot 7^m`$. Squared, (17) reads

```math
B(2m+1)^2 \equiv 4^m\, 7^m\, B(1, p)^2 \pmod p.
```

Rodriguez Villegas and Zagier prove $`L(\psi^{2k-1}, k) = 2 (2\pi/\sqrt7)^k \Omega_7^{2k-1} B(k)^2/(k-1)!`$, with $`B(1) = 1/2`$. At $`k = 1`$ this is $`L(E, 1) = \pi\Omega_7/\sqrt7`$ for $`E`$ = 49a1, and $`L(E, 1)/\Omega^+ = 1/2`$ from modular symbols (Cremona's tables), so $`\Omega^+ = 2\pi\Omega_7/\sqrt7`$. PARI's period agrees to 60 digits. The square-root identity of sqrt-7.md, checked there with PARI but not proved, is $`L(\psi \otimes (\cdot/p), 1) = 2 (2\pi/\sqrt7)(\Omega_7/\sqrt p) B(1, p)^2`$ at split $`p`$.

With these, the two sides of (48) at $`p`$ are

```math
V(k) = \frac{(k-1)!\, \pi^{k-1} L(\psi^{2k-1}, k)}{(\Omega^+)^{2k-1}} = 2^{1-2m}\, 7^m\, B(2m+1)^2, \qquad \frac{\sqrt p\, L(E^{(p)}, 1)}{\Omega^+} = 2 B(1, p)^2 .
```

So (48) reads $`7^m B(2m+1)^2 \equiv 4^m B(1, p)^2`$. Times $`7^m`$, with $`7^{2m} \equiv (7/p) = 1`$, this is (17) squared. The step uses that $`B(2m+1)^2`$ is $`p`$-integral, which holds as $`V(k)`$ is $`p`$-integral in the proof of (48), and $`B(1, p)`$ is an integer.

