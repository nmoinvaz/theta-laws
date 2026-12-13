# Every CM curve over Q

Notation is on [notation.md](notation.md). What is proved, what is checked, the controls and the scripts are on [status.md](status.md).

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
