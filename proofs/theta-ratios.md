# Proof: the terms of Hopkins's sum have real ratios

The claim is in (219) on [inert-2.md](../docs/inert-2.md#discriminant-dp), and in (226) and (233) on [several-primes.md](../docs/several-primes.md): at the Heegner point $`\tau`$ of each law, $`\theta_Q(\tau)/\theta_{Q'}(\tau)`$ is real for all classes $`Q, Q'`$ with $`\theta_{Q'}(\tau) \ne 0`$. The proof uses only that $`K`$ has class number 1.

**Setting.** Let $`n`$ be $`N`$ in (226) and $`dN`$ in (219) and (233), so that the classes $`Q = [a, b, c]`$ have discriminant $`-n`$, and $`n \equiv 3 \pmod 4`$. In each law $`\tau = (-b_0 + \sqrt{-d})/(2n)`$ with $`b_0^2 + d = 4nc_0`$. So $`\tau`$ is a root of $`[n, b_0, c_0]`$, a Heegner point of discriminant $`-d`$ and level $`n`$. The form is primitive: a prime dividing $`n`$, $`b_0`$ and $`c_0`$ would divide $`d`$, and in (219) and (233), where $`d \mid n`$ and $`d \mid b_0`$, $`c_0 \equiv (4N)^{-1} \pmod d`$.

**Step 1, conjugation.** $`\theta_Q(\tau) = \sum_{x, y} e^{2\pi i \tau Q(x, y)}`$ has integer coefficients, so $`\overline{\theta_Q(\tau)} = \theta_Q(-\bar\tau)`$.

**Step 2, the Fricke involution.** Let $`A_Q`$ be the Gram matrix of $`Q`$, of determinant $`n`$. Poisson summation gives $`\theta_Q(-1/(nz)) = -i\sqrt n\, z\, \theta_{Q^\#}(z)`$, with $`Q^\#`$ the form of $`n A_Q^{-1}`$, which is $`[c, -b, a]`$, equivalent to $`Q`$. So

```math
\theta_Q\bigl(-1/(nz)\bigr) = -i\sqrt n\, z\, \theta_Q(z)
```

with a factor that does not depend on $`Q`$.

**Step 3, the Heegner points.** $`-\bar\tau = (b_0 + \sqrt{-d})/(2n)`$ is a root of $`[n, -b_0, c_0]`$, and $`w = -1/(n\tau) = (b_0 + \sqrt{-d})/(2nc_0)`$ of $`[nc_0, -b_0, 1]`$. Both are Heegner points of discriminant $`-d`$ and level $`n`$ with the same $`B = -b_0`$. The $`\Gamma_0(n)`$-classes of such points with a fixed $`B \bmod 2n`$ correspond to the classes of $`[A/n, B, nC]`$ in $`\mathrm{Cl}(-d)`$, as $`-d`$ is fundamental ([Gross–Kohnen–Zagier](https://doi.org/10.1007/BF01458081), p. 499, and the Proposition of §I.1 with $`m = 1`$). $`\mathrm{Cl}(-d)`$ is trivial. So $`w = \gamma(-\bar\tau)`$ for some $`\gamma = \bigl(\begin{smallmatrix} \alpha & \beta \\ \kappa & \delta \end{smallmatrix}\bigr) \in \Gamma_0(n)`$.

**Step 4.** Every $`\theta_Q`$ of discriminant $`-n`$ lies in $`M_1(\Gamma_0(n), \chi_{-n})`$, with one character for all $`Q`$. So $`\theta_Q(w) = \chi_{-n}(\delta)\, (-\kappa\bar\tau + \delta)\, \theta_Q(-\bar\tau)`$, and with Steps 1 and 2

```math
\overline{\theta_Q(\tau)} = F\, \theta_Q(\tau), \qquad F = \frac{-i\sqrt n\, \tau}{\chi_{-n}(\delta)\, (-\kappa\bar\tau + \delta)},
```

with $`F`$ the same for every $`Q`$. So $`\theta_Q(\tau)/\theta_{Q'}(\tau)`$ equals its conjugate. ∎

The same argument applies at every conductor of (226) and (233), at those of (237), where $`n = 2^k 7^e N`$ and $`b_0`$ is odd, at (240) over $`\mathbb Q(\sqrt{-2})`$, with $`-8`$ for $`-d`$, and at every Heegner point of level $`n`$ and discriminant $`-d`$. It needs $`h(-d) = 1`$ only in Step 3. By (236) at $`m = N`$, checked but not proved, $`F = -\kappa(\sqrt{-d}/\mathfrak N)\, \psi(\mathfrak N)/\sqrt{-N}`$ at $`N \equiv 3 \pmod 4`$ and $`\kappa(\sqrt{-d}/\mathfrak N)\, \psi(\mathfrak N)/\sqrt N`$ at $`N \equiv 1 \pmod 4`$, and by (242) $`F = (\sqrt{-2}/\mathfrak N)\, \psi(\mathfrak N)/\sqrt{-N}`$ at (240) ([several-primes.md](../docs/several-primes.md#the-atkinlehner-involutions)). [hopkins_dp.py](../laws/hopkins_dp.py), [hopkins_composite.py](../laws/hopkins_composite.py) and [hopkins_dn.py](../laws/hopkins_dn.py) check the reality at every class they compute.

## At every class number

Let $`D`$, $`N`$, $`\mathfrak N`$ and the points $`\tau_X`$ be as in (247) on [class-two.md](../docs/class-two.md#the-product-at-every-class-number), with $`h = h(D)`$ arbitrary. The same four steps give

```math
\text{(248)}\quad \theta_Q(\tau_Y) = F\, \overline{\theta_Q(\tau_X)} \quad \text{whenever } XY[\mathfrak N] = 1 \text{ in } \mathrm{Cl}(D), \qquad F = \frac{\lambda}{a_X \sqrt{-N}}, \quad (\lambda) = \overline{\mathfrak a_X \mathfrak a_Y \mathfrak N},
```

with $`F`$ the same for every class $`Q`$ of discriminant $`-N`$, $`\lambda \in \mathcal O_K`$ and $`\mathfrak a_X = [a_X, (-b_X + \sqrt D)/2]`$. So $`\lvert F \rvert^2 = a_Y/a_X`$.

**Proof.** $`\tau_X`$ is a root of $`[a_X N, b, c]`$. Its class is $`X[\mathfrak N]`$, as the composite of $`[a_X, b, Nc] \sim X`$ and $`[N, b, a_X c]`$, the form of $`\mathfrak N`$. By Step 1, $`\overline{\theta_Q(\tau_X)} = \theta_Q(-\bar\tau_X)`$, with $`-\bar\tau_X`$ a root of $`[a_X N, -b, c]`$. By Step 2 at $`z = -\bar\tau_X`$, $`\theta_Q(w) = i\sqrt N\, \bar\tau_X\, \theta_Q(-\bar\tau_X)`$, with $`w = 1/(N\bar\tau_X)`$ a root of $`[Nc, b, a_X]`$. So $`w`$ has the $`B`$ of $`\tau_X`$, and its class in Step 3 is that of $`[c, b, N a_X] \sim [N a_X, -b, c]`$, which is $`(X[\mathfrak N])^{-1} = Y`$. The point $`\tau_Y`$, a root of $`[a_Y N, b', c']`$ with $`b' \equiv b \pmod{2N}`$, has class $`[a_Y, b', Nc'] \sim Y`$. So $`w = \gamma\tau_Y`$ with $`\gamma \in \Gamma_0(N)`$, and Step 4 gives $`\theta_Q(\tau_Y) = F\, \overline{\theta_Q(\tau_X)}`$ with $`F = i\sqrt N\, \bar\tau_X / (\chi_{-N}(\delta)(\kappa\tau_Y + \delta))`$. With $`\beta = (-b + \sqrt D)/2`$, of norm $`a_X N c`$, this is $`a_X\sqrt{-N}\, F = -\bar\beta/(\chi_{-N}(\delta)(\kappa\tau_Y + \delta))`$. As $`\gamma \in \mathrm{SL}_2(\mathbb Z)`$, $`\langle 1, \tau_Y \rangle = (\kappa\tau_Y + \delta)\langle 1, w \rangle`$, with $`\langle 1, \tau_Y \rangle = \mathfrak a_Y \mathfrak N/(a_Y N)`$ and $`\langle 1, w \rangle = \mathfrak N \mathfrak c/(Nc)`$, where $`\mathfrak c = [c, \beta] = (\beta)(\mathfrak a_X \mathfrak N)^{-1}`$. So $`(\kappa\tau_Y + \delta) = c\, \mathfrak a_X \mathfrak a_Y \mathfrak N/(a_Y(\beta))`$, and $`(a_X \sqrt{-N}\, F) = a_X a_Y N\, (\mathfrak a_X \mathfrak a_Y \mathfrak N)^{-1} = \overline{\mathfrak a_X \mathfrak a_Y \mathfrak N}`$. ∎

- Where $`X^2[\mathfrak N] = 1`$, $`Y = X`$ and the ratios $`\theta_Q(\tau_X)/\theta_{Q'}(\tau_X)`$ are real. At $`h = 1`$ this is the claim above. At odd $`h`$ it holds at exactly one class.
- At $`h = 2`$, $`Y = X[\mathfrak N]`$. Where $`\mathfrak N`$ is not principal, the moduli of (248) are (245), which is proved. Where it is principal, the ratios at both points are real.
- [hopkins_norm.py](../laws/hopkins_norm.py) checks (248) at every class $`X`$ and every class $`Q`$, up to inversion, with $`\theta_Q(\tau_X) \ne 0`$, in the run of (247): 351,563 pairs at 120 fields with $`h \le 5`$, and that $`a_X \sqrt{-N}\, F`$ generates $`\overline{\mathfrak a_X \mathfrak a_Y \mathfrak N}`$ at all 41,301 classes $`X`$ where some $`\theta_Q(\tau_X) \ne 0`$. With $`Y = X^{-1}`$, the control, the ratio is the same at every $`Q`$ at 18 of 13,662 points.

## Lean

[ThetaRatios.lean](../lean/ThetaLaws/Ternary/ThetaRatios.lean) proves the algebra of Steps 1 to 4 and of the section "At every class number". Complex numbers are pairs over an ordered field. The points of Step 3 ($`-1/(n \cdot (-\bar\tau))`$ as a Heegner point), the action on the classes ($`Q^\#(x, y) = Q(y, -x)`$, $`[c, b, a] \sim [a, -b, c]`$, $`Y = (X[\mathfrak N])^{-1}`$), the factor $`F`$ and $`\lvert F \rvert^2 = a_Y/a_X`$, and the reality of the ratios at $`h = 1`$ are proved from the hypotheses: Steps 1, 2 and 4 at every point of the upper half plane, the class map with its composition, and the bijection of Gross, Kohnen and Zagier. The hypotheses on $`\theta`$ hold with $`\theta = 0`$, and at the three points used with $`\theta \ne 0`$ at $`d = 4`$, $`n = 25`$. The row is on [lean-ternary.md](../docs/lean-ternary.md).
