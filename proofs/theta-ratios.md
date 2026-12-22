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
