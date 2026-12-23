# Proof: the Atkin–Lehner involutions on Hopkins's sum, laws (236), (242), (249) and (250)

The statements are on [several-primes.md](../docs/several-primes.md#the-atkinlehner-involutions) and [class-two.md](../docs/class-two.md#the-other-conductors), and the notation is on [notation.md](../docs/notation.md). The proof has three parts. Poisson summation gives $`\theta_Q`$ under $`W_m`$ for every class $`Q`$ at once (Theorem AL). An explicit matrix moves one Heegner point to the other and gives the constant as a residue symbol (Lemma H). The symbol becomes the one of (236) by Jacobi reciprocity and (232), which is proved on [psi-reciprocity.md](psi-reciprocity.md) (Lemmas S and P). The same steps give the pairing of (233), and so (220) with the 8-rank criterion of [Piccolo](https://arxiv.org/abs/2106.04309), and (249) and (250) at every class number. Over $`\mathbb Q(\sqrt{-2})`$ they give (242), with (232) proved there in the same way.

No source found states Theorem AL. It is the classical computation of $`\theta \mid W_m`$ for a lattice, done for each class with the class of the image named.

## Theorem AL

Let $`n`$ be odd, squarefree and $`\equiv 3 \pmod 4`$, $`m \mid n`$ and $`m' = n/m`$. Let $`W_m = \bigl(\begin{smallmatrix} m\alpha & \beta \\ n & m \end{smallmatrix}\bigr)`$ with $`m\alpha - m'\beta = 1`$, of determinant $`m`$. For a class $`Q`$ of discriminant $`-n`$ let $`\theta_Q(z) = \sum_{x, y} e(zQ(x, y))`$ with $`e(w) = e^{2\pi i w}`$, and let $`A_m = [m, m, (m + m')/4]`$ and $`\chi_m(Q) = (k/m)`$ for a value $`k`$ of $`Q`$ prime to $`m`$. With $`\varepsilon_k = 1`$ or $`i`$ at $`k \equiv 1`$ or $`3 \pmod 4`$, for every $`z`$ in the upper half plane

```math
\theta_Q(W_m z) = C_m\, \chi_m(Q)\, (nz + m)\, \theta_{QA_m}(z), \qquad C_m = \frac{-i\, \varepsilon_{m'}}{\sqrt m} \Bigl(\frac{m}{m'}\Bigr), \qquad C_m \sqrt{m^*} = \Bigl(\frac{m}{m'}\Bigr),
```

with $`m^* = (-1)^{(m-1)/2} m`$ and $`\sqrt{m^*} = i\sqrt m`$ at $`m \equiv 3 \pmod 4`$. At $`m = n`$ it is the Fricke involution of [theta-ratios.md](theta-ratios.md).

**Step 1, a representative.** Mod each $`p \mid n`$, $`Q \equiv u_p \ell_p^2`$ with $`\ell_p`$ a nonzero linear form and $`u_p \ne 0`$, as $`p`$ divides the discriminant and $`Q`$ is primitive. As $`\mathrm{SL}_2(\mathbb Z) \to \prod_{p \mid n} \mathrm{SL}_2(\mathbb F_p)`$ is onto, there is a basis $`v_1, v_2`$ of $`\mathbb Z^2`$ with $`\ell_p(v_1) \equiv 0`$ at $`p \mid m`$ and $`\ell_p(v_2) \equiv 0`$ at $`p \mid m'`$. In it $`Q = [A, B, C]`$ with $`m \mid A`$, $`m' \mid C`$, and $`n \mid B`$, as $`B \equiv 2u_p \ell_p(v_1)\ell_p(v_2) \pmod p`$. With $`B^2 - 4AC = -n`$:

```math
Q = [ma, nb, m'c], \qquad 4ac - nb^2 = 1.
```

So $`a`$ and $`c`$ are prime to $`n`$, and $`b`$ is odd.

**Step 2, the involution.** With $`t = z + 1/m'`$, $`nz + m = nt`$ and $`W_m z = \alpha/m' - 1/(mm'^2 t)`$. As $`Q(x, y) \equiv max^2 \pmod{m'}`$ and $`m\alpha \equiv 1 \pmod{m'}`$, $`e(\alpha Q(x, y)/m') = e(ax^2/m')`$. Put $`x = x_0 + m'l`$ with $`x_0 \bmod m'`$. Then $`Q(x, y) = m' R(l + x_0/m', y)`$ with $`R = [na, nb, c]`$, and

```math
\theta_Q(W_m z) = \sum_{x_0 \bmod m'} e\Bigl(\frac{ax_0^2}{m'}\Bigr) \sum_{(l, y) \in \mathbb Z^2} e\Bigl(-\frac{R(l + x_0/m', y)}{nt}\Bigr).
```

**Step 3, Poisson.** $`R`$ has Gram matrix $`G = \bigl(\begin{smallmatrix} 2na & nb \\ nb & 2c \end{smallmatrix}\bigr)`$ of determinant $`n`$, and $`nG^{-1}`$ is the Gram matrix of $`q = [c, -nb, na]`$. The inner sum is $`\sum_w \exp(-\pi (w + s)^T S (w + s))`$ with $`S = G/(-int)`$ and $`s = (x_0/m', 0)`$. Poisson summation gives $`\det(S)^{-1/2} \sum_\mu \exp(-\pi \mu^T S^{-1} \mu + 2\pi i \mu \cdot s)`$, with $`\det(S)^{-1/2} = -i\sqrt n\, t`$, positive at $`t = i`$. So the inner sum is

```math
-i\sqrt n\, t \sum_{\mu \in \mathbb Z^2} e\bigl(t\, q(\mu)\bigr)\, e(\mu_1 x_0/m').
```

**Step 4, the Gauss sum.** As $`4ac \equiv 1 \pmod{m'}`$, completing the square gives $`\sum_{x_0} e((ax_0^2 + \mu_1 x_0)/m') = e(-c\mu_1^2/m')\, g(a; m')`$, and $`g(a; m') = (a/m')\, \varepsilon_{m'} \sqrt{m'}`$ by Gauss's evaluation ([quadratic Gauss sum](https://en.wikipedia.org/wiki/Quadratic_Gauss_sum)). Then $`t\, q(\mu) - c\mu_1^2/m' = z\, q(\mu) + m(a\mu_2^2 - b\mu_1\mu_2)`$, so the phase is $`e(z\, q(\mu))`$, and with $`\sqrt n \sqrt{m'}\, t = (nz + m)/\sqrt m`$,

```math
\theta_Q(W_m z) = \frac{-i\, \varepsilon_{m'}}{\sqrt m} \Bigl(\frac{a}{m'}\Bigr) (nz + m)\, \theta_q(z).
```

**Step 5, the class.** $`q = [c, -nb, na] \sim [na, nb, c]`$. Let $`\omega = (-nb + \sqrt{-n})/2`$ and $`[A, \omega]`$ the ideal of the form $`[A, nb, \cdot]`$, which is invertible, as $`\mathcal O = \mathbb Z[(1 + \sqrt{-n})/2]`$ is maximal. Forms map to ideals this way as an isomorphism of class groups ([Cox, Primes of the form x² + ny²](https://doi.org/10.1002/9781118400722), Theorem 7.7). Let $`\mathfrak m_n = [m, (-m + \sqrt{-n})/2]`$, the ideal of $`A_m`$, and $`\mathfrak b' = [a, \omega]`$. Then

- $`\sqrt{-n}\, \mathfrak b' \subset [na, \omega]`$, as $`a\sqrt{-n} = 2a\omega + b \cdot na`$ and $`\sqrt{-n}\, \omega = -nb\,\omega - 2c \cdot na`$, by $`nb^2 + 1 = 4ac`$;
- $`\mathfrak m_n \mathfrak b' \subset [ma, \omega]`$, as $`a(-m + \sqrt{-n})/2 = a\omega + ma(m'b - 1)/2`$ and the other products lie in the ideal $`[ma, \omega]`$.

Both pairs have the same norm, $`na`$ and $`ma`$, so both inclusions are equalities. So $`[q] = [\mathfrak b'] = [Q][A_m]^{-1} = [Q][A_m]`$, as $`A_m^2 = 1`$.

**Step 6, the character.** Let $`k_1`$ be an odd value of $`Q`$ at a primitive vector, prime to $`n`$, which a primitive form takes, and move $`Q`$ to $`[k_1, B, C]`$. Then $`4k_1 Q(x, y) = (2k_1x + By)^2 + ny^2`$, so $`(k/p) = (k_1/p)`$ at every value $`k`$ prime to $`p \mid n`$, and $`\chi_p`$ is well defined. As $`B^2 \equiv -n \pmod{4k_1}`$, $`\prod_{p \mid n} \chi_p(Q) = (k_1/n) = (-n/k_1) = 1`$, so $`\chi_m(Q) = \chi_{m'}(Q)`$. $`Q`$ takes the value $`ma`$, prime to $`m'`$, so $`(a/m') = (m/m')\, \chi_{m'}(Q) = (m/m')\, \chi_m(Q)`$. This gives $`C_m`$. At $`m \equiv 1 \pmod 4`$, $`m' \equiv 3`$, $`\varepsilon_{m'} = i`$ and $`C_m\sqrt m = (m/m')`$. At $`m \equiv 3`$, $`\varepsilon_{m'} = 1`$ and $`C_m \cdot i\sqrt m = (m/m')`$. ∎

**The transformation law.** $`\theta_Q \in M_1(\Gamma_0(n), \chi_{-n})`$ ([Iwaniec, Topics in Classical Automorphic Forms](https://bookstore.ams.org/GSM/17), Theorem 10.9, for the Gram matrix of $`Q`$, of determinant $`n`$ and level $`n`$). So $`\theta_Q(\gamma z) = (\delta/n)\, (\gamma_{21} z + \delta)\, \theta_Q(z)`$ for $`\gamma \in \Gamma_0(n)`$ with lower row $`(\gamma_{21}, \delta)`$, as $`\chi_{-n}(\delta) = (\delta/n)`$, the Jacobi symbol, for $`-n \equiv 1 \pmod 4`$ fundamental. For $`2 \times 2`$ matrices with $`j(g, z) = g_{21} z + g_{22}`$, $`j(gh, z) = j(g, hz)\, j(h, z)`$.

## The Heegner points: law (236)

Let $`d \in \{7, 11, 19, 43, 67, 163\}`$, $`\kappa = (2/d)`$, and $`\psi(\mathfrak p) = (u + v\sqrt{-d})/2`$ the generator of $`\mathfrak p`$ that is a square mod $`\sqrt{-d}`$, as in (232). So $`(2u/d) = 1`$. Let $`\mathfrak N = \prod \mathfrak p_i`$ over distinct split primes $`p_i`$, with $`\sqrt{-d} \equiv s_i \pmod{\mathfrak p_i}`$, $`N = \prod p_i`$, and $`n = N`$ at $`N \equiv 3 \pmod 4`$ or $`n = dN`$ at $`N \equiv 1 \pmod 4`$. The point of a conductor is $`(-b + \sqrt{-d})/(2n)`$ with $`b \equiv s_i \pmod{p_i}`$ at the primes it takes, $`b \equiv -s_i`$ at their conjugates, $`d \mid b`$ at $`n = dN`$, and $`b^2 + d = 4nc`$. Let $`\tau`$ be the point of $`\mathfrak N`$, with $`b, c`$, and $`\tau'`$ that of $`\mathfrak N_m = \bar{\mathfrak m}\mathfrak n`$, with $`b'`$, for $`m \mid N`$ and $`m' = n/m`$. Then $`b - b' = 2m't`$ and $`b + b' = 2mt'`$ for integers $`t, t'`$, so $`b = m't + mt'`$.

**Lemma H.** Let $`\mu = (u + v\sqrt{-d})/2`$ generate $`\mathfrak m`$, so $`u + vb = 2mw`$ with $`w \in \mathbb Z`$ and $`u^2 + dv^2 = 4m`$. Let $`y = wt - vc`$ and

```math
M = \begin{pmatrix} m(w - vt') & y \\ vn & mw \end{pmatrix}, \qquad \gamma = W_m M^{-1} = \begin{pmatrix} m\alpha w - \beta v m' & \beta(w - vt') - \alpha y \\ n(w - v) & \delta \end{pmatrix}, \qquad \delta = m(w - vt') - m'y.
```

Then $`\det M = m`$, $`M\tau = \tau'`$, $`j(M, \tau) = \mu`$, and $`\gamma \in \Gamma_0(n)`$ has determinant 1. Moreover

```math
\delta = \tfrac{u - vb}{2} + m'(vt - y), \qquad v\delta = 1 + m\,(vw - v^2t' - w^2 + vwt').
```

*Proof.* $`j(M, \tau) = v(-b + \sqrt{-d})/2 + mw = \mu`$. $`4\det M = (2mw - vb)^2 + dv^2 = u^2 + dv^2 = 4m`$, using $`b = m't + mt'`$ and $`b^2 + d = 4nc`$. In $`M\tau = \tau'`$, the coefficient of $`\sqrt{-d}`$ asks $`2m(w - vt') = u - vb'`$, and the rational part asks $`4ny = u(b - b') - v(d + bb')`$; both follow from the definitions. $`W_m\, \mathrm{adj}(M)`$ is $`m\gamma`$ entry by entry, using $`m\alpha - m'\beta = 1`$, so $`\gamma`$ is integral, with $`\det\gamma = m \cdot m/m^2 = 1`$ and $`n \mid \gamma_{21}`$. The two identities follow from $`v^2 m'c = 1 - mw^2 + vwb`$, which is $`\det M = m`$ divided by $`m`$. ∎

So $`W_m\tau = \gamma\tau'`$, and $`n\tau + m = j(W_m, \tau) = j(\gamma, \tau')\, \mu`$. Theorem AL at $`z = \tau`$ and the transformation law at $`\tau'`$ give, for every class $`Q`$,

```math
\theta_Q(\tau') = \Bigl(\frac{m}{m'}\Bigr) \Bigl(\frac{\delta}{n}\Bigr) \frac{\mu}{\sqrt{m^*}}\, \chi_m(Q)\, \theta_{QA_m}(\tau).
```

So (236) is the claim that $`(m/m')(\delta/n) = \varepsilon_m`$ at $`\mu = \psi(\mathfrak m)`$. Symbols at ideals are products over their primes, all of degree 1, so $`(x/\mathfrak m) = (x/m)`$ for $`x \in \mathbb Z`$.

**Lemma S.** $`(m/m')(\delta/n) = (-1/m)\, (\sqrt{-d}/\mathfrak m)\, (\bar\mu/\mathfrak m)\, (\mu/\mathfrak n)`$.

*Proof.* By Lemma H, $`v\delta \equiv 1 \pmod m`$, so $`(\delta/m) = (v/m)`$, and $`\delta \equiv (u - vb)/2 \pmod{m'}`$. As $`\sqrt{-d} \equiv b \pmod{\mathfrak n}`$, $`(u - vb)/2 \equiv \bar\mu \pmod{\mathfrak n}`$. At $`n = dN`$, $`m'`$ also holds $`d`$, where $`(u - vb)/2 \equiv u/2`$, and $`u/2`$ is a square mod $`d`$, as $`(2u/d) = 1`$. So $`(\delta/n) = (v/m)(\bar\mu/\mathfrak n)`$. Mod $`\mathfrak m`$, $`\mu \equiv 0`$, so $`v\sqrt{-d} = \mu - \bar\mu \equiv -\bar\mu`$ and $`(v/m) = (-1/m)(\sqrt{-d}/\mathfrak m)(\bar\mu/\mathfrak m)`$. Last, $`(m/m') = (m/\mathfrak n) = (\mu/\mathfrak n)(\bar\mu/\mathfrak n)`$: at $`n = dN`$ the factor $`(m/d)`$ is 1, as every $`p \mid m`$ splits. ∎

**Lemma P.** For a split prime $`p`$ with $`\psi(\mathfrak p) = (u + v\sqrt{-d})/2`$,

```math
\Bigl(\frac{\psi(\bar{\mathfrak p})}{\mathfrak p}\Bigr) = \Bigl(\frac{u}{p}\Bigr) = \begin{cases} (\sqrt{-d}/\mathfrak p) & p \equiv 1 \pmod 4 \\ \kappa & p \equiv 3 \pmod 4. \end{cases}
```

*Proof.* $`\bar\psi(\mathfrak p) \equiv (u - vs)/2 \equiv u \pmod{\mathfrak p}`$, with $`s \equiv \sqrt{-d}`$, as $`u + vs \equiv 0`$; and $`\psi(\bar{\mathfrak p}) = \overline{\psi(\mathfrak p)}`$, as conjugation fixes $`\mathcal O/(\sqrt{-d}) = \mathbb F_d`$. From $`u^2 + dv^2 = 4p`$, $`u \equiv v \pmod 2`$, and an odd prime dividing $`u`$ and $`v`$ would divide $`p`$.

- At $`p \equiv 1 \pmod 4`$, $`(u/p) = (-v/p)(s/p) = (v/p)(s/p)`$. Write $`v = \pm 2^f v'`$ with $`v'`$ odd. Then $`(v'/p) = (p/v') = (4p/v') = (u^2/v') = 1`$. If $`f = 1`$, $`u/2`$ is even and $`p = (u/2)^2 + d(v/2)^2 \equiv d \equiv 3 \pmod 4`$, which is not the case. At $`f = 2`$ the factor is $`(2/p)^2 = 1`$, and at $`f \ge 3`$, $`p \equiv (u/2)^2 \equiv 1 \pmod 8`$. So $`(v/p) = 1`$.
- At $`p \equiv 3 \pmod 4`$ with $`u, v`$ odd, $`(\lvert u \rvert/p) = (p/\lvert u \rvert)(-1)^{(\lvert u \rvert - 1)/2}`$ and $`(p/\lvert u \rvert) = (d/\lvert u \rvert) = (\lvert u \rvert/d)(-1)^{(\lvert u \rvert - 1)/2}`$. So $`(\lvert u \rvert/p) = (\lvert u \rvert/d)`$, and as $`(-1/p) = (-1/d) = -1`$, $`(u/p) = (u/d) = (2/d) = \kappa`$.
- At $`p \equiv 3 \pmod 4`$ with $`u, v`$ even, $`p = u_1^2 + dv_1^2`$ with $`u = 2u_1`$, $`v_1`$ odd, $`u_1 = \pm 2^g u'`$, $`g \ge 1`$ and $`u'`$ odd. As in the odd case $`(u'/p) = (u'/d)`$, so $`(u/p) = (2/p)^{g+1} (\pm u'/d)`$ and $`(u/d) = (2/d)^{g+1}(\pm u'/d)`$. At $`g = 1`$ the exponent is even, and at $`g \ge 2`$, $`p \equiv d \pmod 8`$. So $`(u/p) = (u/d) = \kappa`$. ∎

**The product.** (232) is stated for primes above 3, but its proof uses only that $`\psi(\mathfrak p)`$ and $`\psi(\mathfrak q)`$ are prime to $`2d`$ and squares mod $`\sqrt{-d}`$, so it holds at $`p = 3`$, which splits only at $`d = 11`$. Let $`\sigma_p = (\sqrt{-d}/\mathfrak p)`$, $`e_p = [p \equiv 3 \pmod 4]`$, and $`t`$ the number of $`p \mid m`$ with $`e_p = 1`$. (232) gives $`(\psi(\mathfrak p)/\mathfrak q)(\psi(\mathfrak q)/\mathfrak p) = (-1)^{e_pe_q} \sigma_p^{e_q} \sigma_q^{e_p}`$, and with $`\psi(\bar{\mathfrak q}) = q/\psi(\mathfrak q)`$ and $`(p/q)(q/p) = (-1)^{e_pe_q}`$, $`(\psi(\bar{\mathfrak q})/\mathfrak p)(\psi(\bar{\mathfrak p})/\mathfrak q) = \sigma_p^{e_q}\sigma_q^{e_p}`$. With Lemma P on the diagonal, each $`\sigma_p`$ occurs $`1 + t`$ times mod 2, so for $`\mu = \psi(\mathfrak m)`$

```math
\Bigl(\frac{\bar\mu}{\mathfrak m}\Bigr) = \prod_{p, q \mid m} \Bigl(\frac{\psi(\bar{\mathfrak q})}{\mathfrak p}\Bigr) = \kappa^t \Bigl(\frac{\sqrt{-d}}{\mathfrak m}\Bigr)^{1 + t}.
```

**Proof of (236).** By Lemma S and the product, with $`(-1/m) = (-1)^t`$,

```math
\Bigl(\frac{m}{m'}\Bigr)\Bigl(\frac{\delta}{n}\Bigr) = \Bigl(\frac{\psi(\mathfrak m)}{\mathfrak n}\Bigr) \Bigl(-\kappa\Bigl(\frac{\sqrt{-d}}{\mathfrak m}\Bigr)\Bigr)^t,
```

and $`t \equiv [m \equiv 3 \pmod 4] \pmod 2`$. This is $`\varepsilon_m`$. ∎

At $`m = N`$ and $`n = N`$, $`A_N`$ is principal, $`\chi_N = 1`$ and $`\tau_{\bar{\mathfrak N}} = -\bar\tau`$, so (236) gives the factor $`F = -\kappa(\sqrt{-d}/\mathfrak N)\, \psi(\mathfrak N)/\sqrt{-N}`$ of [theta-ratios.md](theta-ratios.md), and the same at $`n = dN`$ with $`\sqrt N`$. Both are now proved.

## The pairing of (233), and (220)

At $`n = dN`$ take $`m = d`$. Then $`M = \bigl(\begin{smallmatrix} -b & -2c \\ 2n & b \end{smallmatrix}\bigr)`$ has determinant $`d`$, fixes $`\tau`$ and has $`j(M, \tau) = \sqrt{-d}`$. With $`b = db_1`$, $`\gamma = W_d M^{-1} = \bigl(\begin{smallmatrix} \alpha b - 2N\beta & 2\alpha c - \beta b_1 \\ n(b_1 - 2) & 2Nc - b \end{smallmatrix}\bigr) \in \Gamma_0(n)`$. As $`\sqrt{-d} = \sqrt{d^*}`$, the argument above gives $`\theta_Q(\tau) = (d/N)((2Nc - b)/n)\, \chi_d(Q)\, \theta_{QA}(\tau)`$, with $`A = A_d`$ and $`\chi_d = \chi`$. Here

- $`(d/N) = (N/d) = 1`$, as $`N \equiv 1 \pmod 4`$ and each $`p_i`$ splits;
- $`4Nc = db_1^2 + 1 \equiv 1 \pmod d`$, so $`((2Nc - b)/d) = (2Nc/d) = (2/d) = \kappa`$;
- $`((2Nc - b)/N) = (-b/N) = (b/N) = (\sqrt{-d}/\mathfrak N)`$.

So $`\theta_{QA}(\tau) = \kappa(\sqrt{-d}/\mathfrak N)\, \chi(Q)\, \theta_Q(\tau)`$, the pairing of (233). ∎

At $`N = p`$ this is (220) with $`\varepsilon = \kappa(\sqrt{-d}/\mathfrak p)`$. As $`s^2 \equiv -d`$, $`(-d/p)_4 = (s/p) = (\sqrt{-d}/\mathfrak p)`$. At $`p \equiv 1 \pmod 4`$ with $`(-d/p) = 1`$, $`8 \mid h(-dp)`$ exactly where $`(-d/p)_4 = 1`$ ([Piccolo](https://arxiv.org/abs/2106.04309), §3.3, (3.2), proved there by class field theory for $`q \in \{3, 7, 11, 19, 43, 67, 163\}`$). So $`\varepsilon = +1`$ exactly where $`8 \mid h(-7p)`$ at $`d = 7`$, and where $`8 \nmid h(-dp)`$ at $`\kappa = -1`$: this is (220). ∎

## Every class number: law (249)

Let $`D`$, $`N \equiv 3 \pmod 4`$, $`\mathfrak N`$ and $`\tau_X`$ be as in (247), $`m \mid N`$ prime, $`m' = N/m`$, and $`\mathfrak m = [m, \beta_0]`$ the prime of $`\mathfrak N`$ above $`m`$, with $`\beta_0 = (-b + \sqrt D)/2`$ for the $`b`$ of any point of $`\mathfrak N`$. For a root $`z = (-B + \sqrt D)/(2A)`$ of a primitive form $`[A, B, C]`$ with $`N \mid A`$, $`\langle 1, Nz \rangle = (A/N)^{-1}[A/N, (-B + \sqrt D)/2]`$, the ideal of $`[A/N, B, NC]`$. So the class of $`z`$ in the bijection of [Gross–Kohnen–Zagier](https://doi.org/10.1007/BF01458081) (p. 499), used in [theta-ratios.md](theta-ratios.md), is the class of the lattice $`\langle 1, Nz \rangle`$.

**Proof.** Let $`X' = X[\mathfrak m]^{-1}`$, $`\tau = \tau_{X'}`$, a root of $`f = [a'N, b, c]`$, and $`w = W_m\tau`$.

- $`w`$ is a root of $`g(x, y) = f(mx - \beta y, -Nx + m\alpha y)/m`$, of discriminant $`D`$, with $`g = [N(a'm - b + cm'),\ b + 2m'\beta b - 2a'N\beta - 2cN\alpha,\ \cdot]`$. So $`N`$ divides its first coefficient, and its middle one is $`\equiv b \pmod{2m'}`$ and $`\equiv -b \pmod{2m}`$, as $`m\alpha + m'\beta = 2m\alpha - 1`$. So $`w`$ is a point of $`\mathfrak N_m`$.
- $`\langle 1, Nw \rangle = (N\tau + m)^{-1} \langle N\tau + m,\ N(m\alpha\tau + \beta) \rangle`$. The second lattice has index $`m`$ in $`\Lambda = \langle 1, N\tau \rangle`$, contains $`m\Lambda`$, and is $`\langle m, N\tau \rangle`$, as $`m \mid N\beta`$. With $`N\tau = \beta_0/a'`$, it is $`a'^{-1}[a'm, \beta_0] = a'^{-1}\, \mathfrak m\, [a', \beta_0]`$: the product lies in $`[a'm, \beta_0]`$, as $`\beta_0^2 = -b\beta_0 - a'Nc`$, and the norms are both $`a'm`$. So the class of $`w`$ is $`X'[\mathfrak m] = X`$.

By the bijection, $`w = \gamma^{-1}\tau'_X`$ with $`\gamma \in \Gamma_0(N)`$. Theorem AL at $`z = \tau_{X'}`$ and the transformation law give

```math
\theta_Q(\tau'_X) = F\, \chi_m(Q)\, \theta_{QA_m}(\tau_{X'}), \qquad F = \Bigl(\frac{\delta}{N}\Bigr) C_m\, (\gamma_{21} w + \delta)\, (N\tau_{X'} + m),
```

with $`F`$ the same for every $`Q`$. As $`\mathrm{Im}\, \gamma z = \mathrm{Im}\, z/\lvert j(\gamma, z) \rvert^2`$ and $`\mathrm{Im}\, W_m z = m\, \mathrm{Im}\, z/\lvert nz + m \rvert^2`$, $`\lvert F \rvert^2 = \mathrm{Im}\, \tau_{X'}/\mathrm{Im}\, \tau'_X = a_X/a_{X'}`$. This is (249). ∎

## The sign of λ: law (250)

Let $`X = Y`$, so $`X^2[\mathfrak N] = 1`$, and $`D = -q`$ with $`q`$ prime. Let $`\tau = \tau_X`$, a root of $`[aN, b, c]`$, $`\beta_0 = (-b + \sqrt D)/2`$, and $`\lambda_0 = (u + v\sqrt D)/2`$ a generator of $`\overline{\mathfrak a^2 \mathfrak N}`$, so $`u^2 + qv^2 = 4a^2N`$. In the proof of (248), $`\lambda = -(\delta/N)\, aN\bar\tau/j(\gamma, \tau)`$ for any $`\gamma \in \Gamma_0(N)`$ with $`\gamma\tau = 1/(N\bar\tau)`$.

**The matrix.** $`\bar\lambda_0 \in \mathfrak a\mathfrak N = [aN, \beta_0]`$ gives $`\bar\lambda_0 = kaN - v\beta_0`$ with $`k = (u - vb)/(2aN) \in \mathbb Z`$. As $`\bar\lambda_0 \bar\beta_0 \in a\, \mathfrak a \mathfrak N = [a^2N, a\beta_0]`$ and $`\beta_0\bar\beta_0 = aNc`$, $`a \mid vc + kb`$. Put $`B = -(vc + kb)/a`$ and

```math
\gamma = \begin{pmatrix} v & -k \\ Nk & -B \end{pmatrix}, \qquad \det\gamma = 1, \qquad \gamma\tau = \frac{1}{N\bar\tau}, \qquad \lambda_0\, (Nk\tau - B) = -aN\bar\tau.
```

$`a \det\gamma = v^2c + vkb + k(u - vb)/2 = a`$ by $`k(u + vb) = 2a - 2cv^2`$, which is $`u^2 + qv^2 = 4a^2N`$ with $`b^2 + q = 4aNc`$. $`\gamma\tau = 1/(N\bar\tau)`$ is $`Nv\lvert\tau\rvert^2 - 2Nk\, \mathrm{Re}\,\tau + B = 0`$, with $`\lvert\tau\rvert^2 = c/(aN)`$. The last identity, in its rational and $`\sqrt D`$ parts, reduces to the same two relations. So $`\lambda = (-B/N)\, \lambda_0`$, which does not depend on the sign of $`\lambda_0`$.

**Proof of (250).** $`2\lambda \equiv (-B/N)\, u \pmod{\sqrt D}`$, and $`(-1/q) = -1`$, so $`(2\lambda/\sqrt D) = (-B/N)(u/q)`$. From $`\det\gamma = 1`$, $`v(-B) = 1 - Nk^2`$, so $`(-B/N) = (v/N)`$. As $`u \equiv vb \pmod N`$, $`(\sqrt D/\mathfrak N) = (b/N) = (u/N)(v/N)`$. So (250) is $`(u/qN) = 1`$.

$`\lambda_0`$ is primitive: $`q \nmid a`$, as $`a \le \sqrt{q/3}`$, so $`\mathfrak a^2 \mathfrak N`$ is divisible by no rational integer. So no odd prime divides both $`u`$ and $`v`$, and an odd prime dividing $`u`$ and $`a`$ or $`N`$ divides $`qv^2`$, hence $`v`$. Write $`u = \pm 2^e u'`$ with $`u'`$ odd. As $`qN \equiv 1 \pmod 4`$, $`(u'/qN) = (qN/u')`$, and $`qNv^2 \equiv (2aN)^2 \pmod{u'}`$ gives $`(qN/u') = 1`$. So $`(u/qN) = (2/qN)^e`$.

- At $`e = 0`$ this is 1.
- At $`e \ge 1`$, $`v`$ is even, and $`u_1^2 + qv_1^2 = a^2N`$ with $`u = 2u_1`$, $`v = 2v_1`$ and $`u_1 \not\equiv v_1 \pmod 2`$, by primitivity. So $`a`$ is odd, $`a^2N \equiv 3 \pmod 4`$ forces $`u_1`$ even and $`v_1`$ odd, and $`u_1^2 + q \equiv N \pmod 8`$. At $`e = 2`$ the factor is a square, and at $`e \ge 3`$, $`N \equiv q \pmod 8`$, so $`(2/qN) = 1`$. ∎

## Over Q(√−2): law (242)

Let $`K = \mathbb Q(\sqrt{-2})`$, $`E: y^2 = x^3 + 4x^2 + 2x`$ and $`\psi`$ its Grössencharakter. By [Hashimoto, Long and Yang](https://arxiv.org/abs/1110.5815), Lemma 3, $`\psi((\lambda)) = \varepsilon(\lambda)\lambda`$ for $`\lambda = x + y\sqrt{-2}`$ prime to 2, with $`\varepsilon(\lambda) = \chi_{-8}(x)(-1)^{y/2}`$ at $`y`$ even and $`-\chi_{-8}(x)`$ at $`y`$ odd. As $`\varepsilon(-\lambda) = -\varepsilon(\lambda)`$, $`\psi(\mathfrak p)`$ is the generator with $`\varepsilon = 1`$. $`\varepsilon`$ depends on $`x \bmod 8`$ and $`y \bmod 4`$, that is on $`\lambda \bmod 4\sqrt{-2}`$, and $`\varepsilon(\bar\lambda) = \varepsilon(\lambda)`$, so $`\psi(\bar{\mathfrak p}) = \overline{\psi(\mathfrak p)}`$. Its trace is $`a_p`$, so this is the normalization of (242).

Let $`N \equiv 3 \pmod 4`$ be a product of distinct split primes, $`\mathfrak p_i = (p_i, \sqrt{-2} - r_i)`$, $`\sigma_p = (\sqrt{-2}/\mathfrak p) = (r/p)`$ and $`e_p = [p \equiv 3 \pmod 4]`$. The split primes are those $`\equiv 1, 3 \pmod 8`$, so $`(-2/m) = 1`$ and $`m \equiv 1`$ or $`3 \pmod 8`$ for every $`m \mid N`$. In the coordinates of Lemma H, $`d = 8`$, $`\mu = (u + v\sqrt{-8})/2 = x + y\sqrt{-2}`$ with $`u = 2x`$, $`v = y`$, and the point of a conductor is $`(-b + \sqrt{-8})/(2N)`$ with $`b`$ even, $`b \equiv 2r_i \pmod{p_i}`$ at the primes it takes, $`b \equiv -2r_i`$ at their conjugates, and $`b^2 + 8 = 4Nc`$. Theorem AL holds at $`n = N`$, and Lemma H and its consequence

```math
\theta_Q(\tau') = \Bigl(\frac{m}{m'}\Bigr) \Bigl(\frac{\delta}{N}\Bigr) \frac{\mu}{\sqrt{m^*}}\, \chi_m(Q)\, \theta_{QA_m}(\tau)
```

hold with the same proofs, which use only $`b = m't + mt'`$, $`b^2 + d = 4nc`$ and $`u^2 + dv^2 = 4m`$. $`b`$ and $`b'`$ are even, so $`t`$ and $`t'`$ are integers. So does Lemma S, with $`n = N`$ and $`\sqrt{-8} \equiv b`$: $`(m/m')(\delta/N) = (-1/m)(\sqrt{-8}/\mathfrak m)(\bar\mu/\mathfrak m)(\mu/\mathfrak n)`$, and $`(\sqrt{-8}/\mathfrak m) = (2/m)(\sqrt{-2}/\mathfrak m)`$.

**Lemma P′.** $`(\psi(\bar{\mathfrak p})/\mathfrak p) = (2x/p)`$ is $`\sigma_p`$ at $`p \equiv 1 \pmod 8`$ and 1 at $`p \equiv 3 \pmod 8`$.

*Proof.* $`\overline{\psi(\mathfrak p)} = x - y\sqrt{-2} \equiv 2x \pmod{\mathfrak p}`$, as $`x + y\sqrt{-2} \equiv 0`$. From $`x^2 + 2y^2 = p`$, $`x`$ is odd and prime to $`y`$.

- At $`p \equiv 1 \pmod 8`$, $`y`$ is even and $`(2/p) = (-1/p) = 1`$, so $`(2x/p) = (-yr/p) = (y/p)\sigma_p`$. Write $`y = \pm 2^f y'`$ with $`y'`$ odd. Then $`(y'/p) = (p/\lvert y' \rvert) = (x^2/\lvert y' \rvert) = 1`$, so $`(y/p) = 1`$.
- At $`p \equiv 3 \pmod 8`$, $`y`$ is odd, so $`\varepsilon = -\chi_{-8}(x) = 1`$ gives $`x \equiv 5`$ or $`7 \pmod 8`$. By reciprocity, $`(\lvert x \rvert/p) = (p/\lvert x \rvert)(-1)^{(\lvert x \rvert - 1)/2} = (2/\lvert x \rvert)(-1)^{(\lvert x \rvert - 1)/2} = (-2/\lvert x \rvert)`$. For positive $`x`$, $`(-2/x) = -1`$ at $`x \equiv 5, 7 \pmod 8`$. For negative $`x`$, $`\lvert x \rvert \equiv 3, 1 \pmod 8`$, so $`(-2/\lvert x \rvert) = 1`$, and $`(-1/p) = -1`$. Either way $`(x/p) = -1`$, and $`(2/p) = -1`$, so $`(2x/p) = 1`$. ∎

**Lemma R, (232) over $`\mathbb Q(\sqrt{-2})`$.** For split primes $`p \ne q`$ and any primes $`\mathfrak p \mid p`$, $`\mathfrak q \mid q`$,

```math
\Bigl(\frac{\psi(\mathfrak p)}{\mathfrak q}\Bigr) \Bigl(\frac{\psi(\mathfrak q)}{\mathfrak p}\Bigr) = (-1)^{e_pe_q}\, \sigma_p^{e_q}\, \sigma_q^{e_p}.
```

*Proof.* As on [psi-reciprocity.md](psi-reciprocity.md). Let $`\alpha = \psi(\mathfrak p)`$, $`\beta = \psi(\mathfrak q)`$, and $`\pi = \sqrt{-2}`$, the one place over 2. Hilbert reciprocity for $`(\alpha, \beta)`$ has the odd places $`\mathfrak p`$ and $`\mathfrak q`$, so $`(\alpha/\mathfrak q)(\beta/\mathfrak p) = (\alpha, \beta)_\pi`$. For $`(\pi, \alpha)`$ the only odd place is $`\mathfrak p`$, so $`\sigma_p = (\pi, \alpha)_\pi`$. With $`(-1)^{e_pe_q} = (p, q)_{\mathbb Q_2}`$, the lemma says $`D(\alpha, \beta) = 1`$ for

```math
D(x, y) = (x, y)_\pi\, (Nx, Ny)_{\mathbb Q_2}\, (\pi, x)_\pi^{\chi(y)}\, (\pi, y)_\pi^{\chi(x)}, \qquad \chi(x) = [Nx \equiv 3 \pmod 4].
```

$`D`$ depends only on the classes of $`x`$ and $`y`$ in $`V = \mathcal O_\pi^\times/\text{squares}`$. As $`(1 + 2\pi w)^2 = 1 + 4\pi(w + \pi w^2)`$ and $`w \mapsto w + \pi w^2`$ is onto mod $`\pi`$, Hensel's lemma puts $`1 + 4\pi\mathcal O_\pi`$ in the squares. So the class depends on $`x \bmod 4\sqrt{-2}`$. The 16 units mod $`4\sqrt{-2}`$ have squares $`1`$ and $`-1 + 2\sqrt{-2}`$, so $`V`$ has 8 classes. $`\alpha`$ and $`\beta`$ lie in the kernel of $`\varepsilon`$, 8 units mod $`4\sqrt{-2}`$ and 4 classes of $`V`$. [sqrt2.py](atkin-lehner/sqrt2.py) computes $`D`$ from PARI's Hilbert symbols at $`\pi`$ at all 16 pairs of these classes, and $`D = 1`$ at all. ∎

**The product.** As for (236), with Lemma P′ on the diagonal, $`\psi(\bar{\mathfrak q}) = q/\psi(\mathfrak q)`$ and $`(p/q)(q/p) = (-1)^{e_pe_q}`$, Lemma R gives $`(\psi(\bar{\mathfrak q})/\mathfrak p)(\psi(\bar{\mathfrak p})/\mathfrak q) = \sigma_p^{e_q}\sigma_q^{e_p}`$, and each $`\sigma_p`$ occurs $`(1 - e_p) + (t - e_p) \equiv 1 + t`$ times, with $`t`$ the number of $`p \mid m`$ with $`e_p = 1`$. So $`(\bar\mu/\mathfrak m) = (\sqrt{-2}/\mathfrak m)^{1+t}`$ at $`\mu = \psi(\mathfrak m)`$.

**Proof of (242).** By Lemma S and the product, with $`(-1/m)(2/m) = (-2/m) = 1`$,

```math
\Bigl(\frac{m}{m'}\Bigr)\Bigl(\frac{\delta}{N}\Bigr) = \Bigl(\frac{\psi(\mathfrak m)}{\mathfrak n}\Bigr) \Bigl(\frac{\sqrt{-2}}{\mathfrak m}\Bigr)^{2 + t},
```

and $`t \equiv [m \equiv 3 \pmod 4] \pmod 2`$. This is $`\varepsilon_m`$, and $`\mu/\sqrt{m^*} = \psi(\mathfrak m)/\sqrt{m^*}`$ is the constant. ∎

At $`m = N`$, $`A_N`$ is principal, $`\chi_N = 1`$, $`\varepsilon_N = (\sqrt{-2}/\mathfrak N)`$ and $`\tau_{\bar{\mathfrak N}} = -\bar\tau`$. So $`\overline{\theta_Q(\tau)} = (\sqrt{-2}/\mathfrak N)\, \psi(\mathfrak N)\, \theta_Q(\tau)/\sqrt{-N}`$, the constant of [theta-ratios.md](theta-ratios.md) at $`d = 8`$, is proved too.

## Checks

[signs.py](atkin-lehner/signs.py), output in [proofs_atkin-lehner-signs.txt](../results/proofs_atkin-lehner-signs.txt), checks the finite steps in integers at the six fields, at every $`N`$ of one or two split primes below 20,000 and three below 100,000, and every $`m \mid N`$: 40,876 pairs $`(N, m)`$.

- Lemma H (the determinant, $`M\tau = \tau'`$, integrality and determinant of $`\gamma`$, the two identities for $`\delta`$), Lemma S in both steps, the product formula and (236) as $`(m/m')(\delta/n) = \varepsilon_m`$ hold at all pairs.
- Lemma P holds at all 6,722 split primes below 20,000, and the pairing of (233) at all 6,832 cases with $`N \equiv 1 \pmod 4`$.
- The 8-rank criterion of Piccolo and $`(-d/p)_4 = (\sqrt{-d}/\mathfrak p)`$ hold at all 610 primes $`p \equiv 1 \pmod 4`$ below 3,000.
- For (249), the form of $`W_m\tau_{X'}`$ and its class $`X'[\mathfrak m]`$ at all 4,722 points of 92 fundamental $`D`$ above $`-300`$, with $`N = pq`$ below 600.
- For (250), $`\gamma`$ and $`(u/q) = (u/N)`$ at all 1,716 classes with $`X = Y`$, at 49 primes $`q`$ below 500.

Controls: the unflipped root $`b' = b`$ in Lemma H holds at none. $`\psi(\bar{\mathfrak m})`$ for $`\psi(\mathfrak m)`$ in (236) holds at 26,896 of 40,876 pairs, Lemma P with its two lines swapped at 3,423 of 6,722 primes, (233) with $`\kappa`$ alone at 3,357 of 6,832, $`X'[\mathfrak m]^{-1}`$ for $`X'[\mathfrak m]`$ in (249) at 1,031 of 4,722, and $`\lambda_0`$ for $`\lambda`$ in (250) at 736 of 1,716.

[theta.py](atkin-lehner/theta.py), output in [proofs_atkin-lehner-theta.txt](../results/proofs_atkin-lehner-theta.txt), checks the analytic steps in floating point.

- The Gauss sum at all 350 odd $`n`$ below 700 and every $`a`$; with $`\varepsilon_n = 1`$, the control, it holds only at the 175 with $`n \equiv 1 \pmod 4`$.
- Theorem AL at a random point, at every class and every $`m \mid n`$ for squarefree $`n \equiv 3 \pmod 4`$ below 700: 3,309 classes at 357 pairs $`(n, m)`$. Without $`\chi_m`$, the control, it holds at the 2,289 with $`\chi_m(Q) = 1`$; with $`\theta_Q`$ for $`\theta_{QA_m}`$ at none of the 1,908 where they differ, and with $`+i`$ for $`-i`$ at none.
- (236) with the constant of Lemma H at every class, at the six fields and every $`N`$ of one or two primes below 3,000: 1,908 pairs, and the pairing of (233) at 387. With $`\psi(\bar{\mathfrak m})`$, the control, it holds at none. Five $`N`$ where every term vanishes are skipped.
- (250) as $`a\sqrt{-N}\, \theta_Q(\tau)/\overline{\theta_Q(\tau)} = (-B/N)\, \lambda_0`$ at all 314 points; with $`\lambda_0`$, the control, at 132.

[sqrt2.py](atkin-lehner/sqrt2.py), output in [proofs_atkin-lehner-sqrt2.txt](../results/proofs_atkin-lehner-sqrt2.txt), checks the (242) section.

- $`\varepsilon(\psi(\mathfrak p)) = 1`$ with $`\psi(\mathfrak p) = a_p/2 + y\sqrt{-2}`$ from PARI's $`a_p`$, and Lemma P′, at all 842 primes over the 421 split primes below 6,667.
- Lemma R at all 4,760 ordered pairs of primes over distinct split primes below 400, where the $`\psi(\mathfrak p)`$ meet all 16 pairs of classes. PARI's Hilbert symbols give $`(\alpha/\mathfrak q)(\beta/\mathfrak p) = (\alpha, \beta)_\pi`$ at all 832 pairs it tests and $`\sigma_p = (\pi, \psi(\mathfrak p))_\pi`$ at all 70 primes, and $`D = 1`$ at all 16 pairs of classes of $`\ker\varepsilon`$.
- Lemma H, Lemma S in both steps, the product and (242) as $`(m/m')(\delta/N) = \varepsilon_m`$ at all 5,243 pairs $`(N, m)`$, at the 1,191 $`N \equiv 3 \pmod 4`$ of one or two split primes below 20,000 and three below 100,000.
- The consequence of Lemma H, $`\theta_Q(\tau')`$ in floating point, at all 307 pairs $`(N, m)`$ with $`N`$ below 3,000, 2,817 classes.

Controls: $`-\psi(\mathfrak p)`$ has $`\varepsilon = 1`$ at none; Lemma P′ with its lines swapped holds at 419 of 842; Lemma R without the $`\sigma`$ at 2,880 of 4,760; $`D = 1`$ at only 40 of the 64 pairs of all of $`V`$; the product without the diagonal at 2,829 of 5,243; $`\bar\mu`$ in the symbol of (242) at 3,165, and $`(\sqrt{-8}/\mathfrak m)`$ for $`(\sqrt{-2}/\mathfrak m)`$ at 2,026; $`\theta_Q(\tau')`$ with $`\bar\mu`$ at none of 307. The unflipped root $`b' = b`$ in Lemma H holds at none.

[AtkinLehner.lean](../lean/ThetaLaws/AtkinLehner.lean) proves the finite steps: the matrices and identities of Lemma H, of the pairing at $`m = d`$, of (249) and of (250); Lemma S; Lemma P at both residues mod 4, through $`(u/qN) = 1`$ at $`u^2 + qv^2 = 4a^2N`$, which is also the last step of (250); the product over the primes of $`m`$, with the residue map multiplicative and the cross terms from (232); the symbol of the pairing of (233); the sign of (250); and Lemma P′, the product and $`\varepsilon_m`$ of (242), with Lemma H at $`d = 8`$. Points of $`K`$ are integer pairs, and a symbol at a prime of degree 1 is the Jacobi symbol of the residue. The hypotheses are the laws of the Jacobi symbol, as `Jacobi`, (232), Lemma R, and the normalization of Hashimoto, Long and Yang. Theorem AL, the transformation law, Gauss's sum, the ideal-class steps, Hilbert reciprocity and the bijection of Gross–Kohnen–Zagier are not formalized. [lean_atkin-lehner.txt](../results/lean_atkin-lehner.txt) has the axioms, the build time and twelve mutants, each of which fails.

## Lean

[AtkinLehnerPair.lean](../lean/ThetaLaws/AtkinLehnerPair.lean) extends AtkinLehner.lean with the step at $`N = p`$ of the pairing of (233) and (220): $`(d/p) = 1`$, the constant $`\kappa\,(\sqrt{-d}/\mathfrak p)`$ from `pairing_symbol`, $`(-d/p)_4 = (\sqrt{-d}/\mathfrak p)`$ by Euler's criterion, the inversion $`\theta_{QA} = \pm\chi(Q)\,\theta_Q`$, and $`\varepsilon = +1`$ exactly where $`8 \mid h(-7p)`$ at $`d = 7`$ and $`8 \nmid h(-dp)`$ at $`d`$ inert, given Piccolo's criterion. The hypotheses are the same `Jacobi`, Euler's criterion, Theorem AL with the transformation law, and Piccolo's criterion. The row is on [lean-ternary.md](../docs/lean-ternary.md).
