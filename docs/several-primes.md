# Hopkins's sum at several primes

Notation is on [notation.md](notation.md), and what is proved, what is checked, the controls and the scripts are on [status3.md](status3.md). The setting is that of Hopkins's sum: (53) on [cm.md](cm.md), and (215)–(225) on [inert-2.md](inert-2.md#hopkinss-sum), at the six fields $`d = 7`$, 11, 19, 43, 67 and 163. (233) and (234) carry the classes of discriminant $`-dp`$ of (219) to several primes. (235) puts the congruences of (53) and (58) at every conductor in one form. (236) gives the Atkin–Lehner involutions, which move the Heegner point between the conductors above $`N`$. (237) takes the sum to the conductors at 2 over $`\mathbb Q(\sqrt{-7})`$. (238) and (239) give the involutions of (236) and the congruences of (235) there. (240)–(242) give the sum, its congruences and its involutions over $`\mathbb Q(\sqrt{-2})`$.

## Two primes

Hopkins's sum also runs over a conductor of two primes. In the setting of (53), let $`p \equiv 3`$ and $`q \equiv 1 \pmod 4`$ be primes split in $`K`$, $`N = pq`$, $`\mathfrak p`$ and $`\mathfrak q`$ primes over them, and $`\varphi((\beta)) = (\beta/\mathfrak p)(\beta/\mathfrak q)\, \beta`$, of conductor $`\mathfrak p \mathfrak q`$, as $`(-1/\mathfrak p \mathfrak q) = -1`$. Let $`t`$ be odd with $`t \equiv \sqrt{-d}`$ mod $`\mathfrak p`$ and mod $`\mathfrak q`$, $`\tau = (-t + \sqrt{-d})/(2N)`$, and $`\theta_Q(\tau)`$ over the classes $`Q`$ of discriminant $`-N`$. Then

```math
\text{(226)}\quad L(\varphi, 1) = \frac{\pi}{\sqrt N}\; \overline{\sum_Q \theta_Q(\tau)}, \qquad |\theta_Q(\tau)| = c(\Lambda_Q)\, N^{1/4}\, |\eta(z_d)|^2
```

with $`c`$ of (215) on the class of $`\Lambda_Q`$, the ratios real, and $`\theta_Q(\tau) = 0`$ exactly where $`\Lambda_Q \cong \mathcal O_K^2`$. Where 2 is inert the zeros are counted by (215) at $`N`$, with its $`\tfrac14`$. So $`U(N) = N^{1/4} |L(\varphi, 1)|/(\pi |\eta(z_d)|^2) = |\sum_Q \pm c(\Lambda_Q)|`$.

- The first equation is Hecke's, as in (219): $`\omega_t = (-t + \sqrt{-d})/2`$ lies in $`\mathfrak p \mathfrak q`$, so on $`n + m\omega_t`$ the character is $`(n/N) = \chi_{-N}(n)`$. The ratios are real as in (219) ([theta-ratios.md](../proofs/theta-ratios.md)). The rest is checked, by the route of (219).
- $`d`$ is inert in $`\mathbb Q(\sqrt{-N})`$, as in $`\mathbb Q(\sqrt{-p})`$, so the $`\tfrac14`$ of (215) returns, against the $`\tfrac12`$ of (225).

Let $`A = [p, p, (p+q)/4]`$, the class of order 2, and $`\pi_{\mathfrak p} = u + v\omega`$ a generator of $`\mathfrak p`$, with conjugate $`\bar\pi_{\mathfrak p}`$. Where $`\theta_{Q_0}(\tau) \ne 0`$:

```math
\text{(227)}\quad \theta_A(\tau) = \kappa \Bigl(\frac{\bar\pi_{\mathfrak p}}{\mathfrak q}\Bigr) \frac{c(\Lambda_A)}{c(\Lambda_{Q_0})}\, \theta_{Q_0}(\tau), \qquad \kappa = \begin{cases} -1 & 2 \text{ inert and } p = x^2 + dy^2 \\ 1 & \text{otherwise} \end{cases}
```

- The symbol does not depend on the generator, as $`(-1/\mathfrak q) = 1`$. At $`d = 7`$ every $`c`$ is 1.
- Where 2 is inert, $`c(\Lambda_{Q_0}) = 0`$ exactly where $`\pi_{\mathfrak p}\pi_{\mathfrak q} \equiv \pm 1 \pmod 2`$, $`c(\Lambda_A) = 0`$ exactly where $`\pi_{\mathfrak p}\bar\pi_{\mathfrak q} \equiv \pm 1 \pmod 2`$, and each is $`c_2`$ otherwise. This is the criterion of (216) for the two ideals $`\mathfrak p \mathfrak q`$ and $`\mathfrak p \bar{\mathfrak q}`$ of norm $`N`$: each vanishes where its ideal has a generator $`x + y\sqrt{-d}`$.
- Inversion fixes only $`Q_0`$ and $`A`$. Where 2 is inert every $`c`$ is even, so $`U(N) \equiv c(\Lambda_{Q_0}) + c(\Lambda_A) \pmod 4`$. At $`d = 11`$, 19 and 67, $`U(N) \equiv 2 \pmod 4`$ exactly where neither $`p`$ nor $`q`$ is $`x^2 + dy^2`$: the condition of (216) at each prime. At $`d = 43`$ and 163, $`4 \mid U(N)`$.
- At $`d = 7`$, $`U^\varepsilon \equiv h(-N) - 1 + (\bar\pi_{\mathfrak p}/\mathfrak q) \pmod 4`$. By Rédei, $`4 \mid h(-N)`$ exactly where $`(p/q) = 1`$, and $`(p/q) = (\pi_{\mathfrak p}/\mathfrak q)(\bar\pi_{\mathfrak p}/\mathfrak q)`$. So $`U(N)`$ is even, and $`4 \mid U(N)`$ exactly where $`(\pi_{\mathfrak p}/\mathfrak q) = 1`$, against $`H(p)`$ odd in (52).
- (227) came from a search over the residue symbols of each prime at the other at the 81 cases below 8,000 at $`d = 7`$, and over the 2-adic bits of the generators where 2 is inert. It then held at all 2,058 cases from 8,000 to 60,000. No source found gives (226) or (227); Hopkins and Pacetti take a prime conductor.
- [hopkins_composite.py](../laws/hopkins_composite.py) checks (226) and (227) at every $`N`$ below 60,000: 715, 897, 1,296, 1,011, 850 and 360 cases at $`d = 7`$, 11, 19, 43, 67 and 163, and 411,432 classes, with $`L(\varphi, 1)`$ from its Dirichlet series. Without the conjugate, the control, the sum matches $`L`$ at 189 of the 5,129 cases. The zeros with $`\tfrac12`$ for $`\tfrac14`$ match at 113 of 4,414. With $`(\pi_{\mathfrak p}/\mathfrak q)`$ for $`(\bar\pi_{\mathfrak p}/\mathfrak q)`$, (227) holds at 326 of 715 at $`d = 7`$, and with $`\kappa = 1`$ at 621 of 1,610 where 2 is inert.

The sum also satisfies a congruence of the shape of (53). Let $`E`$, $`\Lambda = \Omega\, \mathcal O_K`$ and $`k = (p+1)/2`$ be as in (53), $`\pi_{\mathfrak q}`$ a generator of $`\mathfrak q`$, and $`e_k(\mathfrak q) = \sum'_{\beta \in \mathcal O_K} (\beta/\mathfrak q)\, (\Omega \beta)^{-k}`$ the Eisenstein sum $`e_k`$ twisted at $`\mathfrak q`$. Then

```math
\text{(228)}\quad U(N)^2 \equiv \Bigl(\frac{\pi_{\mathfrak p}}{\mathfrak q}\Bigr) (-d)^{-k/2}\, \pi_{\mathfrak q}^{k}\, e_k(\mathfrak q)^2 \pmod{\mathfrak p}
```

- Without $`\mathfrak q`$ it is (53). Mod $`\mathfrak p`$, $`\varphi`$ agrees with $`\beta \mapsto (\beta/\mathfrak q)\, \beta^k`$, whose Eisenstein sum over $`\Lambda`$ is $`e_k(\mathfrak q)`$.
- At $`P = \Omega/\pi_{\mathfrak q}`$, $`\pi_{\mathfrak q}^k e_k(\mathfrak q) = \sum_{a \bmod q} (a/q)\, \wp^{(k-2)}(aP)/(k-1)!`$. Galois acts on it through the residue symbol at $`\mathfrak q`$, so its square lies in $`K`$. Frobenius at $`\mathfrak p`$ acts on $`E[\mathfrak q]`$ as $`\pi_{\mathfrak p}`$, so mod $`\mathfrak p`$ the sum lies in $`\mathbb F_p`$ exactly where $`(\pi_{\mathfrak p}/\mathfrak q) = 1`$. The symbol in (228) is forced, and the content is the constant, that of (53) times $`\pi_{\mathfrak q}^k`$.
- [hopkins_composite.py](../laws/hopkins_composite.py) reduces $`E`$ mod $`p`$ and takes $`P`$ of order $`q`$ on the line where Frobenius acts as $`\pi_{\mathfrak p} \bmod \mathfrak q`$. It skips the 436 cases where $`\pi_{\mathfrak p} \equiv \pm \bar\pi_{\mathfrak p} \pmod{\mathfrak q}`$, where Frobenius does not tell $`E[\mathfrak q]`$ from $`E[\bar{\mathfrak q}]`$. (228) holds at the other 2,870 cases with $`q \le 400`$ below 60,000, 113 of them with $`U(N) = 0`$, where the sum vanishes too. The constant came from 28 cases at $`d = 11`$ and the symbol from 171 at five fields, all with $`p \lt 400`$ and $`q \le 53`$. It then held at all 2,558 cases beyond those bounds, 208 at $`d = 163`$. With $`\bar\pi_{\mathfrak q}`$ for $`\pi_{\mathfrak q}`$, the control, it holds at 24 of the 2,757 cases with $`U(N) \ne 0`$.
- No source found gives (228). Pacetti's formula and Hopkins's take a prime conductor.

Mod $`\mathfrak q`$ the weight is odd, as in (58). Let $`k' = (q+1)/2`$ and $`e_{k'}(\mathfrak p) = \sum'_{\beta \in \mathcal O_K} (\beta/\mathfrak p)\, (\Omega\beta)^{-k'}`$. Let $`\pi^*_{\mathfrak p} = u + v z_d`$ be the generator of $`\mathfrak p`$ with $`u \equiv 1 \pmod 4`$ at $`d = 7`$. Where 2 is inert, take $`v \equiv 1 \pmod 4`$, or $`u \equiv 1`$ where $`v`$ is even. Then

```math
\text{(230)}\quad U(N)^2 \equiv (-d)^{(q-1)/4}\, \frac{\pi^*_{\mathfrak p}}{\sqrt{-d}}\, e_{k'}(\mathfrak p)^2 \pmod{\mathfrak q}
```

- (58) reads $`W^2 \equiv -(-d)^{(k-1)/2} S_k^2`$, with the twist at $`\sqrt{-d}`$. Here the twist is at $`\mathfrak p`$, and the constant carries $`\pi^*_{\mathfrak p}/\sqrt{-d}`$. As $`k'`$ is odd, the sign of the generator matters, and $`-1`$ is a square mod $`q`$, so the sign is not forced.
- For the Frobenius generators $`\psi(\mathfrak p)`$ and $`\psi(\mathfrak q)`$, of trace $`a_p`$ and $`a_q`$, $`(\psi(\mathfrak q)/\mathfrak p) = (\psi(\mathfrak p)/\mathfrak q)(\sqrt{-d}/\mathfrak q)`$ at all 5,129 cases of (226). Frobenius at $`\mathfrak q`$ acts on $`E[\mathfrak p]`$ as $`\psi(\mathfrak q)`$, so $`e_{k'}(\mathfrak p)`$ lies in $`\mathbb F_q`$ exactly where $`(\psi(\mathfrak q)/\mathfrak p) = 1`$. This relation, the case $`p \equiv 3`$, $`q \equiv 1 \pmod 4`$ of (232), makes that consistent with (230).
- $`\pi^*_{\mathfrak p} = (\sqrt{-d}/\mathfrak p)\, \psi(\mathfrak p)`$, by the lemma of [psi-reciprocity.md](../proofs/psi-reciprocity.md). So (230) reads $`U(N)^2 \equiv (\sqrt{-d}/\mathfrak N)\, \psi(\mathfrak p)\, e_{k'}(\mathfrak p)^2/\sqrt{-d}`$, the form of (235).
- The monomial came from 301 cases with $`p \lt 120`$. Then $`\pi^*_{\mathfrak p}`$ came from the sign at 263 primes below 1,000, with two $`q`$ each, by a search over the 2-adic digits of $`u`$ and $`v`$, $`h(-p) \bmod 4`$ and their products. It then held at all 98 cases at the 53 primes from 1,000 to 1,300.
- [hopkins_composite.py](../laws/hopkins_composite.py) checks (230) at every $`N`$ below 60,000 with $`p \le 400`$, on the $`\mathfrak p`$-torsion of $`E`$ mod $`q`$. It holds at all 3,173 cases, 1,366 of them with $`q \ge 600`$, beyond the fit, and 114 with $`U(N) = 0`$. It skips 202 where $`\pi_{\mathfrak q} \equiv \pm \bar\pi_{\mathfrak q} \pmod{\mathfrak p}`$. With $`\bar\pi^*_{\mathfrak p}`$ for $`\pi^*_{\mathfrak p}`$, the control, it holds at 12 of 3,059, and with $`\psi(\mathfrak p)`$ at 1,628 of 3,053. No source found gives (230).

The relation in (230) is one case of a reciprocity law for the generators that $`E`$ fixes. For split primes $`p \ne q`$ above 3, with $`\psi(\mathfrak p)`$ and $`\psi(\mathfrak q)`$ as in (230),

```math
\text{(232)}\quad \Bigl(\frac{\psi(\mathfrak p)}{\mathfrak q}\Bigr) \Bigl(\frac{\psi(\mathfrak q)}{\mathfrak p}\Bigr) = (-1)^{\frac{p-1}{2} \frac{q-1}{2}} \Bigl(\frac{\sqrt{-d}}{\mathfrak p}\Bigr)^{(q-1)/2} \Bigl(\frac{\sqrt{-d}}{\mathfrak q}\Bigr)^{(p-1)/2}
```

- Proved ([psi-reciprocity.md](../proofs/psi-reciprocity.md)). $`\psi(\mathfrak p)`$ is a square mod $`\sqrt{-d}`$, so Hilbert reciprocity turns both sides into bimultiplicative forms on $`(\mathcal O_K \otimes \mathbb Z_2)^\times`$ mod squares. [psi_reciprocity.py](../laws/psi_reciprocity.py) checks them at witnesses of every pair of classes.
- At $`p \equiv q \equiv 1 \pmod 4`$ the two symbols agree. At $`p \equiv 3`$, $`q \equiv 1`$ the factor is $`(\sqrt{-d}/\mathfrak q)`$, as in (230), and at $`p \equiv q \equiv 3`$ it is $`-(\sqrt{-d}/\mathfrak p)(\sqrt{-d}/\mathfrak q)`$. Without the $`\sqrt{-d}`$ factors, the control, (232) holds at 22,788 of the 39,542 ordered pairs below 1,000.
- The law for elements $`\equiv 1 \pmod 4`$ is classical. (232) is its form for generators normalized at $`\sqrt{-d}`$ rather than at 2.

## Several primes

(227) is the first case of a rule at every product of split primes. Let $`p_1, \dots, p_n`$ be distinct primes split in $`K`$ with $`N = p_1 \cdots p_n \equiv 3 \pmod 4`$, $`\mathfrak p_i`$ a prime over $`p_i`$, $`\mathfrak N = \mathfrak p_1 \cdots \mathfrak p_n`$ and $`\varphi((\beta)) = (\beta/\mathfrak N)\, \beta`$, with $`t`$, $`\tau`$ and $`\theta_Q`$ as in (226) at $`N`$. Each factorization $`N = mn`$ with $`m \equiv 3 \pmod 4`$ gives the class $`A_m = [m, m, (m+n)/4]`$. Let $`\mathfrak m`$ and $`\mathfrak n`$ be the parts of $`\mathfrak N`$ over $`m`$ and $`n`$, and $`\pi_{\mathfrak m}`$ a generator of $`\mathfrak m`$. Where $`\theta_{Q_0}(\tau) \ne 0`$:

```math
\text{(229)}\quad \theta_{A_m}(\tau) = \kappa_m \Bigl(\frac{\bar\pi_{\mathfrak m}}{\mathfrak n}\Bigr) \frac{c(\Lambda_{A_m})}{c(\Lambda_{Q_0})}\, \theta_{Q_0}(\tau), \qquad \kappa_m = \begin{cases} -1 & 2 \text{ inert and } \pi_{\mathfrak m} \equiv 1 \pmod 2 \\ 1 & \text{otherwise} \end{cases}
```

- As $`N \equiv 3 \pmod 4`$, exactly one factor of each factorization is $`3 \bmod 4`$, so each class of order 2 is one $`A_m`$. The symbol does not depend on the generator, as $`(-1/\mathfrak n) = (-1/n) = 1`$.
- At $`n = 2`$, $`m = p`$ and (229) is (227); there $`\pi_{\mathfrak p} \equiv 1 \pmod 2`$ exactly where $`p = x^2 + dy^2`$. At $`d = 7`$ the signs multiply with the classes, at all 497 cases with three primes below 400,000.
- Where 2 is inert, $`c(\Lambda_{A_m}) = 0`$ exactly where $`\bar\pi_{\mathfrak m} \pi_{\mathfrak n} \equiv 1 \pmod 2`$, the criterion of (216) for $`\bar{\mathfrak m} \mathfrak n`$, and it is $`c_2`$ otherwise. Likewise $`c(\Lambda_{Q_0}) = 0`$ exactly where $`\pi_{\mathfrak N} \equiv 1 \pmod 2`$.
- (229) came from three primes below 400,000. The symbol came from $`d = 7`$, by a fit over GF(2) to the residue symbols of each generator and its conjugate at the other primes. Then $`\kappa`$ came from the five other fields, as a function of $`\pi_{\mathfrak m}`$ and $`\pi_{\mathfrak n}`$ mod 2. It then held at all 70,337 classes at three primes from 400,000 to 3,000,000, at all 11,968 at four primes, and at all 485 at five.
- The classes of order 4 do not continue (229). At $`d = 7`$, with $`N = pq`$ and $`(p/q) = 1`$, the two classes $`B`$ with $`B^2 = A`$ share their term, and $`\theta_B/\theta_{Q_0} = \pm 1`$. At the 1,818 pairs below 300,000 no product of up to six quadratic or quartic symbols gives its sign above 57%. The symbols are those of $`\pi_{\mathfrak p}`$, $`\bar\pi_{\mathfrak p}`$, $`z`$, $`\bar z`$, $`\sqrt{-7}`$, 2, 3 and $`p`$ at $`\mathfrak p`$ and $`\mathfrak q`$, $`h(-N)`$ mod 32, and the Rédei symbols of a generator of $`\mathfrak q^{h(-p)}`$ in $`\mathbb Q(\sqrt{-p})`$. The same symbols give $`8 \mid h(-N)`$ at all 1,818, as $`(p/q)_4 = (2/q)`$. At discriminant $`-7N`$ the genus field contains $`K`$, as in (222), and $`A`$ of (233) is a square only at $`p \equiv q \equiv 1 \pmod 4`$. There the classes $`B`$ with $`B^2 = A`$ form two pairs, and $`\theta_B \theta_{BA_p} = (\psi(\bar{\mathfrak p})/\mathfrak q)\, \theta_{Q_0}^2`$ at all 223 cases below 60,000, the sign of $`A_p`$ in (234) without its $`(\sqrt{-7}/\mathfrak p)`$. Where the two pairs agree, their common sign is again no product of these symbols: the best gives 65% of 94 cases.
- [hopkins_genus.py](../laws/hopkins_genus.py) computes $`\theta_{Q_0}`$ and the classes of order 2 alone. It covers every $`N`$ below 3,000,000 that is a product of at least three split primes with $`N \equiv 3 \pmod 4`$: 59,913 cases with 196,215 classes, 3,906 of them with four primes and 71 with five. With $`(\pi_{\mathfrak m}/\mathfrak n)`$ for $`(\bar\pi_{\mathfrak m}/\mathfrak n)`$, the control, (229) holds at 44,822 of the 90,678 classes with both terms nonzero. With $`\kappa_m = 1`$ it holds at 32,988 of the 72,582 where 2 is inert, and the zero rule with $`\pi_{\mathfrak m} \pi_{\mathfrak n}`$ at 85,741 of 178,119. No source found gives (229).

(228) and (230) hold at three primes, with the product of the other two primes in place of $`\mathfrak q`$ or $`\mathfrak p`$. In the setting of (229) with $`n = 3`$, let $`U(N) = |\sum_Q \theta_Q(\tau)|/(N^{1/4} |\eta(z_d)|^2)`$. For each prime $`\ell`$ of the three, let $`\mathfrak n = \mathfrak N/\mathfrak l`$, $`k = (\ell+1)/2`$ and $`e_k(\mathfrak n) = \sum'_{\beta} (\beta/\mathfrak n)\, (\Omega\beta)^{-k}`$, with the Jacobi symbol at $`\mathfrak n`$. Then, mod $`\mathfrak l`$,

```math
\text{(231)}\quad U(N)^2 \equiv \begin{cases} (\pi_{\mathfrak l}/\mathfrak n)\, (-d)^{-k/2}\, \pi_{\mathfrak n}^k\, e_k(\mathfrak n)^2 & \ell \equiv 3 \pmod 4 \\ (-d)^{(\ell-1)/4}\, \pi^*_{\mathfrak n}\, e_k(\mathfrak n)^2/\sqrt{-d} & \ell \equiv 1 \pmod 4 \end{cases}
```

- $`\pi^*_{\mathfrak n}`$ is the generator of $`\mathfrak n`$ normalized as in (230). The product of the normalized generators of the two primes, the control, holds at 1,025 of the 1,683 cases with $`\ell \nmid U(N)`$, so the normalization is of the generator of $`\mathfrak n`$ itself, not multiplicative.
- Where all three primes are $`3 \bmod 4`$, each gives a congruence of the first kind. Otherwise the prime $`3 \bmod 4`$ gives one of the first kind and the other two give the second.
- [hopkins_congruence3.py](../laws/hopkins_congruence3.py) sums over the points of order $`n = N/\ell`$ on $`E[\mathfrak n]`$ mod $`\ell`$, at every $`N`$ below 400,000 with $`\ell \le 1{,}200`$ and $`N/\ell \le 1{,}500`$. That is 3,886 cases at $`d = 7`$, 11, 19, 43 and 67. (231) holds at all 1,723 congruences of the first kind and all 1,738 of the second, 124 of them with $`\ell \mid U(N)`$. With $`\bar\pi_{\mathfrak n}`$ for $`\pi_{\mathfrak n}`$, the control, the first kind holds at 15 of 1,654. It skips 1,123 where Frobenius does not separate a pair of lines. The forms came from (228) and (230), with the two normalizations of the second kind tried on 405 cases. No source found gives (231).

## Discriminant −dN

(219) and (220) carry to a conductor of several primes with $`N \equiv 1 \pmod 4`$, over the classes of discriminant $`-dN`$. In the setting of (219), let $`p_1, \ldots, p_n`$ be distinct primes split in $`K`$ with $`N = p_1 \cdots p_n \equiv 1 \pmod 4`$, $`\mathfrak N = \mathfrak p_1 \cdots \mathfrak p_n`$ and $`\varphi = \psi\, (\cdot/\mathfrak N)`$. Let $`b`$ be odd with $`b \equiv s_i \pmod{p_i}`$, $`d \mid b`$ and $`b^2 \equiv -d \pmod{4dN}`$, $`\tau = (-b + \sqrt{-d})/(2dN)`$, and $`\theta_Q(\tau)`$ over the classes of discriminant $`-dN`$. With $`A = [d, d, (d + N)/4]`$ and $`\chi`$ as in (220), $`\kappa = 1`$ at $`d = 7`$ and $`-1`$ where 2 is inert, and $`(\sqrt{-d}/\mathfrak N) = \prod_i (\sqrt{-d}/\mathfrak p_i)`$:

```math
\text{(233)}\quad L(\varphi, 1) = \frac{\pi}{\sqrt{dN}}\; \overline{\sum_Q \theta_Q(\tau)}, \qquad |\theta_Q(\tau)| = c_Q\, (dN)^{1/4}\, |\eta(z_d)|^2, \qquad \theta_{QA}(\tau) = \kappa \Bigl(\frac{\sqrt{-d}}{\mathfrak N}\Bigr) \chi(Q)\, \theta_Q(\tau)
```

- The first equation is Hecke's, proved as in (219): on $`\beta = n + m\omega_b`$ the character of $`\varphi`$ mod $`\sqrt{-d}\, \mathfrak N`$ is $`\chi_{-dN}(n)`$. The ratios are real as in (219) ([theta-ratios.md](../proofs/theta-ratios.md)). The rest is checked only: the $`c_Q`$ are integers with the values of (215).
- At $`n = 1`$ it is (219) and (220). There $`8 \mid h(-dp)`$ exactly where $`(-d/p)_4 = 1`$ ([arXiv 2106.04309](https://arxiv.org/abs/2106.04309)), and $`(-d/p)_4 = (\sqrt{-d}/\mathfrak p)`$, so the $`\varepsilon`$ of (220) is $`\kappa (\sqrt{-d}/\mathfrak p)`$. This is the form that continues: the rule of (220) through $`h(-dN)`$, the control, holds at 18,928 of the 37,897 cases with two to four primes.
- At $`p \equiv q \equiv 3 \pmod 4`$ the fit gave $`-\kappa\, (\psi(\mathfrak p)/\mathfrak q)(\psi(\mathfrak q)/\mathfrak p)`$, which (232) turns into $`\kappa (\sqrt{-d}/\mathfrak N)`$.

For $`m \mid N`$ let $`A_m = [m, m, (m + dN/m)/4]`$, $`\mathfrak m`$ and $`\mathfrak n`$ the parts of $`\mathfrak N`$ over $`m`$ and $`N/m`$, and $`\psi(\bar{\mathfrak m}) = \prod \psi(\bar{\mathfrak p}_i)`$ over $`p_i \mid m`$, with $`\psi(\mathfrak p)`$ as in (232). Where $`\theta_{Q_0}(\tau) \ne 0`$,

```math
\text{(234)}\quad \theta_{A_m}(\tau) = \kappa_m \Bigl(\frac{\psi(\bar{\mathfrak m})}{\mathfrak n}\Bigr) \Bigl(\kappa \Bigl(\frac{\sqrt{-d}}{\mathfrak m}\Bigr)\Bigr)^{[m \equiv 1 \ (4)]} \frac{c(\Lambda_{A_m})}{c(\Lambda_{Q_0})}\, \theta_{Q_0}(\tau), \qquad \kappa_m = \begin{cases} -1 & 2 \text{ inert},\ \psi(\mathfrak m) \equiv 1 \pmod 2 \\ 1 & \text{otherwise} \end{cases}
```

- The $`2^n`$ classes $`A_m`$ are those of order dividing 2, with $`A_1 = Q_0`$, $`A_N = A`$ and $`A_{N/m} = A A_m`$. At $`m = N`$, (234) is the pairing of (233) at $`Q_0`$.
- Where 2 is inert, $`c(\Lambda_{A_m}) = 0`$ exactly where $`\bar\pi_{\mathfrak m} \pi_{\mathfrak n} \equiv 1 \pmod 2`$, and it is $`c_2`$ otherwise, as in (229). So $`c(\Lambda_{Q_0}) = c(\Lambda_A) = 0`$ exactly where $`\pi_{\mathfrak N} \equiv 1 \pmod 2`$.
- (229) is the same formula at $`N \equiv 3 \pmod 4`$, over the classes of discriminant $`-N`$, with $`m \equiv 3 \pmod 4`$. By (232) the formula at $`N/m \equiv 1 \pmod 4`$ agrees with it at two primes.
- (233) and (234) came from two primes below 60,000. A search over products of up to four symbols gave $`\varepsilon`$ and the signs of $`A_p`$ and $`A_q`$ at every case, in each residue class mod 4 and field. In the form of (234) they then held at every class at three and four primes.
- [hopkins_dn.py](../laws/hopkins_dn.py) covers every such $`N`$ with two primes below 200,000, three below 1,000,000 and four below 6,000,000: 54,718 cases, 18,353, 21,053 and 15,312 of them. At the 4,366 below 40,000 it computes all 1,584,472 classes, and (233) holds at every case and class. With $`\kappa`$ alone, the control, the pairing holds at 618,006 of the 1,229,244 nonzero classes.
- Every $`c(\Lambda_{A_m})`$ is 0 or $`c_2`$, at 486,828 classes. The zero rule holds at all 408,130 where 2 is inert, and with $`\pi_{\mathfrak m} \pi_{\mathfrak n}`$, the control, at 222,876. (234) holds at the 9,058 signs of the fit and at all 194,387 held out: 20,887 at two primes, 70,419 at three and 103,081 at four. Without the factor of $`\sqrt{-d}`$, the control, it holds at 150,554 of 203,445. No source found gives (233) or (234).

## The congruences in one form

The congruences of (53), (58), (228), (230) and (231) are one law, at every conductor. Let $`N = \ell n`$ be a product of distinct primes split in $`K`$, with $`\mathfrak N = \mathfrak l \mathfrak n`$ as in (226) or (233), $`k = (\ell + 1)/2`$, and $`\psi(\mathfrak n) = \prod \psi(\mathfrak q)`$ over the primes of $`\mathfrak n`$, with $`\psi(\mathfrak q)`$ as in (232). Let $`e_k(\mathfrak n) = \sum' (\beta/\mathfrak n)(\Omega\beta)^{-k}`$ as in (228), $`S_k(\mathfrak n) = \sum' (\beta/\sqrt{-d})(\beta/\mathfrak n)(\Omega\beta)^{-k}`$, and $`W(N) = |\sum_Q \theta_Q(\tau)|/((dN)^{1/4} |\eta(z_d)|^2)`$ in the setting of (233). Then

```math
\text{(235)}\quad \begin{cases} U(N)^2 \equiv \Bigl(\dfrac{\sqrt{-d}}{\mathfrak N}\Bigr) \psi(\mathfrak n)\, \dfrac{e_k(\mathfrak n)^2}{\sqrt{-d}} & N \equiv 3 \pmod 4 \\ W(N)^2 \equiv -\Bigl(\dfrac{\sqrt{-d}}{\mathfrak N}\Bigr) \psi(\mathfrak n)\, S_k(\mathfrak n)^2 & N \equiv 1 \pmod 4 \end{cases} \pmod{\mathfrak l}
```

- At $`n = 1`$ the lines are (53) and (58), as $`(-d)^{(p+1)/4} \equiv \sqrt{-d}\, (\sqrt{-d}/\mathfrak p)`$ and $`(-d)^{(p-1)/4} \equiv (\sqrt{-d}/\mathfrak p)`$ mod $`\mathfrak p`$.
- At $`N \equiv 3 \pmod 4`$ the first line is (228), (230) and (231). (232) turns the symbols and $`\pi_{\mathfrak n}^k`$ of (228) and of the first kind of (231) into it. The lemma of [psi-reciprocity.md](../proofs/psi-reciprocity.md), $`\pi^*_{\mathfrak n} = (\sqrt{-d}/\mathfrak n)\, \psi(\mathfrak n)`$, turns (230) and the second kind into it. So the first line is proved at $`n = 1`$, and checked wherever (228), (230) and (231) are.
- The second line is new at $`n \ge 2`$. It has the $`\psi(\mathfrak n)`$ of the first line, and $`-1`$ in place of $`1/\sqrt{-d}`$, as (58) has in place of (53).
- The second line came from two primes below 12,000. A search over powers of $`\sqrt{-d}`$ and $`\psi(\mathfrak q)`$ found one factor that makes the ratio of the two sides $`\pm 1`$, and the sign was $`-(\sqrt{-d}/\mathfrak N)`$ at all 667 cases with $`\ell \nmid W(N)`$.
- [hopkins_congruence_dn.py](../laws/hopkins_congruence_dn.py) checks the second line at every $`N = \ell q \equiv 1 \pmod 4`$ below 40,000 with $`\ell \le 1{,}000`$, $`q \le 300`$ and $`dq \le 3{,}000`$, which leaves out $`d = 163`$. That is 3,784 pairs and 1,895 congruences, with 132 skipped where $`\psi(\mathfrak l) \equiv \pm\psi(\bar{\mathfrak l}) \pmod{\mathfrak q}`$. $`W(N)`$ is an integer at all 3,784.
- $`\ell \mid W(N)`$ exactly where $`\ell \mid S_k(\mathfrak q)`$, at 151 cases. (235) holds at all 1,744 others, 1,077 of them held out. With $`+(\sqrt{-d}/\mathfrak N)`$, the control, it holds at 0, and with $`\psi(\bar{\mathfrak q})`$ at 2.
- With $`dq \le 50{,}000`$ in place of 3,000 it takes in $`d = 67`$ and 163 at every $`q \le 300`$, in [hopkins_congruence_dn_67_163.txt](../results/hopkins_congruence_dn_67_163.txt). That is 560 and 212 pairs, and 438 and 118 congruences. (235) holds at all 430 and 117 with $`\ell \nmid W(N)`$, 270 and 82 of them held out, and both controls hold at none.
- At three primes it checks every $`N = \ell q_1 q_2 \equiv 1 \pmod 4`$ below 300,000 with $`q_1 q_2 \le 1{,}500`$ and $`dq_1q_2 \le 12{,}000`$, which leaves out $`d = 67`$ and 163, with the points in degree at most 700 over $`\mathbb F_\ell`$. That is 2,321 cases and 1,169 congruences. 1,450 are skipped where a line is not cut out, 1,083 of them at $`d = 11`$, where the line of $`E[\mathfrak q]`$ at $`q = 3`$ never is, and 105 lie over the degree.
- There $`W(N)`$ is an integer at all 2,321, and $`\ell \mid W(N)`$ exactly where $`\ell \mid S_k(\mathfrak n)`$, at 64 cases. (235) holds at all 1,105 others, all held out. With $`+(\sqrt{-d}/\mathfrak N)`$ it holds at 0, and with $`\psi(\bar{\mathfrak n})`$ at 4. No source found gives the second line.
- With $`dq_1q_2 \le 100{,}000`$ it takes in $`d = 67`$, but not 163, whose split primes start at 41. That is 379 cases and 252 congruences. (235) holds at all 246 with $`\ell \nmid W(N)`$, all held out, and both controls hold at none.

## The Atkin–Lehner involutions

The classes of order 2 move the Heegner point to the other conductors above $`N`$, with explicit constants. Let $`n = N`$ and $`\tau_{\mathfrak N}`$ be as in (226) at $`N \equiv 3 \pmod 4`$, or $`n = dN`$ and $`\tau_{\mathfrak N}`$ as in (233) at $`N \equiv 1 \pmod 4`$. For $`m \mid N`$ let $`\mathfrak m`$ be the part of $`\mathfrak N`$ above $`m`$, $`\mathfrak n = \mathfrak N/\mathfrak m`$ and $`\mathfrak N_m = \bar{\mathfrak m}\, \mathfrak n`$. Let $`A_m = [m, m, (m + n/m)/4]`$, $`\chi_m(Q) = (Q(x, y)/m)`$ at a value prime to $`m`$, $`m^* = (-1)^{(m-1)/2}\, m`$, and $`\psi(\mathfrak m) = \prod \psi(\mathfrak p)`$ as in (232). Then for every class $`Q`$

```math
\text{(236)}\quad \theta_Q(\tau_{\mathfrak N_m}) = \varepsilon_m\, \frac{\psi(\mathfrak m)}{\sqrt{m^*}}\, \chi_m(Q)\, \theta_{QA_m}(\tau_{\mathfrak N}), \qquad \varepsilon_m = \Bigl(\frac{\psi(\mathfrak m)}{\mathfrak n}\Bigr) \Bigl(-\kappa \Bigl(\frac{\sqrt{-d}}{\mathfrak m}\Bigr)\Bigr)^{[m \equiv 3 \ (4)]}
```

- At $`n = dN`$ the class $`A_d`$ fixes $`\tau_{\mathfrak N}`$, and the same identity with constant $`\kappa(\sqrt{-d}/\mathfrak N)`$ is the pairing of (233).
- Summed over $`Q`$, (236) gives $`\sum_Q \theta_Q(\tau_{\mathfrak N_m}) = \varepsilon_m \chi_m(A_m)\, \psi(\mathfrak m)/\sqrt{m^*} \cdot \sum_Q \chi_m(Q)\, \theta_Q(\tau_{\mathfrak N})`$. So the genus characters at one Heegner point give the $`L`$-values of (226) or (233) at every conductor above $`N`$.
- At $`Q = Q_0`$, $`\theta_{A_m}(\tau_{\mathfrak N})`$ is $`\theta_{Q_0}(\tau_{\mathfrak N_m})`$ times a constant of modulus 1. So the signs of (227), (229) and (234) compare $`\theta_{Q_0}`$ at two Heegner points. Beyond $`Q_0`$, $`\theta_{QA_p}/\theta_Q`$ is not $`\pm`$ a genus character. Below 15,000 the best genus character fits 241 of 292 cases at $`d = 11`$, and at most 43 at the other fields, of 55 to 348.
- At $`m = N`$, $`\mathfrak N_N = \bar{\mathfrak N}`$ and $`\tau_{\bar{\mathfrak N}} = -\bar\tau_{\mathfrak N}`$, so $`\overline{\theta_Q(\tau)} = F\, \theta_Q(\tau)`$ with $`F = -\kappa(\sqrt{-d}/\mathfrak N)\, \psi(\mathfrak N)/\sqrt{-N}`$ at $`N \equiv 3 \pmod 4`$ and $`F = \kappa(\sqrt{-d}/\mathfrak N)\, \psi(\mathfrak N)/\sqrt N`$ at $`N \equiv 1 \pmod 4`$. This is the factor of [theta-ratios.md](../proofs/theta-ratios.md), checked at every class of 204 cases with one to three primes, $`n = 1`$ among them.
- The constant came from two primes below 4,000, as the ratio of the two sides, one value at every class of each of 2,477 pairs $`(N, m)`$. Its modulus is 1 and its argument that of $`\psi(\mathfrak m)/\sqrt{m^*}`$, never of $`\psi(\bar{\mathfrak m})/\sqrt{m^*}`$. A search over products of up to four residue symbols and residue classes gave the sign, and (232) puts it in the one form above.
- [hopkins_atkin_lehner.py](../laws/hopkins_atkin_lehner.py) checks (236) at every class and every $`m \mid N`$, at two primes below 20,000, three below 60,000 and four below 300,000, at the six fields. That is 6,225 cases, 34,203 pairs $`(N, m)`$ and 9,525,830 classes. It holds at all 34,203, 32,079 of them held out, and $`A_d`$ as in (233) at all 3,125 cases with $`N \equiv 1 \pmod 4`$.
- With $`\psi(\bar{\mathfrak m})`$ in the constant, the control, (236) holds at 0. With $`\psi(\bar{\mathfrak m})`$ in the symbol it holds at 19,887, and without the factor at $`m \equiv 3 \pmod 4`$ at 24,011, as these change $`\varepsilon_m`$ only at some $`m`$. No source found gives (236). [Eum](https://doi.org/10.1515/math-2023-0126) applies the involutions to the average of $`\theta_Q`$ over a genus.

## Conductors at 2

At $`d = 7`$ the prime 2 splits, and the conductor may hold a power of one prime over it. Let $`\mathfrak p_2 = (z)`$, of norm 2, and $`r_2 \in \mathbb Z_2`$ the even root of $`x^2 - x + 2`$, so that $`a + bz \mapsto a + br_2`$ identifies $`(\mathcal O_K/\mathfrak p_2^k)^\times`$ with $`(\mathbb Z/2^k)^\times`$. Let $`\chi_2`$ be $`\chi_{-4}`$, $`\chi_8`$ or $`\chi_{-8}`$ there, of conductor $`\mathfrak p_2^k`$ with $`k = 2`$ or 3, $`e \in \{0, 1\}`$, and $`N = p_1 \cdots p_n`$ a product of distinct odd primes split in $`K`$, or 1, with $`\mathfrak N`$ and $`s_i`$ as in (233). Let

```math
\varphi((\beta)) = \chi_2(\beta) \Bigl(\frac{\beta}{\sqrt{-7}}\Bigr)^e \Bigl(\frac{\beta}{\mathfrak N}\Bigr) \beta, \qquad \chi_2(-1) \Bigl(\frac{-1}{N}\Bigr) = (-1)^{e+1},
```

$`n = 2^k 7^e N`$, and $`\tau = (-b + \sqrt{-7})/(2n)`$ with $`b \equiv 2r_2 - 1 \pmod{2^{k+1}}`$, $`b \equiv s_i \pmod{p_i}`$ and $`7^e \mid b`$. Then, over the classes of discriminant $`-n`$,

```math
\text{(237)}\quad L(\varphi, 1) = \frac{\pi}{\sqrt n}\; \overline{\sum_Q \theta_Q(\tau)}, \qquad |\theta_Q(\tau)| = n^{1/4}\, |\eta(z_7)|^2,
```

with $`[1, 0, 1]`$ counted $`\tfrac12`$ at $`n = 4`$.

- The condition on $`\chi_2(-1)`$ makes $`\varphi`$ well defined. It leaves six families: $`N \equiv 1 \pmod 4`$ for $`(\chi_{-4}, 0)`$, $`(\chi_{-8}, 0)`$ and $`(\chi_8, 1)`$, and $`N \equiv 3 \pmod 4`$ for the other three.
- The first equation is Hecke's, as in (219). The choice of $`b`$ puts $`\omega_b = (-b + \sqrt{-7})/2`$ in the conductor $`\mathfrak p_2^k (\sqrt{-7})^e \mathfrak N`$, so on $`\beta = a + c\,\omega_b`$ the character of $`\varphi`$ is $`\chi_{-n}(a)`$. It is odd by the condition on $`\chi_2(-1)`$, and $`-n`$ is fundamental. The ratios are real by [theta-ratios.md](../proofs/theta-ratios.md).
- Every class has modulus one unit, with no zeros, as in (219) at $`d = 7`$. So $`W = \lvert \sum_Q \theta_Q(\tau) \rvert/(n^{1/4} |\eta(z_7)|^2)`$, the sum taken without the weight, is a sum of $`h(-n)`$ signs.
- $`2^\omega \mid W`$, with $`\omega`$ the number of odd primes dividing $`n`$. At $`e = 0`$ and one prime, $`4 \mid W`$ exactly where $`\chi_8(\psi(\mathfrak p)) = 1`$, with $`\psi(\mathfrak p)`$ as in (232) and $`\chi_8`$ taken through $`r_2`$. Equivalently, $`4 \mid W`$ exactly where $`(z/\mathfrak p) = (-1/p)`$, as $`(z/\mathfrak p) = (-1/p)\, \chi_8(\psi(\mathfrak p))`$. That supplement to (232) at $`\mathfrak p_2`$ is of the kind Hilbert reciprocity gives. It holds at all 4,777 split primes below 100,000, and without $`(-1/p)`$ at 2,366.
- Elsewhere $`2^{\omega+1} \mid W`$ is no symbol. At $`e = 1`$ and one prime, no product of up to three of 17 residue symbols, quartic symbols, classes and bits of $`h(-n)`$ gives it at more than 77% of each family's 184 to 197 cases below 6,000. At two primes, no product of up to three of 14 gives it at more than 79% of 121 to 130 below 12,000. Nor is the sign of the sum against the principal class a symbol: at one prime below 6,000 the best product of up to three of 16 symbols, classes and bits of $`h(-n)`$ and $`W`$ fits 66% of a family.
- The sum came from the first ten cases of each family, at every Heegner point of level $`n`$. It held at those over $`\mathfrak p_2`$ and failed at those over $`\bar{\mathfrak p}_2`$. Hopkins and Pacetti take $`N`$ a prime of norm $`\equiv 3 \pmod 4`$, so neither reaches a conductor at 2. No source found gives (237).
- [hopkins_at_2.py](../laws/hopkins_at_2.py) checks (237) at $`N = 1`$ and at every $`N`$ with one prime below 20,000, two below 50,000 and three below 150,000, in the six families: 7,707 cases and 1,867,566 classes. The sum, the moduli and the reality hold at all, $`W`$ is an integer and $`2^\omega \mid W`$ at all 7,707. At the Heegner point over $`\bar{\mathfrak p}_2`$, the control, the sum holds at 76.
- The rule for $`4 \mid W`$ holds at all 1,679 cases with one prime, 1,114 of them above 6,000, beyond the fit. With $`(\sqrt{-7}/\mathfrak p)`$ for $`\chi_8(\psi(\mathfrak p))`$, the control, it holds at 839.

## The involutions at 2

(236) holds at the conductors of (237), with $`\chi_2`$ for the symbol at $`\mathfrak p_2^k`$. In the setting of (237), let $`m = 2^{kj} m'`$ with $`j \in \{0, 1\}`$ and $`m' \mid N`$, $`\mathfrak m = \mathfrak p_2^{kj} \mathfrak m'`$ with $`\mathfrak m'`$ the part of $`\mathfrak N`$ above $`m'`$, and $`\mathfrak n`$ the rest of the conductor $`\mathfrak p_2^k (\sqrt{-7})^e \mathfrak N`$. Let $`\chi_{\mathfrak m} = \chi_2^j\, (\cdot/\mathfrak m')`$, $`\chi_{\mathfrak n}`$ the other factors of $`\varphi`$, $`m^*`$ the discriminant of $`\chi_{\mathfrak m}`$, and $`\psi(\mathfrak m) = z^{kj} \psi(\mathfrak m')`$ with $`\psi(\mathfrak m')`$ as in (232). Let $`A_m`$ be the class of the ideal of norm $`m`$ above $`m`$ in the order of discriminant $`-n`$, $`\chi_m(Q) = \chi_2(Q)^j \prod_{p \mid m'} (Q/p)`$ at values of $`Q`$ prime to the modulus, and $`\tau_{\mathfrak m}`$ the Heegner point of (237) over $`\bar{\mathfrak m} \mathfrak n`$. Then

```math
\text{(238)}\quad \theta_Q(\tau_{\mathfrak m}) = \varepsilon_m\, \frac{\psi(\mathfrak m)}{\sqrt{m^*}}\, \chi_m(Q)\, \theta_{QA_m}(\tau), \qquad \varepsilon_m = \chi_{\mathfrak n}(\psi(\mathfrak m)) \bigl(-\chi_{\mathfrak m}(\sqrt{-7})\bigr)^{[\chi_{\mathfrak m}(-1) = -1]},
```

with $`\sqrt{m^*}`$ the principal root.

- This is (236) with $`\kappa = 1`$ and $`\chi_{\mathfrak m}`$ for $`(\cdot/\mathfrak m)`$. $`\psi(\mathfrak p_2) = z`$ is a square mod $`\sqrt{-7}`$, as (232) asks, and $`m^*`$ is $`-4`$, 8 or $`-8`$ at 2. At $`j = 1`$, $`A_m`$ is principal at $`k = 2`$, where the ideal of norm 4 is $`(2)`$, and $`[2, 0, n/8]`$ at $`k = 3`$.
- At $`m = 2^k`$ the point moves from $`\mathfrak p_2`$ to $`\bar{\mathfrak p}_2`$, with $`\varepsilon = 1`$ at $`\chi_{-4}`$, $`(z/\mathfrak N)`$ at $`\chi_8`$ and $`-(z/\mathfrak N)`$ at $`\chi_{-8}`$. So $`\lvert \sum_Q \chi_2(Q)\, \theta_Q(\tau) \rvert`$ is the sum of (237) over $`\bar{\mathfrak p}_2`$, its control. The twisted sums at one point give the $`L`$-values at every conductor $`\bar{\mathfrak m} \mathfrak n`$.
- At $`e = 1`$, $`A_7 = [7, 0, n/28]`$ pairs the terms at one point: $`\theta_Q(\tau) = \chi_2(\sqrt{-7})\, (\sqrt{-7}/\mathfrak N)\, \chi_7(Q)\, \theta_{QA_7}(\tau)`$. That is the pairing of (233), $`\kappa(\sqrt{-d}/\mathfrak N)`$, with $`\chi_2`$ added.
- At $`m = 2^k`$ the class and the twist came from a search over the classes of order 2 and the genus characters, at 138 cases. The constant came from 1,011 cases with $`N`$ below 20,000, and its sign is the rule of (236). The odd and mixed $`m`$ were then predicted from (236), not fit.
- [hopkins_at_2_atkin_lehner.py](../laws/hopkins_at_2_atkin_lehner.py) checks (238) at every class and every $`m \mid 2^k N`$, at $`N = 1`$ and at every $`N`$ with one prime below 10,000, two below 30,000 and three below 100,000, in the six families. That is 4,365 cases, 26,997 pairs $`(N, m)`$ and 821,646 classes. It holds at all 26,997, 23,826 of them held out, and the pairing by $`A_7`$ at all 2,186 cases with $`e = 1`$.
- With $`\psi(\bar{\mathfrak m})`$ in the constant, the control, (238) holds at 0. Without the factor at odd $`\chi_{\mathfrak m}`$ it holds at 19,544, as that factor is 1 wherever $`\chi_{\mathfrak m}`$ is even or $`\chi_{\mathfrak m}(\sqrt{-7}) = -1`$, and without $`\chi_2`$ in $`\chi_m`$ at 2.
- No source found gives (238).


## The congruences at 2

(235) holds at the conductors of (237) as well, with $`\chi_2`$ for the symbol at $`\mathfrak p_2^k`$. In the setting of (237), let $`N = \ell n'`$ with $`\ell`$ prime, $`\mathfrak N = \mathfrak l \mathfrak n'`$, $`\mathfrak n = \mathfrak p_2^k \mathfrak n'`$, $`\kappa = (\ell + 1)/2`$, $`\psi(\mathfrak n) = z^k \psi(\mathfrak n')`$, and $`(\sqrt{-7}/\mathfrak N)_2 = \chi_2(\sqrt{-7})\, (\sqrt{-7}/\mathfrak N)`$, the character of $`\mathfrak p_2^k \mathfrak N`$ at $`\sqrt{-7}`$. With $`E`$ and $`\Omega`$ as in (53), $`e_\kappa(\mathfrak n) = \sum' \chi_2(\beta) (\beta/\mathfrak n') (\Omega\beta)^{-\kappa}`$ and $`S_\kappa(\mathfrak n) = \sum' \chi_2(\beta) (\beta/\sqrt{-7}) (\beta/\mathfrak n') (\Omega\beta)^{-\kappa}`$,

```math
\text{(239)}\quad \begin{cases} W(N)^2 \equiv \Bigl(\dfrac{\sqrt{-7}}{\mathfrak N}\Bigr)_2 \psi(\mathfrak n)\, \dfrac{e_\kappa(\mathfrak n)^2}{\sqrt{-7}} & e = 0 \\ W(N)^2 \equiv -\Bigl(\dfrac{\sqrt{-7}}{\mathfrak N}\Bigr)_2 \psi(\mathfrak n)\, S_\kappa(\mathfrak n)^2 & e = 1 \end{cases} \pmod{\mathfrak l}
```

- These are the lines of (235), with $`\chi_2`$ for the symbol at $`\mathfrak p_2^k`$ and $`\psi(\mathfrak p_2) = z`$. As there, the first line has no $`(\cdot/\sqrt{-7})`$ in $`\varphi`$ and the second has it. At $`N = \ell`$, $`\mathfrak n = \mathfrak p_2^k`$.
- Mod $`\ell`$ the sums come from torsion points, as in (235), with $`R = \Omega/z^k`$ weighted by $`\chi_2`$. $`\wp(\Omega/z^2) = -\sqrt{-7}/4`$ lies in $`K`$, as the ray class field of $`\mathfrak p_2^2`$ is $`K`$. $`\wp(\Omega/z^3)`$ and $`\wp(3\Omega/z^3)`$ are the roots of $`X^2 - (\sqrt{-7}/2) X - 21/16 - 7\sqrt{-7}/8`$.
- The constant came from one prime below 3,000. There the ratio of $`W^2`$ to the torsion sum squared was $`\pm 1/((\sqrt{-7})^{1+e} z^k)`$ mod $`\mathfrak l`$ at all 586 cases with $`\ell \nmid W`$, with the sign $`(-1)^e \chi_2(\sqrt{-7})(\sqrt{-7}/\mathfrak l)`$. Written with $`e_\kappa`$ and $`S_\kappa`$, that is (239). Two and three primes were then held out.
- [hopkins_congruence_at_2.py](../laws/hopkins_congruence_at_2.py) checks (239) at every prime $`\ell \ge 5`$ of $`N`$ with $`N/\ell \le 600`$, in the six families. It takes one prime below 6,000, two below 20,000 with the smaller at most 150, and three below 60,000 with the two smaller multiplying to at most 600, with the points in degree at most 400 over $`\mathbb F_\ell`$. That is 2,625 cases and 3,396 congruences, with 93 skipped where Frobenius does not separate a pair of lines and 153 over the degree.
- $`\ell \mid W(N)`$ exactly where $`\ell`$ divides the sum, at 368 cases. (239) holds at all 3,028 others, 2,442 of them held out. With the opposite sign, the control, it holds at 0, and with $`\psi(\bar{\mathfrak n})`$ at 25. Without $`\chi_2(\sqrt{-7})`$ it holds at 0 of the 2,014 at $`\chi_{-4}`$ and $`\chi_8`$, where $`\chi_2(\sqrt{-7}) = -1`$.
- No source found gives (239).

## Hopkins's sum over Q(√−2)

The sum of (226) exists over $`K = \mathbb Q(\sqrt{-2})`$ too, where 2 ramifies. Let $`N = p_1 \cdots p_n \equiv 3 \pmod 4`$ be a product of distinct primes split in $`K`$, so $`p_i \equiv 1`$ or $`3 \pmod 8`$, with $`\mathfrak p_i = (p_i, \sqrt{-2} - r_i)`$, $`\mathfrak N = \prod \mathfrak p_i`$ and $`\varphi((\beta)) = (\beta/\mathfrak N)\, \beta`$, a Hecke character of conductor $`\mathfrak N`$ as $`(-1/N) = -1`$. Let $`b`$ be even with $`b \equiv 2r_i \pmod{p_i}`$ and $`b^2 \equiv -8 \pmod{4N}`$, and $`\tau = (-b + \sqrt{-8})/(2N)`$. Then, over the classes of discriminant $`-N`$, with $`[1, 1, 1]`$ counted $`\tfrac13`$ at $`N = 3`$,

```math
\text{(240)}\quad L(\varphi, 1) = \frac{\pi}{\sqrt N}\; \overline{\sum_Q \theta_Q(\tau)}, \qquad |\theta_Q(\tau)| = (4N)^{1/4}\, |\eta(\sqrt{-2})|^2.
```

Let $`W(N) = \lvert \sum_Q \theta_Q(\tau) \rvert/((4N)^{1/4} |\eta(\sqrt{-2})|^2)`$. Let $`\Lambda = \Omega\mathcal O`$ be the lattice of $`E: y^2 = x^3 + 4x^2 + 2x`$ and $`\psi`$ its Grössencharakter, normalized by $`\psi(\mathfrak p) = a_p/2 + b\sqrt{-2} \in \mathfrak p`$. Let $`N = \ell n`$ and $`\mathfrak N = \mathfrak l \mathfrak n`$ with $`\ell \ge 5`$, $`k = (\ell + 1)/2`$, $`\psi(\mathfrak n) = \prod \psi(\mathfrak q)`$ over the primes of $`\mathfrak n`$, and $`e_k(\mathfrak n) = \sum' (\beta/\mathfrak n)(\Omega\beta)^{-k}`$. Then

```math
\text{(241)}\quad W(N)^2 \equiv \Bigl(\frac{\sqrt{-2}}{\mathfrak N}\Bigr) \psi(\mathfrak n)\, \frac{e_k(\mathfrak n)^2}{4\sqrt{-2}} \pmod{\mathfrak l}.
```

- The first equation is Hecke's, as in (219). $`\omega_b = -b/2 + \sqrt{-2}`$ lies in $`\mathfrak N`$, so on $`\beta = a + c\,\omega_b`$ the character of $`\varphi`$ is $`\chi_{-N}(a)`$. The ratios are real by [theta-ratios.md](../proofs/theta-ratios.md), as $`h(-8) = 1`$.
- (240) needs $`N \equiv 3 \pmod 4`$. At $`N \equiv 1`$, $`\varphi`$ needs an odd character at $`\sqrt{-2}`$, whose conductor $`(2\sqrt{-2})`$ never holds $`\omega_b`$.
- As at $`d = 7`$, every class has modulus one unit, with no zeros. So $`W(N)`$ is a sum of $`h(-N)`$ signs, odd at a prime, where $`h(-p)`$ is odd. Normalized by the principal class the sum is $`\equiv h(-p) \pmod 4`$ there, as in (217), since $`Q`$ and $`Q^{-1}`$ have equal terms. At two and three primes $`W`$ is even, and $`v_2(W) = 1`$ occurs at both.
- (241) is the first line of (235) at $`d = 8`$, with $`\sqrt{-2}`$ for $`\sqrt{-d}`$, and at $`n = 1`$ it has the form of (53). Over $`2\Lambda`$ the 4 drops, as $`e_k(2\Lambda)^2 = 2^{-2k} e_k^2 \equiv e_k^2/4`$. At one prime it came from the primes below 4,000, as the one ratio $`\pm 1/(4\sqrt{-2})`$ of the two sides, with the sign $`(\sqrt{-2}/\mathfrak p)`$. At two primes with $`N`$ below 20,000, $`\ell \le 400`$ and $`q \le 120`$ the factor $`\psi(\mathfrak n)`$ and the sign were fit, and are those of (235).
- Mod $`\ell`$, $`\psi(\mathfrak n)^k e_k(\mathfrak n) \equiv \sum_{a \bmod n} (a/n)\, \wp^{(k-2)}(aP)/(k-1)!`$ with $`P = \Omega/\psi(\mathfrak n)`$, as in (231). $`P`$ is a sum of points of order $`q`$ on the lines where Frobenius acts as $`\psi(\mathfrak l) \bmod \mathfrak q`$. At $`q = 3`$ Frobenius cannot separate the two lines, so those cases are skipped.
- [hopkins_sqrt2.py](../laws/hopkins_sqrt2.py) checks (240) at every $`N`$ with one prime below 20,000, two below 60,000 and three below 200,000: 3,037 cases and 151,031 classes. The sum, the moduli and the reality hold at all, and $`W`$ is an integer at all. At the point over $`\bar{\mathfrak N}`$, the control, the sum holds only at the 267 cases with $`W = 0`$.
- It checks (241) at the 363 primes from 5 to 12,000, where $`W(p) \ne 0`$ and $`\lvert W(p) \rvert \le h(-p)`$, below $`p`$. It holds at all, 223 of them above 4,000, beyond the fit.
- At two primes with $`\ell \le 1{,}000`$ and $`q \le 300`$ it checks 623 congruences, 46 skipped. $`\ell \mid W(N)`$ exactly where $`\ell \mid e_k(\mathfrak n)`$, at 91, and (241) holds at all 532 others, 389 of them beyond the fit. At three primes with $`q_1 q_2 \le 1{,}500`$ it checks 276, 837 skipped, mostly at $`q = 3`$. The zeros match at 30, and (241) holds at all 246 others.
- With the opposite sign, the control, (241) holds at 0 of 1,141. With $`\psi(\bar{\mathfrak n})`$ for $`\psi(\mathfrak n)`$ it holds at 1 of 778.
- Hopkins and Pacetti take $`-d`$ prime, so neither reaches $`d = 8`$. (158) and the square-root formulas give the twists of $`y^2 = x^3 + 4x^2 + 2x`$, not $`\varphi`$. No source found gives (240), (241) or (242).

The involutions of (236) act here too. In the notation of (236), with $`n = N`$, $`\tau_{\mathfrak N} = \tau`$ and $`\psi`$ the Grössencharakter of $`E: y^2 = x^3 + 4x^2 + 2x`$, normalized by $`\psi(\mathfrak p) = a_p/2 + b\sqrt{-2} \in \mathfrak p`$, for every class $`Q`$

```math
\text{(242)}\quad \theta_Q(\tau_{\mathfrak N_m}) = \varepsilon_m\, \frac{\psi(\mathfrak m)}{\sqrt{m^*}}\, \chi_m(Q)\, \theta_{QA_m}(\tau_{\mathfrak N}), \qquad \varepsilon_m = \Bigl(\frac{\psi(\mathfrak m)}{\mathfrak n}\Bigr) \Bigl(\frac{\sqrt{-2}}{\mathfrak m}\Bigr)^{[m \equiv 3 \ (4)]}
```

- (242) is (236) at $`d = 8`$, with $`-\kappa = 1`$. The normalization of (232) is empty here, as $`\mathcal O/(\sqrt{-2}) = \mathbb F_2`$, and $`E`$ fixes the sign of $`\psi(\mathfrak p)`$ instead. The sign was fit at one prime below 3,000, two below 12,000 and three below 40,000.
- At $`m = N`$ the class $`A_N`$ is principal and $`\chi_N = 1`$. So $`\overline{\theta_Q(\tau)} = (\sqrt{-2}/\mathfrak N)\, \psi(\mathfrak N)\, \theta_Q(\tau)/\sqrt{-N}`$, the constant of [theta-ratios.md](../proofs/theta-ratios.md).
- [hopkins_sqrt2_atkin_lehner.py](../laws/hopkins_sqrt2_atkin_lehner.py) checks (242) at every class and every $`m \mid N`$, at the $`N`$ of (240) with one prime below 20,000, two below 60,000 and three below 200,000. That is 3,037 cases, 12,493 pairs $`(N, m)`$ and 760,543 classes. It holds at all, 10,266 of them beyond the fit.
- With $`\psi(\bar{\mathfrak m})`$ in the constant, the control, (242) holds at 0. The other controls change $`\varepsilon_m`$ only at some $`m`$: $`\psi(\bar{\mathfrak m})`$ in the symbol holds at 7,657, and $`\varepsilon_m`$ without the factor at $`m \equiv 3`$ at 9,552. The character $`\chi_{-4}\psi`$ of $`y^2 = x^3 - 4x^2 + 2x`$ holds at the 4,728 pairs with $`m \equiv 1 \pmod 4`$, where it agrees with $`\psi`$, and at no other.
