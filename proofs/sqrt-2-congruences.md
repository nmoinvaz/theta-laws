# Proofs: congruences over Q(√−2)

The statements are on [sqrt-2.md](../docs/sqrt-2.md), the notation is on [notation.md](../docs/notation.md), and the phases and (160)–(162) are proved on [sqrt-2.md](sqrt-2.md).

## Law (168)

Let $`D = q\, \frac{d}{dq}`$ with $`q = e^{2\pi i\tau}`$, $`\theta_i = \theta_i(\tau)`$ of nome $`e^{\pi i\tau}`$, $`B = \theta_4^4`$, $`a = \theta_2^4/\theta_4^4`$ and $`x = 2a + 1`$. Jacobi's and Ramanujan's equations are

```math
D \log \theta_2,\ D \log \theta_3,\ D \log \theta_4 = \frac{E_2 + \theta_2^4 + 2\theta_4^4}{24},\ \frac{E_2 + \theta_2^4 - \theta_4^4}{24},\ \frac{E_2 - 2\theta_2^4 - \theta_4^4}{24}, \qquad DE_2 = \frac{E_2^2 - E_4}{12}, \qquad E_4 = \theta_2^8 + \theta_2^4\theta_4^4 + \theta_4^8,
```

so $`Da = Ba(a + 1)/2`$.

*Lemma.* Let $`f`$ have weight $`k`$, $`g`$ be modular of weight 2, $`\varphi = E_2 - g`$, $`\Omega = E_4 + 12(Dg - E_2 g/6) + g^2`$, $`\vartheta_k = D - k\varphi/12`$, and $`f_{[0]} = f`$, $`f_{[r+1]} = \vartheta_{k+2r} f_{[r]} - r(k + r - 1)\, \frac{\Omega}{144}\, f_{[r-1]}`$. With $`\varphi^* = \varphi - 3/(\pi\, \mathrm{Im}\, \tau)`$ and $`\partial^n`$ the $`n`$-fold Maass derivative,

```math
\partial^n f = \sum_{r=0}^n \binom nr \prod_{i=r}^{n-1} (k + i)\, \Bigl(\frac{\varphi^*}{12}\Bigr)^{n-r} f_{[r]},
```

and the same holds with $`D`$ for $`\partial`$ and $`\varphi`$ for $`\varphi^*`$. *Proof.* $`\partial_{k+2r} f_{[r]} = f_{[r+1]} + r(k + r - 1)\frac{\Omega}{144} f_{[r-1]} + (k + 2r)\frac{\varphi^*}{12} f_{[r]}`$ and $`\partial_2 \frac{\varphi^*}{12} = \bigl(\frac{\varphi^*}{12}\bigr)^2 - \frac{\Omega}{144}`$, as $`DE_2 - E_2^2/12 = -E_4/12`$. Apply $`\partial_{k+2n}`$ to the sum and collect: induction on $`n`$, as in Zagier's case $`g = 0`$. The holomorphic case is the same computation with $`1/\mathrm{Im}\,\tau`$ set to 0. ∎

At $`\tau_0 = \sqrt{-2}`$, $`\theta_2^4/\theta_3^4 = (\sqrt2 - 1)^2`$, the singular modulus $`k_2 = \sqrt2 - 1`$ squared, so $`a = (\sqrt2 - 1)/2`$ and $`x = \sqrt2`$. $`\tau_0`$ is fixed by $`\tau \mapsto -2/\tau`$, and $`E_2^*(-1/\tau) = \tau^2 E_2^*(\tau)`$ at $`\tau = \tau_0/2`$ gives $`E_2^*(\tau_0) = -E_2^*(\tau_0/2)/2`$. The nonholomorphic parts cancel in $`2E_2^*(2\tau) - E_2^*(\tau) = \theta_2(2\tau)^4 + \theta_3(2\tau)^4`$, so $`E_2^*(\tau_0/2) = 2E_2^*(\tau_0) - (\theta_2^4 + \theta_3^4)(\tau_0)`$ and

```math
E_2^*(\sqrt{-2}) = \frac{(\theta_2^4 + \theta_3^4)(\sqrt{-2})}{4}.
```

Take $`g = (\theta_2^4 + \theta_3^4)/4 = Bx/4`$. Then $`\varphi^*(\tau_0) = 0`$, so $`\partial^n f(\tau_0) = f_{[n]}(\tau_0)`$, and $`\Omega = 9B^2x^2/16`$. For $`f = \theta_4`$, $`k = 1/2`$, $`\delta = 0`$, and $`f = \eta^3 = \theta_2\theta_3\theta_4/2`$, $`k = 3/2`$, $`\delta = 1`$, write $`f_{[r]} = f B^r p_r(a)`$. The equations above give

```math
p_{r+1} = \frac{a(a+1)}{2}\, p_r' - \frac{(4r + 1 - 2\delta)\, x}{32}\, p_r - \frac{r(2r - 1 + 2\delta)\, x^2}{512}\, p_{r-1},
```

and $`p_r(a) = 2^{-9r/2} q_r(x/\sqrt2)`$ turns this into the recursion of (168), with $`y = x/\sqrt2 = 1`$ at $`\tau_0`$. There $`\theta_2^4\theta_3^4 = B^2 a(a + 1) = B^2/4`$, so $`\eta^3(\tau_0) = 2^{-3/2}\theta_4(\tau_0)^3`$, and

```math
\partial^r f(\tau_0) = q_r(1)\, \theta_4(\sqrt{-2})^{2j+1}\, 2^{-(9j - 3\delta)/4}, \qquad j = 2r + \delta.
```

At $`n = 1`$, (165) has $`\lambda = 1`$, $`c_1 = 1`$ and $`u = 1`$, and its $`\vartheta^{(j)}`$ is this: $`\theta(w/2) = \sum e^{\pi i k^2 w}`$ at $`w = 1 + \sqrt{-2}`$ is $`\theta_4(\sqrt{-2})`$, and $`T'(w)/2`$ at $`w = \sqrt{-2}`$ is $`\eta^3`$ by Jacobi. So $`m_{1,j} = q_{\lfloor j/2 \rfloor}(1)`$, with the sign of (167). ∎ The $`L`$ line of (168) is that of (165) at $`n = 1`$, proved on [sqrt-2-lines.md](sqrt-2-lines.md#the-l-lines-of-159-163165-and-168).

## Law (169)

Let $`p \ge 5`$, $`h = (p - 1)/2`$, $`f = \eta^3`$ and $`k = 3/2`$. In the holomorphic form of the lemma at $`n = h`$, every term with $`r \lt h`$ has the factor $`k + h - 1 = p/2`$, and the rest is $`p`$-integral. So $`f_{[h]} \equiv D^h \eta^3 \pmod p`$ as series in $`q^{1/8}`$. By Fermat,

```math
D^h \eta^3 = \sum_{n \ge 0} (-1)^n (2n + 1) \Bigl(\frac{(2n+1)^2}{8}\Bigr)^h q^{(2n+1)^2/8} \equiv 8^{-h}\, \eta^3 \pmod p,
```

as the terms with $`p \mid 2n + 1`$ vanish on both sides. Dividing by $`\eta^3`$, $`B^h p_h(a) \equiv 8^{-h}`$.

Let $`F(\lambda) = {}_2F_1(\tfrac12, \tfrac12; 1; \lambda) = \sum_n \binom{2n}n^2 (\lambda/16)^n`$. Its coefficients are $`\equiv \binom hn^2`$ for $`n \lt p`$, as $`-1/2 \equiv h`$, and by Lucas they factor over the base $`p`$ digits, so $`F(\lambda) \equiv H_p(\lambda)\, F(\lambda)^p \pmod p`$. Jacobi's $`\theta_3^2 = F(\lambda)`$ with $`\lambda = \theta_2^4/\theta_3^4`$ then gives

```math
\theta_3^{4h}\, H_p(\lambda) = \sum_{i=0}^h \binom hi^2 \theta_2^{4i}\, \theta_3^{4(h-i)} \equiv 1 \pmod p,
```

the Hasse invariant of the Legendre family. So $`B^h p_h(a) \equiv 8^{-h}\theta_3^{4h} H_p(\lambda)`$ as series. Both sides are $`\sum_i c_i\, \theta_2^{4i}\theta_4^{4(h-i)}`$ with $`p`$-integral $`c_i`$, and $`\theta_2^{4i}\theta_4^{4(h-i)} = 16^i q^{i/2}(1 + O(q^{1/2}))`$, so the $`c_i`$ agree mod $`p`$. With $`\theta_2^4 = B(x - 1)/2`$ and $`\theta_3^4 = B(x + 1)/2`$, $`p_h(a) \equiv 16^{-h} \sum_i \binom hi^2 (x - 1)^i (x + 1)^{h-i}`$, and $`p_h = 2^{-9h/2} q_h(x/\sqrt2)`$ gives (169). At $`p = 3`$, $`q_1(y) = y`$, and $`x/2 \equiv 2x \pmod 3`$. ∎

[recursion168.py](sqrt-2/recursion168.py) checks the steps: the equations of Jacobi and Ramanujan and $`2E_2(2\tau) - E_2(\tau) = \theta_2(2\tau)^4 + \theta_3(2\tau)^4`$ at two points, $`a`$ and $`E_2^*`$ at $`\sqrt{-2}`$, the lemma symbolically for $`n \le 8`$, $`\Omega`$ and the step of $`p_r`$ symbolically, $`p_r = 2^{-9r/2} q_r`$ for $`r \le 12`$, and for $`p = 5, \ldots, 31`$ the three congruences of (169) past the Sturm bound. Its controls: $`g = 0`$, whose values at $`\sqrt{-2}`$ are not integers, and $`8^{-h+1}`$, which fails wherever $`8 \not\equiv 1`$.

[Law168.lean](../lean/ThetaLaws/Sqrt2/Law168.lean) proves in Lean, with the identities above as hypotheses, the step $`\mathcal D^{[r]} f = q_r(y)\, G^r f`$ with $`y = x/\sqrt2`$ and $`G = B/(16\sqrt2)`$, which makes every coefficient an integer, the value at $`\sqrt{-2}`$ through the lemma (proved for (47) in [Eta27.lean](../lean/ThetaLaws/Eta27.lean)), the table of $`q_r(1)`$, and the factor $`p`$ of the first step of (169).

## Laws (172) and (173)

Double the weights as in [Eta27.lean](../lean/ThetaLaws/Eta27.lean): on weight $`\kappa/2`$, $`\mathcal D = D - \kappa P`$ with $`P = \varphi/24`$, $`Q = 2P^2 - DP = \Omega/288`$, and

```math
f_{[0]} = f, \qquad f_{[n+1]} = D f_{[n]} - (\kappa + 4n)\, P f_{[n]} - n(\kappa + 2n - 2)\, Q f_{[n-1]},
```

the $`f_{[r]}`$ of the lemma of (168). Let $`p \ge 5`$, $`h = (p - 1)/2`$, and $`f`$ one of $`\theta_4`$ ($`\kappa = 1`$, $`\delta = 0`$) and $`\eta^3`$ ($`\kappa = 3`$, $`\delta = 1`$) with $`\varphi`$ of (168), or $`\theta_3`$ ($`\kappa = 1`$, $`\delta = 0`$) with $`\varphi = E_2`$. Every $`q`$-expansion below is a $`p`$-integral series in $`q^{1/8}`$, and $`\equiv`$ is mod $`p`$.

*Step 1, the base.* At $`\delta = 1`$, $`f_{[h]} \equiv 8^{-h}\eta^3`$ is the first step of (169). At $`\delta = 0`$, every term with $`r \le h`$ of the lemma at $`n = h + 1`$, $`k = 1/2`$ has the factor $`k + h = p/2`$, so $`f_{[h+1]} \equiv D^{h+1} f`$. As $`k^{p+1} \equiv k^2`$ for every integer $`k`$, $`D^{h+1} f \equiv 2^{-h} D f = 2^{-h}(f_{[1]} + P f)`$ for $`f = \sum (\pm1)^k q^{k^2/2}`$.

*Step 2, the induction.* With $`\varepsilon = 2^{-h}`$ for $`\theta_4`$ and $`\theta_3`$ and $`8^{-h}`$ for $`\eta^3`$,

```math
f_{[M+h]} \equiv \varepsilon\, \bigl(f_{[M]} + (2M + \delta - 1)\, P f_{[M-1]}\bigr), \qquad M \ge 1 - \delta.
```

Step 1 is the case $`M = 1 - \delta`$. Apply the recursion at $`n = M + h`$: as $`2h \equiv -1`$, its coefficients are $`\kappa + 4M - 2`$ and $`(M + h)(\kappa + 2M - 3)`$. Expand $`D`$ of the right side with $`D f_{[r]} = f_{[r+1]} + (\kappa + 4r) P f_{[r]} + r(\kappa + 2r - 2) Q f_{[r-1]}`$ and $`DP = 2P^2 - Q`$. The terms in $`P^2 f_{[M-1]}`$, $`Q f_{[M-1]}`$ and $`PQ f_{[M-2]}`$ cancel at $`\kappa = 1 + 2\delta`$, $`\delta = 0, 1`$, and $`P f_{[M]}`$ gets $`2M + \delta + 1`$. At $`M = 1 - \delta`$, $`\kappa + 2M - 3 = 0`$, so the first step needs no $`f_{[h - \delta]}`$.

*Step 3, the Hasse invariant.* By Kummer's congruence and von Staudt–Clausen, $`E_{p+1} \equiv E_2`$ and $`E_{p-1} \equiv 1`$ as $`q`$-series. Write $`P = (E_2 - g)/24`$, with $`g = (\theta_2^4 + \theta_3^4)/4`$ or 0, and $`\alpha = 2M + \delta - 1`$. Then

```math
U = f_{[M+h]} - \varepsilon\alpha\, \frac{E_{p+1}}{24}\, f_{[M-1]}, \qquad V = \varepsilon\Bigl(f_{[M]} - \alpha\, \frac{g}{24}\, f_{[M-1]}\Bigr)
```

have the same $`q`$-expansion. $`U/f`$ and $`V/f`$ are homogeneous polynomials in $`\theta_2^4`$, $`\theta_3^4`$ with $`p`$-integral coefficients, of degrees $`M + h`$ and $`M`$: $`E_{p+1}`$ is a $`p`$-integral polynomial in $`E_4`$ and $`E_6`$, which are such polynomials. Write them as $`B^{M+h} A(x)`$ and $`B^M A'(x)`$ with $`B = \theta_4^4`$ and $`x = (\theta_2^4 + \theta_3^4)/\theta_4^4`$, or as $`\theta_3^{4(M+h)} A(u)`$ and $`\theta_3^{4M} A'(u)`$ with $`u = (\theta_2^4 - \theta_4^4)/\theta_3^4`$. From the proof of (169), $`\theta_3^{4h} H_p(\lambda) \equiv 1`$, which is $`2^{-h} B^h (x + 1)^h H_p\bigl(\tfrac{x - 1}{x + 1}\bigr) \equiv 1`$ and $`\theta_3^{4h} H_p\bigl(\tfrac{1 + u}{2}\bigr) \equiv 1`$. So $`B^{M+h}`$ times $`A(x) - 2^{-h}(x + 1)^h H_p\bigl(\tfrac{x - 1}{x + 1}\bigr) A'(x)`$ is $`\equiv 0`$. $`B`$ is a unit series and $`x = 1 + 32q^{1/2} + \cdots`$ is transcendental over $`\mathbb F_p`$, so the Hasse polynomial divides $`A`$ in $`\mathbb F_p[x]`$, and in the same way in $`\mathbb F_p[u]`$.

Divide $`U`$ by $`f G^{M+h}`$ with $`G`$ of (168), or by $`\theta_3^{4(M+h)+1}/48^{M+h}`$. $`f_{[r]}/(f G^r) = q_r(y)`$, and $`P_r = 48^r f_{[r]}/\theta_3^{4r+1}`$ for $`f = \theta_3`$ by [hasse172.py](sqrt-2/hasse172.py) (d). So $`q_{M+h} \equiv \alpha\, c\, q_{M-1}`$ modulo $`p`$ and the Hasse polynomial, over $`\mathbb F_p(\sqrt2)`$ and hence over $`\mathbb F_p`$, with $`c = \varepsilon E_{p+1}/(24 G^{h+1})`$ one polynomial in $`y`$. Its case $`\delta = 0`$, $`M = 1`$ is $`q^{(0)}_{h+1} \equiv c`$, and $`\varepsilon`$ of $`\eta^3`$ is $`4^{-h} \equiv 1`$ times that of $`\theta_4`$. With $`r = M - 1`$, this is the first congruence of (172), and the same steps give that of (173). (169) says that $`q^{(1)}_h`$ is the Hasse polynomial in $`y`$.

*Step 4, at the CM point.* The Legendre curve of $`\lambda(\sqrt{-2}) = (\sqrt2 - 1)^2`$ has $`j = 8000`$ and that of $`\lambda(i) = 1/2`$ has $`j = 1728`$. By Deuring they are supersingular at the primes inert in $`\mathbb Q(\sqrt{-2})`$ and $`\mathbb Q(i)`$, where $`H_p`$ vanishes on them. At $`y = 1`$ and $`u = 0`$ the first congruences become $`m_{1,j+p+1} \equiv (j + 1)\, m_{1,p+1}\, m_{1,j}`$ and $`P_{n+h+1}(0) \equiv (2n + 1) P_{h+1}(0) P_n(0)`$.

*Consequences.* Write $`J = j + t(p + 1)`$ with $`0 \le j \le p`$. The factor at $`j + s(p + 1)`$ is $`\equiv j + s + 1`$, so $`m_{1,J} \equiv C^t (j + 1)(j + 2) \cdots (j + t)\, m_{1,j}`$ with $`C = m_{1,p+1}`$. It is $`\equiv 0`$ when $`j + t \ge p`$, and when $`j = p`$ by (169). For $`J \lt p^2`$ the bound of (166) is $`\lfloor (j + t)/p \rfloor`$, positive exactly then; every $`J \ge p^2`$ has $`j + t \ge p`$. So $`p`$ divides $`m_{1,J}`$ wherever the bound is positive. Where $`j + t \lt p`$, $`J!/(pt)! = (pt + 1) \cdots (pt + j + t) \equiv (j + t)!`$, and $`R_{1,J} \equiv C^t R_{1,j}`$, which is (170) at $`n = 1`$. At $`J = p^2 - 1`$, $`m_{1,J} \equiv C^{p-1} (p - 1)! \equiv -1`$ by Wilson's theorem, as $`p \nmid C`$: by Step 3, $`C \equiv c(1)`$, and $`c`$ is $`E_{p+1}`$ written in $`y`$, while $`y = 1`$ is a zero of $`E_{p-1}`$. By [Katz](https://web.math.princeton.edu/~nmk/zannier22.pdf), Theorem 3.1, $`E_{p-1}`$ and $`E_{p+1}`$ have no common zero mod $`p`$ for $`p \ge 5`$, so $`q^{(0)}_{h+1}`$ and $`q^{(1)}_h`$ are coprime in $`\mathbb F_p[y]`$, and $`P_{h+1}`$ and $`H_p\bigl((1 + u)/2\bigr)`$ in $`\mathbb F_p[u]`$. For Romik's sequence, $`d(n) = P_{2n}(0)/18^n`$, $`J = 4n`$ is even so $`j \le p - 1`$, and $`18^{(p^2-1)/4} \equiv (2/p)^{(p+1)/2} = 1`$ as $`(p + 1)/2`$ is even, which gives the rest of (173) for $`p \ge 7`$. At $`p = 3`$, Krattenthaler and Müller's Theorem 1(1) with $`e = 2`$ gives $`9 \mid d(n)`$ for $`n \ge 5`$, and $`d(2) = -1`$, $`d(3) = 51`$, $`d(4) = 849`$. ∎

[hasse172.py](sqrt-2/hasse172.py) checks the steps. It checks the induction step symbolically, and Steps 1 and 2 as $`q`$-series for $`\theta_4`$, $`\eta^3`$ and $`\theta_3`$ at $`p = 5, \ldots, 31`$. It also checks $`E_{p\pm1}`$ mod $`p`$, $`P_r = 48^r f_{[r]}/\theta_3^{4r+1}`$ against Krattenthaler and Müller's recursion, the zeros of $`H_p`$ at the CM points for $`p \lt 400`$, the factorial step, and the coprimality at $`5 \le p \lt 400`$. Its controls: $`2M + \delta`$ for $`2M + \delta - 1`$, and the split primes, which give no zeros.

[Law172.lean](../lean/ThetaLaws/Sqrt2/Law172.lean) formalizes Steps 1 and 2 in a ring with a derivation where $`2h + 1 = 0`$: the induction step for any $`P`$, and the bases from Fermat's $`D^{h+1} f = \varepsilon Df`$ and $`D^h f = \varepsilon f`$ through the factor $`\kappa + 2n - 2`$ of (169). Steps 3 and 4 are cited.

## Law (174)

The proof of (172) applies with these changes.

*Over $`\mathbb Q(\sqrt{-3})`$.* $`f = F_b = \eta(3\tau)^3`$ or $`F_c = a\eta/6`$, both of weight 3/2, so $`\delta = 1`$, with $`a, b, c`$ the cubic theta functions of [cubic.md](cubic.md#law-47). From the Borweins' $`b(q) = \bigl(3a(q^3) - a(q)\bigr)/2`$ and $`c(q) = \bigl(a(q^{1/3}) - a(q)\bigr)/2`$, with $`b = \eta(\tau)^3/\eta(3\tau)`$ and $`c = 3\eta(3\tau)^3/\eta(\tau)`$, $`a\eta = \eta(\tau/3)^3 + 3\eta(3\tau)^3`$. So both are $`\sum_m a_m\, m\, q^{m^2/24}`$, and Step 1 gives $`f_{[h]} \equiv 24^{-h} f`$ for both. Step 2 is that of (47): $`\mathcal D^{[n]} F_b = b_n(t)\, G^n F_b`$ and $`\mathcal D^{[n]} F_c = c_n(t)\, G^n F_b`$, with $`t = a/2c`$ and $`G = c^2/6`$. $`E_4 = a(a^3 + 8c^3)`$ and $`E_6 = a^6 - 20a^3c^3 - 8c^6`$, so in Step 3 every form is a homogeneous polynomial in $`a`$ and $`c`$ with $`p`$-integral coefficients, and the modulus is $`E_{p-1}/c^{p-1}`$ written in $`t`$. By Step 1, $`b_h \equiv 24^{-h} 6^h\, E_{p-1}/c^{p-1}`$, so $`b_h`$ is the modulus up to a constant. At $`\rho_3`$, $`t = 0`$ and $`j = 0`$, supersingular at $`p \equiv 2 \pmod 3`$.

*Over $`\mathbb Q(\sqrt{-7})`$.* $`f = B = \sum_{n \text{ odd} \gt 0} q^{n^2/8}`$, of weight 1/2, so $`\delta = 0`$ and Step 1 gives $`\varepsilon = 8^{-h}`$. Rodriguez Villegas and Zagier, §7, give Step 2: $`f_{[n]} = 2(A/21)^n B\, b_n(x)`$ with $`x = 441 B^8/A^2 + 7/64`$, and the modular forms on $`\Gamma_0(2)`$ are $`\mathbb C[A, B^8]`$. The modulus is $`E_{p-1}/A^h`$ written in $`x`$. At $`z_0 = (1 + \sqrt{-7})/2`$, $`x = 0`$, which fixes 441, and $`j = -3375`$, supersingular at the $`p`$ inert in $`\mathbb Q(\sqrt{-7})`$.

The rest is Steps 3 and 4 and Katz's theorem as for (172). [rvz_shift.py](../laws/rvz_shift.py) checks (174) in $`\mathbb F_p[x]`$ for $`p \lt 102`$, that $`b_h`$ is a multiple of the Hesse polynomial $`H_3`$, so that $`H_3`$ is the modulus up to a constant for those $`p`$, and the values at $`x = 0`$ for the inert $`p \lt 400`$.

[Law174.lean](../lean/ThetaLaws/Sqrt2/Law174.lean) proves Steps 1 and 2 of (172) for $`F_b`$, $`F_c`$ and $`B`$, takes Step 2 over $`\mathbb Q(\sqrt{-3})`$ from the proof of (47) ($`\mathcal D^{[n]} F_b = b_n(t) G^n F_b`$, with the polynomials of [Eta27.lean](../lean/ThetaLaws/Eta27.lean)) and over $`\mathbb Q(\sqrt{-7})`$ from RVZ §7 as a hypothesis, and gives both congruences modulo $`\hat H`$ with the multiple of the modulus explicit. $`U \equiv V E_{p-1}`$ as forms, the Hasse polynomial, Deuring's theorem and Katz's theorem are hypotheses or cited. The recursion has a model in $`\mathbb Z/5`$.

## Law (175)

Stop Step 3 of (172) before the division: $`U \equiv V E_{p-1}`$ as modular forms mod $`p`$, both sides homogeneous of the same weight in $`\theta_2^4`$ and $`\theta_4^4`$. Divide by $`f G^{M+h}`$. With $`\hat H = E_{p-1}/G^h`$, $`\hat g = g/(24G)`$ and $`c`$ of Step 3, all polynomials in $`y`$,

```math
q_{M+h} \equiv \varepsilon \hat H\, q_M + (2M + \delta - 1)\bigl(c - \varepsilon \hat H \hat g\bigr)\, q_{M-1} \pmod p,
```

in $`\mathbb F_p(\sqrt2)[y]`$ and so in $`\mathbb F_p[y]`$, for $`M \ge 1 - \delta`$. $`\varepsilon`$ is the same for both $`\delta`$, as $`4^{-h} \equiv 1`$. At $`\delta = 1`$, $`M = 0`$, it gives $`\varepsilon \hat H \equiv q^{(1)}_h`$, and at $`\delta = 0`$, $`M = 1`$, $`c - \varepsilon \hat H \hat g \equiv q^{(0)}_{h+1} - q^{(1)}_h q^{(0)}_1`$. With $`r = M - 1`$ this is (175).

At split $`p`$, the CM point is ordinary. [Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf) shows that the unit-root splitting there is the CM splitting, so the $`p`$-adic $`E_2`$ takes the value $`E_2^*`$ at it. As $`E_{p-1} \equiv 1`$ and $`E_{p+1} \equiv E_2`$, $`E_{p+1}/E_{p-1}`$ is the $`p`$-adic $`E_2`$ mod $`p`$. So $`E_{p+1} \equiv E_2^*\, E_{p-1}`$ at $`\sqrt{-2}`$, as algebraic values over the period, and $`E_2^*(\sqrt{-2}) = g(\sqrt{-2})`$ by (168). Hence $`c(1) \equiv \varepsilon \hat H(1) \hat g(1)`$, and at $`y = 1`$, $`m_{1,j+p-1} \equiv m_{1,p}\, m_{1,j}`$ for $`j \ge 1`$.

For $`m_{1,p}`$: write $`t^2 + 4t + 2 = (t - \alpha)(t - \beta)`$ with $`-\alpha = \sqrt2(\sqrt2 - 1)`$ and $`-\beta = \sqrt2(\sqrt2 + 1)`$. Then $`[t^h](t^2 + 4t + 2)^h = \sum_i \binom hi^2 (-\alpha)^{h-i}(-\beta)^i`$, which is $`2^{h/2}`$ times the right side of (169) at $`x = \sqrt2`$. So $`m_{1,p} = q^{(1)}_h(1) \equiv [x^{p-1}](x^3 + 4x^2 + 2x)^h \equiv a_p`$, by $`\#E(\mathbb F_p) \equiv 1 - [x^{p-1}] f(x)^h`$ for $`E: y^2 = f(x)`$. This is (167) at $`n = 1`$ and $`p \ge 5`$. ∎

[sqrt2_recursion.py](../laws/sqrt2_recursion.py) checks (175) in $`\mathbb F_p[y]`$ for $`p \lt 102`$, $`e(1) \equiv 0`$ at the 34 split $`p \lt 400`$, and the congruence at $`y = 1`$. Its controls: $`2r + \delta + 2`$, which holds nowhere, and $`e(1)`$ at the inert $`p`$, where it is $`m_{1,p+1} \not\equiv 0`$.

[Law175.lean](../lean/ThetaLaws/Sqrt2/Law175.lean) proves Step 3 of (172) before the division: $`U = V`$ as $`q`$-series from Steps 1 and 2, the recursion $`q_{M+h} = \varepsilon \hat H q_M + (2M + \delta - 1)(c - \varepsilon \hat H \hat g) q_{M-1}`$ from $`U \equiv V E_{p-1}`$ as forms, which gives (175) with $`\varepsilon \hat H = q^{(1)}_h`$, and $`m_{1,j+p-1} \equiv m_{1,p}\, m_{1,j}`$ from Katz's unit-root splitting as a hypothesis. The recursion has models in $`\mathbb Z/5`$ with and without that splitting.

## Laws (166), (167) and (170) mod p at every n

Let $`n`$, $`w = (b + \sqrt{-2})/n^2`$, $`\lambda`$ and $`\vartheta^{(j)}_n = \partial^r F(w)`$ be those of (165), with $`j = 2r + \delta`$ and $`F`$ the theta of weight $`\kappa/2`$, $`\kappa = 1 + 2\delta`$. Let $`p \ge 5`$ be a prime not dividing $`n`$, $`h = (p - 1)/2`$ and $`\varepsilon = 2^{-h}`$.

*The CM points.* As $`b^2 \equiv -2 \pmod{n^2}`$, $`\mathbb Z + \mathbb Z w`$ is a $`\mathbb Z[\sqrt{-2}]`$-module. It contains $`\lambda^{-2} = \bar\lambda^2/n^2`$ and has the covolume $`\sqrt2/n^2`$ of $`\lambda^{-2}\mathbb Z[\sqrt{-2}]`$, so the two are equal. Hence $`w = \gamma\sqrt{-2}`$ for a $`\gamma \in \mathrm{SL}_2(\mathbb Z)`$ of bottom row $`(c, d)`$ with $`c\sqrt{-2} + d = \pm\lambda^2`$, and $`G(w) = \lambda^{2k} G(\sqrt{-2})`$ for $`G = E_k`$ and $`E_2^*`$. `law157_matrix` in [Law157.lean](../lean/ThetaLaws/Sqrt2/Law157.lean) gives $`\gamma`$ for $`w/2`$ and $`\sqrt{-2}/2`$ or $`(1 + \sqrt{-2})/2`$, with $`c`$ even, and so for $`w`$.

*Maass derivatives.* Let $`g`$ be that of (168), with $`g(\sqrt{-2}) = E_2^*(\sqrt{-2})`$, and $`g_n = g|_2\gamma^{-1}`$. $`\Gamma(2)`$ is normal in $`\mathrm{SL}_2(\mathbb Z)`$, and $`S`$ and $`T`$ permute $`\theta_2^4`$, $`\theta_3^4`$ and $`\theta_4^4`$ up to sign. So $`g_n`$ is a form on $`\Gamma(2)`$ with coefficients in $`\frac14\mathbb Z`$, and $`g_n(w) = (c\sqrt{-2} + d)^2 g(\sqrt{-2}) = E_2^*(w)`$. By the lemma of (168) with $`g_n`$, $`\partial^r F(w) = F_{[r]}(w)`$, the iterates of (172) with $`P = (E_2 - g_n)/24`$.

*Steps 1 and 2.* $`F = 2\sum_{\ell \ge 1} s\, \chi(\ell)\, \ell^\delta\, e(\ell^2 w/\nu)`$ with $`\nu \in \{2, 8\}`$, $`s \in \{1, \frac12\}`$ and $`\chi(\ell) \in \{0, \pm1\}`$. So Fermat gives $`D^{h+1} F \equiv \nu^{-h} DF`$ at $`\delta = 0`$ and $`D^h F \equiv \nu^{-h} F`$ at $`\delta = 1`$, and $`\nu^{-h} \equiv \varepsilon`$ as $`4^{-h} \equiv 1`$. At $`\delta = 1`$ the lemma's factor $`\kappa + 2h - 2 = p`$ gives $`F_{[h]} \equiv D^h F`$. Every $`q`$-expansion is $`p`$-integral, and Step 2 holds for any $`P`$, so Steps 1 and 2 of (172) hold for $`F`$. With $`\alpha = 2M + \delta - 1`$ and $`g_n`$ for $`g`$, $`U \equiv V \equiv V E_{p-1}`$ as $`q`$-series, with $`U`$ and $`V`$ of Step 3.

*The $`q`$-expansion principle.* $`W = U - V E_{p-1}`$ is a modular form of weight $`\kappa/2 + 2M + 2h`$, with the multiplier of $`F`$, of level prime to $`p`$, and its $`q`$-expansion is $`\equiv 0`$. $`W^2`$ has integral weight and $`q`$-expansion $`\equiv 0 \pmod{p^2}`$, so by the $`q`$-expansion principle, as in [Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf), $`W^2/p^2`$ is $`p`$-integral. Its value at $`w`$ is then $`p`$-integral over the period of $`\mathbb C/(\mathbb Z + \mathbb Z w) = \lambda^{-2}\, \mathbb C/\mathbb Z[\sqrt{-2}]`$, a CM curve of good reduction at $`p`$. That period is $`(\lambda\, \theta_4(\sqrt{-2}))^2`$ up to a $`p`$-unit: $`\theta_3^2`$ is the period of the Legendre curve, which has good reduction at odd $`p`$, and $`\theta_4^4/\theta_3^4 = 2(\sqrt2 - 1)`$ at $`\sqrt{-2}`$. Write

```math
\langle G \rangle = \frac{G(w)}{(\lambda\, \theta_4(\sqrt{-2}))^{2\,\mathrm{wt}\, G}}.
```

Then $`\langle W \rangle \equiv 0`$ modulo every prime $`\mathfrak p`$ over $`p`$. $`\langle G \rangle`$ does not depend on $`n`$ for $`G = E_k`$ or $`E_2^*`$, and $`\langle g_n \rangle = \langle E_2^* \rangle`$. By (165), $`\langle \vartheta^{(j)}_n \rangle = m_{n,j}\, \sigma\, 2^{-9j/4} \lambda^{-j}`$ with $`\sigma = \sqrt{u_{n,j} c_n 2^{3\delta/2}}\, \sqrt\lambda/\lambda`$, a $`\mathfrak p`$-unit that depends on $`j`$ only through $`\delta`$, as $`\lambda\bar\lambda = n`$ is prime to $`p`$. So

```math
\langle \partial^{M+h} F \rangle - \varepsilon\alpha\, \frac{\langle E_{p+1} \rangle}{24}\, \langle \partial^{M-1} F \rangle \equiv \varepsilon \langle E_{p-1} \rangle \Bigl(\langle \partial^M F \rangle - \alpha\, \frac{\langle E_2^* \rangle}{24}\, \langle \partial^{M-1} F \rangle\Bigr) \pmod{\mathfrak p}.
```

*Inert $`p`$.* By Deuring the curve is supersingular at $`p`$, and $`E_{p-1}`$ reduces to the Hasse invariant, so $`\langle E_{p-1} \rangle \equiv 0`$. With $`j = 2M - 2 + \delta`$, so $`\alpha = j + 1`$, the units above give

```math
m_{n,j+p+1} \equiv (j + 1)\, C \lambda^{p+1}\, m_{n,j}, \qquad C = \varepsilon\, 2^{9(p+1)/4}\, \frac{\langle E_{p+1} \rangle}{24},
```

with $`C`$ the same at every $`n`$. Frobenius at the inert $`p`$ is conjugation, so $`\lambda^{p+1} \equiv \lambda\bar\lambda = n`$, and $`n = 1`$, $`j = 0`$ gives $`C \equiv m_{1,p+1}`$. At $`\delta = 1`$, $`M = 0`$, $`\alpha = 0`$ and $`p \mid m_{n,p}`$. The consequences of (172) follow with $`n\, m_{1,p+1}`$ for $`m_{1,p+1}`$. $`p \mid m_{n,J}`$ wherever the bound of (166) is positive, and that bound is at most 1 for $`J \lt p^2`$, so (166) holds in full there. $`R_{n,J+p+1} \equiv n\, m_{1,p+1} R_{n,J}`$ where the bound at $`J + p + 1`$ is 0, which is (170) there.

*Split $`p`$.* The curve is ordinary, and $`\langle E_{p+1} \rangle \equiv \langle E_2^* \rangle \langle E_{p-1} \rangle`$, as in (175) at $`\sqrt{-2}`$ and so at every $`w`$. The $`\alpha`$ terms cancel, and with $`j = 2M + \delta \ge 1`$,

```math
m_{n,j+p-1} \equiv C' \lambda^{p-1}\, m_{n,j}, \qquad C' = \varepsilon\, 2^{9(p-1)/4}\, \langle E_{p-1} \rangle.
```

$`\lambda^{p-1} \equiv 1`$ modulo either prime over $`p`$, and $`n = 1`$, $`j = 1`$ gives $`C' \equiv m_{1,p} \equiv a_p`$ by (175). This is (167) for $`p \ge 5`$.

*$`p = 3`$.* $`E_2`$ is not modular and $`1/24`$ is not 3-integral, so take $`A = \theta_2^4 + \theta_3^4`$ for $`E_{p-1}`$ and $`W = 2A^2 - E_4`$ for $`E_{p+1}`$. $`g_n`$ is one of $`(\theta_2^4 + \theta_3^4)/4`$, $`(\theta_4^4 - \theta_2^4)/4`$ and $`-(\theta_3^4 + \theta_4^4)/4`$, which $`S`$ and $`T`$ permute, and each is $`\equiv E_2 \equiv 1 \pmod 3`$, as is $`A`$. So $`P = (E_2 - g_n)/24`$ is 3-integral, and with $`A = 1 + 3a`$, $`E_4 - 1 \equiv 2(E_2 - 1) \pmod 9`$ gives $`W - A g_n \equiv E_2 - g_n \pmod 9`$. The steps above then hold with $`A`$ and $`W`$. $`W/A \equiv E_2 \pmod 3`$ is the 3-adic $`E_2`$ mod 3, so Katz gives $`\langle W \rangle \equiv \langle E_2^* \rangle \langle A \rangle`$, and the three $`4g`$ all reduce to the Hasse invariant, so $`\langle A \rangle`$ is the same mod $`\mathfrak p`$ at every $`n`$. With $`m_{1,1} = m_{1,3} = 1 \equiv a_3 = -2 \pmod 3`$, this is (167) at $`p = 3`$.

*Split $`p \mid n`$.* $`F`$ then has level divisible by $`p`$. As $`\lambda`$ is primitive and $`n`$ squarefree, $`\lambda`$ lies in exactly one prime $`\mathfrak p`$ over $`p`$, once, and is a unit at $`\bar{\mathfrak p}`$. The $`p`$-part of the level structure of $`F`$ at $`w`$ is the subgroup generated by $`1/p^2`$ in $`\mathbb C/\lambda^{-2}\mathbb Z[\sqrt{-2}]`$, which is $`E[\bar{\mathfrak p}^2]`$, as $`\alpha/p^2 \in \lambda^{-2}\mathbb Z[\sqrt{-2}]`$ exactly when $`\alpha \in \bar{\mathfrak p}^2`$. At a prime $`\mathfrak P`$ over $`\bar{\mathfrak p}`$, where $`\mathfrak p`$ acts by units, $`E[\bar{\mathfrak p}^\infty]`$ is the formal group, so this is the canonical subgroup. A form of level $`Np^2`$, $`p \nmid N`$, read on level structures in the canonical subgroup is one of [Katz](https://web.math.princeton.edu/~nmk/old/padicinterp.pdf)'s $`p`$-adic modular forms of level $`N`$, with the same $`q`$-expansion. So the $`q`$-expansion principle and the ordinary step above hold modulo $`\mathfrak P`$, where $`\lambda^{p-1} \equiv 1`$, and (167) holds at $`p \mid n`$ too.

*$`j = 0`$ at $`p \mid n`$.* By Katz, the Hodge splitting at an ordinary CM point is the unit-root splitting, so there the Maass derivatives of $`F`$ are the values of $`\theta^r F`$, with $`\theta = D`$ on $`q`$-expansions, up to the same $`\mathfrak P`$-units at every $`r`$; the case $`r = 1`$ for $`E_2`$ is the one used above. Termwise, $`D^{r+h} F \equiv \varepsilon D^r F \pmod p`$ for $`r \ge 1`$: $`\ell^{p-1} \equiv 1`$ for $`p \nmid \ell`$, and the terms with $`p \mid \ell`$ vanish on both sides. At $`r = 0`$, $`\delta = 0`$, those terms survive in $`F`$ unless $`\chi(\ell) = 0`$ for $`p \mid \ell`$, which is the case $`p \mid n`$. So $`m_{n,p-1} \equiv a_p\, m_{n,0}`$ at $`p \mid n`$, the 36 such cases checked, and it fails at $`p \nmid n`$, holding at only 10 of 120. ∎

[twists166.py](sqrt-2/twists166.py) checks the steps: the lattice $`\mathbb Z + \mathbb Z w = \lambda^{-2}\mathbb Z[\sqrt{-2}]`$ at the 276 $`(n, b)`$ with $`n \lt 400`$, the shape of the four thetas, and both congruences on the $`m_{n,j}`$ of 26 $`(n, b)`$ with $`n \lt 60`$, $`j \le 50`$, and the forms at $`p = 3`$ mod 9. Its controls: $`\bar\lambda`$ for $`\lambda`$, the factor $`n`$ dropped, $`-m_{1,p}`$ for $`m_{1,p}`$, and $`E_4`$ for $`W`$. At $`p \mid n`$ the congruence of (167) holds at all 1344 of its cases there, and at 456 more at $`n = 123`$ and $`129`$.

[Law166.lean](../lean/ThetaLaws/Sqrt2/Law166.lean) derives the consequences from the congruence in any commutative ring where $`p = 0`$: the closed form $`m_{n,j+t(p+1)} = C^t (j + 1) \cdots (j + t)\, m_{n,j}`$, $`m_{n,J} = 0`$ where the bound of (166) is positive, and $`R_{n,J} = C^t R_{n,j}`$ where it is 0. Steps 1 and 2 are those of [Law172.lean](../lean/ThetaLaws/Sqrt2/Law172.lean), stated for any $`f`$ with Fermat's congruence; the $`q`$-expansion principle and Deuring are cited.
