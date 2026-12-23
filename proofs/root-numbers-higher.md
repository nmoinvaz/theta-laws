# Proofs: root numbers of the quartic and sextic twists

The statements are on [cm5.md](../docs/cm5.md). The method is that of [root-numbers.md](root-numbers.md): the root number is a product of Tate's local constants, the constants at the primes of $`D`$ are evaluated by Jacobi sums, and what is left is a finite check at the primes over 2 and 3.

| Law | Status | Rests on |
|---|---|---|
| (127) | proved, citing Tate, Neukirch and Ireland–Rosen | Lemmas J and P and Proposition Q below; [quartic_root.py](root-numbers/quartic_root.py) at all 2,048 classes of $`D`$ at $`1 + i`$ |
| (130) | proved, citing Tate, Neukirch, Ireland–Rosen and Tate's algorithm | Lemmas E and S and Proposition S below; [sextic_root.py](root-numbers/sextic_root.py) at all units, all 864 classes mod 72 and all added primes |

References are those of [root-numbers.md](root-numbers.md): [Tate], [Neukirch] and [IR], with Lemma E there. Tamagawa numbers come from Tate's algorithm, as in [Silverman], J. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves, Springer 1994, IV §9. Here $`(x, y)_v`$ is the Hilbert symbol of [Neukirch, V §3] for the 4th or 6th roots of unity, with the tame formula (3.4), and the product formula VI (8.1). For a prime $`\mathfrak p \nmid n`$, $`(x/\mathfrak p)_n \in \mu_n`$ is the power residue symbol, $`(x/\mathfrak p)_n \equiv x^{(N\mathfrak p - 1)/n} \pmod{\mathfrak p}`$, and $`(x/\mathfrak p)_2`$ is its power $`n/2`$.

## Quartic twists

Let $`K = \mathbb Q(i)`$, $`\mathfrak q = (1 + i)`$, and $`D = u P`$ with $`u = i^m (1 + i)^n`$ and $`P = \prod_j \pi_j^{e_j}`$, the $`\pi_j`$ distinct primary primes, $`\pi \equiv 1 \pmod{2 + 2i}`$, and $`1 \le e_j \le 3`$. Let $`D_j = D/\pi_j^{e_j}`$, $`p_j = N\pi_j`$ where $`\pi_j`$ is split, and $`\pi_j = -q_j`$ where it is inert.

**The character.** Let $`\psi_0((\beta)) = \chi_0(\beta)\beta`$ with $`\chi_0(\beta) = \zeta^{-1}`$ for $`\beta \equiv \zeta \pmod{2 + 2i}`$, $`\Phi_0`$ its idele class character, normalized as in [root-numbers.md](root-numbers.md), and $`\kappa = \prod_v (-D, \cdot)_v`$, which is trivial on $`K^*`$ by the product formula. At a primary $`\pi \nmid 2D`$ of norm $`p`$, the tame formula gives $`\kappa_\pi(\pi) = \overline{(-D/\pi)_4}`$. So $`\Phi_D = \Phi_0 \kappa`$ takes $`\overline{(-D/\pi)_4}\,\pi/p`$ there, and it is the idele class character of $`\psi_D`$. As in the proof of Proposition T, $`W = i\, e_{\mathfrak q}(\Phi_D) \prod_j e_{\pi_j}(\Phi_D)`$, where $`e_v`$ is the phase of the local constant.

The local components are these. At $`\pi_j`$, $`\Phi_0`$ is unramified, with $`\Phi_0^u(\pi_j) = (\pi_j/\lvert \pi_j \rvert)\, \chi_0(\pi_j) = \pi_j/\lvert \pi_j \rvert`$ by triviality on $`\pi_j \in K^*`$. The tame formula gives $`\kappa(x) = (x/\pi_j)_4^{e_j}`$ on units and $`\kappa(\pi_j) = \overline{((-1)^{e_j} (-D_j)/\pi_j)_4}`$. At $`\mathfrak q`$, $`\Phi_D = \Phi_0 \cdot (-D, \cdot)_{\mathfrak q}`$, with $`\Phi_0(x) = \zeta`$ for units $`x \equiv \zeta \pmod{2 + 2i}`$ and $`\Phi_0^u(1 + i) = \zeta_8`$.

**Lemma J.** Let $`\pi`$ be primary of norm $`p \equiv 1 \pmod 4`$, and $`\chi(a) = (a/\pi)_4`$ on $`\mathbb F_p = \mathcal O/\pi`$. With the Gauss and Jacobi sums of [IR, Ch. 8] and $`\rho = \chi^2`$:

- $`J(\chi, \chi) = -\chi(-1)\pi`$;
- $`g(\chi)^2 = -\chi(-1)\pi\sqrt p`$ and $`g(\bar\chi)^2 = -\chi(-1)\bar\pi\sqrt p`$;
- $`(-\bar\pi/\pi)_2 = (-1)^{(p-1)/4}`$.

*Proof.* $`J = \sum_a \chi(a(1 - a))`$. The terms at $`a`$ and $`1 - a`$ agree, and $`a = 1/2`$ gives $`\chi(4)^{-1} = \chi(-1)`$, as $`-4 = (1 + i)^4`$. Each of the $`(p-3)/2`$ pairs gives $`2\chi(\cdot) \equiv 2 \pmod{2 + 2i}`$. So $`J \equiv \chi(-1) + p - 3 \equiv \chi(-1) + 2`$, and $`-\chi(-1) J \equiv -1 - 2\chi(-1) \equiv 1 \pmod{2 + 2i}`$. Mod $`\pi`$, $`J \equiv \sum_a a^{(p-1)/4}(1-a)^{(p-1)/4} = 0`$, as the degree is below $`p - 1`$. As $`\lvert J \rvert^2 = p`$, $`-\chi(-1)J`$ is the primary generator of $`(\pi)`$, which is $`\pi`$.

By [IR, Ch. 8 §3], $`g(\chi)^2 = J(\chi, \chi)\, g(\rho)`$, and $`g(\rho) = \sqrt p`$ by Gauss [IR, Ch. 6 §4]. Conjugation gives the second sum.

Write $`\pi = A + Bi`$ with $`A`$ odd and $`B`$ even. Then $`-\bar\pi \equiv -2A \pmod \pi`$, so $`(-\bar\pi/\pi)_2 = (-2A/p) = (2/p)(\lvert A \rvert/p)`$. By Jacobi reciprocity, $`(\lvert A \rvert/p) = (p/\lvert A \rvert) = (B^2/\lvert A \rvert) = 1`$, and $`(2/p) = (-1)^{(p-1)/4}`$ at $`p \equiv 1 \pmod 4`$. ∎

**Lemma P.** $`e_{\pi_j}(\Phi_D)^2 = (\pi_j/\lvert \pi_j \rvert)^{e_j} (-1)^{t_j} \epsilon_j`$, with $`\epsilon_j = (D_j/\pi_j)_2`$ where $`e_j`$ is odd and $`\epsilon_j = 1`$ where $`e_j = 2`$.

*Proof.* Let $`e = e_j`$ and $`\xi = \Phi_D`$ on units at $`\pi_j`$, so $`\xi = \chi^e`$ with $`\chi = (\cdot/\pi_j)_4`$. The conductor is $`\pi_j`$ and $`n_v = 0`$, so $`e_{\pi_j} = \Phi_D^u(\pi_j)\, \tau/\lvert \tau \rvert`$ with $`\tau = \sum_y \xi^{-1}(y)\, e^{-2\pi i\, \mathrm{Tr}(y/\pi_j)}`$, by the formula of [root-numbers.md](root-numbers.md).

At split $`\pi_j`$, take $`y \in \mathbb Z`$. Then $`\mathrm{Tr}(y/\pi_j) = y a/p`$ with $`a = \mathrm{Tr}\, \pi_j \equiv \bar\pi_j \pmod{\pi_j}`$, so $`\tau = \xi(-a)\, g(\chi^{-e})`$. Squaring, and with Lemma J,

```math
e_{\pi_j}^2 = \Bigl(\frac{\pi_j}{\lvert \pi_j \rvert}\Bigr)^2 \Bigl(\frac{(-1)^e(-D_j)}{\pi_j}\Bigr)_2 \Bigl(\frac{-\bar\pi_j}{\pi_j}\Bigr)_2^{e} \frac{g(\chi^{-e})^2}{p}, \qquad \frac{g(\chi^{-e})^2}{p} = 1,\ -\chi(-1)\frac{\bar\pi_j}{\lvert \pi_j \rvert},\ -\chi(-1)\frac{\pi_j}{\lvert \pi_j \rvert}
```

at $`e = 2, 1, 3`$. At $`e = 2`$, $`g(\rho)^2 = \rho(-1) p = p`$, and the symbol is $`(-D_j/\pi_j)_2 = (D_j/\pi_j)_2 = (-1)^{t_j}`$. At odd $`e`$, $`\chi(-1) = (-1)^{(p-1)/4} = (-\bar\pi_j/\pi_j)_2`$ by Lemma J, so the product is $`-(D_j/\pi_j)_2`$, and $`t_j = 1`$.

At inert $`\pi_j = -q`$, $`\xi`$ is trivial on $`\mathbb F_q^*`$, as $`4 \mid q + 1`$. The additive character $`y \mapsto e^{2\pi i\, \mathrm{Tr}(y)/q}`$ is trivial exactly on $`y \in \mathbb F_q`$ with $`\mathrm{Tr}\, y = 0`$, the line $`i\,\mathbb F_q`$. Summing over the cosets of $`\mathbb F_q^*`$ gives $`\tau = q\, \xi^{-1}(i) - \sum_x \xi^{-1}(x) = q\, \xi^{-1}(i)`$. Here $`\xi(i)^2 = (i/\pi_j)_2^e = (-1)^{e(q^2-1)/4} = 1`$ and $`(-1/\pi_j)_2 = 1`$, so $`e_{\pi_j}^2 = (D_j/\pi_j)_2`$, which is $`(\pi_j/\lvert \pi_j \rvert)^e (-1)^e (D_j/\pi_j)_2`$. At $`e = 2`$, $`(D_j/\pi_j)_2 = (-1)^{t_j}`$, and at odd $`e`$, $`(-1)^e (D_j/\pi_j)_2 = (-1)^{t_j} (D_j/\pi_j)_2`$. ∎

**Proposition Q.** (127) holds at $`D`$ if and only if

```math
e_{\mathfrak q}(\Phi_D)^2 = i^m \zeta_8^n\, (u, P)_{\mathfrak q, 2}\, (-1)^{\log_2 c + k},
```

with $`(u, P)_{\mathfrak q, 2}`$ the quadratic Hilbert symbol. Both sides depend only on $`m`$, $`n`$ and $`P`$ mod 32.

*Proof.* By Lemma P, $`W^2\, \bar D/\lvert D \rvert = -e_{\mathfrak q}^2\, \overline{i^m \zeta_8^n}\, (-1)^{\sum t_j} \prod_{e_j \text{ odd}} (D_j/\pi_j)_2`$, and (127) says this is $`-(-1)^{\sum t_j + \log_2 c + k}`$, as $`2a`$ is even. Write $`(D_j/\pi_j)_2 = (u/\pi_j)_2 \prod_{l \ne j} (\pi_l/\pi_j)_2^{e_l}`$. Over odd $`e_j`$ the factors with even $`e_l`$ are 1, and those with odd $`e_l`$ come in pairs $`(\pi_l/\pi_j)_2 (\pi_j/\pi_l)_2`$. By the product formula and the tame formula, such a pair is $`(\pi_l, \pi_j)_{\mathfrak q, 2}`$, and $`(u/\pi_j)_2 = (u, \pi_j)_{\mathfrak q, 2}`$. quartic_root.py checks that the quadratic symbol at $`\mathfrak q`$ of any two primary units is 1, at the 64 pairs of classes mod 8, which covers them as $`1 + 8\mathcal O`$ consists of squares. So $`\prod_{e_j \text{ odd}} (D_j/\pi_j)_2 = (u, P)_{\mathfrak q, 2}`$.

By [Neukirch II (5.5)], $`x \mapsto x^4`$ maps $`1 + \mathfrak q^3`$ onto $`1 + \mathfrak q^7`$, so $`1 + 32\mathcal O`$ consists of 4th powers. The local constant at $`\mathfrak q`$ depends on $`\Phi_D`$ there, so on $`-D`$ mod $`K_{\mathfrak q}^{*4}`$. The Tamagawa number $`c`$ and $`k`$ depend on the model over $`K_{\mathfrak q}`$, as $`E_D \cong E_{\lambda^4 D}`$, and the law takes them at $`D`$ itself with $`v_{\mathfrak q}(D) = n`$. ∎

quartic_root.py builds $`\Phi_D`$ at $`\mathfrak q`$ from the quartic symbols. They are bimultiplicative and trivial on $`1 + 32\mathcal O`$, so it finds them on three generators of $`(\mathcal O/32)^*`$ and at $`1 + i`$, by the product formula from the tame symbols at the odd primes. It computes the Gauss sum exactly in $`\mathbb Q(\zeta_{512})`$, checks $`\tau\bar\tau = 2^a`$, and takes $`c`$ and $`k`$ from Tate's algorithm in PARI, as qtwist.py does. The identity holds at all 2,048 triples $`(m, n, P \bmod 32)`$, with output in [proofs_root-numbers-quartic.txt](../results/proofs_root-numbers-quartic.txt). So (127) is proved. As a check of the conventions, $`\Phi_D`$ at $`\mathfrak q`$ agrees with the character of qtwist.py, $`i^{-x(\beta)}`$, at every unit mod 32, for $`D = u\pi^e`$ at seven primes.

The second form of (127) follows, as $`L(\psi_D, 1) = W\, \overline{L(\psi_D, 1)}`$ gives $`(L/\lvert L \rvert)^4 = W^2`$, and $`\lvert V_D \rvert^4 = \lvert D \rvert\, \lvert L/\Omega \rvert^4`$. The same holds for (130) with sixth powers.

## Sextic twists

Let $`K = \mathbb Q(\sqrt{-3})`$, $`\mathcal O = \mathbb Z[\omega]`$ with $`\omega = e^{\pi i/3}`$, $`s = \sqrt{-3} = 2\omega - 1`$, and $`D = u P`$ with $`u = \omega^k 2^a s^b`$ and $`P = \prod_j \pi_j^{e_j}`$, the $`\pi_j`$ distinct primary primes, $`\pi \equiv 2 \pmod 3`$, and $`1 \le e_j \le 5`$. A split $`\pi_j`$ has norm $`p_j \equiv 1 \pmod 6`$, and an inert one is $`q_j \equiv 5 \pmod 6`$. Let $`D_j = D/\pi_j^{e_j}`$.

**The character.** By Lemma E, $`\psi_0((\pi)) = -\overline{(4/\pi)_6}\,\pi`$ at primary $`\pi \nmid 6`$ is the character of $`y^2 = x^3 + 1`$, with $`\psi_0((\beta)) = \chi_0(\beta)\beta`$ and $`\chi_0`$ of conductor 6. So $`\psi_D = \psi_0 \cdot \overline{(D/\cdot)_6}`$, and as for quartic twists its idele class character is $`\Phi_D = \Phi_0 \kappa`$ with $`\kappa = \prod_v (D, \cdot)_v`$ sextic. Then $`W = i\, e_2\, e_s \prod_j e_{\pi_j}`$. At $`\pi_j`$, $`\Phi_0^u(\pi_j) = (\pi_j/\lvert \pi_j \rvert)\, \chi_0(\pi_j)`$ with $`\chi_0(\pi_j)^3 = -1`$, by Lemma E. On units $`\kappa = (\cdot/\pi_j)_6^{e_j}`$, and $`\kappa(\pi_j) = \overline{((-1)^{e_j} D_j/\pi_j)_6}`$.

**Lemma S.** $`e_{\pi_j}(\Phi_D)^3 = (\pi_j/\lvert \pi_j \rvert)^{e_j} R_j`$, with $`R_j = -(D_j/\pi_j)_2`$ at even $`e_j`$ and $`R_j = (D_j/\pi_j)_2\, \lambda_j`$ at odd $`e_j`$. Here $`\lambda_j = -(-\bar\pi_j/\pi_j)_2\, \iota_j`$ at split $`\pi_j`$, with $`\iota_j = 1`$ at $`p_j \equiv 1`$ and $`\iota_j = i`$ at $`p_j \equiv 3 \pmod 4`$, and $`\lambda_j = -(-1)^{(q_j+1)/2}`$ at inert $`\pi_j`$. With $`a = \mathrm{Tr}\, \pi_j`$, $`(-\bar\pi_j/\pi_j)_2`$ is $`-1`$ at $`p_j \equiv 3 \pmod 4`$, and at $`p_j \equiv 1 \pmod 4`$ it is $`(-1)^{(a-1)/2}`$ for odd $`a`$ and $`-(2/p_j)(-1)^{(A-1)/2}`$ for $`a = 2A`$. So $`\lambda_j`$ depends only on $`\pi_j`$ mod 8.

*Proof.* At split $`\pi = \pi_j`$ of norm $`p`$, let $`\chi = (\cdot/\pi)_6`$, $`\chi_3 = \chi^2`$ and $`\rho = \chi^3`$. As in Lemma P, $`\tau = \xi(-a)\, g(\chi^{-e})`$ with $`\xi = \chi^e`$, and $`\xi(-a)^3 = (-\bar\pi/\pi)_2^e`$. So

```math
e_{\pi}^3 = -\Bigl(\frac{\pi}{\lvert \pi \rvert}\Bigr)^3 \Bigl(\frac{(-1)^e D_j}{\pi}\Bigr)_2 \Bigl(\frac{-\bar\pi}{\pi}\Bigr)_2^e \Bigl(\frac{g(\chi^{-e})}{\sqrt p}\Bigr)^3 .
```

The proof of Lemma E gives $`J(\chi_3, \chi_3) = \pi`$, so $`g(\chi_3)^3 = p\pi`$ and $`g(\bar\chi_3)^3 = p\bar\pi`$. Gauss's sign [IR, Ch. 6 §4] gives $`g(\rho) = \iota_p \sqrt p`$, so $`g(\rho)^3 = (-1/p)\, \iota_p\, p^{3/2}`$. At $`e = 1`$, $`\chi^{-1} = \chi_3 \rho`$, and $`g(\chi_3) g(\rho) = J(\chi_3, \rho)\, g(\chi_3\rho)`$ with $`J(\chi_3, \rho) = \chi_3(4)\pi`$, by the identity in Lemma E. So $`g(\chi_3\rho)^3 = p\, g(\rho)^3/\pi^2`$. At $`e = 5`$ the same holds with $`\bar\pi`$. Altogether $`(g(\chi^{-e})/\sqrt p)^3 = (\pi/\lvert \pi \rvert)^{e-3} \gamma_e`$, with $`\gamma_e = 1`$ at even $`e`$ and $`(-1/p)\iota_p`$ at odd $`e`$. Collecting gives $`R_j`$.

At inert $`\pi_j = q`$, $`\chi_0(q) = -1`$, and as in Lemma P, $`\tau = q\, \xi^{-1}(s)`$, as $`s\,\mathbb F_q`$ is the kernel of the trace. Since $`-3`$ is not a square mod $`q`$, $`(s/q)_2 = (-3)^{(q^2-1)/4} = (-1)^{(q+1)/2}`$, and $`(-1/q)_2 = 1`$. So $`e_q^3 = -(D_j/q)_2 (-1)^{e(q+1)/2}`$.

For the last claim, $`(-\bar\pi/\pi)_2 = (-a/p)`$, with $`4p = a^2 + 3b^2`$ and $`a \equiv 1 \pmod 3`$. Write $`a = 2^t a'`$ with $`a'`$ odd. An odd prime dividing $`a'`$ does not divide $`b`$, and $`4p \equiv 3b^2`$ modulo it, so $`(p/\lvert a' \rvert) = (3/\lvert a' \rvert) = (\lvert a' \rvert/3)(-1)^{(\lvert a' \rvert - 1)/2}`$, with $`(\lvert a' \rvert/3) = \mathrm{sgn}(a')(-1)^t`$. Jacobi reciprocity then gives $`(a'/p) = (-1)^t`$ at $`p \equiv 3`$ and $`(a'/p) = (-1)^t (-1)^{(a'-1)/2}`$ at $`p \equiv 1 \pmod 4`$. If $`a = 2A`$ is even, then $`p = A^2 + 3B^2`$: at $`p \equiv 1 \pmod 4`$, $`A`$ is odd and $`t = 1`$; at $`p \equiv 3 \pmod 4`$, $`t = 2`$ where $`p \equiv 7`$ and $`t \ge 3`$ where $`p \equiv 3 \pmod 8`$. Collecting the factors $`(-1/p)`$ and $`(2/p)^t`$ gives the values stated. ∎

**Tamagawa numbers at $`\pi_j`$.** As $`v(\Delta) = 2e_j`$ and $`\pi_j \nmid 6`$, the Kodaira type at $`\pi_j`$ is II, IV, I$`_0^*`$, IV$`^*`$, II$`^*`$ for $`e_j = 1, \ldots, 5`$. By Tate's algorithm [Silverman, IV §9], $`c = 1`$ for II and II$`^*`$, $`c \mid 4`$ for I$`_0^*`$, and for IV and IV$`^*`$, $`c = 3`$ when $`D_j`$ is a square mod $`\pi_j`$ and $`c = 1`$ otherwise. So $`(-1)^{v_3(c_{\pi_j})}`$ is $`-(D_j/\pi_j)_2`$ at even $`e_j`$ and 1 at odd $`e_j`$.

**Proposition S.** Let $`H(x, y) = (x, y)_{2, 2}`$, the quadratic symbol at 2, and

```math
A(u, X) = i\, e_2(\Phi_D)^3\, e_s(\Phi_D)^3\, \overline{\omega^k i^b}\, (u, X)_{2, 2}\, (u, X)_{s, 2}\, (-1)^{v_3(c_2) + v_3(c_s) + v_s(u_s)}, \qquad \Lambda = \prod_{e_j \text{ odd}} \lambda_j \prod_{\substack{j \lt l \\ e_j, e_l \text{ odd}}} H(\pi_j, \pi_l),
```

with $`X`$ the class of $`P`$ mod 72 and $`u_s`$ the scaling to a minimal model at $`s`$. Then (130) holds at $`D`$ if and only if $`A(u, X)\, \Lambda = 1`$, and $`A`$ depends only on $`u`$ and $`X`$.

*Proof.* By Lemma S, $`W^3\, \bar D/\lvert D \rvert = -i\, e_2^3 e_s^3\, \overline{\omega^k i^b} \prod_j R_j`$, as $`u/\lvert u \rvert = \omega^k i^b`$. (130) says this is $`(-1)^{f_3} = -(-1)^{\sum_v v_3(c_v) + v_s(u_s)}`$, as $`2v_3(T)`$ is even. At even $`e_j`$ the factor $`-(D_j/\pi_j)_2`$ appears on both sides. At odd $`e_j`$, write $`(D_j/\pi_j)_2 = (u/\pi_j)_2 \prod_{l \ne j} (\pi_l/\pi_j)_2^{e_l}`$. As for quartic twists, the factors with even $`e_l`$ are 1, the pairs with odd $`e_l`$ give $`\prod_{v \in S} (\pi_l, \pi_j)_{v, 2} = H(\pi_l, \pi_j)`$, the symbol at $`s`$ being tame between units, and $`\prod_{e_j \text{ odd}} (u/\pi_j)_2 = (u, P)_{2, 2}\, (u, P)_{s, 2}`$.

By [Neukirch II (5.5)], $`1 + 8\mathcal O`$ consists of 6th powers at 2, and $`1 + 9\mathcal O`$ at $`s`$. So $`\Phi_D`$ at 2 and at $`s`$, $`c_2`$, $`c_s`$ and $`v_s(u_s)`$ depend on $`u`$ and on $`X`$. ∎

[sextic_root.py](root-numbers/sextic_root.py) computes $`A`$ at every $`(k, a, b)`$ and every $`X`$ in the group $`G`$ of the 864 classes mod 72 of products of primary primes. It builds $`\Phi_D`$ from sextic symbols: the quadratic part from PARI, and the cubic part from the tame formula at 2 and from the product formula at $`s`$. Their Gauss sums are exact in $`\mathbb Q(\zeta_{24})`$ and $`\mathbb Q(\zeta_{486})`$, with $`\tau\bar\tau`$ checked, and $`c_v`$ and $`u_s`$ come from Tate's algorithm in PARI. It checks

- $`A(u, 1) = 1`$ at all 216 units;
- $`A(u, X x^e)\, \lambda(x)\, H(X, x) = A(u, X)`$ at odd $`e`$ and $`A(u, X x^e) = A(u, X)`$ at even $`e`$, for all $`u`$, all $`X \in G`$, all $`e`$, and all 432 classes $`x`$ mod 72 of primary split primes and 12 of inert ones.

All 414,305,280 cases hold, with output in [proofs_root-numbers-sextic.txt](../results/proofs_root-numbers-sextic.txt). Without $`H`$, 321,926,400 hold, and without $`\lambda`$, 229,547,520.

These imply $`A(u, X)\Lambda = 1`$ at every $`D`$, by induction on the number of primes. Adding $`\pi`$ with exponent $`e`$ takes $`X`$ to $`X x^e`$. At odd $`e`$ it multiplies $`\Lambda`$ by $`\lambda(x) \prod_{e_j \text{ odd}} H(\pi_j, \pi) = \lambda(x)\, H(X, x)`$, as $`X`$ is the product of the odd-exponent $`\pi_j`$ times a square. At even $`e`$, $`\Lambda`$ is unchanged. So (130) is proved.

## Lean

- Neukirch II (5.5) for Proposition Q, that $`1 + 32\mathcal O`$ consists of fourth powers in $`\mathbb Z_2[i]`$, is proved in core Lean at every $`N`$ ([GaussHensel.lean](../lean/ThetaLaws/Congruences/GaussHensel.lean)): each $`u \equiv 1 \pmod{32}`$ in $`\mathbb Z[i]`$ has a $`z \equiv 1 \pmod 8`$ with $`z^4 \equiv u \pmod{2^N}`$, by a Hensel step that gains one bit of precision, an identity in any commutative ring. [QuarticElem.lean](../lean/ThetaLaws/Congruences/QuarticElem.lean) uses it for the classes mod 32 of the quartic symbol: a bimultiplicative pairing on elements that is locally constant depends on $`y`$ only mod 32. [QuarticElemJoin.lean](../lean/ThetaLaws/Congruences/QuarticElemJoin.lean) builds the class symbol of `law127_finite` from such a pairing and applies it. The pairing on elements, with PARI's values, stays a hypothesis.
