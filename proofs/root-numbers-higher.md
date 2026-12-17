# Proofs: root numbers of the quartic and sextic twists

The statements are on [cm5.md](../docs/cm5.md). The method is that of [root-numbers.md](root-numbers.md): the root number is a product of Tate's local constants, the constants at the primes of $`D`$ are evaluated by Jacobi sums, and what is left is a finite check at the primes over 2 and 3.

| Law | Status | Rests on |
|---|---|---|
| (127) | proved, citing Tate, Neukirch and Ireland–Rosen | Lemmas J and P and Proposition Q below; [quartic_root.py](root-numbers/quartic_root.py) at all 2,048 classes of $`D`$ at $`1 + i`$ |
| (130) | no route found: see the last section | |

References are those of [root-numbers.md](root-numbers.md): [Tate], [Neukirch] and [IR]. Here $`(x, y)_v`$ is the Hilbert symbol of [Neukirch, V §3] for the 4th or 6th roots of unity, with the tame formula (3.4), and the product formula VI (8.1). For a prime $`\mathfrak p \nmid n`$, $`(x/\mathfrak p)_n \in \mu_n`$ is the power residue symbol, $`(x/\mathfrak p)_n \equiv x^{(N\mathfrak p - 1)/n} \pmod{\mathfrak p}`$, and $`(x/\mathfrak p)_2`$ is its power $`n/2`$.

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
