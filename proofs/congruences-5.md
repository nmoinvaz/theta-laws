# Proofs: the vanishing (V), and integrality at $`d`$ in (63)

This page continues [congruences.md](congruences.md) and [congruences-4.md](congruences-4.md), and keeps their setting and notation: Theorem C, Proposition P, Theorem C\*, Lemma E, Lemma W′ and Theorem I. Here $`d \ge 7`$, $`\pi_{\mathfrak p}`$ is the generator of $`\mathfrak p`$, $`\pi`$ the real number, $`\mathfrak C = (\sqrt{-d})`$, and $`v`$ the valuation of $`\mathfrak D`$ with $`v(p) = 1`$. The statements are on [cm.md](../docs/cm.md). The checks are [congruences/vanish63.py](congruences/vanish63.py) and [congruences/dpart.py](congruences/dpart.py), with output in [proofs_congruences-vanish63.txt](../results/proofs_congruences-vanish63.txt) and [proofs_congruences-dpart.txt](../results/proofs_congruences-dpart.txt).

| Law | Status | Rests on |
|---|---|---|
| (V) of congruences-4.md | proved, citing Hida–Tilouine, Betina–Hsieh and Katz | Theorem V |
| (63) where an Euler factor vanishes | proved, citing Hida–Tilouine, Betina–Hsieh, Tate and Katz | Theorem V, Theorem C\*, Proposition P; vanish63.py |
| $`\tilde N \in \mathbb Z`$ in (63), and so $`N \in \mathbb Z`$ | proved, citing Rubin, Serre–Tate, Silverman, Hida–Tilouine, Betina–Hsieh, Katz and Tate | Theorem I, Lemma L, Theorem V; integral.py, dpart.py, vanish63.py |
| (56) where $`p \mid U \ne 0`$ and $`v_p(Q_j) \lt 0`$ | empty: $`p \nmid U`$ wherever $`U \ne 0`$, by Lemma U of [congruences-4.md](congruences-4.md) | |

No law is false. vanish63.py checks (63) at all 51 cases $`(d, p, n)`$ with $`p \lt 3000`$ where an Euler factor vanishes, most of them beyond the double precision of laws/heegner10.py.

References, beyond those of congruences.md and congruences-4.md:

- [HT], H. Hida and J. Tilouine, Anti-cyclotomic Katz p-adic L-functions and congruence modules, Ann. Sci. ÉNS 26 (1993): Theorem II, p. 193, which allows ramified primes in $`\mathfrak C`$.
- [Katz76], 8.3.16, 8.3.17, 8.6.7, 8.7.1–8.7.3, 9.4.1–9.4.7, 9.4.32, 9.4.33, 10.4.6, 10.4.8 and 10.4.10.
- [AEC], II.2.11, II.4.2, III.4.10, III.8.6, IV.1 and VII.3.1.
- [ST], J.-P. Serre and J. Tate, Good reduction of abelian varieties, Ann. of Math. 88 (1968): §1 and the good reduction of Theorem I.

## Theorem V: the vanishing (V)

Let $`\mathcal M`$ be the measure of [HT, Theorem II] on $`G = \mathrm{Gal}(K(\mathfrak C p^\infty)/K)`$, with $`\Sigma = \{c\}`$, normalized as (4.13) of [BH] with $`\Omega_\infty = c_E`$ and $`\Omega_p`$ of Lemma H, as in Theorem C. Theorem C uses it for $`\varepsilon = \chi_E`$.

[BH] §4.3 builds its measure for $`\mathfrak C`$ prime to $`p\, d_{K/F}`$, which excludes $`\mathfrak C = (\sqrt{-d})`$. [HT, Theorem II] allows ramified primes in $`\mathfrak C`$, so it gives $`\mathcal M`$. Its formula is (4.13) up to the factor $`\lambda_{\mathfrak p}(-1) = \pm 1`$, which cancels in the uses of congruences.md and plays no role below. So the uses of (4.13) for (63) rest on [HT].

**Theorem V.** Let $`\eta`$ be a character of $`G`$ of finite order and conductor $`\mathfrak C \mathfrak p^f`$, $`f \ge 1`$, with $`\eta(\bar{\mathfrak p}) = 1`$. Then $`\int_G \hat\eta\, d\mathcal M = 0`$.

This is (V). In Theorem C\* for $`\varepsilon = \chi_E`$, the characters at the zeros $`\xi - 1`$ of $`F`$ are such $`\eta`$, with $`\eta(\bar{\mathfrak p}) = \zeta\xi^c = 1`$. Their tame part at $`\mathfrak p`$ is $`\theta = \omega^{s-1}`$, nontrivial as $`2 \le s = e(p-1)/n \lt p - 1`$, so $`f \ge 1`$.

*Proof.* **The family.** Let $`w_n = (p-1)p^n`$ and $`\lambda_n((\beta)) = \eta((\beta))\, \bar\beta^{-w_n}`$, well defined as $`w_n`$ is even. It has weight $`w_n \Sigma`$ and conductor $`\mathfrak C \mathfrak p^f`$, like $`\lambda_A`$ of Theorem C. Its avatar is $`\hat\eta`$ times $`x^{-w_n}`$, with $`x`$ the component of the idele at a prime above $`p`$, a unit of $`\mathbb Z_p`$ on the support, and $`x^{w_n} \in 1 + p^{n+1}\mathbb Z_p`$. So $`\hat\lambda_n \to \hat\eta`$ uniformly, and

```math
\int_G \hat\lambda_n\, d\mathcal M \to \int_G \hat\eta\, d\mathcal M .
```

**Hida–Tilouine.** As in the proof of Theorem C\*, (4.13) gives

```math
\int_G \hat\lambda_n\, d\mathcal M = \kappa\, \Omega_p^{w_n} (-1)^{w_n} (w_n - 1)!\; \frac{\lambda_{n,\mathfrak p}(2\vartheta)}{\varepsilon(0, \lambda_{n,\mathfrak p})}\, F_n\, \frac{L_{\mathrm{fin}}(0, \lambda_n)}{c_E^{w_n}}, \qquad F_n = 1 - \lambda_n(\bar{\mathfrak p}),
```

with $`\kappa \ne 0`$ not depending on $`n`$. The factor $`\prod_{\mathfrak l \mid \mathfrak C}(1 - \lambda_n(\mathfrak l))`$ of [HT] is 1, as $`\lambda_n`$ is ramified at $`\sqrt{-d}`$. As there, $`v(\varepsilon(0, \lambda_{n,\mathfrak p})^{-1}) = f w_n - v(\mathcal G)`$, with $`\mathcal G`$ a Gauss sum of $`\eta`$ on the units at $`\mathfrak p`$.

**Katz.** Take [Katz76, §9.4] with $`M = \mathcal O`$, the embedding $`i_p`$, and $`(E_M, \omega) = (E, \omega_E)`$. Katz's $`\mathfrak p`$ is the prime that $`i_p`$ induces, our $`\bar{\mathfrak p}`$, and his $`\lambda`$ generates it [8.7.3], so $`v(i_p\lambda) = 1`$. His periods are $`\Omega = \pm c_E`$ [8.3.17, 8.6.7] and $`c \in \mathfrak D^\times`$ [8.3.16]. By 9.4.4, $`\nu(\mathcal O)`$ is a measure on $`\mathcal O \otimes \hat{\mathbb Z}`$, supported on $`(\mathcal O \otimes \mathbb Z_p)^\times \times \hat{\mathcal O}_{\mathrm{not}\, p}`$.

As $`\bar m \equiv m \pmod{\sqrt{-d}}`$ for $`m \in \mathcal O`$, $`\eta((\bar m)) = \epsilon(m)\, g(m)`$ for $`m`$ prime to $`\mathfrak C \bar{\mathfrak p}`$, by the Chinese remainder theorem on $`\mathcal O/\mathfrak C \bar{\mathfrak p}^f`$. Here $`\epsilon`$ is a character of $`\mathbb Z_p^\times`$ of exact conductor $`p^f`$, evaluated at $`i_p(m)`$, as $`i_p`$ induces $`\bar{\mathfrak p}`$, and $`g`$ a character of $`(\mathcal O/\sqrt{-d})^\times`$. Both are extended by zero. So $`g`$ has the prime-to-$`p`$ conductor $`N_0 = d`$ and transforms by $`\rho = g`$, as 9.4.5 and 10.4.8 ask. By 9.4.32 and 9.4.33, the conjugate $`\lambda_n \circ c`$, of type $`(a, b) = (-w_n, 0)`$, is interpolated by

```math
\nu_n = \int \epsilon^{-1}(m)\, m^{w_n - 1}\, g(m)\, d\nu(\mathcal O) ,
```

and 9.4.7, Case II with $`\varepsilon_1 = \epsilon^{-1}`$, $`\varepsilon_2 = 1`$, $`k = w_n - 1`$ and $`l = 0`$, gives

```math
\nu_n = c^{w_n}\, \frac{\mathcal G_K\, \lambda^{f w_n}}{\epsilon^{-1}(\langle\lambda^f\rangle)\, g(\lambda^f)}\; \frac{(-1)^{w_n} (w_n - 1)!}{\Omega^{w_n}}\, \Bigl(1 - \frac{g(\bar\lambda)\, \epsilon(\langle\lambda\rangle)}{\bar\lambda^{w_n}}\Bigr) \sum_{m \in \mathcal O,\ \lambda \nmid m} \frac{g(m)\, \epsilon(m)}{m^{w_n}} ,
```

with $`\mathcal G_K = g(\zeta_f, \epsilon^{-1})`$ his Gauss sum. Here $`\langle\lambda\rangle = i_p(\bar\lambda)`$ [8.7.3], so the factor in parentheses is $`1 - \lambda_n \circ c((\bar\lambda)) = 1 - \lambda_n((\lambda)) = F_n`$. The sum is $`2 L_{\mathrm{fin}}(0, \lambda_n \circ c) = 2 L_{\mathrm{fin}}(0, \lambda_n)`$.

**The ratio.** So $`\int_G \hat\lambda_n\, d\mathcal M = R_n \nu_n`$ for every $`n`$, with

```math
R_n = \frac{\kappa}{2}\, \Bigl(\frac{\Omega_p}{c}\Bigr)^{w_n} \Bigl(\frac{\Omega}{c_E}\Bigr)^{w_n} \frac{\lambda_{n,\mathfrak p}(2\vartheta)\, \epsilon^{-1}(\langle\lambda^f\rangle)\, g(\lambda^f)}{\varepsilon(0, \lambda_{n,\mathfrak p})\, \mathcal G_K\, \lambda^{f w_n}} .
```

$`\Omega_p`$ and $`c`$ are units, $`\Omega/c_E = \pm 1`$, and the values of $`\lambda_{n,\mathfrak p}`$, $`\epsilon`$ and $`g`$ are roots of unity. So $`v(R_n) = f w_n - v(\mathcal G) - v(\mathcal G_K) - f w_n`$, which does not depend on $`n`$. This holds also where $`L_{\mathrm{fin}}(0, \lambda_n) = 0`$.

**The limit.** On the support, $`\epsilon^{-1}(m)\, m^{w_n-1} g(m) \to \epsilon^{-1}(m)\, m^{-1} g(m)`$ uniformly, so $`\nu_n \to \mathcal L_\nu(\epsilon^{-1}/x, g)(\mathcal O)`$ in Katz's notation (10.4.6). By 10.4.8 and 10.4.10, Case II with $`\varepsilon_1 = \epsilon^{-1}`$ of exact conductor $`p^f`$ and $`\varepsilon_2`$ trivial, that value is a finite sum of $`p`$-adic logarithms times

```math
1 - \frac{\rho(\bar\lambda)}{\varepsilon_1(\bar\lambda)} = 1 - g(\bar\lambda)\, \epsilon(\bar\lambda) = 1 - \eta((\lambda)) = 1 - \eta(\bar{\mathfrak p}) = 0 .
```

So $`\nu_n \to 0`$, and $`\lvert \int_G \hat\lambda_n\, d\mathcal M \rvert = \lvert R_n \rvert\, \lvert \nu_n \rvert \to 0`$. With the first display, $`\int_G \hat\eta\, d\mathcal M = 0`$. ∎

The same argument at $`N_0 = 1`$ is the route of Theorem C\* through [Gross], which takes 10.4.9–10.4.12 at conductors dividing $`p^\infty`$. Here only the factor of 10.4.10 is used, not the value of its sum.

**Consequences.**

- **(63) at vanishing factors.** Theorem C\* holds for $`\varepsilon = \chi_E`$: its claim $`\nu(\xi - 1) = 0`$ is Theorem V, and the rest of its proof is unchanged. So (†) of Proposition P holds for even $`\chi`$ without condition on the Euler factors, and the proof of (63) in congruences.md carries over.
- **$`p`$-integrality in (63).** Part 3 of Theorem I now holds at every split $`p`$: where $`F(T_1)`$ is not a unit, $`-\Omega_p \lambda_{e,\mathfrak p}(2\vartheta)\, \varepsilon(0, \lambda_{e,\mathfrak p})^{-1} L(\varphi_e, 1)/c_E = L^*(T_1) \in \mathfrak D`$, as $`F(T_1) \ne 0`$.
- vanish63.py lists the 51 cases $`(d, p, n)`$ of (63) with $`p \lt 3000`$ and an Euler factor $`\equiv 0 \pmod p`$. They are those of trivial.py. At each it computes $`L(\varphi_e, 1)`$ by Lemma E with PARI, at the precision $`\lvert \tilde N \rvert`$ needs, and checks it against laws/heegner10.py. $`\tilde N`$ is an integer and $`\tilde N \equiv R \pmod{\mathfrak p}`$ at all 51. heegner10.py itself resolves 16 of them, with the same result.

## Lemma L: the $`\sqrt{-d}`$-part

In (63), $`\bar{\mathfrak f} = \mathfrak C \bar{\mathfrak p}`$ and $`P = c_E/(\sqrt{-d}\, \bar\pi_{\mathfrak p})`$ has order $`dp`$. Let $`P_d`$ and $`P_p`$ be its parts of order $`d`$ and $`p`$, so $`P_d`$ generates $`E[\sqrt{-d}]`$ and $`tP = t P_d + t P_p`$ for $`t \in \mathbb Z`$.

**Lemma L.** For $`t_d \in \mathbb F_d^\times`$ and $`t_p \in \mathbb F_p^\times`$,

```math
Y_e = \frac12 \sum_{t_d,\, t_p} \chi_E(t_d)\, \chi^e(t_p)\, A(t_d P_d,\, t_p P_p),
```

and $`v_d(Y_e) \ge 1/2`$, with $`v_d(d) = 1`$.

*Proof.* **The formula.** $`\mathcal O/\bar{\mathfrak f} \cong \mathbb Z/dp`$, so the $`t`$ of Lemma E are integers, and $`\xi'_e(t) = \chi_E(t)\chi^e(t)`$. As in Lemma E, $`E_1(u + v) = E_1(u) + E_1(v) + A(u, v)`$. With $`u = t_d P_d`$ and $`v = t_p P_p`$, the term $`E_1(t_d P_d)`$ sums to zero against $`\sum_{t_p} \chi^e(t_p) = 0`$, and $`E_1(t_p P_p)`$ against $`\sum_{t_d} \chi_E(t_d) = 0`$.

**The good model.** Let $`L`$ be a finite extension of $`K_{\mathfrak C}`$ containing the coordinates of $`E[dp]`$, over which $`E`$ has good reduction [ST], with a model of differential $`\omega' = \mu\, \omega_E`$, $`v_d(\mu) = 1/4`$, as in Theorem I. By Lemma E, $`A = \mu(\lambda' + a'_1/2)`$, and the terms $`a'_1/2`$ sum to zero. So

```math
2 Y_e = \mu \sum_{t_p} \chi^e(t_p)\, S(t_p\, P_p), \qquad S(Q) = \sum_{t_d \in \mathbb F_d^\times} \chi_E(t_d)\, \lambda'(t_d P_d, Q) ,
```

and it is enough that $`v_d(S(Q)) \ge 1/4`$ for each $`Q = t_p P_p`$.

**$`E[\sqrt{-d}]`$ in the formal group.** Let $`\alpha = \sqrt{-d} \in \mathrm{End}(E)`$. It extends to the good model by the Néron mapping property [ST, §1], and acts on $`\omega'`$ by $`\pm\sqrt{-d}`$, which is not a unit. So its reduction $`\tilde\alpha`$ is inseparable [AEC, II.4.2]. Reduction is injective on $`E[\ell^\infty]`$ for a prime $`\ell \ne d`$ [AEC, VII.3.1], so $`\deg\tilde\alpha = \deg\alpha = d`$ by [AEC, III.8.6]. As $`d`$ is the residue characteristic, $`\tilde\alpha`$ is purely inseparable and $`\tilde E[\tilde\alpha] = 0`$ [AEC, II.2.11, III.4.10]. So all of $`E[\alpha]`$ lies in the formal group $`\hat E`$ over $`\mathcal O_L`$. The power series $`[\alpha](z)`$ then has exactly $`d`$ zeros in the open disc, all simple, as they are a group and $`[\alpha]'(0) \ne 0`$. So its Weierstrass degree is $`d`$.

**The Teichmüller coordinate.** Let $`\mu_{d-1} \subset \mathbb Z_d^\times`$ act on $`\hat E`$ by the $`\mathbb Z_d`$-module structure, so $`[\zeta](z) = \zeta z + O(z^2)`$, and let $`w = \frac{1}{d-1} \sum_\zeta \zeta^{-1} [\zeta](z) \in z + z^2 \mathcal O_L[[z]]`$. Then $`w([\zeta]R) = \zeta\, w(R)`$. As $`[\alpha]`$ commutes with each $`[\zeta]`$, in $`w`$ it is $`\sum a_i w^i`$ with $`a_i = 0`$ unless $`i \equiv 1 \pmod{d-1}`$. $`v_d(a_1) = 1/2`$ and $`a_d`$ is a unit, so the Newton polygon gives $`v_d(w(R)) = 1/(2(d-1))`$ for every $`R \ne 0`$ in $`E[\alpha]`$.

**The sum.** The proof uses only that $`Q \ne O`$ has order prime to $`d`$, as $`t_p P_p`$ does. So $`Q`$ reduces to a point $`\ne \tilde O`$ with integral coordinates [AEC, VII.3.1]. For $`R \in \hat E`$, the expansions of $`x'`$ and $`y'`$ [AEC, IV.1] give $`x'(R) - x'(Q) = z^{-2} U(z)`$ and $`y'(R) - y'(Q) = -z^{-3} V(z)`$ with $`U, V \in \mathcal O_L[[z]]`$ and $`U(0) = V(0) = 1`$. So $`\lambda'(R, Q) = \sum_{k \ge -1} g_k\, w(R)^k`$ with $`g_k \in \mathcal O_L`$. Now $`t_d P_d = [\tau(t_d)] P_d`$, with $`\tau`$ the Teichmüller character of $`\mathbb F_d^\times`$, as $`t_d - \tau(t_d) \in d\mathbb Z_d`$ kills $`P_d`$, and $`\chi_E = \tau^{(d-1)/2}`$. With $`w_0 = w(P_d)`$,

```math
S(Q) = \sum_{k \ge -1} g_k\, w_0^k \sum_{\zeta \in \mu_{d-1}} \zeta^{(d-1)/2 + k} = (d - 1) \sum_{k \equiv (d-1)/2 \ (d-1)} g_k\, w_0^k .
```

For $`d \ge 7`$, $`k = -1`$ is not $`\equiv (d-1)/2`$, so every surviving $`k`$ is at least $`(d-1)/2`$, and $`v_d(S(Q)) \ge \frac{d-1}{2} \cdot \frac{1}{2(d-1)} = \frac14`$. ∎

Slope by slope, the bound is only $`v_d(\lambda') \ge -1/(2(d-1))`$: the quadratic character removes the pole and every power of $`w_0`$ below $`(d-1)/2`$.

dpart.py checks the formula against $`L(\varphi_e, 1)`$ of laws/heegner10.py at the four (63) cases of integral.py, to $`5 \cdot 10^{-14}`$. It also checks the bound at all six fields, with $`Q`$ of order 2 and 3. In the minimal model the slope sum is $`\mu S(Q)`$, as the change of model takes $`\lambda`$ to $`\mu\lambda'`$ plus a constant and $`\sum_{t_d} \chi_E(t_d) = 0`$, so its valuation is at least $`1/2`$. The product of its squares over the nonzero $`Q`$ of one order is rational, and its $`d`$-adic valuation is at least the number of $`Q`$ at all twelve. It equals it at order 3 in five fields and at order 2 at $`d = 7`$, so the bound is sharp. The slope-by-slope bound gives less than half of it. Without $`\chi_E`$ the product has $`v_d = 0`$ at $`d = 7`$.

**Theorem I′.** $`\tilde N \in \mathbb Z`$ in (63), and so $`N \in \mathbb Z`$.

*Proof.* Here $`f = \varphi(n)`$, as in Theorem I. By Theorem I, $`\tilde N \in \mathbb Q`$ and is $`\ell`$-integral at $`\ell \nmid dp`$. By the second consequence of Theorem V, it is $`p`$-integral. At $`d`$, $`\tilde N = \pm 2^f (-d)^{-f/2}\, \bar\pi_{\mathfrak p}^{-f/2} \prod_e Y_e`$ over the $`f`$ values of $`e`$, and Lemma L gives $`v_d(\prod_e Y_e) \ge f/2`$. So $`v_d(\tilde N) \ge 0`$. As $`N = \lvert \tilde N \rvert`$, $`N \in \mathbb Z`$ too. ∎

In Lean, [IntegralAtEveryPrime.lean](../lean/ThetaLaws/Integrality/IntegralAtEveryPrime.lean) proves the last step and joins it to the three cases. If $`\tilde N \cdot \mathrm{den} = \mathrm{num}`$ with $`\gcd(\mathrm{num}, \mathrm{den}) = 1`$ and $`\tilde N`$ is $`\ell`$-integral at every prime $`\ell`$, then $`\mathrm{den} = 1`$: a prime $`\ell \mid \mathrm{den}`$ gives $`v_\ell(\tilde N) = -v_\ell(\mathrm{den}) \lt 0`$, since $`v_\ell(\mathrm{num}) = 0`$. The three cases are `at_d_full`, `at_p` and `at_good_E`. The rationality of $`\tilde N`$ enters as a hypothesis.
