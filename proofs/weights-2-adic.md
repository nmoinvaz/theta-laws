# Proofs: congruences between weights at p = 2

The statements are on [cm7.md](../docs/cm7.md) and [cm8.md](../docs/cm8.md), and the notation is on [notation.md](../docs/notation.md). This page extends [weights-p-adic.md](weights-p-adic.md) to $`p = 2`$ at $`d = 7`$, where 2 splits. The finite checks are [weights-2-adic/units.py](weights-2-adic/units.py) and [weights-2-adic/pairs.py](weights-2-adic/pairs.py), with output in [proofs_weights-2-adic.txt](../results/proofs_weights-2-adic.txt).

| Law | Status | Rests on |
|---|---|---|
| (137), the floors at $`j \ge 1`$ and the congruence | proved, citing Hida–Tilouine and Burungale–Flach | Theorem 1 below; the floor at $`j = 0`$ is (123) of [two-adic.md](two-adic.md) |
| (137), "each $`F_j`$ is reached in every class" | checked | an existence claim; see the remark after Theorem 1 |
| (134) | proved, citing Hida–Tilouine | (137) at $`(j, j') = (1, 2)`$ |
| (135) | proved, citing Hida–Tilouine and Burungale–Flach | (137) at $`(j, j') = (0, 1)`$; the link to $`\mathrm{Sel}_2`$ is (123) |

The one input not checked line by line here is that Theorem 5.1 and Theorem II of Hida–Tilouine hold at $`p = 2`$. They state no condition on $`p`$ beyond (0.1), that $`p`$ splits; only their Theorem I and the conjecture after it ask $`p > 2`$. The representability of their moduli problems needs $`p^\alpha \ge 4`$ or an auxiliary level $`M \ge 4`$, which they assume tacitly and which holds along the tower at $`p = 2`$. Section 5 below checks a consequence of Theorem 1 that is stronger than (137) against the data, as evidence that nothing breaks at 2.

## 1. Setting

Let $`K = \mathbb Q(\sqrt{-7})`$, $`\mathcal O = \mathbb Z[z_7]`$, $`2 = z_7 \bar z_7`$, $`\mathcal O^\times = \{\pm 1\}`$. Fix $`\mathfrak n = \mathfrak p_1 \cdots \mathfrak p_k`$, $`u`$ and the parity of $`k_3`$ as in (123), and for $`j \ge 0`$ let

```math
\lambda_{u,j} = \varphi_u^{(j)} N^{-(j+1)}, \qquad \lambda_{u,j}((\beta)) = \zeta(\beta)\, \beta^j \bar\beta^{-(j+1)}, \qquad \zeta = \varepsilon\, (\cdot/\mathfrak n),
```

with $`\zeta`$ a character of $`(\mathcal O/\mathfrak f\mathfrak n)^\times`$ with values $`\pm 1`$. In the convention of Hida–Tilouine (0.3), with the CM type $`\Sigma = \{c\}`$, its infinity type is $`m_0\Sigma + d(1 - c)`$ with $`m_0 = 1`$ and $`d = j`$, as in Step 1 of [weights-p-adic.md](weights-p-adic.md).

The conductor of $`\lambda_{u,j}`$ does not depend on $`j`$. Its odd part is $`\mathfrak c = \mathfrak n \sqrt{-7}^{\,e}`$, with $`e`$ of (134):

- $`(\cdot/\mathfrak n)`$ is ramified exactly at the $`\mathfrak p_i`$.
- By Lemma 1 of [two-adic.md](two-adic.md), the component of $`\varepsilon_u`$ at a place $`v \mid 14`$ is $`\beta \mapsto (u, \beta)_v`$. At $`\sqrt{-7}`$ that is $`(\beta/\sqrt{-7})^{v(u)}`$, so the component of $`\varepsilon`$ there is $`(\beta/\sqrt{-7})^{v(u) + [k_3 \text{ even}]}`$. It is ramified exactly where $`v_{\sqrt{-7}}(u) + [k_3 \text{ odd}] = v_{\sqrt{-7}}(D)`$ is even, that is where $`e = 1`$.
- At $`v \mid 2`$ the component is $`(u, \cdot)_v`$, ramified exactly where $`K_v(\sqrt u)/K_v`$ is. Let $`g`$ be the number of $`v \mid 2`$ where it is not: these are the good primes $`\mathfrak q`$ of (137). [units.py](weights-2-adic/units.py) lists them.

Let $`S`$ be the set of the $`\mathfrak p_i`$ and, where $`e = 1`$, $`\sqrt{-7}`$. So $`\lvert S \rvert = k + e`$.

Fix $`i_2: \bar{\mathbb Q} \to \bar{\mathbb Q}_2`$ inducing $`z_7`$. Then $`\mathfrak P = \bar z_7`$ is the prime of Hida–Tilouine's $`\Sigma`$, and $`\mathfrak P^c = z_7`$. Let $`\mathfrak D`$ be the completion of the integers of the maximal unramified extension of $`\mathbb Q_2`$, and $`v`$ the valuation with $`v(2) = 1`$. All congruences below are in $`\mathfrak D`$ through $`i_2`$. The $`X_j`$ are real algebraic numbers (Lemma 3), integers at every $`\mathfrak n`$ computed; for integers $`v`$ is $`v_2`$.

Let $`\psi`$ be the Hecke character $`\psi((\beta)) = \varepsilon_{-1}(\beta)\, \beta/\bar\beta`$. It is well defined, as $`\varepsilon_{-1}(-1) = 1`$, and has conductor dividing 4. Since $`\varepsilon_{-u} = \varepsilon_{-1}\varepsilon_u`$ (both are even and agree at every split prime),

```math
\lambda_{-u, j+1} = \lambda_{u,j}\, \psi, \qquad \lambda_{(-1)^n u,\, j+n} = \lambda_{u,j}\, \psi^n .
```

So $`u'`$ of (137) is the unit that the twist by $`\psi^{j'-j}`$ produces.

**Lemma 0.** The $`2`$-adic avatar $`\hat\psi`$ takes values in $`1 + 4\mathbb Z_2`$.

*Proof.* At $`v \mid 2`$, $`(-1, x)_2 = \chi_{-4}(x)`$ on $`\mathbb Z_2^\times`$, and at $`\sqrt{-7}`$ the symbol of two units is 1. So $`\varepsilon_{-1}(\beta) = \chi_{-4}(i_{z_7}(\beta))\chi_{-4}(i_{\bar z_7}(\beta)) = \chi_{-4}(N\beta)`$ for $`\beta`$ prime to 14. In $`\mathbb Z_2`$, $`\beta^2 \equiv 1 \pmod 8`$, so $`\beta/\bar\beta = \beta^2/N\beta \equiv N\beta^{-1}`$, and $`\chi_{-4}(N)N^{-1} \equiv 1 \pmod 4`$ for odd $`N`$. So $`\hat\psi \equiv 1 \pmod 4`$ at every Frobenius prime to 14, hence everywhere by continuity and density. ∎

## 2. The Katz measure at p = 2

We cite [Hida–Tilouine, Anti-cyclotomic Katz p-adic L-functions and congruence modules, Ann. Sci. ÉNS 26 (1993)](https://www.numdam.org/article/ASENS_1993_4_26_2_189_0.pdf), Theorem 5.1, formula (5.6a), and the functional equation of Theorem II.

**Theorem A.** For every ideal $`\mathfrak c'`$ of $`\mathcal O`$ prime to 2 there is a $`\mathfrak D`$-valued measure $`\mu_{\mathfrak c'}`$ on $`G(\mathfrak c') = \mathrm{Gal}(K(\mathfrak c' 2^\infty)/K)`$ such that for every Hecke character $`\lambda`$ of conductor dividing $`\mathfrak c' 2^\infty`$ and infinity type $`\Sigma + j(1 - c)`$, $`j \ge 0`$,

```math
\int \hat\lambda\, d\mu_{\mathfrak c'} = -\,\Omega_p^{2j+1}\, W_p(\lambda)\, \frac{\pi^j\, j!}{\mathrm{Im}(\delta)^j\, \Omega_\infty^{2j+1}} \prod_{\mathfrak l \mid \mathfrak c'} (1 - \lambda(\mathfrak l))\; (1 - \lambda(\mathfrak P^c))(1 - \lambda^*(\mathfrak P^c))\; L(0, \lambda),
```

with $`\lambda(\mathfrak l) = 0`$ where $`\lambda`$ is ramified, $`\lambda^*(\mathfrak a) = \lambda(\bar{\mathfrak a})^{-1} N\mathfrak a^{-1}`$, and $`W_p(\lambda) = N(\mathfrak P^{-a})\, G(2\delta; \lambda_{\mathfrak P})`$, $`a`$ the exponent of $`\mathfrak P`$ in the conductor. Where the conductor of $`\lambda`$ is divisible by every prime of $`\mathfrak c'`$,

```math
\int_{G(\mathfrak c')} \hat\lambda\, d\mu_{\mathfrak c'} = W'(\lambda) \int_{G(\bar{\mathfrak c}')} \hat\lambda^*\, d\mu_{\bar{\mathfrak c}'} .
```

The hypotheses, and the reductions of the constants, are those of Step 2 of [weights-p-adic.md](weights-p-adic.md):

- (0.1): 2 splits in $`K`$. (0.2): $`\Sigma = \{c\}`$ is a $`2`$-adic CM type.
- (4.3): $`\mathfrak F`$ the product of the $`\mathfrak p_i \mid \mathfrak c'`$, $`\mathfrak F_c = \mathcal O`$, $`\mathfrak I`$ the power of $`\sqrt{-7}`$. As the $`p_i`$ are distinct, $`\mathfrak F + \bar{\mathfrak F} = \mathcal O`$.
- (0.9): $`\delta = \sqrt{-7}/2`$, $`\mathrm{Im}(\delta) = \sqrt 7/2`$, and the pairing takes $`(1, z_7)`$ to $`\pm 1`$, so the polarization ideal is 1. Hence the factor $`\mathfrak N(\mathfrak c)^{-1}\lambda(\mathfrak c^{-1})`$ of the functional equation is 1.
- $`(\mathcal O^\times : \mathbb Z^\times) = 1`$, $`\Gamma(m_0 + d) = j!`$, $`(-1)^{m_0} = -1`$.

Theorem 5.1 has no condition (i) of Theorem II: (5.6a) holds for every $`\lambda`$ of conductor dividing $`\mathfrak c' 2^\infty`$, ramified or not at the primes of $`\mathfrak c'`$. That is what Lemma 1 uses.

The periods are those of Step 3 and Lemma H of weights-p-adic.md, with $`E`$ = 49a1, which has good ordinary reduction at 2: $`\Omega_\infty = c_E`$, $`\Omega_p = \omega_E/\omega_{\mathrm{can}} \in \mathfrak D^\times`$, $`r = \pi\lvert\eta(z_7)\rvert^2/\lvert c_E \rvert`$ with $`r^4 = 7/16`$, and $`\zeta_E = c_E/\lvert c_E \rvert`$ a root of unity. They do not depend on $`\mathfrak c'`$.

**Lemma 1 (two moduli).** If $`\mathfrak c'' \mid \mathfrak c'`$, both squarefree and prime to 2, and $`\lambda`$ has conductor dividing $`\mathfrak c'' 2^\infty`$, then

```math
\int \hat\lambda\, d\mu_{\mathfrak c'} = \prod_{\mathfrak l \mid \mathfrak c',\ \mathfrak l \nmid \mathfrak c''} (1 - \lambda(\mathfrak l)) \int \hat\lambda\, d\mu_{\mathfrak c''} .
```

*Proof.* Theorem A for both; every other factor is the same. ∎

## 3. Floors and congruences of the measure

**Lemma 2.** Let $`\lambda`$ have infinity type $`\Sigma + j(1 - c)`$, finite part with values $`\pm 1`$, and conductor $`\mathfrak c_S 2^a`$ with $`\mathfrak c_S = \prod_{t \in S} t`$ for a finite set $`S`$ of odd primes. Let $`Y(\lambda) = \int \hat\lambda\, d\mu_{\mathfrak c_S}`$. Then

```math
\text{(a)}\quad v(Y(\lambda)) \ge \lvert S \rvert, \qquad \text{(b)}\quad v\bigl(Y(\lambda\psi^n) - Y(\lambda)\bigr) \ge \lvert S \rvert + v_2(n) + 1 \quad (n \ge 1).
```

*Proof.* Induction on $`\lvert S \rvert`$. At $`S = \emptyset`$, (a) is the integrality of $`\mu_{(1)}`$, and (b) holds with $`v_2(n) + 2`$, as $`\hat\psi^n - 1 \in 2^{v_2(n) + 2}\mathfrak D`$ pointwise by Lemma 0.

For $`t \in S`$ let $`\eta_t`$ be a quadratic character of the ray class group mod $`4t`$ whose restriction to $`(\mathcal O/t)^\times`$ is that of $`\lambda`$. It exists: on $`(\mathcal O/t)^\times \times (\mathcal O/4)^\times`$ take $`\lambda_t \otimes \chi'`$ with $`\chi'`$ trivial if $`\lambda_t(-1) = 1`$ and $`\chi_{-4}`$ on the $`z_7`$ factor otherwise; it is trivial on $`\mathcal O^\times = \{\pm 1\}`$. For $`T \subseteq S`$ let $`\lambda_T = \lambda \prod_{t \notin T} \eta_t`$. It has the same infinity type, finite part with values $`\pm 1`$, and odd conductor $`\mathfrak c_T`$. At $`t \notin T`$, $`\lambda_T(t) = \pm\pi_t^j \bar\pi_t^{-(j+1)}`$ with $`t = (\pi_t)`$, a unit of $`\mathbb Z_2`$, so $`v(1 - \lambda_T(t)) \ge 1`$.

As $`1 - \hat\eta_t \in \{0, 2\}`$ and $`\mu_{\mathfrak c_S}`$ is $`\mathfrak D`$-valued,

```math
\sum_{T \subseteq S} (-1)^{\lvert T \rvert} \int \hat\lambda_T\, d\mu_{\mathfrak c_S} = \int \hat\lambda_\emptyset \prod_{t \in S} (1 - \hat\eta_t)\, d\mu_{\mathfrak c_S} \in 2^{\lvert S \rvert}\mathfrak D,
```

with $`\lambda_\emptyset = \lambda\prod_t \eta_t`$ and $`\lambda_S = \lambda`$. By Lemma 1 the term at $`T`$ is $`\prod_{t \notin T}(1 - \lambda_T(t))\, Y(\lambda_T)`$, of valuation at least $`\lvert S \setminus T \rvert + \lvert T \rvert`$ by induction for $`T \ne S`$. This gives (a).

For (b) apply the same to $`\hat\lambda_\emptyset(\hat\psi^n - 1)\prod_t(1 - \hat\eta_t)`$, which lies in $`2^{\lvert S \rvert + v_2(n) + 2}\mathfrak D`$. With $`a_t = 1 - \lambda_T(t)`$ and $`a'_t = 1 - \lambda_T(t)\psi(t)^n`$, the term at $`T \ne S`$ is

```math
\prod_{t \notin T} a'_t \cdot \bigl(Y(\lambda_T\psi^n) - Y(\lambda_T)\bigr) + \Bigl(\prod_{t \notin T} a'_t - \prod_{t \notin T} a_t\Bigr) Y(\lambda_T).
```

Each $`a_t`$, $`a'_t`$ has valuation at least 1 and $`a'_t - a_t = \lambda_T(t)(1 - \psi(t)^n)`$ at least $`v_2(n) + 2`$, so the difference of products has valuation at least $`\lvert S \setminus T \rvert + v_2(n) + 1`$. With (a) and (b) for $`T`$, both parts have valuation at least $`\lvert S \rvert + v_2(n) + 1`$. ∎

The bound in (b) is one less than that of the base case. The loss comes from the Euler factors at the primes of $`S`$, which move with $`n`$; it is the $`b = v_2(j' - j) + 1`$ of (137) rather than $`v_2(j' - j) + 2`$.

## 4. The values

**Lemma 3.** Let $`Y_j(u) = \int \hat\lambda_{u,j}\, d\mu_{\mathfrak c}`$ with $`\mathfrak c = \mathfrak n\sqrt{-7}^{\,e}`$, and $`E_j(u)`$ the Euler factors at the good primes over 2 of (137) and heegner50.py. Then $`X_j(u)`$ is real algebraic, and

```math
v(X_j(u)) = v(Y_j(u)) + j + 1 - v(E_j(u)), \qquad v(E_j(u)) = 0 \ (j \ge 1), \qquad v(E_0(u)) = g + m .
```

*Proof.* Write $`\lambda = \lambda_{u,j}`$ and $`L = L(\varphi_u^{(j)}, j + 1) = L(0, \lambda)`$.

$`\lambda^*((\beta)) = \zeta(\bar\beta)\, \beta^j\bar\beta^{-(j+1)}`$, of the same infinity type and odd conductor $`\bar{\mathfrak c}`$, and $`L(0, \lambda^*) = \bar L`$, since $`\lambda^*(\mathfrak a) = \overline{\lambda(\bar{\mathfrak a})}`$ by $`\lvert\lambda(\mathfrak a)\rvert^2 = N\mathfrak a^{-1}`$.

*The functional equation.* $`\lambda`$ is ramified at every prime of $`\mathfrak c`$, so Theorem A gives $`Y(\lambda) = W'(\lambda)\, Y(\lambda^*)`$. $`W'(\lambda)`$ is a product over $`\mathfrak l \mid \mathfrak c`$ of $`G((2\delta)^c, \lambda_{\mathfrak l}^{-1}) = \lambda(\varpi_{\mathfrak l}) \sum_{x \in (\mathcal O/\mathfrak l)^\times} \lambda_{\mathfrak l}^{-1}(x)\, e(\cdots)`$. Here $`\lambda(\varpi_{\mathfrak l}) = \pm\pi^j\bar\pi^{-(j+1)}`$ with $`\mathfrak l = (\pi)`$ odd, a unit, and the sum is a quadratic Gauss sum over $`\mathbb F_{N\mathfrak l}`$, whose square is $`\pm N\mathfrak l`$, odd. So $`v(Y(\lambda)) = v(Y(\lambda^*))`$.

*The local factor at 2.* For a character $`\lambda'`$ of infinity type $`\Sigma + j(1 - c)`$ ramified at $`\mathfrak P = (\pi)`$ with exponent $`a`$: $`\lambda'(\varpi_{\mathfrak P}) = \lambda'_\infty(\pi)^{-1} \cdot (\pm 1) = \pm\pi^j\bar\pi^{-(j+1)}`$, of valuation $`-(j + 1)`$ as $`v(\pi) = 0`$, $`v(\bar\pi) = 1`$. The sum in $`G(2\delta; \lambda'_{\mathfrak P})`$ is the Gauss sum of a primitive character of $`(\mathbb Z/2^a)^\times`$ with values $`\pm 1`$, against a character of order $`2^a`$; it lies in $`\mathbb Q(\zeta_{2^a})`$, where 2 has one prime, and has absolute value $`2^{a/2}`$ under every embedding, so valuation $`a/2`$. Hence

```math
v(W_p(\lambda')) = -a + a(j + 1) + \tfrac a2 = a\bigl(j + \tfrac12\bigr),
```

and 0 where $`a = 0`$. The exponent of $`\mathfrak P`$ in the conductor of $`\lambda^*`$ is that of $`\mathfrak P^c`$ in the conductor of $`\lambda`$. So $`v(W_p(\lambda)W_p(\lambda^*)) = (2j + 1)h/2`$, with $`2^h`$ the 2-part of $`N\mathfrak f`$.

*The Euler factors at 2.* $`E := (1 - \lambda(\mathfrak P^c))(1 - \lambda^*(\mathfrak P^c))`$ is the same for $`\lambda^*`$, as $`\lambda^{**} = \lambda`$. As in Step 2 of weights-p-adic.md, $`i_2(E) = E_j(u)`$: the factor at $`z_7`$ is $`1 - \varphi(z_7)/2^{j+1}`$ read in $`K_{z_7}`$, and $`\lambda^*(z_7) = \overline{\varphi(\bar z_7)}/2^{j+1}`$, so the other is the factor at $`\bar z_7`$ read in $`K_{\bar z_7}`$. At a good $`\mathfrak q' = (\pi')`$ with $`\varphi_u(\mathfrak q') = \alpha = \pm\pi'`$, read in $`K_{\mathfrak q'}`$:

- for $`j \ge 1`$, $`\varphi^{(j)}(\mathfrak q')/2^{j+1} = \pm\pi'^j/\bar\pi'^{j+1}`$ has valuation $`j \ge 1`$, so the factor is a unit;
- for $`j = 0`$, $`1 - \alpha/2 = \alpha(\bar\alpha - 1)/2`$ has valuation $`v(\bar\alpha - 1) = v_2(N_{\mathfrak q'})`$, as $`N_{\mathfrak q'} = (1 - \alpha)(1 - \bar\alpha)`$ and $`1 - \alpha`$ is a unit. $`N_{\mathfrak q'}`$ is $`N(1 \mp z_7) \in \{2, 4\}`$, so $`v_2(N_{\mathfrak q'}) = 1 + [N_{\mathfrak q'} = 4]`$, and $`v(E_0) = g + m`$.

*Assembly.* Multiply Theorem A for $`\lambda`$ on $`\mathfrak c`$ and for $`\lambda^*`$ on $`\bar{\mathfrak c}`$, and divide by

```math
X_j(u)^2 = \frac{j!^2\, (N\mathfrak c\, 2^h)^{(2j+1)/2}\, \lvert L\rvert^2}{\pi^{2j+2}\, \lvert\eta(z_7)\rvert^{4(2j+1)}} .
```

With $`\pi\lvert\eta(z_7)\rvert^2/\Omega_\infty = r\zeta_E^{-1}`$ and $`\mathrm{Im}(\delta) = \sqrt7/2`$,

```math
\frac{Y(\lambda)\, Y(\lambda^*)}{X_j(u)^2} = \Omega_p^{2(2j+1)}\, W_p(\lambda)W_p(\lambda^*)\, E^2\, \zeta_E^{-(4j+2)}\, \Bigl(\frac 47\Bigr)^j \Bigl(\frac 7{16}\Bigr)^{j + 1/2} (N\mathfrak c\, 2^h)^{-(2j+1)/2} .
```

$`(4/7)^j (7/16)^{j+1/2} = \sqrt 7 \cdot 4^{-j-1}`$. Taking valuations, $`2v(Y) = 2v(X_j) + 2v(E) - 2j - 2 + (2j+1)h/2 - (2j+1)h/2`$. Every factor but $`X_j^2`$ and $`\lvert L \rvert^2`$ is algebraic, and so is $`Y(\lambda)Y(\lambda^*)/\Omega_p^{2(2j+1)}`$ by Theorem A, so $`X_j`$ is algebraic. ∎

**Lemma E.** $`f_u = 1 + e - g`$ at all 16 units and both parities, with $`f_u`$ of the table of (123). So $`F_0 + g = k + 1 + e`$, and $`F_j + [j = 0]\, g = k + j + 1 + e`$ for every $`j`$.

*Proof.* A finite check over the 32 classes: [units.py](weights-2-adic/units.py) computes $`g`$ from the classes of $`u`$ in $`\mathbb Q_2^\times/\mathbb Q_2^{\times 2}`$ at $`z_7`$ and $`\bar z_7`$, and $`e`$ from $`v_{\sqrt{-7}}(u)`$ and the parity. ∎

## 5. The laws

**Theorem 1.** At $`d = 7`$, every $`\mathfrak n`$ prime to 14 with distinct $`p_i`$, every unit and parity, and every $`0 \le j < j'`$, with $`b = v_2(j' - j) + 1`$ and $`u' = (-1)^{j'-j}u`$:

```math
\delta_j(u) \ge 0 \ (j \ge 1), \qquad \min(\delta_{j'}(u'), b) = \min(\delta_j(u) + [j = 0]\, m,\ b).
```

*Proof.* By Lemmas 3 and E, $`\delta_j(u) + [j = 0]\, m = v(Y_j(u)) - (k + e)`$ for every $`j`$: at $`j \ge 1`$, $`v(X_j) - F_j = v(Y_j) + j + 1 - (k + j + 1 + e)`$; at $`j = 0`$, $`v(X_0) - F_0 = v(Y_0) + 1 - g - m - (k + 1 + e - g)`$.

$`\lambda_{u,j}`$ satisfies the hypotheses of Lemma 2 with $`\lvert S \rvert = k + e`$, and $`\lambda_{u',j'} = \lambda_{u,j}\psi^{j'-j}`$. Lemma 2(a) gives $`v(Y_j(u)) \ge k + e`$, which is $`\delta_j(u) \ge 0`$ at $`j \ge 1`$. Lemma 2(b) gives $`Y_{j'}(u') \equiv Y_j(u) \pmod{2^{k + e + b}}`$, so the two valuations agree below $`k + e + b`$ and are both at least $`k + e + b`$ otherwise. ∎

(137) is Theorem 1 at $`j' \le 4`$, with $`\delta_0 \ge 0`$ from (123), proved in [two-adic.md](two-adic.md) by Burungale–Flach. Theorem 1 holds at every pair, not only $`j' \le 4`$.

**(134).** The floors are (137) at $`j = 1, 2`$, and the equivalence is (137) at $`(j, j') = (1, 2)`$, where $`b = 1`$ and $`u' = -u`$. ∎

**(135).** At the nine units $`\varepsilon_u`$ is ramified at both primes over 2, so $`g = m = 0`$. (137) at $`(j, j') = (0, 1)`$ is $`\delta_0(u) = 0 \iff \delta_1(-u) = 0`$. By (123), $`\delta_0(u) = 0`$ exactly where $`\mathrm{Sel}_2(E_D/K) = E_D[2]`$. ∎

"Each $`F_j`$ is reached in every class" is an existence claim. Theorem 1 reduces it to $`j = 0`$: where $`\delta_0(u) = m = 0`$, $`\delta_j(u_j) = 0`$ for every $`j`$. The data of heegner43.py show it; it is not proved here.

The display after (137), $`X_{j'}(u')/2^{F_{j'}} \equiv \pm(\prod N_{\mathfrak q}/2)^{[j=0]} X_j(u)/2^{F_j} \pmod{2^b}`$, says more than the valuations where $`b - \delta_j \ge 3`$, that is at $`j' - j = 4`$: the odd parts must agree up to sign mod 8. That needs the unit relating $`X_j`$ to $`Y_j`$, which Lemma 3 leaves out; see the section on (152).

### The check

[pairs.py](weights-2-adic/pairs.py) tests the consequence of Theorem 1 at every pair $`0 \le j < j' \le 15`$ on the values of heegner49.py at $`d = 7`$.
