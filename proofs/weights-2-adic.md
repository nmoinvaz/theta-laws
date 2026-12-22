# Proofs: congruences between weights at p = 2

The statements are on [cm7.md](../docs/cm7.md) and [cm8.md](../docs/cm8.md), and the notation is on [notation.md](../docs/notation.md). This page extends [weights-p-adic.md](weights-p-adic.md) to $`p = 2`$ at $`d = 7`$, where 2 splits. The finite checks are [weights-2-adic/units.py](weights-2-adic/units.py), [weights-2-adic/pairs.py](weights-2-adic/pairs.py), [weights-2-adic/reach.py](weights-2-adic/reach.py) and [weights-2-adic/reach152.py](weights-2-adic/reach152.py), [weights-2-adic/law156.py](weights-2-adic/law156.py), with output in [proofs_weights-2-adic.txt](../results/proofs_weights-2-adic.txt), [proofs_weights-2-adic-reach.txt](../results/proofs_weights-2-adic-reach.txt) and [proofs_weights-2-adic-reach152.txt](../results/proofs_weights-2-adic-reach152.txt).

| Law | Status | Rests on |
|---|---|---|
| (137), the floors at $`j \ge 1`$ and the congruence | proved, citing Hida–Tilouine and Burungale–Flach | Theorem 1; the floor at $`j = 0`$ is (123) of [two-adic.md](two-adic.md) |
| (137), the display after it | proved, citing Hida–Tilouine | Theorem 1 and Proposition 2 |
| (137), "each $`F_j`$ is reached in every class" | proved, citing Hida–Tilouine, Burungale–Flach and Burungale–Tian, at every $`j`$ | Proposition R, with one prime in each class |
| (134) | proved, citing Hida–Tilouine | (137) at $`(j, j') = (1, 2)`$ |
| (135) | proved, citing Hida–Tilouine | Theorem 1 at $`(j, j') = (0, 1)`$, where $`m = 0`$; its reading through $`\mathrm{Sel}_2`$ is (123) |
| (152) | proved, citing Hida–Tilouine, with a finite check at one $`\mathfrak n`$ per class | Theorems 2 and 3: even $`\ell`$ in general, odd $`\ell`$ by class invariance and steps.py |
| (152), odd $`Z_j`$ and $`Z_{j+n} \equiv Z_j \bmod 2^{v_2(n)+1}`$ at every $`n`$ | proved, citing Hida–Tilouine | Section 7 |
| (152), "the bound is reached at every $`\ell`$" | proved, citing Hida–Tilouine, with a computation at one $`\mathfrak n`$ | Proposition S: Theorem 2(b) at even $`\ell`$, a period of the level at odd $`\ell`$ |
| (156), the parity of $`j`$: one half or none, as $`\nabla^2 Z_0 \bmod 8`$ says | proved, citing Hida–Tilouine | Theorem 4(a) |
| (156), "the half depends only on $`\ell \bmod 4`$" | proved at $`\lvert S \rvert \le 2`$, citing Hida–Tilouine; checked at $`\lvert S \rvert = 3`$ | Theorem 4(b) |
| (156), "none where $`8 \mid \nabla^2 Z_0`$" | proved at odd $`\ell \ge \lvert S \rvert + 2`$, citing Hida–Tilouine, with a computation at one $`\mathfrak n`$ per class; checked at smaller $`\ell`$ | Theorem 4(c) and Lemma 6 |
| (156), "with one prime the same half at every $`\ell`$" | checked | not a consequence of Theorem 4's premises, by the example after it |

The one input not checked line by line here is that Theorem 5.1 and Theorem II of Hida–Tilouine hold at $`p = 2`$. They state no condition on $`p`$ beyond (0.1), that $`p`$ splits; only their Theorem I and the conjecture after it ask $`p \gt 2`$. The representability of their moduli problems needs $`p^\alpha \ge 4`$ or an auxiliary level $`M \ge 4`$, which they assume tacitly and which holds along the tower at $`p = 2`$. Section 9 checks consequences of Theorems 1 and 2 that are stronger than (137) and (152) against the data, as evidence that nothing breaks at 2.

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

**Theorem A.** For every divisor $`\mathfrak c'`$ of $`\mathfrak n\sqrt{-7}`$ or of $`\bar{\mathfrak n}\sqrt{-7}`$ there is a $`\mathfrak D`$-valued measure $`\mu_{\mathfrak c'}`$ on $`G(\mathfrak c') = \mathrm{Gal}(K(\mathfrak c' 2^\infty)/K)`$ such that for every Hecke character $`\lambda`$ of conductor dividing $`\mathfrak c' 2^\infty`$ and infinity type $`\Sigma + j(1 - c)`$, $`j \ge 0`$,

```math
\int \hat\lambda\, d\mu_{\mathfrak c'} = -\,\Omega_p^{2j+1}\, W_p(\lambda)\, \frac{\pi^j\, j!}{\mathrm{Im}(\delta)^j\, \Omega_\infty^{2j+1}} \prod_{\mathfrak l \mid \mathfrak c'} (1 - \lambda(\mathfrak l))\; (1 - \lambda(\mathfrak P^c))(1 - \lambda^*(\mathfrak P^c))\; L(0, \lambda),
```

with $`\lambda(\mathfrak l) = 0`$ where $`\lambda`$ is ramified, $`\lambda^*(\mathfrak a) = \lambda(\bar{\mathfrak a})^{-1} N\mathfrak a^{-1}`$, and $`W_p(\lambda) = N(\mathfrak P^{-a})\, G(2\delta; \lambda_{\mathfrak P})`$, $`a`$ the exponent of $`\mathfrak P`$ in the conductor. Where the conductor of $`\lambda`$ is divisible by every prime of $`\mathfrak c'`$,

```math
\int_{G(\mathfrak c')} \hat\lambda\, d\mu_{\mathfrak c'} = W'(\lambda) \int_{G(\bar{\mathfrak c}')} \hat\lambda^*\, d\mu_{\bar{\mathfrak c}'} .
```

The hypotheses, and the reductions of the constants, are those of Step 2 of [weights-p-adic.md](weights-p-adic.md):

- (0.1): 2 splits in $`K`$. (0.2): $`\Sigma = \{c\}`$ is a $`2`$-adic CM type.
- (4.3), which Theorem 5.1 asks of $`\mathfrak c'`$: $`\mathfrak F`$ the product of the $`\mathfrak p_i \mid \mathfrak c'`$, $`\mathfrak F_c = \mathcal O`$, $`\mathfrak I`$ the power of $`\sqrt{-7}`$. As the $`p_i`$ are distinct, $`\mathfrak F + \bar{\mathfrak F} = \mathcal O`$.
- (0.9): $`\delta = \sqrt{-7}/2`$, $`\mathrm{Im}(\delta) = \sqrt 7/2`$, and the pairing takes $`(1, z_7)`$ to $`\pm 1`$, so the polarization ideal is 1. Hence the factor $`\mathfrak N(\mathfrak c)^{-1}\lambda(\mathfrak c^{-1})`$ of the functional equation is 1.
- $`(\mathcal O^\times : \mathbb Z^\times) = 1`$, $`\Gamma(m_0 + d) = j!`$, $`(-1)^{m_0} = -1`$.

Theorem 5.1 has no condition (i) of Theorem II: (5.6a) holds for every $`\lambda`$ of conductor dividing $`\mathfrak c' 2^\infty`$, ramified or not at the primes of $`\mathfrak c'`$. That is what Lemma 1 uses.

The periods are those of Step 3 and Lemma H of weights-p-adic.md, with $`E`$ = 49a1, which has good ordinary reduction at 2: $`\Omega_\infty = c_E`$, $`\Omega_p = \omega_E/\omega_{\mathrm{can}} \in \mathfrak D^\times`$, $`r = \pi\lvert\eta(z_7)\rvert^2/\lvert c_E \rvert`$ with $`r^4 = 7/16`$, and $`\zeta_E = c_E/\lvert c_E \rvert`$ a root of unity. They do not depend on $`\mathfrak c'`$.

**Lemma 1 (two moduli).** If $`\mathfrak c'' \mid \mathfrak c'`$, both as in Theorem A, and $`\lambda`$ has conductor dividing $`\mathfrak c'' 2^\infty`$, then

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

**Theorem 1.** At $`d = 7`$, every $`\mathfrak n`$ prime to 14 with distinct $`p_i`$, every unit and parity, and every $`0 \le j \lt j'`$, with $`b = v_2(j' - j) + 1`$ and $`u' = (-1)^{j'-j}u`$:

```math
\delta_j(u) \ge 0 \ (j \ge 1), \qquad \min(\delta_{j'}(u'), b) = \min(\delta_j(u) + [j = 0]\, m,\ b).
```

*Proof.* By Lemmas 3 and E, $`\delta_j(u) + [j = 0]\, m = v(Y_j(u)) - (k + e)`$ for every $`j`$: at $`j \ge 1`$, $`v(X_j) - F_j = v(Y_j) + j + 1 - (k + j + 1 + e)`$; at $`j = 0`$, $`v(X_0) - F_0 = v(Y_0) + 1 - g - m - (k + 1 + e - g)`$.

$`\lambda_{u,j}`$ satisfies the hypotheses of Lemma 2 with $`\lvert S \rvert = k + e`$, and $`\lambda_{u',j'} = \lambda_{u,j}\psi^{j'-j}`$. Lemma 2(a) gives $`v(Y_j(u)) \ge k + e`$, which is $`\delta_j(u) \ge 0`$ at $`j \ge 1`$. Lemma 2(b) gives $`Y_{j'}(u') \equiv Y_j(u) \pmod{2^{k + e + b}}`$, so the two valuations agree below $`k + e + b`$ and are both at least $`k + e + b`$ otherwise. ∎

(137) is Theorem 1 at $`j' \le 4`$, with $`\delta_0 \ge 0`$ from (123), proved in [two-adic.md](two-adic.md) by Burungale–Flach. Theorem 1 holds at every pair, not only $`j' \le 4`$.

**(134).** The floors are (137) at $`j = 1, 2`$, and the equivalence is (137) at $`(j, j') = (1, 2)`$, where $`b = 1`$ and $`u' = -u`$. ∎

**(135).** At the nine units $`\varepsilon_u`$ is ramified at both primes over 2, so $`g = m = 0`$. Theorem 1 at $`(j, j') = (0, 1)`$ is $`\min(\delta_1(-u), 1) = \min(\delta_0(u), 1)`$, and its proof gives $`\delta_0(u) = v(Y_0) - k - e \ge 0`$ by Lemma 2(a), so (123) is not needed. That is $`\delta_0(u) = 0 \iff \delta_1(-u) = 0`$. By (123), $`\delta_0(u) = 0`$ exactly where $`\mathrm{Sel}_2(E_D/K) = E_D[2]`$, the reading that [cm7.md](../docs/cm7.md) gives after (135). ∎

**Proposition R.** In each of the 32 classes of $`u`$ and the parity of $`k_3`$, and at every $`j \ge 0`$, some $`\mathfrak n`$ has $`\delta_j(u) = 0`$. So each $`F_j`$ is reached in every class.

*Proof.* Theorem 1 at $`(0, j)`$, with $`b \ge 1`$, gives $`\delta_j(u_j) = 0`$ wherever $`\delta_0(u) = m = 0`$, $`u_j = (-1)^j u`$. As $`u \mapsto u_j`$ permutes the 16 units and keeps the parity, it is enough to find, in each class, one $`\mathfrak n`$ with $`\delta_0(u) = m = 0`$. [reach.py](weights-2-adic/reach.py) takes the least prime $`\mathfrak n = (\lambda)`$, $`\lambda`$ normalized as in (93), with $`p \equiv 1 \pmod 4`$ at $`k_3`$ even and $`p \equiv 3`$ at $`k_3`$ odd, where

- $`\rho = 0`$. The first part of the proof of Lemma 11 of [two-adic.md](two-adic.md), the matrix of local conditions of $`\mathrm{Sel}_{z_7}`$ and $`\mathrm{Sel}_{\bar z_7}`$, does not use the line, so it holds at every unit. At the witness both kernels have order 2, so $`\dim \mathrm{Sel}_2 = 2`$. By (123), $`L \ne 0`$ and $`\delta_0(u) = 0`$.
- $`m = 0`$. At a good $`\mathfrak q`$, $`E_D`$ is the quadratic twist of $`E`$ by $`K_{\mathfrak q}(\sqrt D)`$, which is unramified, so $`a_{\mathfrak q}(E_D) = \pm a_{\mathfrak q}(E)`$, with $`+`$ exactly where $`D`$ is a square in $`K_{\mathfrak q} = \mathbb Q_2`$. 49a1 has $`\#\tilde E(\mathbb F_2) = 2`$, so $`a_{\mathfrak q}(E) = 1`$, and $`N_{\mathfrak q} = 4`$ exactly where $`D \equiv 5 \pmod 8`$ there. At the witness $`D \equiv 1 \pmod 8`$ at each good place.

The 32 witnesses are primes below 140:

| $`k_3`$ | $`u`$: $`p`$ |
|---|---|
| even | $`1`$: 137; $`z_7, -2, \pm\sqrt{-7}`$: 113; $`\bar z_7, 2`$: 53; $`\bar z_7\sqrt{-7}, -\bar z_7\sqrt{-7}, -z_7`$: 37; $`-1, -\bar z_7, z_7\sqrt{-7}, \pm 2\sqrt{-7}, -z_7\sqrt{-7}`$: 29 |
| odd | $`1`$: 71; $`-\bar z_7, -z_7\sqrt{-7}, -\sqrt{-7}`$: 43; $`z_7, -2`$: 23; the other ten: 11 |

∎

[Reach137.lean](../lean/ThetaLaws/Weights/Reach137.lean) checks each witness by computation, from $`\lambda`$: $`N\lambda = p`$, the bits of $`\lambda`$ in $`\mathbb Z_2`$ at both places, the two kernels, and $`D`$ at the good places. It derives $`\rho = 0`$, $`\delta_0(u) = 0`$, $`m = 0`$ and the exact level of $`Y_j(u_j)`$ at every $`j \ge 1`$ from Lemma 11's matrix, the cited theorems of (123), the trace of the twist, Lemma 3 and the measure, as hypotheses. reach.py checks the witnesses against heegner33.py's full 2-descent, $`m`$ by the class of $`D`$ against $`m`$ by the traces of $`\varphi_u`$ at all 3,360 pairs of a unit and a prime below 3,000, and $`\delta_0(u) = \delta_j(u_j) = 0`$ at $`j \le 4`$ at all 32 witnesses.

## 6. Residues: the display after (137)

Let $`\tilde Z_j(u) = E_j(u)\, X_j(u)/2^{F_j + [j = 0]\, g}`$, in $`\mathbb Z_2`$ by the floors and Lemma 3. Let $`M_j(u) = Y_j(u)/2^{k + e}`$, in $`\mathfrak D`$ by Lemma 2(a). Write $`\lambda = \lambda_{u,j}`$, $`h`$ for the exponent of the 2-part of $`N\mathfrak f`$, and

```math
g_j(u) = W'(\lambda)\, \Omega_p^{4j+2}\, W_p(\lambda) W_p(\lambda^*)\, \zeta_E^{-(4j+2)} \sqrt 7\, (N\mathfrak c\, 2^h)^{-(2j+1)/2} .
```

**Lemma 4.** $`M_j(u)^2 = g_j(u)\, \tilde Z_j(u)^2`$, $`g_j(u)`$ is a unit, and

```math
\frac{g_{j+2}(u)}{g_j(u)} = w^4, \qquad w = \Omega_p^2\, \bar z_7^{-h} \prod_{\mathfrak l \mid \mathfrak c} \bar\pi_{\mathfrak l}^{-1}, \quad \mathfrak l = (\pi_{\mathfrak l}),
```

with $`w \equiv 1 \pmod 2`$.

*Proof.* By the functional equation in Theorem A, $`Y(\lambda)^2 = W'(\lambda)\, Y(\lambda) Y(\lambda^*)`$. Put in the product computed in the proof of Lemma 3 and $`F_j + [j = 0]\, g = k + e + j + 1`$ from Lemma E; the factor $`4^{-j-1}`$ there cancels $`2^{2(j+1)}`$. The valuations of Lemma 3 make $`g_j`$ a unit.

For the ratio, $`\lambda_{u,j+2} = \lambda\chi`$ with $`\chi((\beta)) = (\beta/\bar\beta)^2`$, a character of conductor 1, as $`\varepsilon_{-1}^2 = 1`$. Its local components are trivial on units, so only the uniformizers move:

- each factor $`G((2\delta)^c, \lambda_{\mathfrak l}^{-1})`$ of $`W'`$ gains $`\chi(\mathfrak l) = (\pi_{\mathfrak l}/\bar\pi_{\mathfrak l})^2`$;
- $`W_p(\lambda)`$ gains $`\chi(\mathfrak P)^{-a}`$. Since $`(\lambda\chi)^* = \lambda^*\chi`$, as $`\chi(\bar{\mathfrak a})^{-1} = \chi(\mathfrak a)`$, $`W_p(\lambda^*)`$ gains $`\chi(\mathfrak P)^{-b}`$, with $`a + b = h`$ and $`\chi(\mathfrak P)^{-1} = (z_7/\bar z_7)^2`$;
- $`\Omega_p^8`$, $`\zeta_E^{-8} = 1`$ and $`(N\mathfrak c\, 2^h)^{-2}`$.

The product is $`\Omega_p^8 \prod_{\mathfrak l} \bar\pi_{\mathfrak l}^{-4} \cdot (z_7/(2\bar z_7))^{2h} = w^4`$, as $`z_7/(2\bar z_7) = \bar z_7^{-2}`$. Lemma H of weights-p-adic.md holds at $`p = 2`$ with the same proof, and gives $`\Omega_p \equiv a_2(E)^{-1} = 1 \pmod 2`$; $`\bar z_7`$ and the $`\bar\pi_{\mathfrak l}`$ are odd. ∎

**Proposition 2.** For every $`u`$, parity, $`j \ge 0`$ and even $`n \ge 2`$,

```math
\tilde Z_{j+n}(u) \equiv \pm \tilde Z_j(u) \pmod{2^{v_2(n) + 1}} .
```

*Proof.* Work in the integers $`\mathcal O'`$ of a finite extension of $`\mathfrak D[1/2]`$ that contains a square root $`s`$ of $`g_j`$. By Lemma 4, $`\pm\tilde Z_j = M_j/s`$ and $`\pm\tilde Z_{j+n} = M_{j+n} w^{-n}/s`$. Then $`M_{j+n} w^{-n} - M_j = (M_{j+n} - M_j) w^{-n} + M_j (w^{-n} - 1)`$. The first part has valuation at least $`v_2(n) + 1`$ by Lemma 2(b), as $`\lambda_{u,j+n} = \lambda_{u,j}\psi^n`$. The second has it too, as $`w^{-2} \equiv 1 \pmod 4`$ and $`w^{-n} = (w^{-2})^{n/2}`$. Both $`\tilde Z`$ lie in $`\mathbb Z_2`$, and $`2^{v_2(n)+1}\mathcal O' \cap \mathbb Z_2 = 2^{v_2(n)+1}\mathbb Z_2`$. ∎

**The display after (137).** For $`j' - j`$ odd, $`b = 1`$ and it is Theorem 1. For $`j' - j`$ even, $`u' = u`$, and Proposition 2 gives it with $`E_j`$ and $`E_{j'}`$ inside. They drop out at $`j \lt j' \le 4`$:

- At $`j \ge 1`$ each factor of $`E_j`$ is $`1 - x`$ with $`v(x) = j`$ (Lemma 3). So $`E_{j'} \equiv 1 \pmod{2^b}`$ at $`j' \ge 2`$, as $`b \le j'`$ there, and $`E_1, E_2 \equiv \pm 1 \pmod 4`$, which covers $`(1, 3)`$ and $`(2, 4)`$, where $`b = 2`$.
- At $`j = 0`$ the factor at $`\mathfrak q`$, with $`\alpha = \varphi_u(\mathfrak q)`$ in $`K_{\mathfrak q}`$, is $`1 - \alpha/2 = -N_{\mathfrak q}/(\bar\alpha(1 - \alpha))`$, twice $`-(N_{\mathfrak q}/2)/(\bar\alpha(1 - \alpha))`$, as $`(2 - \alpha)\bar\alpha(1 - \alpha) = -2N_{\mathfrak q}`$. [units.py](weights-2-adic/units.py) gives $`\bar\alpha(1 - \alpha) \equiv 1 \pmod 8`$ where $`N_{\mathfrak q} = 2`$ and $`\equiv 3`$ where $`N_{\mathfrak q} = 4`$. So $`E_0/2^g \equiv \pm 3^m \prod_{\mathfrak q} N_{\mathfrak q}/2 = \pm 6^m \pmod{2^{m+3}}`$. At $`(0, 2)`$, $`3^m \equiv \pm 1 \pmod 4`$. At $`(0, 4)`$, $`6^m \equiv \pm 2^m \pmod 8`$ for $`m \le 2`$.

So the display holds at every pair of (137). With $`E_j`$ and $`E_{j'}`$ kept, as $`\tilde Z_{j'}(u) \equiv \pm \tilde Z_j(u) \pmod{2^b}`$, it holds at every pair with $`j' - j`$ even.

## 7. (152)

$`Z_j(u)`$ of (152) is $`\pm\tilde Z_j(u_j)`$ with $`u_j = (-1)^j u`$, and $`\lambda_{u_j, j} = \lambda_{u,0}\psi^j`$. Fix $`\mathfrak n`$, $`u`$ and the parity, write $`M_j = Y(\lambda_{u,0}\psi^j)/2^{k+e}`$ and $`g_j = g_j(u_j)`$, and let $`w_0`$, $`w_1`$ and $`h_0`$, $`h_1`$ be the $`w`$ and $`h`$ of Lemma 4 at $`u`$ and $`-u`$. First, what follows from Sections 5 and 6:

- $`Z_0`$ is odd exactly where $`\delta_0(u) = m = 0`$, by $`v(E_0) = g + m`$ (Lemma 3).
- There every $`Z_j`$ is odd: Theorem 1 at $`(0, j)`$ gives $`\delta_j(u_j) = 0`$.
- $`Z_{j+n} \equiv Z_j \pmod{2^{v_2(n)+1}}`$ at every $`n \ge 1`$ and $`j`$, not only $`n \le 4`$. For odd $`n`$ both are odd. For even $`n`$, Proposition 2 gives it up to sign, and the sign is $`+`$ as both are $`1 \bmod 4`$.

Let $`\mathcal C`$ be the set of sequences $`(f_j)_{j \ge 0}`$ in $`\mathfrak D`$ with $`v(\nabla^i f) \ge i`$ for every $`i`$ and $`v(\nabla^i f) \ge i + 1`$ for every $`i \ge 2`$.

**Lemma 5.** $`\mathcal C`$ is closed under sums and products. It contains the constants, $`j \mapsto \int f \hat\rho^{\,j}\, d\nu`$ for a $`\mathfrak D`$-valued measure $`\nu`$, $`f`$ with values in $`\mathfrak D`$ and $`\hat\rho \equiv 1 \pmod 4`$, and $`j \mapsto (1 - c\rho^j)/2`$ for $`c \equiv 1 \pmod 2`$ and $`\rho \equiv 1 \pmod 4`$. $`(M_j)`$ lies in $`\mathcal C`$.

*Proof.* By Leibniz, $`\nabla^i(fg)_j = \sum_k \binom ik (\nabla^k f)_j (\nabla^{i-k} g)_{j+k}`$. At $`i \ge 2`$ each term has $`k \ge 2`$, or $`i - k \ge 2`$, or $`k = i - k = 1`$ with the factor $`\binom 21 = 2`$, so it has valuation at least $`i + 1`$. The moments have $`\nabla^i = \int f \hat\rho^{\,j} (\hat\rho - 1)^i\, d\nu`$, of valuation at least $`2i`$, and $`\nabla^i (1 - c\rho^j)/2 = -c\rho^j(\rho - 1)^i/2`$ has at least $`2i - 1`$.

For $`M`$, run the inclusion–exclusion of Lemma 2 for all $`\lambda_{u,0}\psi^j`$ at once. With $`c_t = \lambda_T(t)`$, odd, and $`\psi(t) \equiv 1 \pmod 4`$, it reads

```math
M_S(j) = \pm\int \hat\lambda_\emptyset \hat\psi^j \prod_{t \in S} \frac{1 - \hat\eta_t}2\, d\mu_{\mathfrak c_S} \; \mp \sum_{T \subsetneq S} (-1)^{\lvert T \rvert} \prod_{t \notin T} \frac{1 - c_t \psi(t)^j}2\; M_T(j),
```

and induction on $`\lvert S \rvert`$ gives $`M = M_S \in \mathcal C`$. ∎

**Theorem 2.** Let $`Z_0`$ be odd. Then:

- (a) $`v(\nabla^\ell Z_j) \ge \ell`$ at every $`\ell \ge 2`$ and $`j`$. So (152) holds at every even $`\ell`$.
- (b) Either $`v(\nabla^\ell Z_j) = \ell`$ at every even $`\ell \ge 2`$ and every $`j`$, or at none. The first holds exactly where $`\nabla^2 Z_0 \equiv 4 \pmod 8`$.
- (c) Either $`v(\nabla^\ell Z_j) = \ell`$ at every odd $`\ell \ge 3`$ and every $`j`$, or $`v(\nabla^\ell Z_j) \ge \ell + 1`$ at all of them. The second holds exactly where $`\kappa^2 \equiv \rho \pmod 8`$, with $`\kappa`$ and $`\rho`$ below.

So (152) holds in a run exactly where $`\nabla^3 Z_0 \equiv 0 \pmod{16}`$.

*Proof.* By Lemma 4, $`g_{j+2} = g_j w_{j \bmod 2}^4`$, so $`1/\sqrt{g_j} = C_{j \bmod 2}\, w_{j \bmod 2}^{-j}`$ for two units $`C_0`$, $`C_1`$. As $`\Omega_p^2 \equiv 1 \pmod 4`$, each $`w`$ is $`\pm 1 \bmod 4`$; change its sign, and that of $`C_1`$, to make both $`\equiv 1 \pmod 4`$. Let $`P_j = M_j w_0^{-j}`$, in $`\mathcal C`$ by Lemma 5, and $`\rho = w_0/w_1 \equiv 1 \pmod 4`$. Then $`Z_j = C_0 P_j`$ at even $`j`$ and $`Z_j = C_1 \rho^j P_j`$ at odd $`j`$, the signs of (152) absorbed in $`C_0`$, $`C_1`$: they are constant on each parity, as $`P_{j+2} \equiv P_j \pmod 4`$.

Let $`\kappa = C_1/C_0`$. As $`Z_0`$, $`Z_1`$ are odd and $`P_1 \equiv P_0 \pmod 2`$, $`\kappa \equiv 1 \pmod 2`$. So $`A_j = (1 + \kappa\rho^j)/2`$ and $`q_j = (1 - \kappa\rho^j)/2`$ lie in $`\mathcal C`$, and

```math
\frac{Z_j}{C_0} = A_j P_j + (-1)^j q_j P_j, \qquad \frac{\nabla^\ell Z_j}{C_0} = \nabla^\ell (AP)_j + (-1)^{j+\ell} \sum_i \binom \ell i 2^{\ell - i} \nabla^i (qP)_j,
```

as $`\nabla((-1)^j f) = (-1)^{j+1}(2 + \nabla) f`$. $`AP`$ and $`qP`$ lie in $`\mathcal C`$, so at $`\ell \ge 2`$ the first term and the terms $`i \ge 2`$ have valuation at least $`\ell + 1`$, and

```math
\frac{\nabla^\ell Z_j}{2^\ell C_0} \equiv (qP)_j + \ell\, \frac{\nabla (qP)_j}2 \pmod 2 .
```

This gives (a). Read everything at index $`j`$ in $`\mathfrak D/2`$: $`p = P_j \ne 0`$, $`p' = \nabla P_j/2`$, $`\alpha = A_j`$, $`\beta = q_j`$, $`\alpha' = \nabla A_j/2 = -\nabla q_j/2`$, with $`\alpha + \beta = 1`$. For $`f, g \in \mathcal C`$, $`\nabla(fg)_j/2 \equiv f_j \nabla g_j/2 + g_j \nabla f_j/2`$.

- At $`\ell = 1`$, $`\nabla Z_j/C_0 = 2\bigl(\nabla(AP)_j/2 \mp (qP)_j \mp \nabla(qP)_j/2\bigr)`$, and $`\nabla Z_j \equiv 0 \pmod 4`$. So $`\alpha p' + \alpha' p = \beta p + \beta p' + \alpha' p`$, that is $`p' = \beta p`$.
- At even $`\ell`$ the residue is $`\beta p`$. It vanishes exactly where $`q_j`$ is even, and $`q_j \equiv q_0 \pmod 2`$. That is (b), read at $`(\ell, j) = (2, 0)`$.
- At odd $`\ell \ge 3`$ the residue is $`\beta p + \beta p' + \alpha' p = (\alpha\beta + \alpha') p`$. With $`x = \kappa\rho^j`$ and $`\rho = 1 + 4r`$, $`\alpha\beta + \alpha' \equiv (1 - x^2 + 4rx)/4 \equiv (\rho - \kappa^2)/4 \pmod 2`$, as $`x \equiv 1 \pmod 2`$ and $`\rho^{2j} \equiv 1 \pmod 8`$. It does not depend on $`\ell`$ or $`j`$. That is (c). ∎

**Lemma 6.** $`\kappa^2`$ and $`\rho`$ depend only on $`u`$ and the parity of $`k_3`$, not on $`\mathfrak n`$.

*Proof.* The conductor exponent of $`x \mapsto (u, x)_2`$ on $`\mathbb Q_2^\times`$ is 3 where $`v_2(u)`$ is odd and 0 or 2 where it is even, and $`u \mapsto -u`$ keeps that parity, as [units.py](weights-2-adic/units.py) also checks at the 16 units. So $`a_0 \equiv a_1`$, $`b_0 \equiv b_1`$ and $`h_0 \equiv h_1 \pmod 2`$, where $`a_i`$, $`b_i`$ are the exponents at $`\mathfrak P`$ and $`\mathfrak P^c`$ of $`\varepsilon_u`$ and $`\varepsilon_{-u}`$. $`\rho = \pm\bar z_7^{\,h_1 - h_0}`$ depends on them only.

$`\kappa^2 = C_1^2/C_0^2 = w_1^2\, g_0/g_1`$, with $`\lambda_1 = \lambda_0\psi`$. Take $`g_0/g_1`$ factor by factor.

- $`W'(\lambda_0)/W'(\lambda_1) = \prod_{\mathfrak l \mid \mathfrak c} \psi(\mathfrak l)^{-1}`$, as $`\psi`$ is unramified at $`\mathfrak l`$, so the sums in the Gauss sums agree.
- $`W_p(\lambda_0)/W_p(\lambda_1) = 2^{a_1 - a_0} \lambda_0(\varpi_{\mathfrak P})^{a_1 - a_0} \psi_{\mathfrak P}(\varpi_{\mathfrak P})^{a_1}\, \tau_0/\tau_1`$, with $`\tau_i`$ the sums of the Gauss sums of $`\varepsilon_{\pm u}`$ at $`\mathfrak P`$. Here $`\lambda_0(\varpi_{\mathfrak P}) = \pm z_7^{-1}`$, the sign carrying the symbols of $`\bar z_7`$ at the $`\mathfrak p_i`$, and it drops out as $`a_1 - a_0`$ is even. $`\psi_{\mathfrak P}(\varpi_{\mathfrak P})`$ is the inverse of $`\psi_\infty(\bar z_7)\psi_{\mathfrak P^c}(\bar z_7)`$. The same holds for $`\lambda^*`$ with $`b`$.
- $`\Omega_p^{-4}`$, $`\zeta_E^4`$ and $`N\mathfrak c\, 2^{(3h_1 - h_0)/2}`$.

With $`w_1^2 = \Omega_p^4 \bar z_7^{-2h_1} \prod_{\mathfrak l} \bar\pi_{\mathfrak l}^{-2}`$, the part that depends on $`\mathfrak n`$ is

```math
\prod_{\mathfrak l \mid \mathfrak c} \psi(\mathfrak l)^{-1} N\mathfrak l\, \bar\pi_{\mathfrak l}^{-2} = \prod_{\mathfrak l \mid \mathfrak c} \varepsilon_{-1}(\pi_{\mathfrak l}) = \prod_{\mathfrak l \mid \mathfrak c} \chi_{-4}(N\mathfrak l) = (-1)^{k_3 + e},
```

as $`\psi(\mathfrak l) = \varepsilon_{-1}(\pi_{\mathfrak l})\pi_{\mathfrak l}/\bar\pi_{\mathfrak l}`$ and $`k_3`$ counts the $`p_i \equiv 3 \pmod 4`$. ∎

**Theorem 3.** In each of the 32 classes of $`u`$ and $`k_3 \bmod 2`$, either (152) holds at every $`\mathfrak n`$ where $`Z_0`$ is odd, or it fails at every odd $`\ell \ge 3`$ and every $`j`$ at every such $`\mathfrak n`$.

*Proof.* Theorem 2 and Lemma 6. ∎

So (152) holds in a class as soon as $`\nabla^3 Z_0 \equiv 0 \pmod{16}`$ at one $`\mathfrak n`$ of the class with $`Z_0`$ odd.

**(152).** [steps.py](weights-2-adic/steps.py) finds, on the values of heegner49.py at its defaults, between 1 and 14 runs with $`Z_0`$ odd in each of the 32 classes, 204 in all, and $`\nabla^3 Z_0 \equiv 0 \pmod{16}`$ at every one. By Theorem 3, (152) holds at every $`\mathfrak n`$ with $`Z_0`$ odd in every class. ∎

The finite part rests on $`X_0, \ldots, X_3`$ at one $`\mathfrak n`$ per class, computed to within $`10^{-9}`$ of an integer by heegner49.py; it is a computation, not a certified bound. The rest rests on Hida–Tilouine at $`p = 2`$, as for Theorem 1.

The same run checks Theorem 2 itself: at all 204 runs, $`v(\nabla^\ell Z_j) \ge \ell`$ at every $`\ell \ge 2`$, and both dichotomies hold as $`\nabla^2 Z_0`$ and $`\nabla^3 Z_0`$ predict. The controls of heegner50.py break them: without $`E_j`$ the floor $`\ell`$ holds in 65 of 150 runs, and with $`u`$ for $`u_j`$ in 40 of 84.

"The bound is reached at every $`\ell`$" is an existence claim. At even $`\ell`$, Theorem 2(b) reduces it to $`\ell = 2`$. At odd $`\ell`$ the class $`\mathcal C`$ is too coarse, and a finer one gives a period. Let $`\mathcal G_a`$, for $`a \in \mathbb Z`$, be the sequences $`f`$ in $`\mathfrak D`$ with $`v(\nabla^i f_j) \ge 2i + a`$ at every $`i`$ and $`j`$, and $`U = 2 + \nabla`$, so that $`(Uf)_j = f_j + f_{j+1}`$.

**Lemma 7.** $`\mathcal G_a`$ is closed under sums, and $`\mathcal G_a \mathcal G_b \subseteq \mathcal G_{a+b}`$. It contains the moments of Lemma 5 at $`a = 0`$, and $`1 - \kappa\rho^j`$ for odd $`\kappa`$. $`U`$ maps $`\mathcal G_a`$ into $`\mathcal G_{a+1}`$, and $`V_n = U^{2^n} - 2^{2^n}`$ maps it into $`\mathcal G_{a + 2^n + n + 1}`$. With $`c = \lvert S \rvert + 1 = k + e + 1`$, $`2^c A`$ and $`2^c B`$ lie in $`\mathcal G_0`$, where $`A_j = (1 - q_j)P_j`$ and $`B_j = q_j P_j`$ as in the proof of Theorem 2.

*Proof.* Leibniz as in Lemma 5, each term with valuation at least $`2k + a + 2(i - k) + b`$. The moments have $`v(\nabla^i) \ge 2i`$, and $`\nabla^i(1 - \kappa\rho^j) = -\kappa\rho^j(\rho - 1)^i`$. For $`U`$, $`2f \in \mathcal G_{a+1}`$ and $`\nabla f \in \mathcal G_{a+2}`$. $`V_0 = \nabla`$ and $`V_{n+1} = V_n V_n + 2^{2^n + 1} V_n`$, so the gain $`g_n = 2^n + n + 1`$ of $`V_n`$ satisfies $`g_{n+1} = g_n + 2^n + 1`$, as $`g_n \ge 2^n + 1`$. In the inclusion–exclusion of Lemma 5 the term at $`T`$ is $`\lvert S \setminus T \rvert`$ factors $`(1 - c_t\psi(t)^j)/2`$ times $`M_T`$, so induction on $`\lvert S \rvert`$ gives $`2^{\lvert S \rvert} M \in \mathcal G_0`$. Then $`w_0^{-j}`$ is a moment, and $`2q`$ and $`2(1 - q)`$ lie in $`\mathcal G_0`$. ∎

**Proposition S.** Let $`Z_0`$ be odd in a run, and $`Q = 2^{c+1}`$. From $`\ell = c + 2`$ on, $`\min(v(\nabla^\ell Z_0) - \ell, 2)`$ depends only on $`\ell \bmod Q`$. So if $`v(\nabla^\ell Z_0) = \ell + 1`$ at every odd $`\ell`$ with $`3 \le \ell \lt c + 2 + Q`$, it holds at every odd $`\ell \ge 3`$.

*Proof.* As in the proof of Theorem 2, $`\nabla^\ell Z_0 = C_0\bigl(\nabla^\ell A_0 + (-1)^\ell U^\ell B_0\bigr)`$. By Lemma 7, $`v(\nabla^\ell A_0) \ge 2\ell - c \ge \ell + 2`$ from $`\ell = c + 2`$ on, and

```math
U^{\ell + Q} B_0 - 2^Q U^\ell B_0 = U^\ell V_{c+1} B_0
```

has valuation at least $`\ell + Q + (c + 2) - c = \ell + Q + 2`$. So $`\min(v(\nabla^\ell Z_0) - \ell, 2) = \min(v(U^\ell B_0) - \ell, 2)`$, and it agrees at $`\ell`$ and $`\ell + Q`$. Every odd $`\ell \ge c + 2`$ is congruent mod $`Q`$ to an odd $`\ell'`$ with $`c + 2 \le \ell' \lt c + 2 + Q`$. ∎

**The bound of (152) is reached at every $`\ell`$.** At $`\mathfrak n`$ over 11, $`u = 2`$ and $`k_3`$ odd, $`\lvert S \rvert = 1`$, so $`c = 2`$ and $`Q = 8`$. There [reach152.py](weights-2-adic/reach152.py) finds $`Z_0`$ odd and $`v(\nabla^\ell Z_0) = 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12`$ at $`\ell = 1, \ldots, 11`$. Proposition S gives $`v(\nabla^\ell Z_0) = \ell + 1`$ at every odd $`\ell \ge 3`$, and Theorem 2(b) gives $`v(\nabla^\ell Z_0) = \ell`$ at every even $`\ell`$. So $`v(\nabla^\ell Z_0) = 2\lceil \ell/2 \rceil`$ at every $`\ell \ge 1`$. ∎

This rests on $`Z_0, \ldots, Z_{11}`$ at one run, from values within $`2.3 \cdot 10^{-10}`$ of an integer; as for (152), it is a computation, not a certified bound. [Reach152.lean](../lean/ThetaLaws/Weights/Reach152.lean) formalizes Lemma 7 and Proposition S, with Theorem A, Lemma 1 and the measure as hypotheses, and `reached` derives the levels at every $`\ell`$ from the residues of $`Z_0, \ldots, Z_{11}`$ mod $`2^{48}`$, which it checks by `decide +kernel`.

**(156).** At odd $`\ell`$ the bound of (152) is $`\ell + 1`$, and (156) says where it is reached. Let $`G_j = (1 - \rho^j)/2`$ and $`\kappa = 1 + 2t`$, so that $`q_j = -t + \kappa G_j`$, $`q_0 = -t`$, and

```math
\frac{Z_j}{C_0} = (1 + t) P_j - \kappa (GP)_j + (-1)^j \bigl(-t P_j + \kappa (GP)_j\bigr).
```

Let $`2\mathcal C`$ be the sequences with $`v(\nabla^i f) \ge i + 1`$ at every $`i`$, and $`\ge i + 2`$ at $`i \ge 2`$. With $`T = 2 + \nabla`$, the $`U`$ of Lemma 7, $`\nabla^\ell((-1)^j f) = (-1)^{\ell + j} T^\ell f`$.

**Theorem 4.** Let $`Z_0`$ be odd in a run where (152) holds, with $`\lvert S \rvert = k + e`$. Then $`\rho \equiv 1 \pmod 8`$, and:

- (a) At odd $`\ell \ge 3`$, where $`\nabla^2 Z_0 \equiv 4 \pmod 8`$, $`v(\nabla^\ell Z_{j+1}) = \ell + 1`$ exactly where $`v(\nabla^\ell Z_j) \ge \ell + 2`$; where $`8 \mid \nabla^2 Z_0`$, exactly where $`v(\nabla^\ell Z_j) = \ell + 1`$.
- (b) Where $`\nabla^2 Z_0 \equiv 4 \pmod 8`$ and $`\lvert S \rvert \le 2`$, $`\nabla^{\ell+4} Z_j \equiv 16\, \nabla^\ell Z_j \pmod{2^{\ell+6}}`$ at every $`\ell \ge 2`$ and $`j`$.
- (c) Where $`8 \mid \nabla^2 Z_0`$, $`\nabla^{\ell+2} Z_j \equiv 4\, \nabla^\ell Z_j \pmod{2^{\ell+4}}`$ at every $`\ell \ge \lvert S \rvert + 2`$ and $`j`$, and at odd such $`\ell`$, $`\nabla^\ell Z_0 / 2^\ell C_0 \equiv (\rho - \kappa^2)/4 \pmod 4`$.

*Proof.* The $`Z_j`$ lie in $`\mathbb Z_2`$, whose residue field is $`\mathbb F_2`$; $`\mathfrak D`$'s is larger.

- $`\rho \equiv 1 \pmod 8`$. By Theorem 2(c), (152) at $`\ell = 3`$ is $`\kappa^2 \equiv \rho \pmod 8`$. By the residue at even $`\ell`$ in Theorem 2, $`\nabla^2 Z_0/4 \equiv C_0 q_0 P_0 \pmod 2`$, and $`\nabla^2 Z_0/4`$ and $`C_0 P_0 = Z_0`$ lie in $`\mathbb Z_2`$, so $`t = -q_0`$ is $`\equiv 0`$ or $`1 \pmod 2`$, $`t(1 + t)`$ is even, and $`\kappa^2 = 1 + 4t(1 + t) \equiv 1 \pmod 8`$.
- (a) $`\nabla^\ell Z_{j+1} = \nabla^\ell Z_j + \nabla^{\ell+1} Z_j`$. Both terms have $`v \ge \ell + 1`$ by (152), and by Theorem 2(b) $`v(\nabla^{\ell+1} Z_j) = \ell + 1`$ exactly where $`\nabla^2 Z_0 \equiv 4 \pmod 8`$. In $`\mathbb Z_2`$ two terms of valuation exactly $`\ell + 1`$ add to one of valuation at least $`\ell + 2`$.
- $`GP \in 2\mathcal C`$. $`G_j = -2r \sum_{i \lt j} \rho^i`$ with $`\rho = 1 + 4r`$, $`r`$ even, and $`\nabla^i G = -\rho^j (\rho - 1)^i/2`$, of valuation at least $`3i - 1`$, so $`G \in 2\mathcal C`$; $`2\mathcal C \cdot \mathcal C \subseteq 2\mathcal C`$ by the split of $`\nabla^2(fg)`$ in Lemma 5.
- $`T^4 - 16 = 32\nabla + 24\nabla^2 + 8\nabla^3 + \nabla^4`$ maps $`2\mathcal C`$, and the $`f \in \mathcal C`$ with $`v(\nabla^m f) \ge m + 2`$ from $`m = 4`$ on, into the sequences with $`v(\nabla^i) \ge i + 6`$; $`T^2 - 4 = 4\nabla + \nabla^2`$ maps $`\mathcal C`$ to $`v(\nabla^i) \ge i + 3`$ and $`2\mathcal C`$ to $`\ge i + 4`$; $`T`$ raises each bound by 1. By Lemma 7, $`v(\nabla^m P) \ge 2m - \lvert S \rvert \ge m + 2`$ from $`m = \lvert S \rvert + 2`$ on.
- (b) $`\nabla^{\ell+4} Z_j - 16\nabla^\ell Z_j`$ is $`C_0`$ times $`(1 + t)(\nabla^{\ell+4} - 16\nabla^\ell)P - \kappa(\nabla^{\ell+4} - 16\nabla^\ell)(GP)`$ plus $`(-1)^{\ell+j} T^\ell (T^4 - 16)(-tP + \kappa GP)`$, at $`j`$. Here $`t`$ is odd, so $`1 + t`$ is even, $`v(\nabla^{\ell+4} P) \ge \ell + 6`$ as $`\lvert S \rvert \le 2`$, and $`v(16\nabla^\ell P) \ge \ell + 5`$; the $`GP`$ term has $`v \ge \ell + 6`$ by $`2\mathcal C`$, and the last by the bounds for $`T^4 - 16`$.
- (c) The same with $`\nabla^{\ell+2} - 4\nabla^\ell`$ and $`T^2 - 4`$: $`t`$ is even, and $`v(\nabla^m P) \ge m + 2`$ at $`m = \ell`$ and $`\ell + 2`$. For the value, at odd $`\ell \ge \lvert S \rvert + 2`$ the terms in $`P`$ and $`GP`$ have $`v \ge \ell + 2`$, and $`B = qP = -tP + \kappa GP \in 2\mathcal C`$, so $`T^\ell B_0 \equiv 2^\ell (B_0 + \ell\, \nabla B_0/2) \pmod{2^{\ell+2}}`$, with $`\nabla B_0/2`$ even. With $`G_0 = 0`$, $`G_1 = (1 - \rho)/2`$ and $`\nabla P_0/2 \equiv q_0 P_0 \equiv 0 \pmod 2`$ from the proof of Theorem 2, $`\nabla^\ell Z_0/2^\ell C_0 \equiv -(B_0 + \nabla B_0/2) \equiv t + (\rho - 1)/4 \equiv (\rho - \kappa^2)/4 \pmod 4`$. ∎

So at odd $`\ell \ge 3`$ the bound of (152) is reached at the $`j`$ of one parity or of none, as $`\nabla^2 Z_0 \bmod 8`$ says, and at $`j = 0`$ the residue decides the parity. At $`\lvert S \rvert \le 2`$ the parity depends only on $`\ell \bmod 4`$. Where $`8 \mid \nabla^2 Z_0`$, from $`\ell = \lvert S \rvert + 2`$ on, the bound is reached at every odd $`\ell`$ and $`j`$ or at none, as $`\rho \equiv \kappa^2 \pmod{16}`$ or not; by Lemma 6 that depends only on the class.

**(156) where $`8 \mid \nabla^2 Z_0`$.** [law156.py](weights-2-adic/law156.py) finds a run with $`Z_0`$ odd and $`8 \mid \nabla^2 Z_0`$ in each of the 32 classes, and at each the bound not reached at the least odd $`\ell \ge \lvert S \rvert + 2`$. So $`\rho \equiv \kappa^2 \pmod{16}`$ in every class, and the odd bound is reached at no odd $`\ell \ge \lvert S \rvert + 2`$ and no $`j`$, at every $`\mathfrak n`$ with $`8 \mid \nabla^2 Z_0`$. The values of heegner49.py at its defaults give 29 classes. At the primes below 150 the runs with $`Z_0`$ odd in six classes all have $`\nabla^2 Z_0 \equiv 4 \pmod 8`$, and the other three come from products of two primes of norm below 3,000, at $`j \le 6`$: $`(u, k_3) = (\bar z_7\sqrt{-7}, \text{even})`$ at $`\mathfrak n`$ over $`11 \cdot 71`$, $`(-\bar z_7, \text{odd})`$ over $`37 \cdot 43`$ and $`(-z_7\sqrt{-7}, \text{even})`$ over $`29 \cdot 37`$, each at $`\ell = 5`$. ∎

What is left of (156) is checked only: at $`\ell \lt \lvert S \rvert + 2`$ where $`8 \mid \nabla^2 Z_0`$, the period 4 at $`\lvert S \rvert = 3`$, and the same half at every $`\ell`$ with one prime. The last does not follow from the premises of Theorem 4: over $`\mathbb Z`$, $`Z_j = (-1)^j (1 + 2j)`$ meets them with $`\lvert S \rvert = 1`$, and $`v(\nabla^\ell Z_0) = \ell + v_2(\ell + 1)`$ at odd $`\ell`$, so the bound is reached at $`\ell = 5`$ and not at $`\ell = 3`$.

law156.py checks Theorem 4 on the same 204 runs: (a) at all 8,568 pairs $`(\ell, j)`$, (b) at all 4,840 pairs with $`\lvert S \rvert \le 2`$, and (c) at all 5,652; and on the 96 runs at one prime below 150 with $`j \le 31`$, at all 20,160, 18,954 and 15,282. As controls, (b) with period 2 fails at 770 of 5,720, (c) at $`\ell \lt \lvert S \rvert + 2`$ fails at 288 of 2,148, and without $`E_j`$ (a), (b) and (c) fail at 1,289 of 6,300, 1,898 of 3,795 and 1,994 of 4,010. [Law156.lean](../lean/ThetaLaws/Weights/Law156.lean) formalizes (a)–(c) without the value in (c), with $`\mathbb Z_2`$ as a set of values with residues 0 and 1.

## 8. What the statements could become

- (137) holds at every pair $`0 \le j \lt j'`$, not only $`j' \le 4`$ (Theorem 1), and the display holds at every pair with $`j' - j`$ even when the Euler factors are kept.
- In (152), "$`Z_{j+n} \equiv Z_j \pmod{2^{v_2(n)+1}}`$ at $`n \le 4`$" holds at every $`n`$, by Section 7, without (152).
- In (152), the bound at even $`\ell`$ is reached either at every even $`\ell`$ and $`j`$ of a run or at none, as $`\nabla^2 Z_0 \bmod 8`$ says (Theorem 2).
- In (152), the bound at odd $`\ell`$ is reached at every odd $`\ell \le 31`$ of a run or at none at $`j = 0`$, in all 96 runs of reach152.py; (156) says where, and Theorem 4 proves part of it.

## 9. The checks

Output is in [proofs_weights-2-adic.txt](../results/proofs_weights-2-adic.txt), on the 31 $`\mathfrak n`$ and 496 values per weight of heegner49.py at $`d = 7`$ with its defaults, $`j \le 15`$.

- [units.py](weights-2-adic/units.py): $`f_u = 1 + e - g`$ at all 32 classes (Lemma E), the residues $`\bar\alpha(1 - \alpha) \bmod 8`$ of Proposition 2, and the conductor parities of Lemma 6.
- [pairs.py](weights-2-adic/pairs.py): Theorem 1 at every pair $`0 \le j \lt j' \le 15`$, 59,520 pairs, all passing; one bit more than $`b`$ fails at 10,540 of them. Proposition 2 at all 27,146 pairs with $`j' - j`$ even and both values nonzero; one bit more fails at 9,856.
- [steps.py](weights-2-adic/steps.py): Theorem 2 and the finite part of (152), above.
- [reach.py](weights-2-adic/reach.py), output in [proofs_weights-2-adic-reach.txt](../results/proofs_weights-2-adic-reach.txt): the witnesses of Proposition R. As controls, the least prime with $`\rho \ge 1`$ has $`\delta_0(u) \gt 0`$ in all 31 classes that have one below 3,000, and the least with $`\rho = 0`$ and $`m \ge 1`$ has $`\delta_1(-u) \gt 0`$ in all 14 classes with a good place.
- [reach152.py](weights-2-adic/reach152.py), output in [proofs_weights-2-adic-reach152.txt](../results/proofs_weights-2-adic-reach152.txt), on the 96 runs with $`Z_0`$ odd at one prime below 150 with $`j \le 31`$: the witnesses of Proposition S, 18 runs with $`c = 2`$ and 14 with $`c = 3`$, each also with $`v(\nabla Z_0) = v(\nabla^2 Z_0) = 2`$; and the period itself at all 1,560 pairs $`(\ell, \ell + 2^{c+1})`$ in all 96 runs. As controls, without $`E_j`$ the period fails in 39 of 69 runs, and the odd bound is not reached in 38 of 56 runs with $`c = 2`$ and 26 of 40 with $`c = 3`$. With $`u`$ for $`u_j`$ the sequence has the same shape, and the period holds there too.
- [law156.py](weights-2-adic/law156.py), output in [proofs_weights-2-adic-law156.txt](../results/proofs_weights-2-adic-law156.txt) [proofs_weights-2-adic-law156-deep.txt](../results/proofs_weights-2-adic-law156-deep.txt) and, on the products of two primes, [proofs_weights-2-adic-law156-products.txt](../results/proofs_weights-2-adic-law156-products.txt): Theorem 4 and the witnesses of (156) where $`8 \mid \nabla^2 Z_0`$, above.
