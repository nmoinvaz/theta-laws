# Proofs: congruences between weights at split p

The statements are on [cm8.md](../docs/cm8.md), the values $`X_j`$ are defined at (134) on [cm7.md](../docs/cm7.md), and the notation is on [notation.md](../docs/notation.md). The finite checks are [weights-p-adic/constants.py](weights-p-adic/constants.py) and [weights-p-adic/sign.py](weights-p-adic/sign.py), with output in [proofs_weights-p-adic.txt](../results/proofs_weights-p-adic.txt) and [proofs_weights-p-adic-sign.txt](../results/proofs_weights-p-adic-sign.txt).

| Law | Status | Rests on |
|---|---|---|
| (148) | proved, citing Hida–Tilouine | Theorem W below: the Katz measure of Hida–Tilouine, Tate's local constants, the Hasse invariant |
| (138) at $`j \ge 1`$, with $`E_j = a_{\mathfrak q}^2`$ | proved, citing Hida–Tilouine | Theorem W |
| (138) at $`j = 0`$ | proved, citing Hida–Tilouine and Burungale–Flach | Theorem W; Lemma I below, from Theorem 1 of [two-adic.md](two-adic.md) |
| (138) with $`E_j = 1`$ at $`j \ge 1`$ | false at $`(p, d) = (7, 19)`$ | counterexample below |
| (142) | proved, citing Hida–Tilouine | Theorem W |
| (139) at $`a = 0`$ | proved | Theorem W |
| (139) at $`a = 1`$ | proved, citing Hida–Tilouine and Burungale–Flach; in Lean, `law139_one` | (138) at $`j = 0`$ and Lemma I |
| (139) at $`a = 2`$ | no route found: needs $`p^2 \mid X_{p-1}`$, while the measure gives $`X_{p-1}`$ only mod $`p`$ | |
| (48) and (49) at split $`p`$ | proved, citing Hida–Tilouine and Betina–Hsieh | the same measure, with the local constant at $`p`$ of Betina–Hsieh (4.13); see the last section |

(138) has two forms. In one $`E_j = 1`$ for $`j \ge 1`$. In the other $`E_j = a_{\mathfrak q}^2`$ for $`j \ge 1`$, with $`a_{\mathfrak q}^2`$ the same at both $`\mathfrak q`$. They agree at $`p = 3`$ and 5, where $`a_{\mathfrak q}^2 \equiv \pm 1`$. At $`(p, d) = (7, 19)`$, $`a_{\mathfrak q} = \pm 3`$ and $`a_{\mathfrak q}^2 \equiv 2 \pmod 7`$, so the first form fails wherever $`7 \nmid X_1`$. At the prime over 11 and $`u = 1`$, $`X_1 = 18`$ and $`X_7 = 11397821952 \equiv -2 \cdot 18 \pmod 7`$, not $`\pm 18`$. Part D of the checks gives three more.

## Setting

Let $`K = \mathbb Q(\sqrt{-d})`$ with $`d \in \{1, 2, 7, 11, 19, 43\}`$. These have class number 1. $`D_K`$ is the discriminant, $`\mathcal O_K = \mathbb Z + \tau_K \mathbb Z`$ with $`\tau_K = i`$, $`\sqrt{-2}`$ or $`(1 + \sqrt{-d})/2`$, and $`e_K = (\mathcal O_K^\times : \{\pm 1\})`$ is 2 over $`\mathbb Q(i)`$ and 1 otherwise.

Fix $`\mathfrak n`$, the unit $`u`$ and the parity, and write $`\varphi_j = \varphi_u^{(j)}`$. On principal ideals prime to its conductor, $`\varphi_j((\beta)) = \zeta_j(\beta)\, \beta^{2j+1}`$ with $`\zeta_j(\beta)`$ a root of unity in $`K`$. Here $`\zeta_j = \varepsilon\, (\cdot/\mathfrak n)`$, and over $`\mathbb Q(i)`$ it is $`\varepsilon^{2j+1} (\cdot/\mathfrak n)`$. Let $`\mathfrak c`$ be the conductor, so $`N\mathfrak c = N\mathfrak f\, N\mathfrak n`$ in the notation of (134) and (145). Over $`\mathbb Q(i)`$, $`\varepsilon^{2j+1}`$ is $`\varepsilon`$ or $`\bar\varepsilon`$, so $`\mathfrak c`$ does not depend on $`j`$.

Then

```math
X_j = \frac{j!\, (2^s N\mathfrak c)^{(2j+1)/4}\, \lvert L(\varphi_j, j + 1) \rvert}{\pi^{j+1}\, \Omega^{2j+1}}
```

with $`\Omega`$ of cm8.md and $`s = 0`$ except over $`\mathbb Q(i)`$. There $`s`$ is the same at every weight, as cm8.md records.

Let $`p`$ be an odd prime that splits in $`K`$ and does not divide $`\mathfrak n`$. Then $`p \nmid 2d\, N\mathfrak c`$.

- Fix an embedding $`i_p`$ of $`\bar{\mathbb Q}`$ into $`\mathbb C_p`$, and let $`\mathfrak q`$ be the prime of $`K`$ it induces.
- Let $`\mathfrak D`$ be the completion of the ring of integers of the maximal unramified extension of $`\mathbb Q_p`$.
- Write $`\mathfrak q = (\pi_{\mathfrak q})`$, $`\alpha_{\mathfrak q} = \varphi_0(\mathfrak q)`$ and $`a_{\mathfrak q} = \alpha_{\mathfrak q} + \bar\alpha_{\mathfrak q}`$.

Every congruence below is in $`\mathfrak D`$, through $`i_p`$. The $`X_j`$ are real algebraic numbers by Step 6 and integers at every $`\mathfrak n`$ computed. For integers these are the congruences of cm8.md.

The Euler factor of cm8.md is $`E_j = \prod_{\mathfrak q' \mid p} (1 - \varphi_j(\mathfrak q')/p^{j+1})`$, with each factor read in $`K_{\mathfrak q'}`$. Reading in $`K_{\bar{\mathfrak q}}`$ is $`i_p`$ after complex conjugation, so $`E_j = i_p(E_j^{\mathrm{alg}})`$ with

```math
E_j^{\mathrm{alg}} = \Bigl(1 - \frac{\varphi_j(\mathfrak q)}{p^{j+1}}\Bigr) \Bigl(1 - \frac{\overline{\varphi_j(\bar{\mathfrak q})}}{p^{j+1}}\Bigr) \in K.
```

## Theorem W

Fix $`j_0 \ge 0`$ and write $`j = j_0 + (p - 1)t`$. There are a unit $`K_1 \in \mathfrak D^\times`$, a sign $`\epsilon`$, signs $`\sigma_t`$, a $`\mathfrak D`$-valued measure $`\nu`$ on a profinite group $`G`$, and a continuous $`\psi: G \to 1 + p\mathfrak D`$, such that for every $`t \ge 0`$

```math
\int_G \psi^t \, d\nu = \sigma_t\, \epsilon^t\, K_1\, [a_{\mathfrak q}^2]^{-t}\, E_j X_j.
```

Here $`[a_{\mathfrak q}^2]`$ is the Teichmüller lift of $`a_{\mathfrak q}^2 \bmod p`$.

The proof takes six steps.

### Step 1: the characters

Let $`\lambda_j = \varphi_j N^{-(j+1)}`$. On $`(\beta)`$ prime to $`\mathfrak c`$, $`\lambda_j((\beta)) = \zeta_j(\beta)\, \beta^j \bar\beta^{-(j+1)}`$. Let $`\chi((\beta)) = (\beta/\bar\beta)^{p-1}`$ for every $`\beta \ne 0`$. It is well defined, since a unit $`v`$ gives $`(v/\bar v)^{p-1} = v^{2(p-1)} = 1`$: $`v^4 = 1`$ and $`4 \mid 2(p - 1)`$.

So $`\chi`$ is a Hecke character of conductor 1. Over $`\mathbb Q(i)`$, $`\varepsilon^{2(p-1)} = 1`$, so $`\zeta_{j+p-1} = \zeta_j`$ in every case, and

```math
\lambda_{j_0 + (p-1)t} = \lambda_{j_0}\, \chi^t.
```

In the convention of Hida and Tilouine (0.3), with the CM type $`\Sigma = \{c\}`$, $`\lambda_j(x_\infty) = \bar x^{1+j} x^{-j}`$. This is the infinity type $`m_0 \Sigma + d(1 - c)`$ with $`m_0 = 1`$ and $`d = j \ge 0`$.

### Step 2: the Katz measure

We cite [Hida–Tilouine, Anti-cyclotomic Katz p-adic L-functions and congruence modules, Ann. Sci. ÉNS 26 (1993), Theorem II](https://www.numdam.org/article/ASENS_1993_4_26_2_189_0.pdf). Take $`M = K`$ and $`F = \mathbb Q`$. The hypotheses hold as follows.

- (0.1): $`p`$ splits in $`K`$. Theorem II has no condition on $`p`$ beyond (0.1); only Theorem I asks $`p \gt 2`$.
- (0.2a, b): $`\Sigma = \{c\}`$ is a $`p`$-adic CM type. Its prime $`\mathfrak P`$, induced by $`i_p \circ c`$, is $`\bar{\mathfrak q}`$, so $`\mathfrak P^c = \mathfrak q`$.
- The conductor: take $`\mathfrak C = \mathfrak c`$, prime to $`p`$. Its split part is $`\mathfrak F \mathfrak F_c`$ with conditions (4.3a). For each pair of conjugate split primes, put the higher power in $`\mathfrak F`$ and the other in $`\mathfrak F_c`$.
- (i): every prime of $`\mathfrak F`$ divides the conductor of $`\lambda_j`$, which is $`\mathfrak c`$.
- (ii): $`m_0 = 1 \gt 0`$ and $`d = j \ge 0`$, by Step 1.
- (0.9a, b): $`\delta`$ with $`\delta^c = -\delta`$ and $`\mathrm{Im}(\delta^\sigma) = \sqrt{\lvert D_K \rvert}/2`$. The pairing $`\mathrm{Tr}(x \bar y / 2\delta)`$ takes $`(1, \tau_K)`$ to $`\pm 1`$, so it induces $`\mathcal O_K \wedge \mathcal O_K \cong \mathbb Z`$.

Theorem II gives a $`\mathfrak D`$-valued measure $`\mu`$ on the ray class group $`G = G_\infty(\mathfrak C)`$ mod $`\mathfrak C p^\infty`$. For every $`j \ge 0`$,

```math
\int_G \hat\lambda_j \, d\mu = \Omega_p^{1+2j}\; i_p(A_j), \qquad A_j = -e_K \Bigl(\frac{2\pi}{\sqrt{\lvert D_K \rvert}}\Bigr)^j j!\; E_j^{\mathrm{alg}}\, \frac{L(\varphi_j, j + 1)}{\Omega_\infty^{1+2j}}.
```

The factors of Theorem II reduce as follows.

- $`W_p(\lambda_j) = 1`$, as $`\lambda_j`$ is unramified at $`p`$.
- $`(-1)^{m_0} = -1`$, $`\Gamma(m_0 + d) = j!`$, $`\sqrt{\lvert D_F \rvert} = 1`$ and $`\pi^d/\mathrm{Im}(\delta)^d = (2\pi/\sqrt{\lvert D_K \rvert})^j`$.
- $`\prod_{\mathfrak L \mid \mathfrak C} (1 - \lambda_j(\mathfrak L)) = 1`$, as every $`\mathfrak L \mid \mathfrak C`$ divides the conductor and Hida–Tilouine set $`\lambda(\mathfrak L) = 0`$ there.
- $`L(0, \lambda_j) = L(\varphi_j, j + 1)`$, primitive.
- At $`\mathfrak P^c = \mathfrak q`$: $`\lambda_j(\mathfrak q) = \varphi_j(\mathfrak q)/p^{j+1}`$. With $`\lambda^*(\mathfrak a) = \lambda(\bar{\mathfrak a})^{-1} N\mathfrak a^{-1}`$ and $`\varphi_j(\mathfrak a)\overline{\varphi_j(\mathfrak a)} = N\mathfrak a^{2j+1}`$, $`\lambda_j^*(\mathfrak q) = \overline{\varphi_j(\bar{\mathfrak q})}/p^{j+1}`$. So the two factors at $`\mathfrak q`$ make $`E_j^{\mathrm{alg}}`$.

The avatar is multiplicative, so $`\hat\lambda_{j_0 + (p-1)t} = \hat\lambda_{j_0} \hat\chi^t`$.

The avatar $`\hat\chi`$ is $`\equiv 1 \pmod p`$ on $`G`$. Take $`\mathfrak a = (\beta)`$ prime to $`\mathfrak C p`$, and its idele $`x_{\mathfrak a}`$, trivial at $`p`$. Then $`\hat\chi(x_{\mathfrak a}) = i_p((\beta/\bar\beta)^{p-1})`$. Both $`i_p(\beta)`$ and $`i_p(\bar\beta)`$ are in $`\mathbb Z_p^\times`$, so this is $`\equiv 1 \pmod p`$. Every class of the finite quotients $`\mathrm{Cl}_K(\mathfrak C p^n)`$ holds an ideal prime to $`\mathfrak C p`$, so these ideles are dense, and $`\hat\chi`$ is continuous.

### Step 3: the complex period

Let $`E/\mathbb Q`$ be the curve with CM by $`\mathcal O_K`$ in the table, with Néron differential $`\omega_E`$ and lattice of periods $`\Lambda_E = c_E \mathcal O_K`$. Each has good reduction at every $`p \nmid 2d`$.

| $`d`$ | $`E`$ | conductor | $`\Delta_E`$ | $`r^4`$ |
|---|---|---|---|---|
| 1 | $`[0,0,0,1,0]`$ | 64 | $`-64`$ | $`1/4`$ |
| 2 | $`[0,1,0,-3,1]`$ | 256 | 512 | 2 |
| 7 | $`[1,-1,0,-2,-1]`$ | 49 | $`-7^3`$ | $`7/16`$ |
| 11 | $`[0,-1,1,-7,10]`$ | 121 | $`-11^3`$ | $`11/16`$ |
| 19 | $`[0,0,1,-38,90]`$ | 361 | $`-19^3`$ | $`19/16`$ |
| 43 | $`[0,0,1,-860,9707]`$ | 1849 | $`-43^3`$ | $`43/16`$ |

Take the test object of Hida–Tilouine (4.4) to be $`E`$, with $`\mathcal O_K`$ acting through $`c`$, $`\omega = \omega_E`$, and $`\mathbb C^\Sigma/\Sigma(\mathcal O_K) = \mathbb C/\mathcal O_K \to \mathbb C/\Lambda_E`$, $`z \mapsto c_E z`$. Then $`\Omega_\infty = c_E`$ and $`\Omega_p = \omega_E/\omega_{\mathrm{can}}`$. The remark after (0.8) says only the ratio $`\Omega_\infty/\Omega_p`$ matters, and $`\omega_E`$ is nowhere vanishing on the smooth model over $`\mathbb Z_{(p)}`$.

Let $`r = \pi\Omega/\lvert c_E \rvert`$. Then $`r^4`$ is the rational number in the table.

- $`\Delta(\mathbb Z + \tau \mathbb Z) = (2\pi)^{12} \eta(\tau)^{24}`$ ([Serre, A Course in Arithmetic, VII.4.4, Theorem 6](https://link.springer.com/book/10.1007/978-1-4684-9884-4)).
- $`\Delta(c\Lambda) = c^{-12}\Delta(\Lambda)`$, and $`\Delta(\Lambda_E) = \Delta_E`$ for the Néron differential.
- So $`\lvert c_E \rvert^{12} = (2\pi)^{12} \lvert \eta(\tau_K) \rvert^{24} / \lvert \Delta_E \rvert`$. With $`\Omega = \lvert \eta(\tau_K) \rvert^2`$, times $`\sqrt 2`$ at $`d = 2`$, this gives $`r^{12} = \lvert \Delta_E \rvert / 2^{12}`$, times $`2^6`$ at $`d = 2`$.

Part A of the checks computes $`r^4`$ from PARI's periods. Since $`E`$ is defined over $`\mathbb R`$, $`\bar\Lambda_E = \Lambda_E`$, so $`\bar c_E / c_E \in \mathcal O_K^\times`$. Hence $`\zeta_E = c_E/\lvert c_E \rvert`$ has $`\zeta_E^4 = \pm 1`$.

### Step 4: the p-adic period

**Lemma H.** $`\Omega_p \in \mathfrak D^\times`$, $`\Omega_p^{p-1} \equiv a_p(E)^{-1} \pmod{p\mathfrak D}`$, and $`a_{\mathfrak q}^2 \equiv \pm a_p(E)^2 \pmod p`$.

*Proof.* $`\omega_{\mathrm{can}} = i_*(dt/t)`$ for an isomorphism $`i`$ of the formal multiplicative group onto $`\hat E`$ over $`\mathfrak D`$ (Hida–Tilouine before (4.4a)). Both $`\omega_E`$ and $`\omega_{\mathrm{can}}`$ generate the invariant differentials of $`\hat E`$ over $`\mathfrak D`$, so $`\Omega_p`$ is a unit.

For a formal group $`\Phi`$ over an $`\mathbb F_p`$-algebra with invariant differential $`\omega`$, let $`A(\Phi, \omega)`$ be the coefficient of $`z^p`$ in $`[p](z)`$, for a parameter $`z`$ with $`\omega = (1 + O(z))\, dz`$. It has these properties.

- It does not depend on $`z`$.
- $`A(\Phi, c\,\omega) = c^{1-p} A(\Phi, \omega)`$.
- It is unchanged by isomorphisms.
- $`A(\hat{\mathbb G}_m, dt/t) = 1`$, as $`(1 + t)^p - 1 \equiv t^p`$.

For $`E`$ over $`\mathbb F_p`$, write $`[p] = V \circ \phi`$ with $`\phi`$ the Frobenius, $`\phi(z) = z^p`$, and $`V`$ its dual ([Silverman, AEC, III.6.1–6.2](https://link.springer.com/book/10.1007/978-0-387-09494-6)). So $`[p](z) = V'(0) z^p + O(z^{2p})`$, and $`V'(0)`$ is the scalar by which $`V`$ acts on $`\omega`$ (AEC IV.4.3). As $`\phi + V = [a_p]`$ (AEC V.2.3.1 and III.6.2), with $`\phi^*\omega = 0`$ (AEC II.4.2c) and $`[a_p]^*\omega = a_p \omega`$ (AEC III.5.2, III.5.3), $`A(\hat E, \omega_E) = a_p \bmod p`$.

Reduce $`\omega_E = \Omega_p\, \omega_{\mathrm{can}}`$ mod $`p`$. Then $`a_p \equiv \Omega_p^{1-p} A(\hat E, \omega_{\mathrm{can}}) = \Omega_p^{1-p}`$.

For the last claim: $`\alpha_{\mathfrak q} = \zeta_0(\pi_{\mathfrak q})\pi_{\mathfrak q}`$ has norm $`p`$. So does the Frobenius $`\psi_E(\mathfrak q) \in \mathcal O_K`$ of $`E`$ at $`\mathfrak q`$, with $`a_p(E) = \mathrm{Tr}\, \psi_E(\mathfrak q)`$ (Deuring; [Silverman, Advanced Topics, Theorem II.10.5](https://link.springer.com/book/10.1007/978-1-4612-0851-8)). The elements of norm $`p`$ are $`v\pi_{\mathfrak q}`$ and $`v\bar\pi_{\mathfrak q}`$ with $`v`$ a unit.

- Where the units are $`\pm 1`$, every such element has trace $`\pm t`$, with $`t = \mathrm{Tr}\, \pi_{\mathfrak q}`$, so $`a_{\mathfrak q}^2 = a_p(E)^2 = t^2`$.
- Over $`\mathbb Q(i)`$, with $`\pi_{\mathfrak q} = x + yi`$, the traces are $`\pm 2x`$ and $`\pm 2y`$, and $`4x^2 + 4y^2 = 4p`$.

∎

In particular $`[a_{\mathfrak q}^2] = \pm [a_p(E)^2]`$. Where the units are $`\pm 1`$, the trace argument also gives $`a_{\bar{\mathfrak q}} = \pm a_{\mathfrak q}`$. Over $`\mathbb Q(i)`$ at $`p = 5`$, part C of the checks finds $`\lvert a_{\mathfrak q} \rvert = \lvert a_{\bar{\mathfrak q}} \rvert = 2`$ in all eight families. That is a finite check, as $`a_{\mathfrak q}`$ depends only on $`\varepsilon(2 \pm i)`$ and a sign.

### Step 5: root numbers

**Lemma R.** For every $`j`$, $`L(\varphi_j, j + 1) = W_j\, \overline{L(\varphi_j, j + 1)}`$ with $`W_j \in \bar{\mathbb Q}`$ and $`i_p(W_j) \in \mathfrak D^\times`$. With $`\gamma \in \mathcal O_K`$ a generator of $`\mathfrak d_K \mathfrak c`$,

```math
W_{j + p - 1} = W_j\, (\gamma/\bar\gamma)^{p-1}.
```

*Proof.* We use [Tate, Number theoretic background, Corvallis 1979, §3](https://ncatlab.org/nlab/files/TateNumberTheory.pdf). Let $`\chi_j`$ be the idele class character of $`\lambda_j`$, so $`\chi_{j,\infty}(z) = z^{-j} \bar z^{j+1} = z^{-(2j+1)} \lVert z \rVert^{j+1}`$.

Tate (3.5.4) at $`s = 0`$ reads $`L(\chi_j, 0) = \varepsilon(\chi_j, 0) L(\chi_j^{-1}, 1)`$. The archimedean factors are both $`\Gamma_{\mathbb C}(j + 1)`$, by (3.1.2), since $`\chi_{j,\infty}^{-1}\lVert z \rVert = \bar z^{-(2j+1)}\lVert z \rVert^{j+1}`$. The finite parts are $`L(\varphi_j, j + 1)`$ and $`\sum \lambda_j(\mathfrak a)^{-1} N\mathfrak a^{-1} = \overline{L(\varphi_j, j + 1)}`$. So $`W_j = \varepsilon(\chi_j, 0) = \prod_v \varepsilon(\chi_{j,v}, \psi_v, dx_v)`$, with $`\psi = \psi_{\mathbb Q} \circ \mathrm{Tr}`$.

At every finite $`v`$, $`\gamma`$ has valuation $`n(\psi_v) + a(\chi_{j,v})`$, so it serves as Tate's $`c`$.

- At $`v \nmid \mathfrak d_K \mathfrak c`$, (3.2.6.1) gives 1 for the self-dual measure.
- At $`v \mid \mathfrak d_K\mathfrak c`$, (3.2.6.1) and (3.2.6.2), with $`x = w/\gamma`$, give $`\chi_{j,v}(\gamma) \lVert \gamma \rVert_v^{-1} \tau_v \cdot \mathrm{vol}_v`$.
- Here $`\tau_v = \sum_w \chi_{j,v}^{-1}(w) \psi_v(w/\gamma)`$ over $`w \in (\mathcal O_v/\mathfrak p_v^{a})^\times`$ where $`\chi_{j,v}`$ is ramified, and $`\tau_v = 1`$ where it is not.

As $`\chi_j`$ is trivial on $`K^\times`$ and unramified away from $`\mathfrak c`$,

```math
\prod_{v \mid \mathfrak d_K \mathfrak c} \chi_{j,v}(\gamma) = \chi_{j,\infty}(\gamma)^{-1} = \gamma^j \bar\gamma^{-(j+1)}.
```

At infinity (3.2.5) gives $`i^{\pm(2j+1)}`$, with the sign set by $`\psi_\infty`$. From $`j`$ to $`j + p - 1`$ that factor changes by $`(-1)^{p-1} = 1`$, and $`\chi_{j,\infty}(\gamma)^{-1}`$ by $`(\gamma/\bar\gamma)^{p-1}`$.

The $`\tau_v`$ do not change, as $`\chi_{j+p-1}\chi_j^{-1}`$ is the unramified $`\chi`$. Nor do the volumes and $`\lVert \gamma \rVert_v`$.

Each factor is a $`p`$-adic unit.

- $`\gamma`$ is prime to $`p`$.
- The norms $`\lVert \gamma \rVert_v`$ and the volumes are built from $`N\mathfrak p_v`$ with $`v \nmid p`$.
- $`\tau_v`$ is an algebraic integer. Under every embedding it is the Gauss sum of a primitive character of $`(\mathcal O_v/\mathfrak p_v^a)^\times`$, of absolute value squared $`N\mathfrak p_v^a`$. So $`\tau_v`$ divides $`N\mathfrak p_v^a`$, which is prime to $`p`$.

∎

At $`d = 11`$, 19 and 43, part B of the checks computes $`W_j`$ from the approximate functional equation of twist.py, which is how the $`X_j`$ are computed. There $`W_{j+1}/W_j = -\gamma/\bar\gamma`$, at all 365 ratios with $`j = 0, 1`$, to $`4 \cdot 10^{-13}`$. That is the step $`p - 1 = 1`$ of the same computation, where $`i^{\pm 2} = -1`$.

### Step 6: assembly

Let $`L_j = L(\varphi_j, j + 1)`$. Choose $`e_{j_0}`$ with $`e_{j_0}^2 = W_{j_0}`$, equal to $`L_{j_0}/\lvert L_{j_0} \rvert`$ if $`L_{j_0} \ne 0`$. Let $`g = (\gamma/\bar\gamma)^{(p-1)/2} \in K`$.

By Lemma R, $`(L_j/\lvert L_j \rvert)^2 = (e_{j_0} g^t)^2`$ wherever $`L_j \ne 0`$. So $`L_j = \sigma_t \lvert L_j \rvert\, e_{j_0} g^t`$ with $`\sigma_t = \pm 1`$, and $`\sigma_t = 1`$ where $`L_j = 0`$. Put in the definition of $`X_j`$, $`\Omega_\infty = \lvert c_E \rvert \zeta_E`$ and $`r`$, and let $`R = r\, (2^s N\mathfrak c)^{-1/4}`$. Then

```math
A_j = \sigma_t\, E_j^{\mathrm{alg}} X_j\, C\, \kappa^t, \qquad C = -e_K e_{j_0} R\, \zeta_E^{-1} H^{j_0}, \quad H = \frac{2 R^2}{\sqrt{\lvert D_K \rvert}\, \zeta_E^2}, \quad \kappa = g H^{p-1}.
```

Let $`y = (\gamma/\bar\gamma) H^2 = 4 r^4 (\gamma/\bar\gamma)/(\lvert D_K \rvert\, 2^s N\mathfrak c\, \zeta_E^4)`$. This lies in $`K`$, as $`r^4 \in \mathbb Q`$ and $`\zeta_E^4 = \pm 1`$, and $`i_p(y) \in \mathbb Z_p^\times`$. As $`p - 1`$ is even, $`\kappa = y^{(p-1)/2}`$, and $`i_p(\kappa) \equiv \pm 1 \pmod p`$ by Euler's criterion.

With Step 2 and $`E_j = i_p(E_j^{\mathrm{alg}})`$:

```math
\int_G \hat\lambda_{j_0} \hat\chi^t \, d\mu = \sigma_t\, E_j X_j\, K_1\, \bigl(\Omega_p^{2(p-1)}\, i_p(\kappa)\bigr)^t, \qquad K_1 = \Omega_p^{2j_0+1}\, i_p(C).
```

By Lemma H, $`\Omega_p^{2(p-1)} i_p(\kappa) = \epsilon\, [a_{\mathfrak q}^2]^{-1} u_1`$ with $`\epsilon = \pm 1`$ and $`u_1 \in 1 + p\mathfrak D`$.

$`K_1`$ is a unit, factor by factor.

- $`\Omega_p`$, by Lemma H.
- $`e_K \in \{1, 2\}`$, with $`p`$ odd.
- $`e_{j_0}`$, as its square is $`W_{j_0}`$ (Lemma R).
- $`R`$, as $`R^4 = r^4/(2^s N\mathfrak c)`$ is a rational $`p`$-adic unit.
- $`\zeta_E`$, a root of unity.
- $`H`$, as $`H^2 = y\, \bar\gamma/\gamma`$.

Theorem W follows with $`\nu = \hat\lambda_{j_0} \mu`$ and $`\psi = \hat\chi\, u_1^{-1}`$, which is $`\equiv 1 \pmod p`$ by Step 2. Since $`E_j^{\mathrm{alg}} \ne 0`$ (its factors have absolute value $`\ne 1`$) and $`C \kappa \ne 0`$, $`X_j = A_j/(\sigma_t E_j^{\mathrm{alg}} C \kappa^t)`$ is algebraic. ∎

## The laws

Let $`Y_t = \int_G \psi^t \, d\nu`$. As $`\psi \equiv 1 \pmod p`$ and $`\nu`$ is $`\mathfrak D`$-valued,

```math
(\nabla^\ell Y)_t = \sum_{i=0}^{\ell} (-1)^{\ell - i} \binom{\ell}{i} Y_{t+i} = \int_G \psi^t (\psi - 1)^\ell \, d\nu \in p^\ell \mathfrak D.
```

### (148)

The statement: $`d \in \{7, 11, 19, 43\}`$, $`p`$ odd, split and prime to $`\mathfrak n`$. In a class $`j = j_0 + (p - 1)t`$, $`0 \le j_0 \lt p - 1`$, with $`p \nmid E_{j_0} X_{j_0}`$, let $`Z_j = \pm [a_{\mathfrak q}^2]^{-t} E_j X_j`$ with the signs that make $`Z_j \equiv Z_{j_0} \pmod p`$. Then $`\nabla^\ell Z_j \equiv 0 \pmod{p^\ell}`$ for every $`\ell`$, with $`(\nabla Z)_j = Z_{j+p-1} - Z_j`$.

Theorem W gives $`Y_0 = \sigma_0 K_1 E_{j_0} X_{j_0}`$, a unit, and $`Y_t \equiv Y_0 \pmod p`$ for every $`t`$.

So $`[a_{\mathfrak q}^2]^{-t} E_j X_j = \sigma_t \epsilon^t K_1^{-1} Y_t \equiv \sigma_t \epsilon^t \sigma_0 E_{j_0} X_{j_0} \pmod p`$. Signs that make $`Z_j \equiv Z_{j_0}`$ exist. As $`p`$ is odd and $`p \nmid Z_{j_0}`$, they are unique: $`Z_j = \pm K_1^{-1} Y_t`$ with one sign for the whole class. Hence $`\nabla^\ell Z_j = \pm K_1^{-1} \nabla^\ell Y_t \equiv 0 \pmod{p^\ell}`$. ∎

Nothing here uses $`d \ge 7`$, so (148) holds as stated over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-2})`$ as well. Part E of the checks recomputes $`\nabla^\ell Z`$ at $`(d, p) = (11, 3)`$, $`\ell \le 3`$, and $`(19, 5)`$, $`\ell \le 2`$: all 198 differences pass.

### (138)

The statement, at $`(p, d) = (5, 1)`$, $`(3, 2)`$, $`(3, 11)`$, $`(5, 19)`$ and $`(7, 19)`$: $`X_{j+p-1} \equiv \pm E'_j X_j \pmod p`$ with $`E'_0 = N_{\mathfrak q} N_{\bar{\mathfrak q}}`$ and $`E'_j = a_{\mathfrak q}^2`$ for $`j \ge 1`$.

Take any $`j_0 = j \ge 0`$, at $`t = 0`$ and 1. Theorem W and $`Y_1 \equiv Y_0`$, divided by the unit $`K_1`$, give

```math
X_{j+p-1} \equiv \pm\, [a_{\mathfrak q}^2]\, \frac{E_j}{E_{j+p-1}}\, X_j \pmod p.
```

For $`m \ge 1`$, each factor of $`E_m`$ is $`1 - \alpha^m/\bar\alpha^{m+1}`$ with $`\alpha`$ of valuation 1 and $`\bar\alpha`$ a unit, so $`E_m \equiv 1 \pmod p`$. This makes $`X_j`$ $`p`$-integral for $`j \ge 1`$, by Theorem W at $`t = 0`$. At $`j \ge 1`$ it gives $`X_{j+p-1} \equiv \pm a_{\mathfrak q}^2 X_j`$, which is (138) with $`E_j = a_{\mathfrak q}^2`$.

At $`j = 0`$, the factor of $`E_0`$ at $`\mathfrak q`$ is $`1 - 1/\bar\alpha_{\mathfrak q}`$ in $`K_{\mathfrak q}`$, and $`\bar\alpha_{\mathfrak q} \equiv a_{\mathfrak q}`$ there. As $`N_{\mathfrak q} = (1 - \alpha_{\mathfrak q})(1 - \bar\alpha_{\mathfrak q}) \equiv 1 - \bar\alpha_{\mathfrak q}`$, that factor is $`\equiv -N_{\mathfrak q}/a_{\mathfrak q}`$, and likewise at $`\bar{\mathfrak q}`$. So

```math
E_0 \equiv \frac{N_{\mathfrak q} N_{\bar{\mathfrak q}}}{a_{\mathfrak q} a_{\bar{\mathfrak q}}} \pmod p.
```

Step 4 gives $`a_{\bar{\mathfrak q}} = \pm a_{\mathfrak q}`$ at the five $`(p, d)`$ of (138). So $`X_{p-1} \equiv \pm N_{\mathfrak q} N_{\bar{\mathfrak q}} X_0`$, as $`X_0`$ is $`p`$-integral by Lemma I, so that $`E_0`$ may be replaced mod $`p`$. ∎

**Lemma I.** At the five $`(p, d)`$ of (138), at every unit and parity and every $`\mathfrak n`$ with $`k \ge 1`$, $`i_p(X_0) \in \mathfrak D`$.

*Proof.* Where $`L(\varphi_0, 1) = 0`$, $`X_0 = 0`$. Otherwise use Theorem 1 of [two-adic.md](two-adic.md), which rests on Corollary 1 of [Burungale and Flach](https://arxiv.org/abs/2206.09874):

```math
V^2 = 4 \prod_v N(v)^{f_v/4 - \delta_v/12} \cdot \frac{\lvert Ш(E_D/K) \rvert \prod_v c_v}{\lvert E_D(K)_{\mathrm{tors}} \rvert^2}.
```

Its families are those of (138). cm8.md takes $`\mathfrak n`$, $`u`$, the parity and $`\varphi_u^{(0)}`$ from (108) over $`\mathbb Q(i)`$, from (77)–(80) at $`d = 2`$ and from (103)–(107) at $`d = 11`$ and 19, the scripts heegner24.py, heegner18.py and heegner23.py. These are rows 4, 5 and 2 of the table of two-adic.md, and its Lemma 1 covers every unit and parity in them. Its $`\mathfrak n`$ has $`k \ge 1`$ primes $`p_i \gt 3`$, which holds for (138)'s data: one prime or a product of two, with $`p_i \gt 5`$ over $`\mathbb Q(i)`$ and $`p_i \gt 7`$ elsewhere.

Its normalization is that of (138) up to a power of $`2^{1/4}`$. Two-adic.md has $`V = (N\mathfrak f\, N\mathfrak n)^{1/4} \lvert L(\varphi_u, 1) \rvert/(\pi \lvert \eta(\omega_K) \rvert^2)`$. At $`j = 0`$ the definition of $`X_j`$ above gives $`X_0 = 2^{s/4} V`$ over $`\mathbb Q(i)`$, $`X_0 = V/\sqrt 2`$ at $`d = 2`$ and $`X_0 = V`$ at $`d = 11`$ and 19.

Now read the right side at $`p`$.

- By Lemma 3 of two-adic.md the torsion is $`E_D(K)[2]`$, of order 1, 2 or 4.
- Every place in the product lies over 2 or $`d`$, so the product is a positive real number with a power in $`2^{\mathbb Z} d^{\mathbb Z}`$. At the five $`(p, d)`$, $`p \nmid 2d`$, so it is a $`p`$-adic unit.
- $`\lvert Ш \rvert`$ and the $`c_v`$ are positive integers.

So $`X_0^2`$ is a $`p`$-adic unit times $`\lvert Ш \rvert \prod_v c_v`$, and $`v_p(i_p(X_0)) \ge 0`$. ∎

### (142)

Here $`p = 3`$ and $`d = 2`$ or 11. Since $`\psi \equiv 1 \pmod 3`$, $`\psi^3 - 1 = (\psi - 1)(\psi^2 + \psi + 1) \equiv 0 \pmod 9`$. So $`Y_{t+3} \equiv Y_t \pmod 9`$, which is $`j \mapsto j + 6`$. With $`[a_{\mathfrak q}^2] = 1`$ (as $`a_{\mathfrak q}^2 \equiv 1 \pmod 3`$), $`u_1^3 \equiv 1 \pmod 9`$ and $`E_{j+6} \equiv 1 \pmod 9`$, this gives $`X_{j+6} \equiv \pm E_j X_j \pmod 9`$. No integrality of $`X_0`$ is needed, as $`E_j X_j \in \mathfrak D`$ by Theorem W. ∎

### (139)

At $`a = 0`$ the claim is $`v_p(X_{p-1}) \ge 0`$, which is the integrality above. At $`a = 1`$, $`p \mid N_{\mathfrak q} N_{\bar{\mathfrak q}}`$, so (138) at $`j = 0`$ and Lemma I give $`X_{p-1} \equiv 0 \pmod p`$. ∎

At $`a = 2`$ both $`N_{\mathfrak q}`$ are $`\equiv 0 \pmod p`$, so $`v_p(E_0) \ge 2`$. The claim $`p^2 \mid X_{p-1}`$ would need $`Y_1 \equiv Y_0 \pmod{p^2}`$, which is not a property of the measure: $`Y_1 - Y_0 = \int (\psi - 1)\, d\nu`$ is only $`\equiv 0 \pmod p`$. cm8.md records that (138) fails mod $`p^2`$ there. No route found.

## (48) and (49) at split p

**Statement.** $`E/\mathbb Q`$ has CM by an order of class number 1 in $`K`$, $`D_K`$ is the discriminant of $`K`$, $`\psi`$ is the Hecke character of $`E`$, $`p \nmid 6N`$ splits in $`K`$, $`k = (p + 1)/2`$, and $`\Omega_j`$ is $`\Omega^+`$ or $`\Omega^-`$ as in cm.md. With $`L`$-series whose coefficients are 0 at $`q \mid N`$, as in cmuniv.py and cmweights.py,

```math
V(k + j) = \frac{(k + j - 1)!\, \pi^{k+j-1} L(\psi^{p+2j}, k + j)}{\Omega_j^{p+2j}}, \qquad W_j = \frac{j!\, \pi^j\, p^{j+1/2} L(\psi^{2j+1} \otimes (\cdot/p), j + 1)}{\Omega_j^{2j+1}},
```

and (49) is $`V(k + j) \equiv (-1/p)^j a_p^{-2j} W_j \pmod p`$. At $`j = 0`$ it is (48).

**The source.** Theorem II of Hida–Tilouine, in the form of (4.13) of [Betina and Hsieh](https://arxiv.org/abs/2202.07286). Their (4.13) restates Theorem II with the factor $`W_p(\lambda)`$ written as $`\lambda_{\mathfrak P}(2\vartheta)/\varepsilon(0, \lambda_{\mathfrak P}, \psi_{K_{\mathfrak P}})`$, with Tate's $`\varepsilon`$ and the standard additive character, and their $`\vartheta`$ is the $`\delta`$ of (0.9). For $`\lambda`$ unramified at $`\mathfrak P`$ both are 1. For $`\lambda_{\mathfrak P}`$ ramified of exponent 1, Gauss sums turn (4.13) into $`N\mathfrak P^{-1}\, G(-2\delta; \lambda_{\mathfrak P})`$, while (0.10) prints $`G(2\delta; \lambda_{\mathfrak P})`$. The two differ by $`\lambda_{\mathfrak P}(-1)`$. Section 5 of Hida–Tilouine itself takes $`(-2\delta)_q`$ as the component of the differential idele at $`q \mid \mathfrak C p`$. With (0.10) as printed the sign below would be $`(-1/p)^{j+1}`$, which part B of [sign.py](weights-p-adic/sign.py) and every check of (48) at split $`p \equiv 3 \pmod 4`$ contradict. So the proof uses (4.13).

The other hypotheses of (4.13): $`p`$ splits (ord), $`\Sigma = \{c\}`$ is a $`p`$-ordinary CM type, $`\vartheta = -\sqrt{D_K}/2`$ with $`\sqrt{D_K} = i\sqrt{\lvert D_K \rvert}`$ satisfies (d1) and (d2) of their §3.5, as $`(2\vartheta)`$ is the different, and both characters below are critical with $`k = 1`$.

**Two characters.** Let $`\mathfrak C`$ be the conductor of $`\psi`$, prime to $`p`$.

- $`\lambda_A = \psi^{p+2j} N^{-(k+j)}`$ has weight $`\Sigma + (k + j - 1)(1 - c)`$ and is unramified at $`p`$. Its Euler factors at $`p`$ are $`\equiv 1 \pmod p`$, as $`\lambda_A(\mathfrak q)`$ and $`\lambda_A(\bar{\mathfrak q})^{-1} p^{-1}`$ have valuation $`k + j - 1 \ge 2`$.
- $`\lambda_B = \psi^{2j+1}\, (N(\cdot)/p)\, N^{-(j+1)}`$ has weight $`\Sigma + j(1 - c)`$ and is ramified of exponent 1 at both primes over $`p`$, so its Euler factors there are 1.
- $`\lambda_A/\lambda_B = \psi^{p-1} N^{-(p-1)/2} (N(\cdot)/p)`$. As the values of the finite part of $`\psi`$ are units of $`\mathcal O_K`$, whose number divides $`p - 1`$, this is $`(\beta/\bar\beta)^{(p-1)/2} (\beta\bar\beta/p)`$ on $`(\beta)`$. Its avatar is $`\equiv 1 \pmod p`$ at every Frobenius by Euler's criterion, so everywhere, by continuity. So the two have the same prime-to-$`p`$ conductor and $`\hat\lambda_A \equiv \hat\lambda_B \pmod p`$.

The factor $`\prod_{\mathfrak l \mid \mathfrak C} (1 - \lambda(\mathfrak l))`$ of (4.13) removes the Euler factors at $`\mathfrak C`$, which are those at $`q \mid N`$, as every prime ramified in $`K`$ divides $`\mathfrak C`$ (otherwise $`a_q(E) = \psi(\mathfrak q) \ne 0`$ at a prime of additive reduction).

**The local factor at $`\mathfrak P = \bar{\mathfrak q}`$.** $`K_{\bar{\mathfrak q}} = \mathbb Q_p`$ through $`x \mapsto i_p(\bar x)`$, so $`2\vartheta`$ maps to $`c_p = i_p(\sqrt{D_K})`$. On units $`\lambda_{B, \mathfrak P}(u) = (u/p)`$, and $`\lambda_{B, \mathfrak P}(p) = \psi(\bar{\mathfrak q})^{2j+1} p^{-(j+1)}`$. Tate's (3.2.6.2) with $`\psi_{\mathbb Q_p}(x) = e^{-2\pi i \{x\}}`$ gives $`\varepsilon = \lambda_{B, \mathfrak P}(p) (-1/p)\, g_p`$, $`g_p = \sum (u/p) e^{2\pi i u/p}`$, and $`g_p^2 = (-1/p)\, p`$ gives

```math
\frac{\lambda_{B, \mathfrak P}(2\vartheta)}{\varepsilon(0, \lambda_{B, \mathfrak P})} = p^j\, \psi(\bar{\mathfrak q})^{-(2j+1)} \Bigl(\frac{c_p}{p}\Bigr) g_p .
```

**Periods.** Let $`c`$ generate the $`\mathcal O_K`$-module $`\mathcal O_K \Lambda_E`$, so $`E' = \mathbb C/c\mathcal O_K`$ has CM by $`\mathcal O_K`$ and $`z \mapsto z`$ is an isogeny $`E \to E'`$ of degree $`f \in \{1, 2, 3\}`$, the conductor of the order. As $`p \nmid f`$, $`dz`$ on $`E'`$ pulls back to the Néron differential of $`E`$ and is a unit multiple of the Néron differential of $`E'`$ at $`p`$. With it, $`\Omega_\infty = c`$ up to a unit of $`\mathcal O_K`$, whose $`(p-1)`$-th power is 1. The isogeny is an isomorphism of formal groups at $`p`$ that keeps the differential, so Lemma H gives $`\Omega_p^{p-1} \equiv a_p^{-1}`$.

Let $`g_\pm`$ generate $`c\mathcal O_K \cap \mathbb R`$ and $`c\mathcal O_K \cap i\mathbb R`$. $`\Omega^+/g_+`$ and $`i\Omega^-/g_-`$ are rationals whose numerators and denominators divide $`2f`$, so $`p`$-units. $`\gamma_\pm = g_\pm/c \in \mathcal O_K`$ has $`\gamma_\pm/\bar\gamma_\pm \in \mathcal O_K^\times`$, as $`\bar c\mathcal O_K = c\mathcal O_K`$. So $`(\gamma_\pm)`$ is stable under conjugation, and no prime over $`p`$ divides it, or $`g_\pm/p`$ would lie in $`c\mathcal O_K`$. Hence $`i_p(\gamma_\pm)^{p-1} \equiv 1`$, and with $`i^{p-1} = (-1/p)`$,

```math
(c/\Omega^+)^{p-1} \equiv 1, \qquad (c/\Omega^-)^{p-1} \equiv (-1/p) \pmod p .
```

**Assembly.** With $`\Gamma_{\mathbb C}(s) = 2(2\pi)^{-s}\Gamma(s)`$, (4.13) at $`\lambda_A`$ and $`\lambda_B`$ has the factor $`\pi^{j'} j'!/\mathrm{Im}(\vartheta)^{j'}`$ of Hida–Tilouine, $`j'`$ the anticyclotomic weight, and the same constant $`-[\mathcal O_K^\times : \mathbb Z^\times]`$ in front, a unit as $`p \ge 5`$. Divide both values by it and by $`\Omega_p^{2j+1} \mathrm{Im}(\vartheta)^{-j} (\Omega_j/\Omega_\infty)^{2j+1}`$, a unit. The measure is $`\mathfrak D`$-valued and $`\hat\lambda_A \equiv \hat\lambda_B`$, so the quotients lie in $`\mathfrak D`$ and agree mod $`p`$:

```math
\Omega_p^{p-1}\, \mathrm{Im}(\vartheta)^{-(p-1)/2} \Bigl(\frac{\Omega_j}{\Omega_\infty}\Bigr)^{p-1} E_A\, V(k + j) \equiv \psi(\bar{\mathfrak q})^{-(2j+1)} \Bigl(\frac{c_p}{p}\Bigr) \frac{g_p}{\sqrt p}\, W_j \pmod p
```

with $`E_A \equiv 1`$ the Euler factor. So $`V(k + j)`$ and $`W_j`$ are $`p`$-integral. As $`i_p(\psi(\bar{\mathfrak q})) \equiv a_p`$ and $`\Omega_p^{p-1} \equiv a_p^{-1}`$,

```math
V(k + j) \equiv P\, a_p^{-2j}\, W_j, \qquad P = \Bigl(\frac{\Omega_\infty}{\Omega_j}\Bigr)^{p-1} B, \qquad B = \Bigl(\frac{\sqrt{\lvert D_K \rvert}}{2}\Bigr)^{(p-1)/2} \Bigl(\frac{c_p}{p}\Bigr) \frac{g_p}{\sqrt p} .
```

**The sign.** $`B \equiv (-1/p)`$. At $`p \equiv 1 \pmod 4`$, $`g_p = \sqrt p`$ and $`i_p(\sqrt{\lvert D_K \rvert}) = -i_p(i)\, c_p \in \mathbb Z_p`$. Euler's criterion, $`(i_p(i)/p) = (-1)^{(p-1)/4} = (2/p)`$ and $`2^{-(p-1)/2} \equiv (2/p)`$ give $`B \equiv 1`$. At $`p \equiv 3 \pmod 4`$, $`g_p = i\sqrt p`$, so $`B`$ is $`2^{-(p-1)/2} \lvert D_K \rvert^{(p-3)/4} (c_p/p)`$ times $`i_p(i\sqrt{\lvert D_K \rvert}) = c_p`$. With $`\lvert D_K \rvert = -c_p^2`$ this is $`(2/p)(-1)^{(p-3)/4}`$, which is $`-1`$ at $`p \equiv 3`$ and at $`p \equiv 7 \pmod 8`$.

By the periods, $`(\Omega_\infty/\Omega_j)^{p-1} \equiv (-1/p)^{[\Omega_j = \Omega^-]}`$, and $`\Omega_j = \Omega^-`$ exactly when $`j + (p-1)/2`$ is odd. As $`(-1/p)^{(p-1)/2} = (-1/p)`$,

```math
P \equiv \Bigl(\frac{-1}{p}\Bigr)^{j + (p-1)/2 + 1} = \Bigl(\frac{-1}{p}\Bigr)^{j} ,
```

which is (49), and (48) at $`j = 0`$. The congruence holds in $`\mathfrak D`$; for the rational values of cm.md it is the congruence mod $`p`$. ∎

Part A of [sign.py](weights-p-adic/sign.py) recomputes $`P`$ from PARI's periods at the 91 curves of (48), at every split $`p \nmid 6N`$ below 60, $`j \le 3`$ and both embeddings: $`P \equiv (-1/p)^j`$ at all 4,640. With $`(-c_p/p)`$ it holds at all 2,320 with $`p \equiv 1`$ and none with $`p \equiv 3 \pmod 4`$. Part B checks $`V \equiv P a_p^{-2j} W_j`$ end to end at five $`(E, p, j)`$ with $`p \equiv 3 \pmod 4`$, against $`-P`$ at the four nonzero ones. The output is [proofs_weights-p-adic-sign.txt](../results/proofs_weights-p-adic-sign.txt).

## What the proof does not cover

- $`p = 2`$, laws (137) and (152). Hida–Tilouine state Theorem II without $`p \gt 2`$, but at $`p = 2`$ the square root in Step 6 can be ramified. (152) at odd $`\ell`$ also claims one power more than the measure gives.
- Inert and ramified $`p`$, where there is no Katz measure of this kind.
