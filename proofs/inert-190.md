# Proof: the weighted counts where 2 is inert, law (190) at d = 11, 19, 43 and 67, and the level at 163

The statement is on [inert-2.md](../docs/inert-2.md), and the notation is on [notation.md](../docs/notation.md). The finite steps are in [inert_190_proof.py](../laws/inert_190_proof.py), output in [inert_190_proof.txt](../results/inert_190_proof.txt), and those of the level $`4d^2`$ in [inert_190_level.py](../laws/inert_190_level.py).

Let $`d = 11`$, $`K = \mathbb Q(\sqrt{-11})`$, $`E = [0, -1, 1, -7, 10]`$ the curve of conductor 121 with CM by $`\mathcal O_K`$, $`f`$ its newform and $`\Omega`$ its real period. Let $`g_\pm \in S_{3/2}(\Gamma_0(484))`$ be the forms of Kohnen's plus space that [inert_weighted.py](../laws/inert_weighted.py) builds from PARI's basis, with the eigenvalues of $`E`$ and supported on $`(-m/11) = \pm 1`$. The claim has two parts:

```math
g_+(m) = -\tfrac14 S_+(7m), \quad g_-(m) = \tfrac12 S_-(7m) \quad \text{for all } m \ge 0, \qquad \frac{\sqrt{11m}\, L(E^{(-m)}, 1)}{\Omega} = c_\pm\, g_\pm(m)^2
```

for every negative fundamental discriminant $`-m`$ with $`11 \nmid m`$ and $`(-m/11) = \pm 1`$, with $`c_+ = 4`$ and $`c_- = 2`$.

## Step 1: the counts are modular

Take one of the forms, $`Q(x) = \tfrac12 x^{\mathsf T} A x`$ with $`A`$ even, its linear form $`\mu`$ and its vector $`v`$ isotropic mod $`q = 7`$. Extend the weight to all of $`\mathbb Z^3`$: $`\omega(x) = (\langle v, x \rangle/7)`$ if $`7 \nmid \langle v, x \rangle`$, $`(k/7)`$ if $`x \equiv kv \pmod 7`$, else 0. Where $`7 \mid Q(x)`$ this is the weight of (190). Let $`w(x) = (\mu(x)/11)\, \omega(x)`$ and $`\Theta_w(z) = \sum_x w(x)\, e(Q(x) z)`$, so that $`S(7m)`$ is the $`m`$-th coefficient of $`\Theta_w \vert U(7)`$.

$`w`$ is constant on the cosets of $`L_0 = \{x \in 7\mathbb Z^3 : \mu(x) \equiv 0 \pmod{11}\}`$, and $`w(ax) = (a/11)(a/7)\, w(x)`$ for $`a`$ prime to 77. With $`B`$ a basis of $`L_0`$, $`A_0 = B^{\mathsf T} A B`$ and $`N_0`$ the level of $`A_0`$, each coset sum $`\theta_\gamma = \sum_{x \in \gamma + L_0} e(Q(x)z)`$ is Shimura's $`\theta(z; h, A_0, N_0)`$ with $`h = N_0 B^{-1}\gamma`$. The condition $`A_0 h \equiv 0 \pmod{N_0}`$ holds as $`\mathbb Z^3 \subset L_0^\#`$. [Shimura](https://doi.org/10.2307/1970831), Proposition 2.1, gives for $`\left(\begin{smallmatrix} a & b \\ c & \delta \end{smallmatrix}\right) \in \Gamma_0(N_0)`$

```math
\theta_\gamma\Bigl(\frac{az + b}{cz + \delta}\Bigr) = e\bigl(ab\, Q(\gamma)\bigr) \Bigl(\frac{\det A_0}{\delta}\Bigr) \Bigl(\frac{2c}{\delta}\Bigr)^3 \varepsilon_\delta^{-3} (cz + \delta)^{3/2}\, \theta_{a\gamma}(z),
```

and $`e(ab\,Q(\gamma)) = 1`$ as $`Q(\gamma) \in \mathbb Z`$. Summing against $`w`$, with $`a\delta \equiv 1 \pmod{N_0}`$, puts $`\Theta_w`$ in $`M_{3/2}(\Gamma_0(N_0), \chi)`$ with $`\chi(\delta) = (2 \det A/\delta)(\delta/11)(\delta/7)`$, as $`\det A_0 = \det A \cdot [\mathbb Z^3 : L_0]^2`$. As $`7 \mid N_0/4`$, $`U(7)`$ keeps the level and multiplies the character by $`(28/\cdot) = (7/\cdot)`$ (Ono, *The Web of Modularity*, Proposition 3.7). Both forms have $`2\det A = 2^6 \cdot 11^3`$, so the character of $`\Theta_w \vert U(7)`$ is

```math
\Bigl(\frac{11}{\delta}\Bigr)\Bigl(\frac{\delta}{11}\Bigr) \cdot \Bigl(\frac{\delta}{7}\Bigr)\Bigl(\frac{7}{\delta}\Bigr) = 1
```

by quadratic reciprocity, as $`7 \equiv 11 \equiv 3 \pmod 4`$. Both forms give $`N_0 = 23{,}716 = 2^2 \cdot 7^2 \cdot 11^2`$.

## Step 2: the counts are $`g_\pm`$

$`H_+ = -\tfrac14 \Theta_{w_+} \vert U(7) - g_+`$ and $`H_- = \tfrac12 \Theta_{w_-} \vert U(7) - g_-`$ lie in $`M_{3/2}(\Gamma_0(N_0))`$, as $`484 \mid N_0`$. $`H^4`$ has weight 6 and trivial character, as $`\theta^{12}`$ has multiplier $`v_\theta^{12} = 1`$ on $`\Gamma_0(4)`$, so by Sturm's theorem $`H = 0`$ once its first coefficients vanish past $`\tfrac18 [\mathrm{SL}_2(\mathbb Z) : \Gamma_0(N_0)] = 5{,}544`$. The script finds $`H_\pm(m) = 0`$ at every $`m \le 5{,}545`$.

## Step 3: the eigenvalues of $`g_\pm`$ at every prime

Let $`V \subset S_{3/2}(\Gamma_0(484))`$ be the part where $`T(p^2) = a_p(E)`$ at $`p = 3, 5, 7, 13`$. PARI finds $`\dim S_{3/2}(\Gamma_0(484)) = 20`$ and $`\dim V = 4`$. The $`T(p^2)`$ with $`p \nmid 22`$ commute and are self-adjoint, so $`V`$ has a basis of common eigenforms $`h`$, with eigenvalues $`\lambda_p`$. Some $`h(t) \ne 0`$ with $`t`$ squarefree, else Shimura's Euler product for $`\sum_m h(tm^2) m^{-s}`$ makes every coefficient vanish. By [Shimura](https://doi.org/10.2307/1970831)'s Main Theorem and [Niwa](https://doi.org/10.1017/S0027763000016445) the lift $`\mathrm{Sh}_t(h)/h(t)`$ is a nonzero form of $`M_2(\Gamma_0(242))`$ with $`T(p) = \lambda_p`$ at every $`p \nmid 22`$.

In $`M_2(\Gamma_0(242))`$, Eisenstein series included, the part where $`T(p) = a_p(E)`$ at $`p = 3, 5, 7, 13`$ has dimension 2. It holds $`f(z)`$ and $`f(2z)`$, so it is their span, on which $`T(p) = a_p(E)`$ at every $`p \nmid 22`$. So $`\lambda_p = a_p(E)`$ at every $`p \nmid 22`$, and $`V`$ lies in Waldspurger's $`S_{3/2}(484, f)`$.

$`g_\pm \in V`$: the script checks it to $`m = 1{,}588`$, past the Sturm bound 99 of $`\Gamma_0(484)`$. $`g_\pm \vert U(4)`$ lies in $`M_{3/2}(\Gamma_0(1936))`$ by the same proposition and agrees with a form of $`V`$ to $`m = 397`$, past the Sturm bound 396 of $`\Gamma_0(1936)`$, so it lies in $`V`$ too.

## Step 4: Waldspurger's relation

Waldspurger's Corollaire 2 (J. Math. Pures Appl. 60 (1981); restated as Theorem 4.12 of [Pacetti and Tornaría](https://arxiv.org/abs/1005.5135)): for $`h \in S_{3/2}(484, f)`$ and squarefree $`n_1, n_2`$ with $`n_1/n_2`$ a square in $`\mathbb Q_2`$ and in $`\mathbb Q_{11}`$,

```math
h(n_1)^2\, L(f, \chi_{-n_2}, 1) \sqrt{n_2} = h(n_2)^2\, L(f, \chi_{-n_1}, 1) \sqrt{n_1},
```

with $`\chi_{-n}`$ the character of $`\mathbb Q(\sqrt{-n})`$. Take $`h = g_\pm`$ at $`m \equiv 3 \pmod 4`$, with $`n = m`$, and $`h = g_\pm \vert U(4)`$ at $`m = 4n`$ with $`n \equiv 1, 2 \pmod 4`$, so that $`h(n) = g_\pm(m)`$ and $`\chi_{-n}`$ has discriminant $`-m`$. The class of $`n`$ at 2 is $`n \bmod 8`$ if $`n`$ is odd and $`2 \cdot (n/2 \bmod 8)`$ if not, and at 11 it is $`(n/11)`$, fixed by $`(-m/11)`$. So the fundamental $`-m`$ with $`11 \nmid m`$ fall into 16 classes: $`m \equiv 3, 7 \pmod 8`$, or $`m = 4n`$ with $`n \equiv 1, 5 \pmod 8`$ or $`n/2 \equiv 1, 3, 5, 7 \pmod 8`$, each with $`(-m/11) = \pm 1`$. On each class

```math
\frac{\sqrt{11m}\, L(E^{(-m)}, 1)}{\Omega} = \kappa\, g_\pm(m)^2, \qquad \kappa = \frac{\sqrt{11 m_0}\, L(E^{(-m_0)}, 1)}{\Omega\, g_\pm(m_0)^2}
```

at any $`m_0`$ of the class with $`g_\pm(m_0) \ne 0`$.

## Step 5: the 16 constants

$`E`$ has CM by $`\mathcal O_K`$, so its period lattice is an $`\mathcal O_K`$-module: $`\tfrac{1 + \sqrt{-11}}{2}\, \omega_1 = x\omega_1 + y\omega_2`$ with $`x, y \in \mathbb Z`$. PARI's periods give $`y = -11`$ and $`x = 6`$, so $`\omega_2/\omega_1 = (11 - \sqrt{-11})/22`$ exactly. $`E(\mathbb R)`$ is connected, so PARI's $`\Omega^- = -2\,\mathrm{Im}\,\omega_2 = \Omega/\sqrt{11}`$.

Let $`x^-`$ be PARI's modular symbol of $`E`$ of sign $`-1`$ ([msfromell](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_symbols.html)), normalized so that $`2\pi i \int f = x^+ \Omega^+ + x^- i\Omega^-`$, and $`s(D) = \sum_{a \bmod \lvert D \rvert} (D/a)\, x^-(a/\lvert D \rvert)`$. For odd $`\chi_D`$ the formula of Birch and Manin, with Gauss sum $`i\sqrt{\lvert D \rvert}`$, gives

```math
\frac{\sqrt{11 \lvert D \rvert}\, L(E^{(D)}, 1)}{\Omega} = \frac{\sqrt{\lvert D \rvert}\, L(E^{(D)}, 1)}{\Omega^-} = -s(D) \in \mathbb Q.
```

The script checks this against PARI's $`L(E^{(D)}, 1)`$ to 38 digits at $`D = -3, -4, -7, -8, -15, -20, -23, -24`$, which fixes the sign and PARI's scale. At the least $`m_0`$ of each class with $`g_\pm(m_0) \ne 0`$ and $`s(-m_0) \ne 0`$, $`\kappa`$ is 4 on the eight classes with $`(-m/11) = 1`$ and 2 on the eight with $`(-m/11) = -1`$:

| class | $`m_0`$ | $`-s(-m_0)`$ | $`g(m_0)`$ | $`\kappa`$ |
|---|---|---|---|---|
| $`m \equiv 3 \pmod 8`$, + | 35 | 4 | 1 | 4 |
| $`m \equiv 7 \pmod 8`$, + | 7 | 4 | $`-1`$ | 4 |
| $`n \equiv 1 \pmod 8`$, + | 68 | 4 | 1 | 4 |
| $`n \equiv 5 \pmod 8`$, + | 52 | 16 | $`-2`$ | 4 |
| $`n/2 \equiv 1 \pmod 8`$, + | 8 | 4 | 1 | 4 |
| $`n/2 \equiv 3 \pmod 8`$, + | 24 | 4 | $`-1`$ | 4 |
| $`n/2 \equiv 5 \pmod 8`$, + | 40 | 4 | 1 | 4 |
| $`n/2 \equiv 7 \pmod 8`$, + | 120 | 4 | $`-1`$ | 4 |
| $`m \equiv 3 \pmod 8`$, − | 3 | 2 | 1 | 2 |
| $`m \equiv 7 \pmod 8`$, − | 15 | 2 | $`-1`$ | 2 |
| $`n \equiv 1 \pmod 8`$, − | 4 | 2 | 1 | 2 |
| $`n \equiv 5 \pmod 8`$, − | 20 | 2 | 1 | 2 |
| $`n/2 \equiv 1 \pmod 8`$, − | 328 | 8 | $`-2`$ | 2 |
| $`n/2 \equiv 3 \pmod 8`$, − | 152 | 8 | 2 | 2 |
| $`n/2 \equiv 5 \pmod 8`$, − | 104 | 8 | $`-2`$ | 2 |
| $`n/2 \equiv 7 \pmod 8`$, − | 312 | 72 | 6 | 2 |

So $`\kappa = c_\pm`$ on every class, which proves (190) at $`d = 11`$.

[Inert190.lean](../lean/ThetaLaws/Ternary/Inert190.lean) checks this step in core Lean. Sums of squares bound each coordinate of a point of $`Q_\pm = 7m`$, so the 16 counts are complete over their boxes. From the 16 values and Waldspurger's relation, both hypotheses, it derives $`\Lambda = c_\pm S_\pm^2`$ at every fundamental $`-m`$ with $`11 \nmid m`$. Twelve mutants fail to build.

## At d = 19

The same steps prove (190) at $`d = 19`$, for $`E = [0, 0, 1, -38, 90]`$ of conductor 361 with CM by the maximal order of $`\mathbb Q(\sqrt{-19})`$, with the auxiliary prime $`q = 3`$, where $`L(E^{(-3)}, 1) = 2.220208`$. The statement allows any such $`q`$. The table of (190) uses 31, which is checked only. The script runs them with `--d 19 --q 3`, output in [inert_190_proof_19.txt](../results/inert_190_proof_19.txt). There are 44 classes of forms, 20 with nonzero counts to $`m = 304`$.

- Step 1: $`g_+`$ is the combination of three counts with coefficients $`\tfrac12`$, $`\tfrac12`$ and $`-\tfrac14`$, and $`g_-`$ of five with $`-\tfrac12`$ and four times $`\tfrac12`$. Each count has level $`N_0 = 12{,}996 = 2^2 \cdot 3^2 \cdot 19^2`$, and its character is trivial at every residue, by the reciprocity step with $`3 \equiv 19 \equiv 3 \pmod 4`$.
- Step 2: the combinations equal $`g_\pm`$ at every $`m \le 3{,}421`$, past the Sturm bound 3,420.
- Step 3: $`\dim S_{3/2}(\Gamma_0(1444)) = 72`$, and the part where $`T(p^2) = a_p(E)`$ at $`p = 3, 5, 7, 11, 13`$ has dimension 4. In $`M_2(\Gamma_0(722))`$, Eisenstein series included, the part with those $`a_p`$ is spanned by $`f(z)`$ and $`f(2z)`$. $`g_\pm`$ lies in that part to $`m = 4{,}564`$, past the Sturm bound 285 of $`\Gamma_0(1444)`$, and $`g_\pm \vert U(4)`$ to $`m = 1{,}141`$, past 1,140 for $`\Gamma_0(5776)`$.
- Step 4: as at $`d = 11`$, with $`(-m/19)`$ for $`(-m/11)`$.
- Step 5: $`\omega_2/\omega_1 = (19 - \sqrt{-19})/38`$ exactly, and the constants are:

| class | $`m_0`$ | $`-s(-m_0)`$ | $`g(m_0)`$ | $`\kappa`$ |
|---|---|---|---|---|
| $`m \equiv 3 \pmod 8`$, + | 3 | 4 | $`-1`$ | 4 |
| $`m \equiv 7 \pmod 8`$, + | 15 | 4 | $`-1`$ | 4 |
| $`n \equiv 1 \pmod 8`$, + | 132 | 36 | 3 | 4 |
| $`n \equiv 5 \pmod 8`$, + | 52 | 16 | 2 | 4 |
| $`n/2 \equiv 1 \pmod 8`$, + | 136 | 16 | $`-2`$ | 4 |
| $`n/2 \equiv 3 \pmod 8`$, + | 88 | 16 | $`-2`$ | 4 |
| $`n/2 \equiv 5 \pmod 8`$, + | 40 | 16 | $`-2`$ | 4 |
| $`n/2 \equiv 7 \pmod 8`$, + | 56 | 16 | $`-2`$ | 4 |
| $`m \equiv 3 \pmod 8`$, − | 11 | 2 | $`-1`$ | 2 |
| $`m \equiv 7 \pmod 8`$, − | 7 | 2 | 1 | 2 |
| $`n \equiv 1 \pmod 8`$, − | 4 | 2 | 1 | 2 |
| $`n \equiv 5 \pmod 8`$, − | 20 | 18 | 3 | 2 |
| $`n/2 \equiv 1 \pmod 8`$, − | 264 | 8 | $`-2`$ | 2 |
| $`n/2 \equiv 3 \pmod 8`$, − | 24 | 8 | 2 | 2 |
| $`n/2 \equiv 5 \pmod 8`$, − | 104 | 32 | 4 | 2 |
| $`n/2 \equiv 7 \pmod 8`$, − | 120 | 8 | $`-2`$ | 2 |

So $`\kappa = c_\pm`$ on every class, which proves (190) at $`d = 19`$.

[Inert190At19.lean](../lean/ThetaLaws/Ternary/Inert190At19.lean) checks this step in core Lean, as at $`d = 11`$. Sums of squares bound each coordinate of a point of each of the eight forms, so the counts are complete over their boxes. The 16 rows give $`g_\pm(m_0)`$ from the counts and $`\kappa = c_\pm`$, and the law follows from Waldspurger's corollary and the 16 values $`\Lambda`$, both stated as hypotheses. Twelve mutants fail, in [lean_ternary.txt](../results/lean_ternary.txt).

## The level $`4d^2`$ of the counts

This section proves that each count $`F = \Theta_w \vert U(q)`$ of Step 1 is a cusp form of level $`4d^2`$, not only of level $`N_0 = 4 d^2 q^2`$. Its finite checks are in [inert_190_level.py](../laws/inert_190_level.py), output in [inert_190_level_11.txt](../results/inert_190_level_11.txt) and the files for the other $`d`$.

**The lattice.** Let $`K_0 = \{y \in qL : \mu(y) \equiv 0 \pmod d\}`$ with the form $`Q/q`$, which is $`qQ(x)`$ at $`y = qx`$: an even lattice of rank 3 with discriminant group $`D = K_0'/K_0`$ and $`\mathsf q(\gamma) = Q(\gamma)/q \bmod 1`$. As $`K_0 \subset L \subset K_0'`$, the group $`\Lambda = L/K_0`$ of order $`q^3 d`$ lies in $`D`$. $`w`$ is constant on its cosets, so it defines $`v : D \to \mathbb C`$, zero off $`\Lambda`$, and

```math
F(z) = \sum_{x \in L,\ q \mid Q(x)} w(x)\, e\bigl(\tfrac{Q(x)}{q} z\bigr) = \sum_{\gamma \in D} v(\gamma)\, \theta_{K_0 + \gamma}(z).
```

The script finds $`\det K_0 = 2^5 q^3 d^5`$ at the forms of the proof, and $`2^a q^3 d^b`$ at every class, so $`D = D_q \oplus D''`$ orthogonally, with $`D_q`$ of order $`q^3`$ and $`D''`$ the rest. Then $`D_q = \Lambda_q \cong (L/qL, Q/q)`$ and $`\Lambda = \Lambda_q \oplus \Lambda_d`$ with $`\Lambda_d = qL/K_0 \cong \mathbb Z/d`$ by $`\mu`$. The class of $`x \in L`$ has $`q`$-part $`x \bmod qL`$ and $`d`$-part $`\mu(x)`$, so $`v = v_q \otimes v_d`$ with

```math
v_q(x) = \omega(x)\, [\,Q(x) \equiv 0 \bmod q\,], \qquad v_d(k) = (k/d) \text{ on } \Lambda_d, \quad 0 \text{ elsewhere in } D''.
```

**The Weil representation.** For an even lattice $`M`$ of signature $`(b^+, b^-)`$, [Borcherds](https://arxiv.org/abs/alg-geom/9609022) §4 defines $`\rho_M`$ of $`\mathrm{Mp}_2(\mathbb Z)`$ on $`\mathbb C[M'/M]`$ by $`\rho_M(\tilde T) e_\gamma = e(\mathsf q(\gamma)) e_\gamma`$ and $`\rho_M(\tilde S) e_\gamma = \sqrt i^{\,b^- - b^+} \lvert M'/M \rvert^{-1/2} \sum_\delta e(-(\gamma, \delta)) e_\delta`$, and Theorem 4.1 gives $`\Theta_M(A\tau) = (c\tau + \delta)^{b^+/2} \rho_M(\tilde A) \Theta_M(\tau)`$ for $`\Theta_M = \sum_\gamma e_\gamma \theta_{M + \gamma}`$ and $`\tilde A = (A, \sqrt{c\tau + \delta})`$. Comparing coefficients, with $`b^+ = 3`$,

```math
F(A\tau) = (c\tau + \delta)^{3/2} \sum_\gamma \bigl(\rho_D(\tilde A)^{\mathsf T} v\bigr)(\gamma)\, \theta_{K_0 + \gamma}(\tau). \tag{L1}
```

$`\rho_D = \rho_{D_q} \otimes \rho_{D''}`$, as the formulas for $`\tilde T`$ and $`\tilde S`$ are multiplicative and the signature is additive mod 8 (Milgram's formula).

**The $`q`$-part is fixed.** $`\mathrm{Mp}_2(\mathbb Z)`$ is generated by $`\tilde S`$ and $`\tilde T`$ ([Strömberg](https://arxiv.org/abs/1108.0202) §4). $`\rho_{D_q}(\tilde T)`$ is diagonal and $`v_q`$ is supported where $`\mathsf q = 0`$, so it is fixed by $`\rho_{D_q}(\tilde T)`$. $`\rho_{D_q}(\tilde S)`$ is symmetric. With $`\zeta = e(1/q)`$ and $`g = \sum_x \zeta^{Q(x)}`$, $`\rho_{D_q}(\tilde S) v_q = v_q`$ is the identity $`\bar g \sum_\delta \zeta^{-x^{\mathsf T} G \delta} v_q(\delta) = q^3 v_q(x)`$ in $`\mathbb Z[\zeta]`$ for all $`x \in (\mathbb Z/q)^3`$, which the script checks exactly (polynomials mod $`X^q - 1`$, equal in $`\mathbb Z[\zeta]`$ up to a multiple of $`1 + X + \dots + X^{q-1}`$). The elements $`\tilde A`$ with $`\rho(\tilde A)^{\mathsf T} v_q = v_q`$ form a subgroup, so it is all of $`\mathrm{Mp}_2(\mathbb Z)`$.

**The prime-to-$`q`$ part is monomial.** The script finds the level of $`K_0`$ to be $`q\, l''`$ with $`q \nmid l''`$ and $`l'' \mid 4d^2`$ at every class (in fact $`l'' = 4d^2`$), so $`D''`$ has level $`l'' \mid 4d^2`$. [Strömberg](https://arxiv.org/abs/1108.0202), Lemma 5.13: for $`A = \left(\begin{smallmatrix} a & b \\ c & \delta \end{smallmatrix}\right) \in \Gamma_0(l'')`$ and any $`\alpha \in D''`$, $`\rho_{D''}(\tilde A) e_\alpha = e(b\delta\, \mathsf q(\alpha))\, \chi(A)\, e_{\delta\alpha}`$ with $`\chi(A)`$ independent of $`\alpha`$. For $`A \in \Gamma_0(4d^2)`$, $`(\rho_{D''}^{\mathsf T} v_d)(\alpha) = \chi(A)\, e(b\delta\, \mathsf q(\alpha))\, v_d(\delta\alpha)`$. On $`\Lambda_d`$, $`\mathsf q = 0`$ (it lies in the even lattice $`qL`$) and $`v_d(\delta\alpha) = (\delta/d) v_d(\alpha)`$. Off $`\Lambda_d`$, $`\delta\alpha \notin \Lambda_d`$ as $`\delta`$ is prime to $`2d`$, so both sides vanish. So $`v`$ is an eigenvector of $`\rho_D(\tilde A)^{\mathsf T}`$ for every $`A \in \Gamma_0(4d^2)`$, and by (L1) $`F(A\tau) = (c\tau + \delta)^{3/2} \lambda(A) F(\tau)`$ with $`\lvert \lambda(A) \rvert = 1`$.

**The character is trivial.** On $`\Gamma_0(4)`$, $`\theta(A\tau) = v_\theta(A) \sqrt{c\tau + \delta}\, \theta(\tau)`$ with $`\theta = \sum e(n^2 \tau)`$ (Strömberg Remark 5.11), so $`f = F/\theta^3`$ has $`f(A\tau) = \psi(A) f(\tau)`$ with $`\psi(A) = \lambda(A) v_\theta(A)^{-3}`$ constant. As $`f \ne 0`$, $`\psi`$ is a homomorphism on $`H = \Gamma_0(4d^2)`$. By Step 1, $`\psi = 1`$ on $`\Gamma_0(N_0)`$. $`H \to \mathrm{SL}_2(\mathbb Z/q^2)`$ is onto as $`q \nmid 4d^2`$, with kernel in $`\Gamma_0(N_0)`$, and the image of $`\Gamma_0(N_0)`$ is the upper triangular group, whose conjugates contain all upper and lower unipotent matrices, which generate $`\mathrm{SL}_2(\mathbb Z/q^2)`$. So the normal closure of $`\Gamma_0(N_0)`$ in $`H`$ is $`H`$, and $`\psi = 1`$: $`F \in M_{3/2}(\Gamma_0(4d^2), 1)`$, holomorphic at the cusps of $`\Gamma_0(4d^2)`$ as those are cusps of $`\Gamma_0(N_0)`$.

**The character, directly.** Strömberg's Lemma 5.7 and Remark 5.11 give $`\chi(A)`$ on $`D''`$ in closed form, $`\chi(A) = \bigl(\tfrac{\delta}{\lvert D'' \rvert 2^{s}}\bigr) \bigl(\tfrac{c}{\delta}\bigr)^{s} \varepsilon_\delta^{\,1 - s - (-1/\lvert D'' \rvert)}`$ for $`s = \mathrm{sign}(D'')`$. Here $`\lvert D'' \rvert = 2^a d^5`$ with $`a \in \{1, 5\}`$, and $`s = 3 - \mathrm{sign}(D_q) \equiv 1`$ or $`5 \pmod 8`$, as $`\mathrm{sign}(D_q) \equiv 2, 6`$. With $`d \equiv 3 \pmod 4`$ this is $`\chi(A) = (\delta/2)^{a + s} (\delta/d)\, \bar v_\theta(A)`$, so for odd $`a`$ the eigenvalue of $`F`$ is $`\lambda(A) = \chi(A) (\delta/d) = \bar v_\theta(A) = v_\theta(A)^3`$, as $`v_\theta^4 = 1`$. Then $`\psi = 1`$ on all of $`\Gamma_0(4d^2)`$ without Step 1 and without the normal closure, which become a cross-check. The formula, read from a text extraction of the paper in which some symbols are garbled, agrees with the $`\chi(A)`$ measured from the words at 12 matrices at $`d = 11`$ and 19, branch signs included (draft `work/t12_chi.py`, output in [inert_190_character_chi.txt](../results/inert_190_character_chi.txt)). The step `character` of the script confirms it without Lemma 5.13: it builds $`\rho_D`$ from the Jordan decomposition of $`D`$ (dense on $`D_q`$ and $`D_2`$, by FFT on the pieces $`\mathbb Z/d^e`$ of $`D_d`$, $`e \le 2`$), writes $`A \in \Gamma_0(4d^2)`$ as a word in $`\tilde S, \tilde T`$ (Strömberg §4) and applies the word to $`v`$ with the branch $`\varphi_A`$ tracked along it. For 6 or 7 matrices $`A`$ with $`c = \pm 4d^2, 2 \cdot 4d^2, 3 \cdot 4d^2, 4d^2 q`$, at the forms of the proof and at every class of the genus ($`a = 1`$ and $`a = 5`$ both occur), $`\rho(\tilde A)^{\mathsf T} v = \lambda(A) v`$ in all three parts, $`D_d`$ acts monomially, and $`\psi(A) = \lambda(A) \varphi_A(\tau)^3 / (\theta(A\tau)/\theta(\tau))^3 = 1`$ to $`10^{-12}`$. Controls at a $`\delta`$ that is a non-residue mod $`d`$: $`v_q`$ replaced by the cone indicator, by $`\omega`$ with one sign changed, or by a linear character on the cone is not an eigenvector; the dual representation and the weight $`(k/d)`$ replaced by 1 give $`\psi = -1`$; $`A \in \Gamma_0(2d^2) \setminus \Gamma_0(4d^2)`$ is not monomial on $`D_2`$.

**The condition on $`q`$.** $`\rho(\tilde S) v_q = v_q`$ holds if and only if $`(2 \det G / q) = 1`$: in a test of random even ternary forms and all isotropic lines mod $`q`$, for every odd prime $`q \le 23`$, it holds on all lines of the forms with $`(2\det G/q) = 1`$ and on none of the others. In the genus $`2 \det G = 2^{a+1} d^3`$ with $`a`$ odd, so the condition is $`(d/q) = 1`$. It holds for $`(d, q) = (11, 7), (19, 3), (19, 31), (43, 7), (67, 7), (163, 7)`$. Step 1 gives the trivial character for $`q \equiv d \equiv 3 \pmod 4`$ whatever $`(d/q)`$, so the level $`4d^2`$ needs this condition in addition.

**$`F`$ is a cusp form.** At the cusp $`g\infty`$, $`g \in \mathrm{SL}_2(\mathbb Z)`$, (L1) with $`A = g`$ expands $`F \vert g`$ in the $`\theta_{K_0 + \gamma}`$, which have no constant term except $`\theta_{K_0}`$ (constant 1) as $`K_0`$ is positive definite. Its coefficient is $`(\rho(\tilde g)^{\mathsf T} v)(0) = v_q(0)\, (\rho_{D''}(\tilde g)^{\mathsf T} v_d)(0) = 0`$, because $`\rho_{D_q}(\tilde g)^{\mathsf T} v_q = v_q`$ and $`\omega(0) = 0`$.

**Checks.** For every class of the genus of level $`4d^2`$ and rank 1 mod $`d`$ (so for every form in every combination, and with its own $`\mu`$ and an isotropic $`v`$), and for the forms of the proof: $`\det K_0`$, the level $`q\, l''`$ and $`\rho(\tilde S) v_q = v_q`$. Controls: the cone indicator $`1_{Q \equiv 0}`$, $`\omega`$ with one sign changed, and a linear character $`(\langle u, x \rangle / q)`$ on the cone for a non-isotropic $`u`$ are not fixed. Without the theory: the script evaluates $`F(\gamma z)/\theta(\gamma z)^3`$ and $`F(z)/\theta(z)^3`$ from the series at $`z = -\delta/4d^2 + i/4d^2`$ for $`\gamma = \left(\begin{smallmatrix} a & b \\ 4d^2 & \delta \end{smallmatrix}\right) \in \Gamma_0(4d^2) \setminus \Gamma_0(N_0)`$, where $`\mathrm{Im} z = \mathrm{Im} \gamma z = 1/4d^2`$ is the largest possible: the ratio is 1 to $`3 \cdot 10^{-11}`$ in the table below, for two forms at each $`d`$, and both controls give other values. At $`d \le 67`$ the same is done for $`c = 2 \cdot 4d^2`$ and $`3 \cdot 4d^2`$.

| $`d`$ | $`q`$ | forms of the proof | classes of the genus | level of $`K_0`$ | $`\lvert \text{ratio} - 1 \rvert`$ at $`\gamma z`$ | tested |
|---|---|---|---|---|---|---|
| 11 | 7 | 2 | 20 | $`7 \cdot 484`$ | $`< 10^{-12}`$ | 2 forms, least control distance 0.38 |
| 19 | 3 | 8 | 44 | $`3 \cdot 1444`$ | $`< 10^{-12}`$ | 2 forms, least control distance 0.48 |
| 19 | 31 | 8 | 44 | $`31 \cdot 1444`$ | $`< 10^{-12}`$ | 2 forms, least control distance 0.14 |
| 43 | 7 | 50 | 180 | $`7 \cdot 7396`$ | $`3 \cdot 10^{-11}`$ | 2 forms, least control distance 0.24 |
| 67 | 7 | 128 | 412 | $`7 \cdot 17956`$ | $`1 \cdot 10^{-11}`$ | 2 forms, least control distance 0.26 |
| 163 | 7 | 20 | 2,300 | $`7 \cdot 106276`$ | $`1 \cdot 10^{-11}`$ | 2 forms, least control distance 0.11 |

## At d = 43 and 67

(190) holds at $`d = 43`$ and 67. At 43, $`E = [0, 0, 1, -860, 9707]`$ has conductor 1,849 and CM by $`\mathcal O_K`$, $`K = \mathbb Q(\sqrt{-43})`$, with $`q = 7`$, $`L(E^{(-7)}, 1) = 0.666432`$ and $`(c_+, c_-) = (4, 8)`$. At 67, $`E = [0, 0, 1, -7370, 243528]`$, conductor 4,489, $`q = 7`$, $`L(E^{(-7)}, 1) = 0.389506`$ and $`(c_+, c_-) = (4, 2)`$.

The steps are those of $`d = 19`$, except that Step 3 does not use PARI's plus space of weight 3/2: its level $`4d^2`$ is 7,396 and 17,956, out of reach of `mfinit` (step `mftime`). It uses the level $`4d^2`$ of the counts, proved above, and the eigenform argument below. Steps `counts`, `hecke` and `classes` run with `--d 43|67`, and step `symbols` with any `--d`. Output, in parts of under 20 minutes each: [inert_190_proof_43.txt](../results/inert_190_proof_43.txt), [inert_190_proof_67.txt](../results/inert_190_proof_67.txt), and [inert_190_level_43.txt](../results/inert_190_level_43.txt), [inert_190_level_67.txt](../results/inert_190_level_67.txt) for the level.

**The combinations.** `genus` in [inert_weighted.py](../laws/inert_weighted.py) gives 180 classes of level $`4d^2`$ and discriminant $`16d^3`$ or $`d^3`$ that are rank 1 mod 43, 132 with nonzero counts. With the classes named by their Gram matrices $`A`$, $`\mu`$ and $`v`$ as there, the common kernel of $`T(9) - a_3`$ and $`T(25) - a_5`$ on the counts, supported on one class $`(-m/43) = \pm 1`$, is $`2 g_+ = \sum a_Q S_Q(7m)`$ over 17 forms and $`4 g_- = \sum b_Q S_Q(7m)`$ over 33, with integer $`a_Q`$ and $`b_Q`$ (`COMBOS[43]` in the script):

```
g+: 2 g = sum of coefficient * S over
  +1  [[112, -28, -20], [-28, 136, 48], [-20, 48, 194]]  mu=(26, 15, 23)  v=(1, 0, 0)
  -2  [[106, -42, -26], [-42, 114, 46], [-26, 46, 266]]  mu=(20, 1, 17)  v=(0, 0, 1)
  -1  [[106, -36, -48], [-36, 168, 52], [-48, 52, 184]]  mu=(20, 7, 38)  v=(0, 1, 0)
  +1  [[104, -28, -16], [-28, 120, 44], [-16, 44, 234]]  mu=(18, 15, 27)  v=(1, 0, 3)
  -1  [[98, -38, -4], [-38, 106, -16], [-4, -16, 288]]  mu=(12, 5, 39)  v=(1, 0, 0)
  +2  [[98, -8, -6], [-8, 120, 4], [-6, 4, 218]]  mu=(12, 35, 37)  v=(1, 0, 0)
  -1  [[82, -32, -20], [-32, 88, 12], [-20, 12, 416]]  mu=(39, 11, 23)  v=(1, 0, 2)
  -1  [[80, -36, -20], [-36, 128, 52], [-20, 52, 306]]  mu=(37, 7, 23)  v=(1, 0, 4)
  -1  [[50, -16, -24], [-16, 184, -68], [-24, -68, 328]]  mu=(7, 27, 19)  v=(1, 1, 6)
  +1  [[48, -8, -12], [-8, 202, 88], [-12, 88, 304]]  mu=(5, 35, 31)  v=(1, 0, 4)
  -2  [[42, -18, -20], [-18, 106, -16], [-20, -16, 632]]  mu=(42, 25, 23)  v=(1, 0, 0)
  +1  [[42, -14, -20], [-14, 234, 64], [-20, 64, 288]]  mu=(42, 29, 23)  v=(1, 0, 0)
  +2  [[34, -8, -6], [-8, 184, 52], [-6, 52, 426]]  mu=(34, 35, 37)  v=(1, 0, 1)
  -1  [[26, -2, -10], [-2, 106, 14], [-10, 14, 930]]  mu=(26, 41, 33)  v=(1, 0, 4)
  -2  [[26, -6, -12], [-6, 266, 16], [-12, 16, 376]]  mu=(26, 37, 31)  v=(0, 1, 0)
  +1  [[18, -6, -8], [-6, 346, 60], [-8, 60, 424]]  mu=(18, 37, 35)  v=(1, 1, 3)
  -1  [[8, -4, 0], [-4, 346, -86], [0, -86, 946]]  mu=(8, 39, 0)  v=(1, 1, 1)
g-: 4 g = sum of coefficient * S over
  -2  [[144, -44, -60], [-44, 152, 4], [-60, 4, 154]]  mu=(15, 42, 26)  v=(0, 0, 1)
  +1  [[138, -32, -58], [-32, 152, -4], [-58, -4, 154]]  mu=(9, 11, 28)  v=(0, 0, 1)
  +1  [[138, -58, -8], [-58, 154, -44], [-8, -44, 160]]  mu=(9, 28, 35)  v=(0, 1, 0)
  +2  [[122, -30, -16], [-30, 154, -44], [-16, -44, 160]]  mu=(36, 13, 27)  v=(0, 1, 0)
  +1  [[122, -16, -42], [-16, 160, 76], [-42, 76, 178]]  mu=(36, 27, 1)  v=(1, 1, 5)
  +1  [[96, -32, -36], [-32, 154, -74], [-36, -74, 250]]  mu=(10, 11, 7)  v=(0, 1, 0)
  +1  [[96, -32, -4], [-32, 154, -56], [-4, -56, 208]]  mu=(10, 11, 39)  v=(0, 1, 0)
  +1  [[90, -10, -42], [-10, 154, 62], [-42, 62, 226]]  mu=(4, 33, 1)  v=(0, 1, 0)
  -2  [[90, -10, -12], [-10, 154, -56], [-12, -56, 208]]  mu=(4, 33, 31)  v=(0, 1, 0)
  +1  [[74, -34, -26], [-34, 90, -2], [-26, -2, 474]]  mu=(31, 9, 17)  v=(1, 3, 4)
  +1  [[74, -10, -16], [-10, 178, 44], [-16, 44, 208]]  mu=(31, 33, 27)  v=(1, 1, 2)
  -1  [[74, -2, -16], [-2, 186, -60], [-16, -60, 208]]  mu=(31, 41, 27)  v=(1, 1, 2)
  -2  [[64, -28, -12], [-28, 66, 16], [-12, 16, 744]]  mu=(21, 15, 31)  v=(1, 0, 1)
  -2  [[64, -16, -28], [-16, 90, -36], [-28, -36, 496]]  mu=(21, 27, 15)  v=(1, 0, 1)
  -1  [[64, -24, -12], [-24, 138, 26], [-12, 26, 314]]  mu=(21, 19, 31)  v=(1, 1, 0)
  +2  [[64, -24, -4], [-24, 138, -20], [-4, -20, 312]]  mu=(21, 19, 39)  v=(1, 1, 0)
  -2  [[58, -8, -14], [-8, 96, -4], [-14, -4, 466]]  mu=(15, 35, 29)  v=(1, 3, 1)
  -1  [[58, -26, -18], [-26, 154, 14], [-18, 14, 314]]  mu=(15, 17, 25)  v=(0, 1, 0)
  -1  [[58, -26, -10], [-26, 154, 46], [-10, 46, 322]]  mu=(15, 17, 33)  v=(0, 1, 0)
  +2  [[58, -12, -6], [-12, 216, -64], [-6, -64, 226]]  mu=(15, 31, 37)  v=(1, 0, 2)
  +1  [[56, -12, -16], [-12, 64, 28], [-16, 28, 754]]  mu=(13, 31, 27)  v=(1, 0, 0)
  +1  [[56, -16, -12], [-16, 66, 28], [-12, 28, 752]]  mu=(13, 27, 31)  v=(1, 0, 0)
  -1  [[40, -16, -12], [-16, 58, 22], [-12, 22, 1242]]  mu=(40, 27, 31)  v=(1, 1, 6)
  +1  [[40, -8, -12], [-8, 122, 54], [-12, 54, 554]]  mu=(40, 35, 31)  v=(1, 1, 1)
  -2  [[40, -4, -8], [-4, 138, 18], [-8, 18, 466]]  mu=(40, 39, 35)  v=(1, 0, 1)
  +1  [[24, -4, -4], [-4, 58, -28], [-4, -28, 1864]]  mu=(24, 39, 39)  v=(1, 1, 5)
  -2  [[24, -4, -4], [-4, 144, -28], [-4, -28, 746]]  mu=(24, 39, 39)  v=(1, 0, 4)
  -1  [[24, -8, -4], [-8, 146, 30], [-4, 30, 746]]  mu=(24, 35, 39)  v=(1, 0, 4)
  +1  [[16, -4, -4], [-4, 130, 44], [-4, 44, 1248]]  mu=(16, 39, 39)  v=(1, 1, 4)
  +1  [[16, -4, -8], [-4, 216, -84], [-8, -84, 778]]  mu=(16, 39, 35)  v=(1, 1, 0)
  -1  [[10, -2, -2], [-2, 138, -34], [-2, -34, 1858]]  mu=(10, 41, 41)  v=(1, 0, 2)
  +2  [[10, -4, -4], [-4, 208, 36], [-4, 36, 1240]]  mu=(10, 39, 39)  v=(1, 1, 0)
  +1  [[10, -2, -4], [-2, 482, 104], [-4, 104, 552]]  mu=(10, 41, 39)  v=(1, 1, 5)
```

At $`d = 67`$ the same kernel gives 43 forms for $`g_+`$ and 85 for $`g_-`$, in `COMBOS[67]` of the script. In both cases they equal the $`g_\pm`$ of `inert_weighted.py` at every $`m \le 1{,}000`$, both classes, recomputed from all classes of the genus (180 at 43, 412 at 67) by `--step counts`. Write $`G_\pm`$ for the combinations.

- Step 1: each form has $`N_0 = 4 d^2 \cdot 7^2`$ ($`362{,}404`$ at 43, $`879{,}844`$ at 67), and the character of the count is trivial at every residue prime to $`N_0`$, by the reciprocity step of Step 1 with $`7 \equiv d \equiv 3 \pmod 4`$. So each count, and $`G_\pm`$, is in $`M_{3/2}(\Gamma_0(N_0), 1)`$.
- Step 2, the level. By the section above, each count and so $`G_\pm`$ lies in $`S_{3/2}(\Gamma_0(4d^2), 1)`$: cusp form, level $`4d^2`$, trivial character. $`T(p^2)`$ for $`p \nmid 2d`$, 7 included, is then an operator on the space.
- Step 2, the eigenvalues at 3 and 5, in place of the comparison with PARI's $`g_\pm`$: $`T(p^2) G_\pm - a_p G_\pm`$ lies in $`S_{3/2}(\Gamma_0(4d^2), 1)`$, and its fourth power in $`M_6(\Gamma_0(4d^2), 1)`$, as $`\theta^{12}`$ has multiplier $`v_\theta^{12} = 1`$. By Sturm's theorem it vanishes once its coefficients do up to $`\tfrac18 [\mathrm{SL}_2(\mathbb Z) : \Gamma_0(4d^2)]`$, which is 1,419 at 43 and 3,417 at 67. The script counts $`G_\pm`$ to $`m = 25 \cdot 1{,}420`$ at 43 and $`25 \cdot 3{,}418`$ at 67 and finds $`T(9) G_\pm = a_3 G_\pm`$ and $`T(25) G_\pm = a_5 G_\pm`$ to the bound, with $`a_3 = a_5 = 0`$. Controls: one coefficient raised by 1 in a combination, and the eigenvalue $`a_p + 2`$, fail at both primes. Also $`G_\pm \vert U(4)`$, the series $`n \mapsto G_\pm(4n)`$, has the same eigenvalues to the same bounds. It lies in $`S_{3/2}(\Gamma_0(4d^2), 1)`$ by the lemma below.
- Step 3, weight 2. $`M_2(\Gamma_0(2d^2))`$, Eisenstein series included, has a joint eigenspace of $`T(3) = a_3`$ and $`T(5) = a_5`$ of dimension 2, spanned by $`f(z)`$ and $`f(2z)`$: at 43 by PARI's `mfinit([3698, 2], 4)` (dimension 517, 8 min), where $`f(z)`$ and $`f(2z)`$ lie in it to the Sturm bound; at 67 by the plus modular symbols of $`\Gamma_0(8978)`$ (`msinit`, dimension 1,141, 74 s) and the Eisenstein space (next item). With $`a_p + 2`$ the dimension is not 2. The symbols bound the dimension of the joint eigenspace of $`S_2`$ from above by the rank of the stacked $`T(p) - a_p`$ mod 1,000,003, as their entries are integers (checked). By the Eichler–Shimura isomorphism of Hecke modules $`H_1(X_0(N), \mathbb C) \cong S_2 \oplus \overline{S_2}`$ (Stein, *Modular Forms: A Computational Approach*, Appendix A.2, (A.2.1), and Theorem 3.4), in which complex conjugation swaps the two summands, the plus part of the cuspidal symbols is $`S_2`$ as a Hecke module. That PARI's cuspidal plus symbols are that part is not read from a source: step `symbols` finds the same dimension and the same characteristic polynomials of $`T(3)`$ and $`T(5)`$ as on $`S_2`$ at $`d = 11`$ and 19, and at 43 both routes give 2. **The route by symbols is data, not a proof.** At 67 it is the only route.
- Step 3, the Eisenstein part, needed at 67 only. $`E_2(\Gamma_0(8978))`$ from `mfinit([8978, 2], 3)` has dimension 135, the number of cusps less 1, and $`T(3)`$ is invertible on it, as $`a_3 = 0`$ (control: $`T(3) - 4`$ is singular, as $`4 = 1 + 3`$ is the eigenvalue of the Eisenstein series). So a form of $`M_2`$ with $`T(3) = 0`$ lies in $`S_2`$.
- Step 3, weight 3/2, by the eigenform argument. Let $`V \subset S_{3/2}(\Gamma_0(4d^2), 1)`$ be the part where $`T(9) = a_3`$ and $`T(25) = a_5`$. The $`T(p^2)`$ with $`p \nmid 2d`$ commute and are self-adjoint on cusp forms, so $`V`$ has a basis of common eigenforms $`h`$, with eigenvalues $`\lambda_p`$, $`\lambda_3 = a_3`$ and $`\lambda_5 = a_5`$. As at $`d = 19`$, some $`h(t) \ne 0`$ with $`t`$ squarefree, and by Shimura's Main Theorem and Niwa the lift $`\mathrm{Sh}_t(h)/h(t)`$ is a nonzero form of $`M_2(\Gamma_0(2d^2))`$ with $`T(p) = \lambda_p`$ at every $`p \nmid 2d`$. In particular $`T(3) = a_3`$ and $`T(5) = a_5`$, so it lies in the span of $`f(z)`$ and $`f(2z)`$, on which $`T(p) = a_p(E)`$ at every $`p \nmid 2d`$. So $`\lambda_p = a_p(E)`$ at every $`p \nmid 2d`$ and $`V`$ lies in Waldspurger's $`S_{3/2}(4d^2, f)`$. $`G_\pm \in V`$ by Step 2, and so is $`G_\pm \vert U(4)`$ by the lemma.
- Step 4 as at $`d = 11`$, with $`(-m/d)`$ for $`(-m/11)`$, for $`h = G_\pm`$ and $`G_\pm \vert U(4)`$.
- Step 5, the constants. $`\omega_2/\omega_1 = (d - \sqrt{-d})/(2d)`$ exactly, and $`\kappa = c_\pm`$ on all 16 classes, with $`g`$ taken from $`G_\pm`$. The control $`c_\pm`$ doubled fails at all 16. At $`d = 43`$:

| class | $`m_0`$ | $`-s(-m_0)`$ | $`g(m_0)`$ | $`\kappa`$ |
|---|---|---|---|---|
| $`m \equiv 3 \pmod 8`$, + | 3 | 4 | $`1`$ | 4 |
| $`m \equiv 7 \pmod 8`$, + | 7 | 4 | $`-1`$ | 4 |
| $`n \equiv 1 \pmod 8`$, + | 132 | 100 | $`5`$ | 4 |
| $`n \equiv 5 \pmod 8`$, + | 20 | 4 | $`-1`$ | 4 |
| $`n/2 \equiv 1 \pmod 8`$, + | 8 | 4 | $`1`$ | 4 |
| $`n/2 \equiv 3 \pmod 8`$, + | 88 | 36 | $`-3`$ | 4 |
| $`n/2 \equiv 5 \pmod 8`$, + | 104 | 4 | $`1`$ | 4 |
| $`n/2 \equiv 7 \pmod 8`$, + | 120 | 144 | $`6`$ | 4 |
| $`m \equiv 3 \pmod 8`$, − | 35 | 32 | $`-2`$ | 8 |
| $`m \equiv 7 \pmod 8`$, − | 15 | 8 | $`-1`$ | 8 |
| $`n \equiv 1 \pmod 8`$, − | 4 | 8 | $`1`$ | 8 |
| $`n \equiv 5 \pmod 8`$, − | 84 | 72 | $`-3`$ | 8 |
| $`n/2 \equiv 1 \pmod 8`$, − | 520 | 8 | $`1`$ | 8 |
| $`n/2 \equiv 3 \pmod 8`$, − | 152 | 72 | $`3`$ | 8 |
| $`n/2 \equiv 5 \pmod 8`$, − | 40 | 8 | $`1`$ | 8 |
| $`n/2 \equiv 7 \pmod 8`$, − | 56 | 72 | $`-3`$ | 8 |

At $`d = 67`$, with $`c_+ = 4`$ and $`c_- = 2`$:

| class | $`m_0`$ | $`-s(-m_0)`$ | $`g(m_0)`$ | $`\kappa`$ |
|---|---|---|---|---|
| $`m \equiv 3 \pmod 8`$, + | 3 | 4 | 1 | 4 |
| $`m \equiv 7 \pmod 8`$, + | 7 | 4 | 1 | 4 |
| $`n \equiv 1 \pmod 8`$, + | 164 | 64 | 4 | 4 |
| $`n \equiv 5 \pmod 8`$, + | 20 | 36 | $`-3`$ | 4 |
| $`n/2 \equiv 1 \pmod 8`$, + | 8 | 4 | $`-1`$ | 4 |
| $`n/2 \equiv 3 \pmod 8`$, + | 152 | 4 | $`-1`$ | 4 |
| $`n/2 \equiv 5 \pmod 8`$, + | 168 | 144 | $`-6`$ | 4 |
| $`n/2 \equiv 7 \pmod 8`$, + | 120 | 144 | 6 | 4 |
| $`m \equiv 3 \pmod 8`$, − | 19 | 18 | $`-3`$ | 2 |
| $`m \equiv 7 \pmod 8`$, − | 15 | 32 | $`-4`$ | 2 |
| $`n \equiv 1 \pmod 8`$, − | 4 | 2 | 1 | 2 |
| $`n \equiv 5 \pmod 8`$, − | 84 | 32 | $`-4`$ | 2 |
| $`n/2 \equiv 1 \pmod 8`$, − | 328 | 72 | $`-6`$ | 2 |
| $`n/2 \equiv 3 \pmod 8`$, − | 24 | 8 | 2 | 2 |
| $`n/2 \equiv 5 \pmod 8`$, − | 40 | 32 | 4 | 2 |
| $`n/2 \equiv 7 \pmod 8`$, − | 56 | 32 | 4 | 2 |

**Lemma ($`U(4)`$).** If $`f \in M_{3/2}(\Gamma_0(4N), 1)`$ then $`f \vert U(4) \in M_{3/2}(\Gamma_0(4N), 1)`$, and cusp forms go to cusp forms. Here $`f(\gamma z) = j(\gamma, z)^3 f(z)`$ with $`j(\gamma, z) = \theta(\gamma z)/\theta(z) = \varepsilon_\delta^{-1} (c/\delta) \sqrt{cz + \delta}`$.

*Proof.* Let $`\gamma = \left(\begin{smallmatrix} a & b \\ c & \delta \end{smallmatrix}\right) \in \Gamma_0(4N)`$ with $`c > 0`$, and $`F = f \vert U(4) = \tfrac14 \sum_{j=0}^{3} f((z + j)/4)`$. For each $`j`$ let $`j' \in \{0, \dots, 3\}`$ with $`a j' \equiv b + j\delta \pmod 4`$; $`j \mapsto j'`$ is a bijection, as $`\delta`$ is odd. Then $`\gamma'_j = \left(\begin{smallmatrix} a + jc & b' \\ 4c & \delta - c j' \end{smallmatrix}\right)`$ with $`4b' = b + j\delta - (a + jc) j'`$ has determinant 1, lies in $`\Gamma_0(4N)`$, and $`(\gamma z + j)/4 = \gamma'_j ((z + j')/4)`$. With $`w = (z + j')/4`$, $`4c\, w + \delta' = cz + \delta`$ for $`\delta' = \delta - cj'`$. As $`4 \mid c`$, $`\delta' \equiv \delta \pmod c`$, so $`\varepsilon_{\delta'} = \varepsilon_\delta`$ and $`(4c/\delta') = (c/\delta') = (c/\delta)`$, the symbol $`(c/\cdot)`$ being even and periodic mod $`c`$ for $`c > 0`$ with $`4 \mid c`$. So $`j(\gamma'_j, w) = j(\gamma, z)`$ and $`f((\gamma z + j)/4) = j(\gamma, z)^3 f((z + j')/4)`$. Summing over $`j`$ gives $`F(\gamma z) = j(\gamma, z)^3 F(z)`$. For $`c = 0`$ it is the translation invariance of $`F`$. The expansions of $`F`$ at the cusps are combinations of those of $`f`$. $`\square`$

$`U(4)`$ commutes with $`T(p^2)`$ for odd $`p`$, as $`(-4n/p) = (-n/p)`$. Step `u4` confirms the lemma on PARI's $`S_{3/2}(\Gamma_0(4d^2))`$: at $`d = 11`$ and 19 the images under $`U(4)`$ lie in the span of the basis to $`m = 397`$ and $`1{,}141`$, past the Sturm bounds of $`\Gamma_0(16d^2)`$, while those under $`U(2)`$ do not (control).

| step at $`d = 43`$ | status | time | peak memory |
|---|---|---|---|
| `counts`, with the reference $`g_\pm`$ to $`m = 1{,}000`$ (201 s of it) | passes | 207 s | 664 MB |
| level, `inert_190_level.py` | passes | 3 s | 330 MB |
| `hecke`, weight 2, `mfinit` and modular symbols | passes | 474 s (6 s by symbols) | 1,275 MB |
| `classes` | passes | 1 s | 86 MB |

| step at $`d = 67`$ | status | time | peak memory |
|---|---|---|---|
| `counts` | passes | 277 s | 630 MB |
| level | passes | 8 s | 600 MB |
| `hecke`, weight 2, by symbols and the Eisenstein space | passes, data route | 74 s | 1,776 MB |
| `classes` | passes | 4 s | 241 MB |

## At d = 163

The level holds at $`d = 163`$ too: `inert_190_level.py --d 163` checks all 2,300 classes of the genus and the transformation of one form numerically, see [inert_190_level_163.txt](../results/inert_190_level_163.txt). Its step `character` also passes at the first two forms of the genus, 7 matrices each, $`\lvert \psi(A) - 1 \rvert \le 6 \cdot 10^{-11}`$ ([inert_190_character_163.txt](../results/inert_190_character_163.txt)); the other $`d`$ are in the files `inert_190_character_{11,19,43,67}.txt`. (190) is **not proved** at 163, for one reason: the weight 2 side. $`M_2(\Gamma_0(53138))`$ has a plus space of modular symbols of dimension about 6,700, and `msinit(53138, 2, 1)` overflows a 4 GB PARI stack after 22 s, peak 3,860 MB. The combinations at $`d = 163`$ (267 and 533 forms, `inert_190_proof.py --d 163 --step classes`, 985 s, 5,958 MB) pass the 16 constants of Step 5, which assume Step 4. The count side now needs $`T(9)`$ and $`T(25)`$ only to the Sturm bound of $`\Gamma_0(106276)`$, about 20,000 times 25 coefficients, not run.

## What the proof rests on

- Shimura's Proposition 2.1 and Main Theorem, Niwa's level, Sturm's theorem and Waldspurger's Corollaire 2, all published; none of them was reread for the check of the level. Pacetti and Tornaría (arXiv 1005.5135, Introduction) state that the Shimura correspondence takes an eigenform of weight $`k/2`$, level $`4N`$ and character $`\psi`$ to a form of weight $`k-1`$, level $`2N`$ and character $`\psi^2`$. Their Theorem 4.12 restates Corollaire 2 for $`\Theta_p(e_f) \in S_{3/2}(4p^2, \kappa_p)`$ with $`\kappa_p(n) = (p/n)`$ and the index $`d_i`$ for the field $`\mathbb Q(\sqrt{-p d_i})`$, not for trivial character, so Step 4 rests on Corollaire 2 itself.
- At $`d = 43`$ and 67, Borcherds' Theorem 4.1 and Strömberg's Lemma 5.13 for the level $`4d^2`$ of the counts, with the exact checks of `inert_190_level.py`.
- PARI's Hecke matrices on $`S_{3/2}(\Gamma_0(4d^2))`$ at $`d = 11`$ and 19 and on $`M_2(\Gamma_0(2d^2))`$ at 11, 19 and 43, its basis for $`g_\pm`$ at 11 and 19, and the normalization of its modular symbols, which the script confirms against $`L`$-values.
- At $`d = 67`$ the weight 2 eigenspace rests on PARI's plus modular symbols. Read: PARI's manual for `msinit` (the space $`\mathrm{Hom}_G(\Delta_0, V)`$ is "canonically isomorphic to $`H^1_c(X(G), V)`$", with no statement on `mscuspidal`, `mshecke` or the plus part in terms of $`S_2`$); Stein, Theorem 3.4 (the pairing of $`S_2(\Gamma_0(N))`$ with $`H_1(X_0(N), \mathbb Z)`$ is nondegenerate and Hecke equivariant) and (A.2.1) (an isomorphism of Hecke modules $`H_1(X_0(N), \mathbb C) \cong S_2 \oplus \overline{S_2}`$), for the dual space of homology; Buzzard's notes on modular symbols, §3, which report without proof that Ash and Stevens identify $`H^1_c(\Gamma, E)`$ with $`\mathrm{Hom}_\Gamma(\Delta_0, E)`$ when the torsion orders of $`\Gamma`$ are invertible in $`E`$. No source read says that `mscuspidal(msinit(N, 2, 1))` with `mshecke` is $`S_2(\Gamma_0(N))`$ as a Hecke module. The data: equal dimensions and characteristic polynomials of $`T(3)`$, $`T(5)`$ at $`d = 11`$ and 19, equal joint eigenspace at 43, and at 43 and 67 the dimension of PARI's plus space is $`\dim S_2`$ from `mfdim` plus one more than half the number of cusps (475 = 430 + 45 with 88 cusps, 1,141 = 1,072 + 69 with 136). That is the one part of the proof at 67 that is not a theorem or an exact computation on the space itself.
- At $`d = 43`$ and 67 the combinations $`G_\pm`$ are defined by the kernel of $`T(9) - a_3`$ and $`T(25) - a_5`$ on the counts. Their equality with the $`g_\pm`$ of `inert_weighted.py` to $`m = 1{,}000`$ is data, and is not used in the proof.
- The proof covers the auxiliary prime 7 of the table at $`d = 11`$, 43 and 67, and 3 at $`d = 19`$. Step 1 needs $`q \equiv 3 \pmod 4`$, for the character, and the level $`4d^2`$ needs $`(d/q) = 1`$, for $`\rho(\tilde S) v_q = v_q`$.

Mao, Rodriguez Villegas and Tornaría state the modularity of such weighted theta series at prime level and defer its proof; Step 1 proves it here from Shimura's formula, and the level $`4d^2`$ they state for them (arXiv math/0606762, §3.3) from the Weil representation.
