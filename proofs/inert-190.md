# Proof: the weighted counts where 2 is inert, law (190) at d = 11 and 19

The statement is on [inert-2.md](../docs/inert-2.md), and the notation is on [notation.md](../docs/notation.md). The finite steps are in [inert_190_proof.py](../laws/inert_190_proof.py), output in [inert_190_proof.txt](../results/inert_190_proof.txt).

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

$`H_+ = -\tfrac14 \Theta_{w_+} \vert U(7) - g_+`$ and $`H_- = \tfrac12 \Theta_{w_-} \vert U(7) - g_-`$ lie in $`M_{3/2}(\Gamma_0(N_0))`$, as $`484 \mid N_0`$. $`H^4`$ has weight 6 and trivial character, so by Sturm's theorem $`H = 0`$ once its first coefficients vanish past $`\tfrac18 [\mathrm{SL}_2(\mathbb Z) : \Gamma_0(N_0)] = 5{,}544`$. The script finds $`H_\pm(m) = 0`$ at every $`m \le 5{,}545`$.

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

## What the proof rests on

- Shimura's Proposition 2.1 and Main Theorem, Niwa's level, Sturm's theorem and Waldspurger's Corollaire 2, all published.
- PARI's Hecke matrices on $`S_{3/2}(\Gamma_0(4d^2))`$ and $`M_2(\Gamma_0(2d^2))`$, its basis for $`g_\pm`$, and the normalization of its modular symbols, which the script confirms against $`L`$-values.
- The proof covers the auxiliary prime 7 of the table at $`d = 11`$, and 3 at $`d = 19`$. Step 1 needs $`q \equiv 3 \pmod 4`$, for the character; the other steps do not involve $`q`$.

Mao, Rodriguez Villegas and Tornaría state the modularity of such weighted theta series at prime level and defer its proof; Step 1 proves it here from Shimura's formula.
