# Proof: the weighted counts where 2 is inert, law (190) at d = 11 and 19, and its steps at 43, 67 and 163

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

## At d = 43

$`E = [0, 0, 1, -860, 9707]`$ has conductor 1,849 and CM by $`\mathcal O_K`$, $`K = \mathbb Q(\sqrt{-43})`$, with $`q = 7`$, $`L(E^{(-7)}, 1) = 0.666432`$ and $`(c_+, c_-) = (4, 8)`$. **This does not prove (190) at $`d = 43`$.** Step 1 passes, Step 2 passes in the weaker form below, the weight 2 half of Step 3 passes, and Step 5 computes the constants but needs Step 4. The weight 3/2 half of Step 3, the level $`4d^2 = 7{,}396`$ of the counts, is not done, and Step 4 rests on it. The script runs the three steps with `--d 43 --step counts|hecke|classes`, and the measurement behind "not done" with `--step mftime`. Output, in parts of under 20 minutes each: [inert_190_proof_43.txt](../results/inert_190_proof_43.txt).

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

They equal the $`g_\pm`$ of `inert_weighted.py` at every $`m \le 1{,}000`$, both classes, recomputed from all 180 classes by `--step counts`.

- Step 1: each form has $`N_0 = 362{,}404 = 2^2 \cdot 7^2 \cdot 43^2`$, and the character of the count is trivial at every residue prime to $`N_0`$, by the reciprocity step of Step 1 with $`7 \equiv 43 \equiv 3 \pmod 4`$. The Sturm bound of $`\Gamma_0(N_0)`$ is 79,464.
- Step 2, in place of the comparison with PARI's $`g_\pm`$, which needs the plus space at level 7,396: write $`G_\pm`$ for the combinations. $`T(p^2) G_\pm - a_p G_\pm`$ lies in $`M_{3/2}(\Gamma_0(N_0))`$ for $`p \nmid N_0`$, and its fourth power has weight 6, so it vanishes once its coefficients do past 79,464. The script counts $`G_\pm`$ to $`m = 1{,}986{,}625`$ and finds $`T(9) G_\pm = a_3 G_\pm`$ to $`m = 220{,}736`$ and $`T(25) G_\pm = a_5 G_\pm`$ to $`m = 79{,}465`$, with $`a_3 = a_5 = 0`$. So $`G_\pm`$ are exact eigenforms of $`T(9)`$ and $`T(25)`$ in level $`N_0`$. Controls: one coefficient raised by 1 in a combination, and the eigenvalue $`a_p + 2`$, fail at both primes.
- Step 3, weight 2: PARI's `mfinit([3698, 2], 4)` has dimension 517, and the part where $`T(3) = a_3(E)`$ and $`T(5) = a_5(E)`$ has dimension 2, holding $`f(z)`$ and $`f(2z)`$ to the Sturm bound. With $`a_p + 2`$ the dimension is not 2. The plus modular symbols of $`\Gamma_0(3698)`$ (`msinit`, dimension 475) give the same upper bound 2, in 6 s against 8 min, and are what runs at 67.
- Step 3, weight 3/2: not done. `mfinit([4 * 43**2, 3/2], 1)` has dimension about 380. Measured on `mfinit([4 d^2, 3/2], 1)`: 2 s and 104 MB at $`d = 11`$, 59 s and 840 MB at 19, 201 s and 2.2 GB at 23. The last two points give exponents 2.9 in time and 2.2 in memory in the dimension, so about 2.0 h and 33 GB at 43, on a machine with about 6 GB free. The call was not tried.
- Step 4 and the rest need $`G_\pm \in S_{3/2}(\Gamma_0(7396))`$. Given that, any common eigenform $`h`$ of the $`T(p^2)`$, $`p \nmid 86`$, in the part of $`S_{3/2}(\Gamma_0(7396))`$ where $`T(9) = a_3`$ and $`T(25) = a_5`$ has $`T(p^2) = \lambda_p`$ with $`\lambda_3 = a_3`$ and $`\lambda_5 = a_5`$. Its Shimura lift is in $`M_2(\Gamma_0(3698))`$ with $`T(p) = \lambda_p`$, so in the span of $`f(z)`$ and $`f(2z)`$, and $`\lambda_p = a_p(E)`$ at every $`p`$. So $`G_\pm`$ lie in Waldspurger's $`S_{3/2}(7396, f)`$, and Step 4 applies. Mao, Rodriguez Villegas and Tornaría (arXiv math/0606762, §3.3) state level $`4p^2`$ for such series, without proof. Evidence only: $`G_\pm(49n) + (-n/7)\, G_\pm(n) + 7\, G_\pm(n/49) = a_7 G_\pm(n)`$ at every $`n \le 3{,}000`$, which a form of level 7,396 satisfies and which is not an operator on level $`N_0`$.
- Step 5, the constants. $`\omega_2/\omega_1 = (43 - \sqrt{-43})/86`$ exactly, and $`\kappa`$ is $`c_\pm`$ on all 16 classes, with $`g`$ taken from the combinations. The table assumes Step 4:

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

The control $`c_\pm`$ doubled fails at all 16.

| step at $`d = 43`$ | status | time | peak memory |
|---|---|---|---|
| `counts`, with the reference $`g_\pm`$ to $`m = 1{,}000`$ (201 s of it) | passes | 343 s | 663 MB |
| `hecke`, weight 2, `mfinit` and modular symbols | passes | 490 s (6 s by symbols) | 1,276 MB |
| `hecke`, weight 3/2 | not done | about 2.0 h, extrapolated | about 33 GB, extrapolated |
| `mftime`, `mfinit` at $`d = 11, 19, 23`$ | measurement | 287 s | 2,155 MB |
| `classes` | passes, given Step 4 | 1 s | 86 MB |

## At d = 67 and 163

Both have the same status as $`d = 43`$: the counts and the weight 2 side pass where noted, and the level $`4d^2`$ of the counts is not done. The combinations come from the same kernel, 43 and 85 forms at 67 (`COMBOS[67]`) and 267 and 533 at 163, which `--d 163` recomputes (`inert_sha.genus_combination`). $`c_\pm = (4, 2)`$ at 67 and $`(4, 8)`$ at 163.

| step | $`d = 67`$ | $`d = 163`$ |
|---|---|---|
| `counts`: $`N_0`$, character, Sturm bound, $`T(9)`$, $`T(25)`$ eigen to the bound | passes, $`N_0 = 879{,}844`$, bound 191,352, 1,754 s, 802 MB | not done: $`T(9)`$ needs the counts to $`9 \cdot 1{,}122{,}744`$ over 800 forms, about 1.6 h by the time per form at $`10^6`$ in [inert_sha.txt](../results/inert_sha.txt) |
| `hecke`, weight 2, by plus modular symbols of $`\Gamma_0(2d^2)`$ | passes, dimension 1,141, at most 2, with $`a_p + 2`$ at most 0, 62 s, 1,776 MB | not done: `msinit(53138, 2, 1)` overflows a 4 GB PARI stack after 22 s, peak 3,860 MB; the plus space has dimension about 6,700 |
| `hecke`, weight 3/2 | not done, larger than $`d = 43`$ | not done |
| `classes`, 16 constants | passes, 4 s, 241 MB | passes, 985 s, 5,958 MB, including the 2,132-form combination |

Output: [inert_190_proof_67.txt](../results/inert_190_proof_67.txt), [inert_190_proof_163.txt](../results/inert_190_proof_163.txt). The `counts` run at 67 predates the $`T(7^2)`$ evidence line.

## What the proof rests on

- Shimura's Proposition 2.1 and Main Theorem, Niwa's level, Sturm's theorem and Waldspurger's Corollaire 2, all published.
- PARI's Hecke matrices on $`S_{3/2}(\Gamma_0(4d^2))`$ and $`M_2(\Gamma_0(2d^2))`$, its basis for $`g_\pm`$, and the normalization of its modular symbols, which the script confirms against $`L`$-values.
- At $`d = 43`$, 67 and 163 the proof also rests on the level $`4d^2`$ of the counts, which is not proved; see the sections above.
- The proof covers the auxiliary prime 7 of the table at $`d = 11`$, and 3 at $`d = 19`$. Step 1 needs $`q \equiv 3 \pmod 4`$, for the character; the other steps do not involve $`q`$.

Mao, Rodriguez Villegas and Tornaría state the modularity of such weighted theta series at prime level and defer its proof; Step 1 proves it here from Shimura's formula.
