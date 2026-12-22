# Proofs: twisted square roots of central values, (41)–(44)

The statements are (41) and (44) on [sqrt-7.md](../docs/sqrt-7.md), (42) on [hexagonal.md](../docs/hexagonal.md) and (43) on [congruent.md](../docs/congruent.md). The notation is on [notation.md](../docs/notation.md). The exact checks are [rvz-twists/cases.py](rvz-twists/cases.py), built on [rvz-twists/ledger.py](rvz-twists/ledger.py), and the numerical checks are [rvz-twists/checks.py](rvz-twists/checks.py). Their output is [proofs_rvz-twists.txt](../results/proofs_rvz-twists.txt).

| Law | Status | Rests on |
|---|---|---|
| (41) | proved, citing RVZ and Chowla–Selberg | Theorem F, Lemma H, Lemma P7 |
| (44), both lines | proved, citing RVZ and Chowla–Selberg | Theorem F, Lemma H, Lemma P7 |
| (43), all three lines | proved, citing RVZ and Chowla–Selberg | Theorem F, Lemma H, Lemma P4 |
| (42), the lines of $`X_{-4}`$, $`X_{-8}`$ and $`X_8`$ | proved, citing RVZ and Chowla–Selberg | Theorem F, Lemma H, Lemma P3 |
| (42), the line of $`X_1`$, with its sign $`\varepsilon_m`$ and $`g(m) = 0`$ at $`m \equiv 2`$ | proved, citing RVZ and Chowla–Selberg | Theorem F's method, (23) at $`a = 2`$, Lemma H, Lemma P3 |

RVZ is Rodriguez Villegas and Zagier, *Square roots of central values of Hecke L-series*, Advances in Number Theory (Kingston, 1991), Oxford Univ. Press 1993, 81–99, read in the [MPI preprint 92-68](https://archive.mpim-bonn.mpg.de/3763/1/preprint_1992_68.pdf), whose equation numbers are used here. The proof is their method: the factorization formula (23) turns a theta value into a derivative of a weight-1 theta series, Hecke's Eisenstein series turn that into a lattice sum, and the lattice sum is the L-value. RVZ do this for $`\psi^{2k-1}`$ over $`\mathbb Q(\sqrt{-d})`$, $`d \equiv 7 \pmod 8`$ prime. Their sequels (Rodriguez Villegas, Duke 72, 1993; Rodriguez Villegas–Yang, Duke 98, 1999) take characters of conductor prime to 2 and fields other than $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$. None covers these twists, so the step from the lattice sum to the L-value is done here, by a finite exact count.

[Ternary.lean](../lean/ThetaLaws/Ternary.lean) formalizes the proof in Lean: Step 2 and Lemma B at every row, Theorem F, Lemmas H and P, and each law with its constants. The cited formulas of RVZ, Hecke, Jacobi and Chowla–Selberg enter as hypotheses ([lean.md](../docs/lean.md#ternary-forms-and-twists)).

## Setting

$`K = \mathbb Q(\sqrt{-D})`$ with $`D = 7`$, 4 or 3, so $`K = \mathbb Q(\sqrt{-7})`$, $`\mathbb Q(i)`$ or $`\mathbb Q(\sqrt{-3})`$, of class number 1. $`\mathcal O_K = \mathbb Z[\omega]`$ with $`\omega = (1 + \sqrt{-D})/2`$, or $`\omega = i`$. $`w = 2, 4, 6`$ is the number of units, and $`\varepsilon`$ is the odd primitive character of conductor $`D`$: $`(\cdot/7)`$, $`(-4/\cdot)`$ or $`(\cdot/3)`$.

$`\psi`$ is the Hecke character of the law. Over $`\mathbb Q(\sqrt{-7})`$, $`\psi((\alpha)) = (a/7)\, \alpha`$ for $`\alpha = (a + b\sqrt{-7})/2`$. Over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$, $`\psi((\alpha)) = u\alpha`$ with $`u`$ the unit such that $`u\alpha \equiv 1`$ mod $`2 + 2i`$, or mod $`2\sqrt{-3}`$. Write $`\psi((\alpha)) = \psi_f(\alpha)\, \alpha`$, with $`\psi_f(\alpha) = 0`$ when $`\alpha`$ is not prime to the conductor. Let $`\chi`$ be 1, $`(-4/\cdot)`$, $`(8/\cdot)`$ or $`(-8/\cdot)`$, and $`p = k - 1`$.

For a lattice $`\Lambda \subset K`$ and a function $`c`$ on $`\Lambda`$ that is periodic modulo a sublattice, let

```math
S_s(\Lambda, c) = \sum_{\lambda \in \Lambda \setminus 0} c(\lambda)\, f_s(\lambda), \qquad f_s(\lambda) = \frac{\bar\lambda^{2p+1}}{\lvert \lambda \rvert^{2p+2+2s}}.
```

It converges absolutely for $`\mathrm{Re}\, s \gt 1/2`$. As $`\bar\lambda^{2p+1}`$ is a nonconstant harmonic polynomial, it continues to an entire function of $`s`$ (Hecke). Write $`S(\Lambda, c)`$ for its value at $`s = 0`$. Each ideal has $`w`$ generators and the L-series has real coefficients, so

```math
L(\psi^{2k-1} \otimes \chi, k) = S\bigl(\mathcal O_K, W_L\bigr), \qquad W_L(\alpha) = \tfrac1w\, \bar\psi_f(\alpha)^{2k-1}\, \chi(N\alpha).
```

The $`\theta_{(p)}`$ are RVZ's, defined above (23):

```math
\theta_{(p)}\!\begin{bmatrix}\mu\\ \nu\end{bmatrix}\!(z) = i^{-p}\, (2\pi y)^{-p/2} \sum_{n \in \mathbb Z + \mu} H_p\bigl(n\sqrt{2\pi y}\bigr)\, e^{\pi i n^2 z + 2\pi i n \nu}, \qquad y = \mathrm{Im}\, z,
```

with $`H_p`$ the Hermite polynomial. $`\partial`$ is the derivative of notation.md, which is RVZ's $`\partial_k`$.

## Theorem F

Take a row of the table. $`z = (B + \sqrt{-D'})/(2A)`$ with $`D' = 4AC - B^2`$, $`y = \mathrm{Im}\, z`$, and $`a_t`$ are the coefficients of the lemma of Step 2. Then at every $`k \ge 1`$ with $`p = k - 1`$ in the last column,

```math
L(\psi^{2k-1} \otimes \chi, k) = \frac{4\pi \sqrt{2y}}{w \sqrt{D}\, p!\, \kappa} \Bigl(\frac{\pi \sqrt{D'}}{2A}\Bigr)^{p} \Bigl\lvert \theta_{(p)}\!\begin{bmatrix}\mu\\ \nu\end{bmatrix}\!(z) \Bigr\rvert^2 .
```

| Case | $`K`$ | $`\chi`$ | $`(\mu, \nu)`$ | $`z`$ | $`D'`$ | $`a_t`$ at $`t = 1, 2, 4, 8, 16`$ | $`\kappa`$ | $`p`$ |
|---|---|---|---|---|---|---|---|---|
| RVZ | $`\mathbb Q(\sqrt{-7})`$ | 1 | $`(\frac12, 0)`$ | $`z_7 = \frac{1 + \sqrt{-7}}{2}`$ | 7 | $`-1, 4, -2`$ | 2 | all |
| (41) | $`\mathbb Q(\sqrt{-7})`$ | $`(8/\cdot)`$ | $`(0, 0)`$ | $`\sqrt{-7}`$ | 28 | $`1, -2, 2, -4, 4`$ | 4 | all |
| (44), first line | $`\mathbb Q(\sqrt{-7})`$ | $`(-4/\cdot)`$ | $`(\frac12, \frac12)`$ | $`z' = \frac{3 + \sqrt{-7}}{4}`$ | 7 | $`-1, 0, 2`$ | 4 | all |
| (44), second line | $`\mathbb Q(\sqrt{-7})`$ | $`(-8/\cdot)`$ | $`(\frac12, \frac12)`$ | $`\sqrt{-7}`$ | 28 | $`-1, 2, 0, -4, 4`$ | 4 | all |
| (43), $`\theta_3`$ | $`\mathbb Q(i)`$ | 1 | $`(0, 0)`$ | $`i`$ | 4 | $`1, -2, 2`$ | 4 | $`\equiv 0, 3 \pmod 4`$ |
| (43), $`\eta^3`$ | $`\mathbb Q(i)`$ | 1 | $`(\frac12, \frac12)`$ | $`i`$ | 4 | $`-1, 0, 2`$ | 4 | $`\equiv 1, 2 \pmod 4`$ |
| (43), $`\theta_4`$ | $`\mathbb Q(i)`$ | $`(8/\cdot)`$ | $`(0, \frac12)`$ | $`i`$ | 4 | $`0, 1`$ | 2 | all |
| (42), $`X_{-4}`$ | $`\mathbb Q(\sqrt{-3})`$ | $`(-4/\cdot)`$ | $`(0, 0)`$ | $`z_3 = \frac{1 + \sqrt{-3}}{2}`$ | 3 | $`\frac13`$ at 1, $`\frac23`$ at 4 | $`\frac43`$ | all |
| (42), $`X_{-8}`$ | $`\mathbb Q(\sqrt{-3})`$ | $`(-8/\cdot)`$ | $`(0, 0)`$ | $`\sqrt{-3}`$ | 12 | $`\frac13, -\frac23, \frac43`$ at 1, 4, 16 | $`\frac43`$ | all |
| (42), $`X_8`$ | $`\mathbb Q(\sqrt{-3})`$ | $`(8/\cdot)`$ | $`(\frac12, \frac12)`$ | $`\sqrt{-3}`$ | 12 | $`-\frac13, \frac43`$ at 1, 16 | $`\frac43`$ | all |
| (42), zeros | $`\mathbb Q(\sqrt{-3})`$ | 1 | $`(\frac12, \frac12)`$ | $`z_3`$ | 3 | $`-1, 2`$ at 1, 4 | 4 | $`\equiv 1 \pmod 3`$ |

The first row is RVZ's Main Theorem (27) at $`d = 7`$ in this normalization; it is the control of the method. At the other $`p`$ of the two rows of (43) over $`\mathbb Q(i)`$ with $`\chi = 1`$, the count of Step 5 gives $`\theta`$-side $`= 0 \cdot L`$. There Lemma H gives $`\theta_{(p)} = 0`$ or the root number is $`-1`$, so nothing is lost. The last row is used at even $`p`$, where Lemma H gives $`\theta_{(p)} = 0`$ and so $`L = 0`$.

### Step 1: the factorization formula

RVZ (23), with $`a = 1`$ and $`\alpha = 0`$, reads

```math
\frac{(-1)^p p!}{(\pi y)^p} \sum_{m, n \in \mathbb Z} e^{2\pi i (m\nu + n\mu)}\, L_p\bigl(2\pi Q_z(m,n)\bigr)\, e^{\pi (i m n - Q_z(m,n))} = \sqrt{2y}\; \theta_{(p)}\!\begin{bmatrix}\mu\\ \nu\end{bmatrix}\!(z)\; \theta_{(p)}\!\begin{bmatrix}\mu\\ -\nu\end{bmatrix}\!(-\bar z),
```

with $`Q_z(m, n) = \lvert mz - n \rvert^2/(2y)`$, valid for $`\mu, \nu \in \mathbb Q`$. At our $`z`$, $`\lvert mz - n \rvert^2 = f(m,n)/A`$ with $`f = Cm^2 - Bmn + An^2`$, and $`2y = \sqrt{D'}/A`$, so $`Q_z = f/\sqrt{D'}`$. Let $`w_0 = i/(2\sqrt{D'})`$ and

```math
\Phi(w) = \sum_{m, n} c(m, n)\, e^{2\pi i w f(m,n)}, \qquad c(m, n) = (-1)^{2\nu m + 2\mu n + mn}.
```

RVZ (9) at weight 1 says $`\partial^p \sum a(N) e^{2\pi i N w} = (-1)^p p!\, (4\pi v)^{-p} \sum a(N) L_p(4\pi N v)\, e^{2\pi i N w}`$. At $`w_0`$, $`4\pi N v_0 = 2\pi Q_z`$ and $`e^{2\pi i N w_0} = e^{-\pi Q_z}`$, so the left side is $`(4v_0/y)^p\, \partial^p \Phi(w_0) = (4A/D')^p\, \partial^p\Phi(w_0)`$. As $`H_p`$ is real, $`\theta_{(p)}[\mu; -\nu](-\bar z)`$ is $`(-1)^p`$ times the conjugate of $`\theta_{(p)}[\mu; \nu](z)`$. Hence

```math
(\star) \qquad (4A/D')^p\; \partial^p \Phi(w_0) = (-1)^p \sqrt{2y}\, \Bigl\lvert \theta_{(p)}\!\begin{bmatrix}\mu\\ \nu\end{bmatrix}\!(z) \Bigr\rvert^2 .
```

Part A of checks.py checks (23) at every row and $`p \le 5`$ to 48 digits.

### Step 2: $`\Phi`$ as theta series of $`\mathcal O_K`$

Let $`\Theta_{\mathcal O}(w) = \sum_{\beta \in \mathcal O_K} q^{N\beta}`$, $`q = e^{2\pi i w}`$. For an ideal $`\mathfrak a`$ of norm $`t`$, $`\Theta_{\mathcal O}(tw) = \sum_{\alpha \in \mathfrak a} q^{N\alpha}`$.

**Lemma.** $`\Phi(w) = \sum_t a_t\, \Theta_{\mathcal O}(t w)`$ with the $`a_t`$ of the table.

*Proof.* Choose $`\sigma \in \mathcal O_K`$ of norm $`A`$: $`\sigma = 1`$, or $`\sigma = \omega`$ for $`z'`$. Then $`\alpha = \sigma(mz - n)`$ runs over the lattice $`\sigma(\mathbb Z + z\mathbb Z) \subset \mathcal O_K`$ with $`N\alpha = f(m, n)`$, so $`\Phi(w) = \sum_\alpha c(\alpha)\, q^{N\alpha}`$ with $`c`$ extended by 0. Both sides are now $`\sum_{\alpha} W(\alpha) q^{N\alpha}`$ with $`W`$ a function of $`\alpha \bmod 2^5 \mathcal O_K`$ and of the valuations of $`\alpha`$ at 2. Lemma C (count) reduces the identity to finitely many classes, and part 1 of cases.py solves for the $`a_t`$ exactly on them. Over $`\mathbb Q(\sqrt{-7})`$ each $`\Theta_{\mathcal O}(2^j w)`$ enters once for each ideal $`\lambda^a \bar\lambda^{j-a}`$ of norm $`2^j`$; $`a_t`$ is the sum over them. ∎

For (41), for example, this is $`\sum_{m,n} (-1)^{mn} q^{7m^2 + n^2} = \Theta_{\mathcal O}(w) - 2\Theta_{\mathcal O}(2w) + 2\Theta_{\mathcal O}(4w) - 4\Theta_{\mathcal O}(8w) + 4\Theta_{\mathcal O}(16w)`$. It rests on $`\mathbb Z[\sqrt{-7}] = \mathbb Z + 2\mathcal O_K`$, whose indicator on $`\mathcal O_K`$ is $`1 - [\lambda \mid \alpha] - [\bar\lambda \mid \alpha] + 2\,[2 \mid \alpha]`$, $`\lambda = (1 + \sqrt{-7})/2`$, and on $`(-1)^{mn} = 1 - 2\,[\alpha \in 2\mathcal O_K \setminus 2\mathbb Z[\sqrt{-7}]]`$. Part C of checks.py checks the lemma through $`(\star)`$ at $`p \le 5`$ to 30 digits.

### Step 3: Hecke's Eisenstein series

Let $`E(z) = \frac12 \sum'_{m,n} \varepsilon(n)\, (Dmz + n)^{-1}`$, summed by Hecke's trick. Splitting $`n`$ mod $`D`$, the cotangent series and $`\sum_r \varepsilon(r) e^{2\pi i l r/D} = \varepsilon(l)\, i\sqrt D`$ give $`E = L(1, \varepsilon) + (2\pi/\sqrt D) \sum_N \sigma_\varepsilon(N) q^N`$ with $`\sigma_\varepsilon(N) = \sum_{d \mid N} \varepsilon(d)`$ (RVZ (21) at $`r = 0`$; Diamond–Shurman §4.8 for $`D = 3, 4`$). With $`r_{\mathcal O}(N) = w\, \sigma_\varepsilon(N)`$ and $`L(1, \varepsilon) = 2\pi/(w\sqrt D)`$ at class number 1,

```math
\Theta_{\mathcal O} = \frac{w\sqrt D}{2\pi}\, E .
```

By RVZ (16), and their remark after (22) that Hecke's trick commutes with $`\partial`$, $`\partial^p E(z') = \frac{p!}{2}\, (-4\pi\, \mathrm{Im}\, z')^{-p}\, S\bigl(\mathbb Z + Dz'\mathbb Z,\ \varepsilon(n)\bigr)`$, where $`\varepsilon(n)`$ is read at $`\lambda = n + Dmz'`$. As $`\partial^p[g(t\,\cdot)](w_0) = t^p (\partial^p g)(t w_0)`$,

```math
\partial^p\, \Theta_{\mathcal O}(t\,\cdot)\,(w_0) = \frac{w\sqrt D}{2\pi}\, \frac{p!}{2}\, (-4\pi v_0)^{-p}\; S\bigl(\mathbb Z + D t w_0 \mathbb Z,\ \varepsilon(n)\bigr).
```

$`Dtw_0 = (t/2s)\sqrt{-D}`$ with $`D' = Ds^2`$ is imaginary, so $`n = \mathrm{Re}\,\lambda`$. Let $`M_t`$ be the least power of 2 with $`\Lambda_t = M_t(\mathbb Z + Dtw_0\mathbb Z) \subset \mathcal O_K`$. As $`f_0(\lambda/M) = M f_0(\lambda)`$, Step 2 gives

```math
\partial^p\Phi(w_0) = \frac{w\sqrt D}{2\pi}\, \frac{p!}{2}\, (-4\pi v_0)^{-p}\; S_\theta, \qquad S_\theta = \sum_t a_t M_t\, S\bigl(\Lambda_t,\ \varepsilon(\mathrm{Re}\,\lambda / M_t)\bigr).
```

### Step 4: the count

**Lemma B.** $`S_\theta = \kappa\, L(\psi^{2k-1} \otimes \chi, k)`$, with $`\kappa`$ of the table.

*Proof.* Both sides are $`S(\mathcal O_K, W)`$, with $`W_\theta(\alpha) = \sum_t a_t M_t\, [\alpha \in \Lambda_t]\, \varepsilon(\mathrm{Re}\,\alpha/M_t)`$ and $`W_L`$ of the setting. At odd $`D`$, $`\varepsilon(\mathrm{Re}\,\alpha/M) = \varepsilon(M)\, \varepsilon_K(\alpha)`$ and $`\bar\psi_f(\alpha)^{2k-1} = \varepsilon_K(\alpha) \cdot`$(a root of unity read from $`\alpha \bmod 2`$), with $`\varepsilon_K`$ the quadratic character mod $`\sqrt{-D}`$. So $`W = \varepsilon_K \cdot W_2`$ with $`W_2`$ a function of $`\alpha \bmod 2^6`$ and of the valuations of $`\alpha`$ at 2. At $`D = 4`$, $`W`$ is itself such a function. Lemma C (value) reduces $`S_\theta = \kappa L`$ to an identity of averaged weights on finitely many classes, and part 2 of cases.py checks it exactly. ∎

Over $`\mathbb Q(\sqrt{-7})`$ the weights are compared at each $`e = i - j`$, for all $`p`$ at once. Over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$ they depend on $`p \bmod 12`$ through $`f_0`$ at the units and at $`\pi`$, and cases.py runs all 12 residues.

### Step 5: assembly

$`(\star)`$, Step 3 and Lemma B give $`(-1)^p\sqrt{2y}\, \lvert\theta_{(p)}\rvert^2 = (4A/D')^p\, \frac{w\sqrt D}{2\pi}\, \frac{p!}{2}\, (-4\pi v_0)^{-p}\, \kappa L`$. With $`v_0 = 1/(2\sqrt{D'})`$, $`(-4\pi v_0)^{-p} = (-1)^p (\sqrt{D'}/2\pi)^p`$, and this is Theorem F. ∎

Part D of checks.py compares Theorem F with PARI's $`L`$-value at every row and $`k \le 8`$ of the right parity, to 42 digits.

## Lemma C (averaged weights)

Let $`\pi^e`$ be $`\lambda^i \bar\lambda^j`$ over $`\mathbb Q(\sqrt{-7})`$, $`(1+i)^e`$ over $`\mathbb Q(i)`$ and $`2^e`$ over $`\mathbb Q(\sqrt{-3})`$. Every $`\alpha \ne 0`$ is $`\pi^e\beta`$ with $`\beta`$ prime to 2, uniquely. Call $`(e, \beta \bmod 2^A)`$ its class. All weights here are functions of the class.

**Count.** The maps $`\alpha \mapsto u\alpha`$ ($`u`$ a unit), $`\alpha \mapsto \bar\alpha`$, and over $`\mathbb Q(\sqrt{-7})`$ $`\lambda^i\bar\lambda^j\beta \mapsto \lambda^j\bar\lambda^i\beta`$, are bijections of $`\mathcal O_K \setminus 0`$ that keep the norm and map classes to classes. So $`\sum_\alpha W(\alpha) q^{N\alpha}`$ does not change when $`W`$ is replaced by its average $`\tilde W`$ over the group they generate. If $`\tilde W_1 = \tilde W_2`$ on every class, the two series agree.

**Value.** Let $`P_s(r) = \sum \varepsilon_K(\beta) f_s(\beta)`$ over $`\beta \equiv r \bmod 2^A`$ prime to $`2D`$ ($`\varepsilon_K = 1`$ at $`D = 4`$). Then $`\sum_\alpha W(\alpha)\varepsilon_K(\alpha) f_s(\alpha) = \sum_e z_e(s) \sum_r W(\pi^e r) P_s(r)`$ with $`z_e = \varepsilon_K(\pi^e) f_s(\pi^e)`$. Three facts reduce it:

- $`P_s(ur) = \varepsilon_K(u) f_s(u)\, P_s(r)`$ for units $`u`$.
- At real $`s`$, $`P_s(\bar r)`$ is the conjugate of $`P_s(r)`$, and both sides of Lemma B are real: $`\Lambda_t`$ is stable under conjugation, and $`W_L(\bar\alpha) = \overline{W_L(\alpha)}`$.
- $`z_e(s)`$ is analytic for $`\mathrm{Re}\, s \gt -1/2`$, where $`\lvert f_s(\pi) \rvert \lt 1`$, and each $`P_s(r)`$ continues to an entire function.

So for real $`s \gt 1/2`$ each side equals $`\sum_r \tilde C(r; s) P_s(r)`$, where $`\tilde C`$ is the average of $`\sum_e z_e W(\pi^e r)`$ over the units and conjugation. Both sides continue analytically, and at $`s = 0`$ it suffices that $`\tilde C_\theta(r; 0) = \kappa\, \tilde C_L(r; 0)`$ at every odd $`r`$. Over $`\mathbb Q(\sqrt{-7})`$, $`z_{(i,j)} = 2^{-n} z_e`$ with $`n = \min(i, j)`$ and $`e = i - j`$. The phases $`z_e`$ do not repeat, so the weights are compared at each $`e`$ separately, which is again sufficient.

**Finiteness.** $`W`$ depends on $`\alpha`$ mod $`2^A`$, with $`A = 5`$ (count) or 6 (value). Once $`\pi^e \in 2^A\mathcal O_K`$, $`W(\pi^e r) = W(0)`$, and the tail is a geometric series in $`f_0(2)`$ or $`f_0(1+i)`$. Over $`\mathbb Q(\sqrt{-7})`$, $`\lambda \mapsto (2u, v)`$ in $`\mathbb Z_2 \times \mathbb Z_2`$, so for $`i \ge A`$, $`\lambda^i r \equiv (0, v^i r_2)`$ is periodic in $`i`$ with period $`2^{A-2}`$. cases.py runs $`e`$ through one period past $`A`$. ∎

The averages in Lemma C are a sufficient condition, not a necessary one. Each check passed with a single ratio over all classes: 1,024 to 46,080 classes per row, and each of 12 residues of $`p`$ over $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt{-3})`$.

## Lemma H (Hermite and $`\partial`$)

For $`h \ge 0`$,

```math
\theta_{(2h)}\!\begin{bmatrix}0\\ 0\end{bmatrix} = (-8)^h\, \partial^h\theta_3, \quad \theta_{(2h)}\!\begin{bmatrix}\frac12\\ 0\end{bmatrix} = (-8)^h\, \partial^h\theta_2, \quad \theta_{(2h)}\!\begin{bmatrix}0\\ \frac12\end{bmatrix} = (-8)^h\, \partial^h\theta_4, \quad \theta_{(2h+1)}\!\begin{bmatrix}\frac12\\ \frac12\end{bmatrix} = 2\,(-8)^h\, \partial^h \eta^3,
```

with $`\theta_2(z) = \sum_n e^{\pi i (n + 1/2)^2 z}`$ and $`\eta^3`$ of weight 3/2. $`\theta_{(p)}`$ vanishes at odd $`p`$ in the first three and at even $`p`$ in the last.

*Proof.* $`H_{2h}(x) = (-4)^h h!\, L_h^{-1/2}(x^2)`$ (RVZ, below (10)). Each of the first three is $`\sum_n e^{\pi i n^2 z + 2\pi i n\nu}`$ over $`n \in \mathbb Z + \mu`$, of weight 1/2 with exponents $`N = n^2/2`$. So RVZ (9) at $`k = 1/2`$ gives $`\theta_{(2h)} = (-1)^h (2\pi y)^{-h} (-4)^h (4\pi y)^h (-1)^h\, \partial^h = (-8)^h \partial^h`$. For the last, $`H_{2h+1}(x) = 2(-4)^h h!\, x\, L_h^{1/2}(x^2)`$. By Jacobi, $`\sum_{n \in \mathbb Z + 1/2} n\, e^{\pi i n^2 z + \pi i n} = i\, \eta^3(z)`$, with $`\eta^3 = \sum_{n \ge 0} (-1)^n (2n+1)\, q^{(2n+1)^2/8}`$. RVZ (9) at $`k = 3/2`$ gives the factor $`2(-8)^h`$. The sums are symmetric under $`n \to -n`$, which multiplies $`H_p`$ by $`(-1)^p`$ and, at $`(\frac12, \frac12)`$, $`e^{2\pi i n\nu}`$ by $`-1`$. ∎

Part B of checks.py checks each at $`h \le 3`$ to 49 digits.

## Lemma P (periods)

The inputs are classical:

1. Jacobi: $`2\eta^3 = \theta_2\theta_3\theta_4`$ and $`\theta_3^4 = \theta_2^4 + \theta_4^4`$. With $`\lambda = \theta_2^4/\theta_3^4`$, $`16\, \eta^{12} = \theta_3^{12}\, \lambda (1 - \lambda)`$.
2. $`\theta_4(\tau) = \eta(\tau/2)^2/\eta(\tau)`$, so $`\theta_3(\tau) = \theta_4(\tau + 1) = e^{-\pi i/12}\, \eta\bigl(\tfrac{\tau+1}{2}\bigr)^2/\eta(\tau)`$.
3. $`j = 256\, (1 - \lambda + \lambda^2)^3/(\lambda^2 (1-\lambda)^2)`$, and the $`j`$-invariants of the orders of class number 1 (Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Appendix A §3): $`j(z_7) = -15^3`$, $`j(\sqrt{-7}) = 255^3`$, $`j(i) = 1728`$, $`j(z_3) = 0`$, $`j(\sqrt{-3}) = 54000`$.
4. $`\mathrm{Im}(\tau)^{1/2} \lvert \eta(\tau) \rvert^2`$ is invariant under $`\mathrm{SL}_2(\mathbb Z)`$.
5. Chowla–Selberg (*On Epstein's zeta-function*, J. reine angew. Math. 227, 1967): $`\Omega_7 = 7^{1/4} \lvert \eta(z_7) \rvert^2`$ for $`\Omega_7 = \Gamma(\frac17)\Gamma(\frac27)\Gamma(\frac47)/(4\pi^2)`$, as [two-adic.md](two-adic.md) uses; $`\lvert \eta(i) \rvert = \Gamma(\frac14)/(2\pi^{3/4})`$; $`\lvert \eta(z_3) \rvert = 3^{1/8}\, \Gamma(\frac13)^{3/2}/(2\pi)`$. The real periods are $`\Gamma(\frac14)^2/(2\sqrt{2\pi})`$ for $`y^2 = x^3 - x`$ and $`\sqrt3\, \Gamma(\frac13)^3/(2^{4/3}\pi)`$ for $`y^2 = x^3 + 1`$.

By 3, each $`\lambda`$ below is a root of the sextic for its $`j`$, which part E checks exactly in $`\mathbb Q(\sqrt{\pm d})`$. The numerical value of $`\lambda`$ picks out the root. Part E also checks 4 and 5 against PARI to 50 digits.

**P7.** With $`\Omega = \Omega_7`$: $`\theta_3(\sqrt{-7})^2 = 2\Omega/7^{1/4}`$, $`\eta(\sqrt{-7})^6 = \theta_3(\sqrt{-7})^6/64`$, $`\lvert \eta(z') \rvert^2 = \sqrt2\, \Omega/7^{1/4}`$ and $`\lvert \theta_3(z') \rvert = \lvert \eta(z') \rvert`$.

*Proof.* $`\lambda(\sqrt{-7}) = \frac12 - \frac{3\sqrt7}{16}`$, so $`\lambda(1-\lambda) = 1/256`$ and by 1, $`\theta_3(\sqrt{-7}) = 2\eta(\sqrt{-7})`$, both positive. By 2 at $`\tau = \sqrt{-7}`$, where $`(\tau+1)/2 = z_7`$, $`\theta_3(\sqrt{-7})\, \eta(\sqrt{-7}) = \lvert \eta(z_7) \rvert^2`$. So $`\theta_3(\sqrt{-7})^2 = 2\lvert\eta(z_7)\rvert^2 = 2\Omega/7^{1/4}`$. Next, $`z' = 1 - 1/z_7`$, so 4 gives $`\lvert\eta(z')\rvert^2 = (\mathrm{Im}\, z_7/\mathrm{Im}\, z')^{1/2} \lvert\eta(z_7)\rvert^2 = \sqrt2\, \lvert\eta(z_7)\rvert^2`$. $`\lambda(z') = \frac12 + \frac32\sqrt{-7}`$ has $`\lambda(1 - \lambda) = 16`$, and 1 gives $`\lvert\theta_3(z')\rvert^{12} = \lvert\eta(z')\rvert^{12}`$. ∎

**P4.** With $`\Omega = \Gamma(\frac14)^2/(2\sqrt{2\pi})`$, the $`\Omega`$ of (43): $`\Omega = \pi\theta_3(i)^2/\sqrt2`$, $`\theta_4(i)^4 = \theta_3(i)^4/2`$ and $`\eta(i)^3 = \theta_3(i)^3/(2\sqrt2)`$.

*Proof.* $`\lambda(i) = \frac12`$, so $`\theta_4(i)^4 = \theta_3(i)^4/2`$ and by 1, $`16\eta(i)^{12} = \theta_3(i)^{12}/4`$. Then $`\theta_3(i)^2 = 2\eta(i)^2 = \Gamma(\frac14)^2/(2\pi^{3/2})`$ by 5. ∎

**P3.** With $`\Omega`$ the real period of $`y^2 = x^3 + 1`$, the $`\Omega`$ of (39): $`\Omega = 3^{1/4}\pi\, \theta_3(\sqrt{-3})^2`$, $`\lvert\theta_3(z_3)\rvert = \theta_3(\sqrt{-3})`$ and $`\theta_3(\sqrt{-3})^6 = 16\, \eta(\sqrt{-3})^6`$.

*Proof.* $`\lambda(\sqrt{-3}) = (2 - \sqrt3)/4`$ has $`\lambda(1-\lambda) = 1/16`$, so by 1, $`\theta_3(\sqrt{-3})^6 = 16\eta(\sqrt{-3})^6`$ and $`\theta_3 = 2^{2/3}\eta`$ there. By 2 at $`\tau = \sqrt{-3}`$, $`\theta_3(\sqrt{-3})\, \eta(\sqrt{-3}) = \lvert\eta(z_3)\rvert^2`$, so $`\theta_3(\sqrt{-3})^2 = 2^{2/3}\lvert\eta(z_3)\rvert^2 = 2^{2/3}\, 3^{1/4}\, \Gamma(\frac13)^3/(4\pi^2)`$, and $`3^{1/4}\pi\theta_3(\sqrt{-3})^2 = \Omega`$ by 5. $`\lambda(z_3) = (1 + \sqrt{-3})/2`$ has $`\lambda(1 - \lambda) = 1`$, so $`\lvert\theta_3(z_3)\rvert^2 = 2^{2/3}\lvert\eta(z_3)\rvert^2`$. ∎

## The laws

Write $`L_\chi(k) = L(\psi^{2k-1} \otimes \chi, k)`$ and $`m`$ as in each law. $`T_f`$ at a point $`z_0`$ is $`\partial^m f(z_0)/(f(z_0)\, \theta_3(z_0)^{4m})`$.

**Reality.** At $`\sqrt{-7}`$, $`i`$ and $`\sqrt{-3}`$, every $`T_f`$ is real, as $`f`$ has real coefficients and $`-\bar z_0 = z_0`$. At $`z_3`$ and $`z'`$, $`\lvert z_0 \rvert = 1`$, so $`-1/z_0 = -\bar z_0`$. Under $`\tau \to -1/\tau`$, $`\theta_3`$ and $`\eta^3`$ pick up $`(\tau/i)^{1/2}`$ and $`(\tau/i)^{3/2}`$, so $`\partial^m f`$ picks up $`\tau^{2m}`$ more and $`\theta_3^{4m}`$ picks up $`(\tau/i)^{2m} = (-1)^m\tau^{2m}`$. Hence $`\overline{T_f(z_0)} = T_f(-\bar z_0) = (-1)^m T_f(z_0)`$, and $`(8\sqrt{-3})^m T_{\theta_3}(z_3)`$ and $`(8\sqrt{-7})^m T_{\eta^3}(z')`$ are real. So $`v(m)^2 = \lvert v(m) \rvert^2`$ and $`Z_4(m)^2 = \lvert Z_4(m) \rvert^2`$.

**(41).** $`k = 2m + 1`$, $`p = 2m`$, $`y = \sqrt7`$. Theorem F and Lemma H give $`L_8(k) = \frac{\pi^{2m+1}\, 7^{m - 1/4}\, 2^{6m}}{\sqrt2\, p!}\, \bigl(\partial^m\theta_3(\sqrt{-7})\bigr)^2`$. With $`\partial^m\theta_3 = T\, \theta_3^{4m+1}`$ and $`\theta_3^2 = 2\Omega/7^{1/4}`$ (P7), $`\theta_3^{8m+2} = 2^{4m+1}\Omega^{4m+1}/7^{m + 1/4}`$, and

```math
L_8(k) = \frac{(2\pi/\sqrt7)^k\, \Omega^{2k-1}}{\sqrt2\, (k-1)!}\, (16\sqrt7)^{2m}\, T^2 = \frac{(2\pi/\sqrt7)^k\, \Omega^{2k-1}}{\sqrt2\, (k-1)!}\, C(k)^2 . \quad ∎
```

**(44).** $`k = 2m + 2`$, $`p = 2m + 1`$, and Lemma H gives $`\lvert\theta_{(p)}\rvert^2 = 4 \cdot 64^m \lvert\partial^m\eta^3\rvert^2`$.

- At $`\sqrt{-7}`$, Theorem F gives $`L_{-8}(k) = \frac{\pi^{2m+2}\, 2^{6m + 3/2}\, 7^{m + 1/4}}{p!} (\partial^m\eta^3)^2`$. By P7, $`\eta^6 \theta_3^{8m} = \theta_3^{8m+6}/64 = 2^{4m - 3}\, \Omega^{4m+3}/7^{m + 3/4}`$. Substituting $`\partial^m\eta^3 = T\eta^3\theta_3^{4m}`$ and $`T = Z_8(m)/(128\sqrt7)^m`$ gives the second line of (44).
- At $`z'`$, $`y = \sqrt7/4`$, $`D' = 7`$, $`A = 2`$, and Theorem F gives $`L_{-4}(k) = \frac{\pi^{2m+2}\, 2^{2m - 3/2}\, 7^{m + 1/4}}{p!} \lvert\partial^m\eta^3(z')\rvert^2`$. By P7, $`\lvert\eta\rvert^6\lvert\theta_3\rvert^{8m} = \lvert\eta(z')\rvert^{8m+6} = 2^{2m + 3/2}\, \Omega^{4m+3}/7^{m + 3/4}`$. With $`\lvert T \rvert^2 = Z_4(m)^2/448^m`$ this is the first line. ∎

**(43).** $`y = 1`$, $`D' = 4`$, $`A = 1`$, so Theorem F reads $`L = \frac{\pi^{p+1}}{\sqrt2\, \kappa\, p!}\lvert\theta_{(p)}(i)\rvert^2`$ and $`Y_\chi(k) = \frac{\pi^{2p+1}}{\sqrt2\, \kappa\, \Omega^{2p+1}}\, \lvert\theta_{(p)}(i)\rvert^2`$. By P4, $`\Omega^{2p+1} = \pi^{2p+1}\theta_3(i)^{4p+2}/2^{p + 1/2}`$.

- $`k = 4n+1`$, $`p = 4n = 2m`$, $`\kappa = 4`$: $`Y_1 = 2^{p - 2}\, 64^m\, T_{\theta_3}(i)^2 = 2^{16n - 2}\, T^2 = 4^{n-1}\, d(n)^2`$.
- $`k = 4n+2`$, $`p = 2h + 1`$ with $`h = 2n`$, $`\kappa = 4`$: $`\lvert\theta_{(p)}\rvert^2 = 4\cdot 64^h (\partial^h\eta^3)^2`$ and $`\eta(i)^6 = \theta_3(i)^6/8`$, so $`Y_1 = 2^{8h - 2}\, T_{\eta^3}(i)^2 = 4^{n-1}\, d'(n)^2`$.
- $`k = 2m+1`$, $`\chi = (8/\cdot)`$, $`\kappa = 2`$: $`\theta_4(i)^2 = \theta_3(i)^2/\sqrt2`$, so $`Y_8 = 2^{8m - 3/2}\, T_{\theta_4}(i)^2 = e(m)^2/(2\sqrt2)`$. ∎

**(42), three lines.** $`\kappa = 4/3`$ and $`w\sqrt D = 6\sqrt3`$, so Theorem F reads $`L = \frac{\pi\sqrt{2y}}{2\sqrt3\, p!} (\pi\sqrt{D'}/2)^p \lvert\theta_{(p)}\rvert^2`$. $`X_\chi(k) = (k-1)!\, (\pi/\sqrt3)^{k-1} s_\chi^{2k-1} L/\Omega^{2k-1}`$.

- $`X_{-4}(2m+1)`$, at $`z_3`$: $`X_{-4} = \pi^{4m+1}\, 3^{2m + 1/4}\, 2^{4m-1}\, \lvert\partial^m\theta_3(z_3)\rvert^2/\Omega^{4m+1}`$. By P3, $`\Omega = 3^{1/4}\pi\lvert\theta_3(z_3)\rvert^2`$, so $`X_{-4} = 2^{4m-1}\, 3^m \lvert T \rvert^2 = v(m)^2/(2\cdot 4^m)`$.
- $`X_{-8}(2m+1)`$, at $`\sqrt{-3}`$: $`X_{-8} = \pi^{4m+1}\, 2^{8m}\, 3^{2m + 1/4} (\partial^m\theta_3)^2/\Omega^{4m+1} = 2^{8m} 3^m\, T^2 = s(m)^2/4^m`$.
- $`X_8(2m+2)`$, at $`\sqrt{-3}`$: $`X_8 = \pi^{4m+3}\, 2^{8m+3}\, 3^{-1/4} (\partial^m\eta^3)^2/\Omega^{4m+3}`$. By P3, $`\eta^6 = \theta_3^6/16`$ and $`\Omega^{4m+3} = \pi^{4m+3}\, 3^{m + 3/4}\, \theta_3^{8m+6}`$, so $`X_8 = 2^{8m-1}\, 3^{-m-1}\, T^2 = u(m)^2/(6\cdot 36^m)`$. ∎

Every constant above is the product of Theorem F's with the law's, and parts D and E of checks.py check both factors. laws/rvz7d.py, rvz7e.py, lemsq.py and hexsq.py check each line against PARI at every $`k \le 161`$.

## (42) at $`\chi = 1`$

This line takes two thetas, so Theorem F does not give it directly: for $`(\mu, \nu) = (\frac12, 0)`$ and $`(0, \frac12)`$ at $`\sqrt{-3}`$, $`\Phi`$ is not a combination of the $`\Theta_{\mathcal O}(tw)`$ (part 1 of cases.py finds no solution). Their sum is one, and (23) at $`a = 2`$ gives the product.

Let $`\tau_0 = \sqrt{-3}`$, $`p = 2h`$, $`k = 2h + 1`$, $`d_2 = \partial^h\theta_2(\tau_0)`$ and $`d_4 = \partial^h\theta_4(\tau_0)`$. Both are real, as $`\theta_2`$ and $`\theta_4`$ have real coefficients and $`\tau_0`$ is imaginary. Let $`N_p`$ be the factor of Theorem F at $`z = \tau_0`$ without $`\kappa`$, so $`L = N_p \lvert\theta_{(p)}\rvert^2/\kappa`$ in each row, and let $`L = L(\psi^{2k-1}, k)`$.

**Step 1 (the sum).** Let $`\Phi_2`$ and $`\Phi_4`$ be the $`\Phi`$ of Step 1 of Theorem F at $`z = \tau_0`$ with $`(\mu, \nu) = (\frac12, 0)`$ and $`(0, \frac12)`$. By Lemma C (count), $`\Phi_2 + \Phi_4 = 2\Theta_{\mathcal O}(4w)`$. Steps 3–5 of Theorem F then apply with $`\lvert\theta_{(p)}\rvert^2`$ replaced by $`S + T`$, $`S = \lvert\theta_{(p)}[\frac12; 0](\tau_0)\rvert^2`$ and $`T = \lvert\theta_{(p)}[0; \frac12](\tau_0)\rvert^2`$. The count gives $`\kappa_+ = 4`$ at $`p \not\equiv 1`$ and $`\kappa_+ = 0`$ at $`p \equiv 1 \pmod 3`$. By Lemma H, $`S + T = 64^h (d_2^2 + d_4^2)`$, so

```math
64^h\, (d_2^2 + d_4^2) = 4L/N_p \ \text{ at } h \not\equiv 2, \qquad d_2 = d_4 = 0 \ \text{ at } h \equiv 2 \pmod 3 .
```

**Step 2 (the zeros).** At $`h \equiv 2 \pmod 3`$, $`p \equiv 4 \pmod 6`$, and the last row of Theorem F gives $`4L = N_p \lvert\theta_{(p)}[\frac12; \frac12](z_3)\rvert^2 = 0`$ by Lemma H. So $`L = 0`$ there, with no appeal to a root number.

**Step 3 (the product).** Take RVZ (23) with $`a = 2`$, $`\mu = \frac12`$, $`\nu = 0`$, $`\alpha = 0`$ and $`z_c = (-1 + \sqrt{-3})/2`$. Then $`z_c/2 = -1/(\tau_0 + 1)`$, $`-2\bar z_c = \tau_0 + 1`$ and $`\mathbb Z + a\mu = \mathbb Z`$, so the right side is $`\sqrt{2\sqrt3}\; \theta_{(p)}[0; 0]\bigl(-1/(\tau_0 + 1)\bigr)\, \theta_{(p)}[\frac12; 0](\tau_0 + 1)`$.

- From the definition, $`\theta_{(p)}[\frac12; 0](\tau + 1) = e^{\pi i/4}\theta_{(p)}[\frac12; 0](\tau)`$ and $`\theta_{(p)}[0; 0](\tau + 1) = \theta_{(p)}[0; \frac12](\tau)`$.
- $`\partial(f|_k\gamma) = (\partial f)|_{k+2}\gamma`$ (RVZ §2, before (8)) and $`\theta_3(-1/u) = (u/i)^{1/2}\theta_3(u)`$ give $`\partial^h\theta_3(-1/u) = (u/i)^{1/2} u^{2h}\, \partial^h\theta_3(u)`$.
- With Lemma H and $`u = \tau_0 + 1 = 2e^{\pi i/3}`$, the right side is $`F(h)\, d_2 d_4`$ with $`F(h) = 2 \cdot 3^{1/4}\, 256^h\, e^{i\varphi_h}`$ and $`\varphi_h = \pi/6 + 2\pi h/3`$.

As in Step 1 of Theorem F, the left side is $`(2/3)^p\, \partial^p\Phi_\times(w_0)`$ at the same $`w_0 = i/(4\sqrt3)`$, with

```math
\Phi_\times(w) = \sum_{m, n} (-1)^n\, i^{mn}\, q^{m^2 + mn + n^2} .
```

$`\alpha = m z_c - n`$ runs over $`\mathcal O_K`$ with $`N\alpha = m^2 + mn + n^2`$, and the weight $`(-1)^n\, \mathrm{Re}\, i^{mn}`$ depends on $`\alpha \bmod 4`$. By Lemma C (count), $`\mathrm{Re}\, \Phi_\times = \Theta_{\mathcal O}(4w) = (\Phi_2 + \Phi_4)/2`$. At imaginary $`w_0`$, $`\partial^p`$ of a series with real coefficients is real. So the real part of (23), with $`(\star)`$ at $`z = \tau_0`$ for $`\Phi_2 + \Phi_4`$, is

```math
2 \cdot 3^{1/4}\, 256^h \cos\varphi_h\; d_2 d_4 = \Bigl(\frac23\Bigr)^{p} \frac{3^p \sqrt{2\sqrt3}}{2}\, (S + T) = \frac{3^{1/4}\, 256^h}{\sqrt2}\, (d_2^2 + d_4^2) .
```

This is an identity of theta values, with no L in it. At $`h \equiv 0, 1 \pmod 3`$, $`\cos\varphi_h = \varepsilon_h \sqrt3/2`$, so

```math
d_2 d_4 = \varepsilon_h\, \frac{d_2^2 + d_4^2}{\sqrt6} .
```

**Step 4 (assembly).** By the proof of P3, $`\theta_2\theta_4 = \theta_3^2/2`$ at $`\tau_0`$, so $`g(h)\, \bar g(h) = (16\sqrt3)^{2h} d_2 d_4/(\theta_2\theta_4\theta_3^{8h}) = 2 \cdot 768^h d_2 d_4/\theta_3^{8h+2}`$. Steps 1 and 3 give $`d_2 d_4 = \varepsilon_h\, 3^{3/4}\, p!\, L/(\pi^{2h+1}\, 192^h)`$. With $`\Omega = 3^{1/4}\pi\theta_3(\tau_0)^2`$ (P3),

```math
\frac{g(h)\, \bar g(h)}{6 \cdot 36^h} = \varepsilon_h\, \frac{p!\, L}{3^{1/4}\, 9^h\, \pi^{2h+1}\, \theta_3^{8h+2}} = \varepsilon_h\, \frac{p!\, (\pi/\sqrt3)^{p}\, L}{\Omega^{4h+1}} = \varepsilon_h\, X_1(2h+1) .
```

At $`h \equiv 2`$, $`g = \bar g = 0`$ by Step 1 and $`X_1 = 0`$ by Step 2. ∎

Part F of checks.py checks the three q-series identities to $`q^{300}`$, (23) at $`a = 2`$, $`F(h)`$, the identity of Step 3, Step 1, and the line, at $`k \le 9`$ to 46 digits.

A side result fixes the ratio of $`g`$ and $`\bar g`$. Step 3 with Step 1 gives $`d_4/d_2 = \varepsilon_h (\sqrt3 \pm 1)/\sqrt2`$, one of two roots. The other combination, $`\Phi_4 - \Phi_2 = 4\sum_N \sum_{de = N} (12/d)(-4/e)\, q^N`$, picks the root. It is a Hecke Eisenstein series with two characters, $`(2/\pi)\sum'_{m,n} (12/m)(-4/n)\, (4mw + n)^{-1}`$. Its lattice sum, run through the same count, gives $`(T - S)/(T + S) = \pm 1/\sqrt3`$ at $`m \equiv 0, 1 \pmod 3`$ (cases.py, "κ_G"). With $`\theta_4/\theta_2 = (\sqrt3 + 1)/\sqrt2`$ at $`\tau_0`$, $`\bar g(m) = g(m)`$ at $`m \equiv 0`$ and $`\bar g(m) = (\sqrt3 - 2)\, g(m)`$ at $`m \equiv 1`$. This matches the note that $`g(m) \in \mathbb Z`$ or $`(1 + \sqrt3)\mathbb Z`$ with $`\bar g`$ its conjugate. The q-series identity for $`\Phi_4 - \Phi_2`$ is checked to $`q^{300}`$, not proved here, and the line does not need it.

## A note on hexagonal.md

The note under (42) says $`X_\chi(k)`$ is 0 at the other parity of $`k`$, and for $`\chi = 1`$ at $`k \equiv 5 \pmod 6`$ by the root number. Step 2 proves the second part. The first fails for $`\chi = 1`$ at $`k \equiv 2 \pmod 6`$: there the last row of Theorem F gives $`L = N_p \lvert\theta_{(p)}[\frac12; \frac12](z_3)\rvert^2/4`$, which at $`k = 2`$ is $`N_1 \lvert 2\eta(z_3)^3 \rvert^2/4 \ne 0`$. Numerically $`L(\psi^3, 2) = 1.13994862498996145\ldots`$, which is $`\frac32 L(f, 2)`$ for $`f = \eta(3\tau)^8`$, the CM newform of weight 4 and level 9. The factor $`\frac32`$ is the Euler factor at 2.

The cause: at $`3 \mid 2k - 1`$, $`\psi^{2k-1}(\alpha) = \varepsilon_K(\alpha)\, \alpha^{2k-1}`$ on ideals prime to 6, of conductor $`\sqrt{-3}`$. So the $`L`$ of the laws, a sum over $`\alpha`$ prime to 6, is imprimitive there, and level 36 in the note and in laws/hecke.py holds only at $`3 \nmid 2k - 1`$. PARI's functional-equation check fails at $`k = 2, 5, 8, 11`$ with level 36 and either sign. No law uses these $`k`$: (42) at $`\chi = 1`$ takes odd $`k`$, and laws/hexsq.py skips $`k \equiv 5 \pmod 6`$. The note should read "0 at the other parity of $`k`$, except at $`k \equiv 2 \pmod 6`$ for $`\chi = 1`$".
