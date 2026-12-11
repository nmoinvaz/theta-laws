# The theta side of law (15) and of the second line of (21)

Everything here is in `~/w5/work/` (scripts in `work/*.py`, output in `work/out/`, notes in `work/NOTES.md`). `work/RUN_ALL.sh` reruns all checks in about five minutes. Nothing in the README or the existing scripts was changed.

## 0. Verdicts

| Step | Verdict |
|---|---|
| 1. Level | **proved** |
| 2. Comparison | **proved assuming Katz's comparison**, used exactly as in the proof of (5); every hypothesis checked |
| 3. Automorphy | **proved** (matrix, $`\gamma\omega+\delta`$, multiplier); the multiplier cancels in the ratio that is needed |
| 4. Period | cube level and product level **proved**; the single-line period is fixed only up to a cube root of unity: **not proved**, closed by N1 for (15) and by N1 or N2 for (21) |
| 5. Assembly | **(15) with its sign: proved assuming N1.** **(21): proved assuming N1 at the primes with $`B_{(p-1)/9} \not\equiv 0`$** (20 of 39 below 1,600), **assuming N2 at the others** (19 of 39) |
| 6. Mod $`p^2`$ | product line **proved**; the lines of (15), (21) mod $`p^2`$ **proved assuming Step 5 and N3** |

Named statements used:

* **N0.** Katz's $`q`$-expansion principle and comparison at level $`\Gamma_1(576)\cap\Gamma_\infty(p^2)`$, and GMR Prop. 3.2 at the tame level, as quoted in `proofs/congruent-hexagonal.md` (Lemma 1, Lemma 2, Corollary of "The theta lines of (18)", and steps 1–3 of "Laws (5), (6), (11) and (12)"). I did not re-read Katz: the scan at `~/dl/katz/padicinterp.pdf` has no text layer. Rosu's Lemma 6.4 as used in `proofs/cubic.md`, step 4.
* **N1.** RVZ's up-to-sign congruence for (15): $`S_p = t_p^2 \equiv X^2 \pmod p`$ with $`X = s'^{(p-10)/3}\,m!\,B`$ (notation below). RVZ §1, "Third answer" and its variant, proved in RVZ §3 from Katz's $`p`$-adic $`L`$-function, with $`A_{2k} = B_k^2`$. The text of my copy is garbled at the exponents; the congruence is checked at 20 of 20 primes with $`t_p \ne 0`$ (`s5_theta.py`, T9).
* **N2.** The same for (21): $`S'_p \equiv X'^2 \pmod p`$, $`X' = -s'^{(p-19)/6} B'/m!`$. It is not stated in RVZ.
* **N3.** Gross–Koblitz for the cubic Gauss sum: $`\Gamma_p(\tfrac23)^3\rho = 1`$ in $`\mathbb Z_p`$. Checked mod $`p^2`$ at 10 of 10 primes.
* **N4.** $`\varepsilon = (s'/p)`$, i.e. $`\varepsilon = (\sqrt{-3}/\bar\pi_1)_2`$, the Hilbert symbol at 2 in $`\mathbb Q_2(\omega)`$ (quadratic reciprocity in $`\mathbb Z[\omega]`$). Only used to translate my form of (21) into the README's. Checked at 39 of 39 primes (README: 127). Not proved.

### Notation

$`p \equiv 1 \pmod{18}`$ is prime, $`K = \mathbb Q(\omega)`$, $`\pi_1 = c + d\omega`$ is the primary prime of the README ($`\pi_1 \equiv 1 \pmod 3`$), $`\chi = (\cdot/\bar\pi_1)_3`$, $`g`$ its Gauss sum, $`\kappa = g/p^{1/3}`$. $`\mathfrak P`$ is a prime of $`\bar{\mathbb Q}`$ over $`\pi_1`$, $`w \in \mathbb F_p`$ is the residue of $`\omega`$, $`s = 2w+1`$ is $`\sqrt{-3}`$ at $`\mathfrak P`$ and $`s' = -s`$ is $`\sqrt{-3}`$ read mod $`\bar\pi_1`$ (the reading in (15), (21); the exponent $`(p-10)/3`$ is odd, so the two readings differ by a sign). $`\bar\pi_1`$ also denotes its residue at $`\mathfrak P`$.

$`m = (p-1)/3`$, $`n = (p-1)/6`$, $`B = B_{(p-1)/9} = a_m(0)`$, $`B' = B_{(p-1)/18} = a_n(0)`$. $`b, \tau, z`$: $`z = \tau/(3p^2) = ((1-b) + 2\omega)/(6p^2)`$, $`\Lambda = \mathbb Z + \mathbb Z z`$.

$`f(\tau) = \eta(24\tau) = \sum_{k>0} (12/k)\, q^{k^2}`$, $`f_\chi = \sum_{k>0} \chi(k)(12/k)\, q^{k^2}`$, so $`f_\chi(z/24) = \eta_\chi(z)`$ and $`f(z/24) = \eta(z)`$. At $`\mathfrak P`$, $`\chi(k) \equiv k^{2m}`$ and $`\bar\chi(k) \equiv k^{2n}`$.

$`E`$ is $`Y^2 = 4X^3 - 1`$ with $`\omega_0 = dX/Y`$, over $`\mathbb Q`$ ($`\cong y^2 = x^3 - 16`$, the twist by 3 of $`x^3+y^3 = 1`$). $`\mathfrak E = (E, \omega_0, P)`$ with $`P = 1/p^2`$ on $`\mathbb C/\Lambda`$. $`A = E_{p-1}(E, \omega_0)`$.

## 1. Level

**Lemma 1.**
(i) The annihilator of $`1/p^2`$ on $`\mathbb C/\Lambda`$ is $`(\pi_1^2)`$. So $`\langle 1/p^2\rangle = E[\pi_1^2]`$, the canonical subgroup at every $`\mathfrak P \mid \pi_1`$.
(ii) $`6p^2\Lambda = \mathbb Z\,6p^2 + \mathbb Z(\sqrt{-3} - b) = \mu\,\mathbb Z[\omega]`$ with $`\mu = (1+\omega)\cdot 2\sqrt{-3}\,\pi_1^2`$.
(iii) $`\sum_{k \bmod p} \chi(k)\,\theta_{r(k)}(\tau) = c_p\,\chi(6)^{-1}\,\eta_\chi(z)`$, $`c_p = -(-1)^{(p-1)/6}`$, term by term. The same with $`\bar\chi`$.

*Proof.*
1. Let $`\alpha = x + y\omega`$. Then $`\alpha/p^2 = m' + n' z`$ with $`m', n' \in \mathbb Z`$ iff $`n' = 3y`$ and $`x \equiv y(1-b)/2 \pmod{p^2}`$.
2. With $`w_2 = (b-1)/2`$ this is the ideal $`(p^2, \omega - w_2)`$. As $`w_2 \equiv \omega \pmod{\pi_1^2}`$, it lies in $`(\pi_1^2)`$. Both have index $`p^2`$, so they are equal. At $`\bar\pi_1^2`$ the inclusion fails, since $`\omega \equiv w^2 \not\equiv w \pmod{\bar\pi_1}`$.
3. $`[\pi_1]`$ is 0 on differentials at $`\mathfrak P`$, so $`E[\pi_1^\infty]`$ is the kernel of reduction. This gives (i). $`E`$ has good reduction at $`p > 3`$.
4. (ii): the basis $`(6p^2, \sqrt{-3} - b)`$ has determinant $`12p^2`$ in the basis $`(1, \omega)`$ and lies in $`(2\sqrt{-3}\,\pi_1^2)`$, of norm $`12p^2`$. All six unit multiples of $`\mu`$ generate it (21 of 21 primes); I take the unit $`1+\omega`$. Another unit multiplies $`x_1`$ and $`x_2`$ by the same unit, i.e. replaces $`M`$ by $`MS`$ with $`S`$ in the stabilizer of $`\omega`$.
5. (iii): put $`M = 6pn' + 6r - p`$ in $`\theta_r`$, with $`r \equiv 1 \pmod 6`$, $`r \equiv k \pmod p`$. Then $`M \equiv -1 \pmod 6`$, $`M \equiv 6k \pmod p`$, $`e^{\pi i x^2 \tau} = e^{2\pi i M^2 z/24}`$, and $`(-1)^{n'} = c_p(-1)^{(M+1)/6}`$ since $`r`$ is odd. The map $`(k, n') \mapsto M`$ is a bijection onto $`\{M \equiv -1\ (6),\ p \nmid M\}`$, and $`\chi(k) = \chi(M)\chi(6)^{-1}`$. ∎

**Checks** (`s1_level.py`, `s1b_formal.py`, `s1c_numeric.py`):

| Check | Cases | Holds | Control |
|---|---|---|---|
| Ann $`= (\pi_1^2)`$, exact lattices | 21 primes $`p \equiv 1\ (9)`$, $`p < 800`$ | 21 | $`\bar\pi_1^2`$: 0 |
| brute force $`\lvert x\rvert, \lvert y\rvert \le 2p`$ | $`p < 120`$: 4 | 4 | $`\bar\pi_1^2`$: 0 |
| index $`12p^2`$ and generator $`\mu`$ (all six unit multiples) | 21 | 21 | $`\bar\pi_1`$: 0 |
| term bijection, sign and phase | 81,702 pairs $`(k, n')`$, 17 primes $`< 600`$ | 81,702 | $`-c_p`$: 0; no $`\chi(6)`$: 27,234 |
| rewriting at the CM point, $`10^{-9}`$ | 8 primes $`< 260`$ | 8 | $`-`$ sign: 0 |
| $`R_p = -\chi(6)^{-1}\bar\pi_1\,\eta_\chi(z)/\eta(z)`$ | 8 | 8 | |
| Rosu L6.4: $`\eta(z) = (-1)^{(p-1)/6}\bar\pi_1\,\theta_0(\tau)`$ (`t_rosu64.py`) | 12 primes $`< 400`$ | 12 | $`\pi_1`$: 0; $`-`$: 0 |

At $`p = 19, 37, 127`$ both sides of the rewriting are 0 ($`S_p = 0`$); those pass the absolute test only.

**Consequence (exact).** By Rosu's L6.4, $`\theta_0 = (-1)^{(p-1)/6}\bar\pi_1^{-1}\eta(z)`$, so $`R_p = -\chi(6)^{-1}\bar\pi_1\,\eta_\chi(z)/\eta(z)`$. With (14), $`g^3 = -p\bar\pi_1`$, $`\kappa^3 = -\bar\pi_1`$, and $`\omega^{a+1} = 1`$:

```math
\begin{aligned}
3\sqrt{-3}\,\omega^{(a+1)/3}\, t_p &= \chi(6)^{-1}\,\kappa\;\eta_\chi(z)/\eta(z), \\
3\sqrt{-3}\,\omega^{-(a+1)/3}\, t'_p &= \bar\chi(6)^{-1}\,\kappa^2\;\eta_{\bar\chi}(z)/\eta(z), \\
27\, t_p t'_p &= \bar\pi_1\,\eta_\chi(z)\,\eta_{\bar\chi}(z)/\eta(z)^2.
\end{aligned}
```

The third has no cube root in it. The Gauss-sum ratio $`\kappa`$ appears only in the first two.

## 2. Comparison

**Hypotheses, each checked.**

| | Statement | Check |
|---|---|---|
| level | $`f \in M_{1/2}(\Gamma_0(576), \nu)`$, $`\nu`$ quadratic. $`f_\chi`$ has level $`576p^2`$ | `s2_mod.py` M1 |
| character | $`f_\chi(\gamma\tau)/f_\chi(\tau) = \chi(d)\,f(\gamma\tau)/f(\tau)`$ on $`\Gamma_0(576p^2)`$, $`p = 19`$. $`\tilde E_{2m,\bar\chi}(\gamma\tau) = \bar\chi(d)(c\tau+d)^{2m}\tilde E(\tau)`$ on $`\Gamma_0(p)`$. So $`f_\chi\tilde E`$ has trivial nebentype, and so do $`f_\chi^3`$ and $`f_\chi f_{\bar\chi}`$ | M1: 5 of 5, control $`\bar\chi(d)`$: 0. M2: 3 of 3, control $`\chi(d)`$: 0, $`\gamma \notin \Gamma_0(p)`$: 0 of 1 |
| weight | $`f_\chi`$: 1/2. $`D^m f`$: $`1/2 + 2m`$. The gap $`2m`$ is the weight of $`\tilde E_{2m,\bar\chi}`$; for the cube it is $`2(p-1)`$, for the product $`p-1`$: $`E_{p-1}`$ suffices | by construction |
| $`q`$-expansion | $`f_\chi \equiv D^m f`$, $`f_{\bar\chi} \equiv D^n f \pmod{\mathfrak P}`$ coefficientwise; $`\psi(a)a^{2m} \equiv 1`$ for $`\psi = \bar\chi`$ | `s2_coeff.py`: 12 of 12; controls $`\bar\chi`$ for $`\chi`$: 0 |
| normalization | $`p\,B_{2m,\bar\chi} \equiv -1 \pmod{\mathfrak P}`$, so $`v(B) = -1`$ and $`\tilde E \equiv 1 \pmod p`$; same for $`E_{m,\chi}`$. $`E_{p-1} \equiv 1`$ | 12 of 12 each; control $`\chi`$: 0 |
| ordinarity | $`p`$ splits in $`K`$. $`A \equiv (3/p)\bar\pi_1`$ is a unit at $`\mathfrak P`$ (§4). $`\Delta(\mathfrak E) = -27`$, so $`f(\mathfrak E)^{24}`$ is a unit | §4 |
| unit | $`f(\mathfrak E)`$ is a $`\mathfrak P`$-unit, so $`f^4`$ cancels | $`\Delta`$ |
| level structure | Lemma 1 | §1 |

**Proposition C.** In $`\mathbb F_p`$, with $`\mathfrak E = (E, \omega_0, P)`$ and $`h = \tilde E_{2m,\bar\chi}(\mathfrak E)`$, $`h' = \tilde E_{2n,\chi}(\mathfrak E)`$ (the Eisenstein series of §2 with constant term 1, weight $`2m`$ with character $`\bar\chi`$, resp. $`m`$ with $`\chi`$):

```math
\begin{aligned}
&\text{(C0)}\quad h\,\frac{\eta_\chi(z)}{\eta(z)} \equiv 12^m B, \qquad h'\,\frac{\eta_{\bar\chi}(z)}{\eta(z)} \equiv 12^n B', \qquad h^3 \equiv A^2, \quad h'^3 \equiv A, \quad h h' \equiv A, \\
&\text{(C1)}\quad \Bigl(\frac{\eta_\chi(z)}{\eta(z)}\Bigr)^3 A^2 \equiv B^3, \\
&\text{(C2)}\quad \Bigl(\frac{\eta_{\bar\chi}(z)}{\eta(z)}\Bigr)^3 A \equiv \bigl(\tfrac3p\bigr) B'^3, \\
&\text{(C3)}\quad \frac{\eta_\chi(z)\,\eta_{\bar\chi}(z)}{\eta(z)^2}\, A \equiv \bigl(\tfrac3p\bigr) B B'.
\end{aligned}
```

*Proof.*
1. **Quasimodularity.** $`Df = f\,E_2(24\tau)`$, so $`D^k f = f\,Q_k`$ with $`Q_k`$ a quasimodular form of weight $`2k`$ and level 24, and $`\partial^k f = f\,Q_k^*`$ with $`Q_k^*`$ the associated almost holomorphic form (GMR Prop. 2.3, Cor. 2.4 and the proof of Lemma 3.3, with $`DF/F`$ for $`D\Theta/\Theta`$). So $`f(D^mf)^3 = f^4Q_m^3`$ and $`f^2 D^m f D^n f`$ are quasimodular of integral weight $`2 + 6m = 2p`$ and $`p + 1`$, tame level 576, and their almost holomorphic forms are $`f(\partial^m f)^3`$, $`f^2\partial^m f\,\partial^n f`$.
2. **True forms.** $`G_1 = f\,f_\chi^3E_{p-1}^2`$, $`G_1' = f^2 f_\chi f_{\bar\chi}E_{p-1}`$ and $`G_1'' = f\,f_\chi\,\tilde E_{2m,\bar\chi}`$ are holomorphic forms on $`\Gamma_0(576p^2)`$ of integral weight, with trivial nebentype (the character row) and $`\mathfrak P`$-integral coefficients.
3. **Congruence.** By the $`q`$-expansion row, $`G_1 \equiv f(D^mf)^3`$, $`G_1' \equiv f^2 D^mf\,D^nf`$, $`G_1'' \equiv f\,D^m f \pmod{\mathfrak P}`$ as $`q`$-series.
4. **Katz.** By Lemma 1 of "The theta lines of (18)", a true form of level $`576p^2`$ and a $`p$-adic form of level 576 with congruent $`q`$-expansions have congruent values at $`\mathfrak E`$: its level structure is $`\Gamma_1(576) \times`$ canonical $`\mu_{p^2}`$ by Lemma 1 above, and the 24-isogeny from $`E_{z}`$ to $`E_{z/24}`$ has degree prime to $`p`$.
5. **Values.** By the Corollary of that section, $`\vartheta^k f`$ at $`\mathfrak E`$ equals $`\xi^{-(1/2+2k)}\partial^k f(z/24)`$, with $`\omega_0 = \xi\cdot 2\pi i\,dz`$, $`\xi = \lambda x_1/2\pi i`$ (§3). Since $`\partial^k f(z/24) = 24^k\partial^k\eta(z)`$, §3 gives $`[\partial^kf/f](\mathfrak E) = 24^k\,a_k(0)\,\rho_{\rm alg}^k = 12^k a_k(0)`$ ($`\rho_{\rm alg} = 1/2`$, §3).
6. **Units.** Cancel $`f(\mathfrak E)^4`$, $`f(\mathfrak E)^3`$, $`f(\mathfrak E)^2`$ (units). Then $`12^{3m} = 12^{p-1} \equiv 1`$, $`12^{m+n} = 12^{(p-1)/2} \equiv (3/p)`$, $`12^{3n} \equiv (3/p)`$. This gives (C0), first two, and (C1)–(C3), with the values $`E_{p-1}(\mathfrak E) = A`$.
7. $`h^3`$ and $`E_{p-1}^2`$ are forms of weight $`2(p-1)`$ with trivial character and $`q`$-expansion $`\equiv 1`$, so equal at $`\mathfrak E`$ (Lemma 1 again). The same for $`h'^3, hh'`$ against $`E_{p-1}`$. ∎

The cube and the product use only the level-1 form $`E_{p-1}`$ as weight repair. $`E_{2m,\bar\chi}`$ with its character is needed only for the single line (C0).

## 3. Automorphy from $`z`$ to $`\omega`$

By Lemma 1(ii), $`\Lambda = x_1^{-1}\mathbb Z[\omega]`$ with $`x_1 = 6p^2/\mu`$.

```math
x_1 = \gamma\omega + \delta = \bar\mu/2 = \omega\sqrt{-3}\,\bar\pi_1^2, \qquad x_2 = \alpha\omega + \beta = \frac{\sqrt{-3} - b}{\mu}, \qquad M = \begin{pmatrix}\alpha & \beta \\ \gamma & \delta\end{pmatrix} \in SL_2(\mathbb Z), \quad M\omega = z.
```

*Proof.* $`(x_1, x_2)`$ is a $`\mathbb Z`$-basis of $`\mathbb Z[\omega]`$ (Lemma 1(ii)), $`z = x_2/x_1`$ and $`\mathrm{Im}\, z > 0`$, so $`\det = 1`$. $`\bar\mu/2 = \overline{(1+\omega)\sqrt{-3}\,\pi_1^2} = (-\omega)(-\sqrt{-3})\,\bar\pi_1^2`$. ∎

So $`\gamma\omega + \delta`$ is a unit times $`\sqrt{-3}\,\bar\pi_1^2`$, as expected; the unit $`\omega`$ goes with the choice $`1+\omega`$ above. A different choice multiplies $`x_1`$ by a sixth root of unity $`u`$. That does not change the ratio below, since $`\partial^k\eta(\omega) = 0`$ unless $`3 \mid k`$ and then $`u^{2k} = 1`$. Examples $`(\alpha, \beta, \gamma, \delta)`$: $`p = 19`$: $`(10, 3, -37, -11)`$; $`p = 37`$: $`(-5, 9, 26, -47)`$; $`p = 73`$: $`(37, -78, -46, 97)`$.

**Multiplier.** For $`\gamma > 0`$ (else use $`-M`$), with $`s(\delta, \gamma)`$ the Dedekind sum and the principal root,

```math
\eta(z) = \varepsilon_M\,(\gamma\omega + \delta)^{1/2}\,\eta(\omega), \qquad \varepsilon_M = \exp\pi i\Bigl[\frac{\alpha + \delta}{12\gamma} - s(\delta, \gamma) - \frac14\Bigr].
```

Values of $`24\arg\varepsilon_M/2\pi`$ (matrix $`\pm M`$ with $`\gamma > 0`$), $`p = 19, 37, 73, 109, 127, 163, 181, 199`$: $`-2, -5, -2, -5, 4, 2, -5, -3`$. They are not a function of $`p \bmod 72`$ ($`p = 19`$ and $`163`$ are both $`\equiv 19`$ and give $`-2`$ and $`2`$), so I give no closed formula.

**Derivatives.** $`\partial_k`$ commutes with the slash action, so for every $`k`$

```math
\partial^k\eta(z) = \varepsilon_M\, x_1^{1/2 + 2k}\,\partial^k\eta(\omega), \qquad \frac{\partial^k\eta(z)}{\eta(z)} = x_1^{2k}\,\frac{\partial^k\eta(\omega)}{\eta(\omega)}.
```

The multiplier and the branch of the square root cancel in the ratio, which is all that Step 2 uses.

**RVZ's numbers.** $`\partial^k\eta(\omega)/\eta(\omega) = a_k(0)\,\rho^k`$ with $`\rho = -\Gamma(\tfrac13)^6/(32\pi^4)`$ and $`a_k`$ the recursion of RVZ Thm. 3; $`a_k(0) = 0`$ for $`3 \nmid k`$ and $`a_{3k}(0) = B_k`$. My copy of RVZ Thm. 3 is garbled at the formula, so the normalization is verified, not cited. In the model $`E`$, with $`\lambda^6 = g_3(\mathbb Z[\omega])`$, $`\lambda > 0`$, $`\omega_0 = \lambda\,dz`$, $`E_4 = 0`$, $`E_6(E, \omega_0) = -216`$ and

```math
\rho_{\rm alg} := \rho\,(2\pi i/\lambda)^2 = \tfrac12, \qquad [\partial^k\eta/\eta](\mathfrak E) = a_k(0)\,2^{-k}.
```

**Checks** (`s3_auto.py`, `s3_dedekind.py`, `v_norm.py`):

| Check | Cases | Holds | Control |
|---|---|---|---|
| $`\det M = 1`$, $`M\omega = z`$ exactly | 8 primes $`< 260`$ | 8, 8 | |
| $`\partial^k\eta(z)/\eta(z) = x_1^{2k}\,\partial^k\eta(\omega)/\eta(\omega)`$, $`k \le 6`$ | 24 | 24 | $`\bar x_1`$: 0 of 16; $`\sqrt{-3}\pi_1^2`$: 0 of 16 |
| Dedekind-sum multiplier, $`10^{-15}`$ | 8 | 8 | sign of $`s`$: 0 |
| $`\partial^k\eta(\omega)/\eta(\omega) = a_k(0)\rho^k`$, $`k = 0, 3, \dots, 60`$ | 21 | 21 | $`\lvert\rho\rvert`$: 11 (fails at the 10 odd $`k/3`$); $`16n+9`$: 1 |
| zero at $`3 \nmid k`$ | 40 | 40 | |
| $`\rho_{\rm alg} = 1/2`$, $`E_6 = -216`$ | | to 60 digits | $`\lambda^6 = 2g_3`$: false |

## 4. Period

**Lemma 4a.** $`A = E_{p-1}(E, \omega_0) \equiv (3/p)\,\bar\pi_1 \pmod{\mathfrak P}`$. In particular $`A^2 \equiv \bar\pi_1^2`$ and $`A`$ is a unit.

*Proof.*
1. $`E_{p-1}(E, \omega_0) \equiv`$ the Hasse invariant (GMR §3.4 (3.2), from Katz). For $`y^2 = f(x)`$ it is the coefficient of $`x^{p-1}`$ in $`f^{(p-1)/2}`$, which is $`\binom{(p-1)/2}{m}4^m(-1)^{(p-1)/6}`$ for $`f = 4x^3 - 1`$, and it is $\equiv a_p$ (Silverman V.4.1, not read).
2. $`E \cong y^2 = x^3 - 16`$ is the twist by 3 of $`x^3 + y^3 = 1`$. RVZ §2: that curve has $`L(\psi, s)`$ with $`\psi((\alpha)) = \alpha`$ for $`\alpha \equiv 1 \pmod 3`$, so $`a_p = \pi_1 + \bar\pi_1`$. Twisting multiplies by $`(3/p)`$.
3. $`\pi_1 \equiv 0`$ at $`\mathfrak P`$. ∎

(Checks, `v_hasse.py`, `s5_theta.py` T2: $`E_{p-1}(E, \omega_0)`$ computed from $`q`$-series equals the Hasse coefficient mod $`p`$ at 14 of 14 primes, control without $`(-1)^{(p-1)/6}`$: 6. $`a_p(y^2 = x^3-16) = (3/p)(2c - d)`$ at 12 of 12, control without $`(3/p)`$: 5. $`A \equiv (3/p)\bar\pi_1`$ at 39 of 39, control $`A = \bar\pi_1`$: 17.)

**Lemma 4b (Stickelberger, cubed).** $`m!^3\,\bar\pi_1 \equiv -1 \pmod{\mathfrak P}`$.

*Proof.*
1. At $`\mathfrak P`$, $`\chi(k) \equiv k^{2m} = k^{-m}`$, so $`\chi = \omega_{\mathfrak P}^{-m}`$ with $`\omega_{\mathfrak P}`$ the Teichmüller character. Stickelberger's congruence gives $`g \equiv -\lambda^m/m! \pmod{\lambda^{m+1}}`$, $`\lambda = \zeta_p - 1`$.
2. Cube: $`g^3 \equiv -\lambda^{p-1}/m!^3`$. From $`\prod_{a=1}^{p-1}(\zeta^a - 1) = p`$ and $`\zeta^a - 1 = a\lambda(1 + O(\lambda))`$, $`\lambda^{p-1} = -p(1 + O(\lambda))`$.
3. So $`g^3 \equiv p/m!^3`$ relative to $`p`$. With $`g^3 = -p\bar\pi_1`$ (`proofs/cubic.md`, step 1) this is $`-\bar\pi_1 \equiv m!^{-3}`$. ∎

(Check, T1: 39 of 39, control $`+1`$: 0.)

**Lemma 4c (Katz).** Let $`c`$ be the constant of the canonical trivialization at $`P`$, $`c = t(P)/(\zeta_p - 1) \bmod \mathfrak m`$ for the formal parameter $`t`$ of $`(E, \omega_0)`$. Then $`h \equiv c^{-2m}`$, $`h' \equiv c^{-m}`$, and $`c^{-(p-1)} \equiv A`$ ($`A = E_{p-1}(\mathfrak E)`$ because $`E_{p-1} \equiv 1`$). So $`c^{-3m} = A`$, $`h\,h' = A`$, and $`h^3 = A^2`$ by Step 2 (C0). The phase of $`h`$ is the ambiguity of $`A^{2/3}`$ in $`\mu_3(\mathbb F_p)`$.

**What the period does and does not give.**
* *Does:* (C1)–(C3) need no period. With $`1/\bar\pi_1 \equiv -m!^3`$ they become the cube and product statements of Step 5.
* *Does not:* the single line (C0) holds, but $`h`$ itself is only known up to a cube root of unity. This is where $`m!`$ enters. By Lemma 4b, $`m!`$ is a cube root of $`-1/\bar\pi_1`$, and Stickelberger gives $`\kappa \equiv \zeta/m!`$ with $`\zeta^3 = 1`$, where $`\zeta`$ depends on how the real $`p^{1/3}`$ reduces at $`\mathfrak P`$. Feeding Theorem 5.2 into (C0) and the first line of §1 gives $`h \equiv \zeta\,m!^{-2}\cdot 12^m/(3 s\,s'^{(p-10)/3}\,\omega^{(a+1)/3}\chi(6))`$. A direct proof of this needs $`t(P)^{2m}`$ to one more order at $`\mathfrak P`$, i.e. the reduction of the elliptic Gauss sum $`\prod_{a \in (\mathbb F_p^\times)^3} f(aP)`$, a cubic analogue of Matthews' formula expressing $`G_4(\pi)`$ through $`\prod\mathrm{sl}`$ (not read), and the correlation of $`\zeta`$ with $`P`$. I could not do it.

The point of the cube trick is that $`\zeta`$ and $`h`$ enter (C1)–(C3) only through $`\zeta^3 = 1`$ and $`h^3 = A^2`$.

## 5. Assembly

**Theorem 5.1 (proved, given Proposition C).** Mod $`p`$, with $`X = s'^{(p-10)/3}\,m!\,B`$ and $`X' = -s'^{(p-19)/6}B'/m!`$:

```math
\begin{aligned}
&\text{(a)}\quad 27\,t_p t'_p \equiv B B', \\
&\text{(b)}\quad t_p^3 \equiv X^3, \\
&\text{(c)}\quad t'^3_p \equiv -\bar\pi_1 B'^3/(81 s) \equiv \epsilon_*\,X'^3, \qquad \epsilon_* = (s'/p).
\end{aligned}
```

*Proof.*
1. (a): by §1, $`27t_pt'_p = \bar\pi_1\,\eta_\chi\eta_{\bar\chi}/\eta^2`$. By (C3), $`\eta_\chi\eta_{\bar\chi}/\eta^2 \equiv (3/p)BB'/A = BB'/\bar\pi_1`$ (Lemma 4a).
2. (b): cube the first line of §1: $`-81 s\,t_p^3 = -\bar\pi_1(\eta_\chi/\eta)^3`$ (the factors $`\chi(6)^3`$ and $`\omega^{a+1}`$ are 1). By (C1) and $`A^2 = \bar\pi_1^2`$, $`81 s\,t_p^3 \equiv B^3/\bar\pi_1`$. By Lemma 4b, $`1/\bar\pi_1 \equiv -m!^3`$, so $`t_p^3 \equiv -m!^3B^3/(81 s) = m!^3B^3/s'^9 = X^3`$, using $`s'^8 = 81`$ and $`s'^{p-1} = 1`$.
3. (c): cube the second line: $`-81 s\,t'^3_p = \bar\pi_1^2(\eta_{\bar\chi}/\eta)^3 \equiv \bar\pi_1^2 B'^3/\bar\pi_1`$ by (C2) and Lemma 4a. So $`t'^3 \equiv -\bar\pi_1B'^3/(81 s)`$. Compare with $`X'^3 = -s'^{(p-19)/2}B'^3(-\bar\pi_1) = \bar\pi_1 s'^{(p-1)/2}B'^3/s'^9`$ and $`s'^9 = 81 s' = -81 s`$: $`X'^3 = s'^{(p-1)/2}\,t'^3`$. ∎

**Theorem 5.2 ((15) with its sign, assuming N1).** $`t_p \equiv (2\omega + 1)^{(p-10)/3}\,m!\,B_{(p-1)/9} \pmod{\bar\pi_1}`$.

*Proof.* If $`X \equiv 0`$ then $`t_p^3 \equiv 0`$ by (b). Otherwise let $`\delta = t_p/X \in \mathbb F_p`$. By (b), $`\delta^3 = 1`$. By N1, $`\delta^2 = 1`$. So $`\delta = 1`$. (RVZ's up-to-sign statement leaves $`\delta = \pm 1`$; the cube fixes the sign.) ∎

**Theorem 5.3 (second line of (21)).** Let $`\varepsilon = (s'/p)`$ (N4).
(i) If $`B_{(p-1)/9} \not\equiv 0 \pmod p`$ and N1 holds, then $`\varepsilon\,t'_p \equiv -(2\omega+1)^{(p-19)/6}\,B_{(p-1)/18}/m! \pmod{\bar\pi_1}`$.
(ii) If $`B_{(p-1)/9} \equiv 0`$ (then $`t_p = 0`$), N2 gives the same.

*Proof.*
(i) By 5.2, $`t_p \equiv X \ne 0`$. By (a), $`t'_p \equiv BB'/(27X)`$. A direct computation of exponents gives $`XX' = s'^{(p-13)/2}(-1)\,BB'$, and $`s'^{-6} = -1/27`$, so $`XX' = \epsilon_* BB'/27`$. Hence $`t'_p \equiv \epsilon_* X'`$. With $`\varepsilon = \epsilon_*`$ this is the line.
(ii) If $`X' \equiv 0`$, (c) gives $`t'_p \equiv 0`$. Otherwise N2 gives $`t'_p \equiv \sigma X'`$ with $`\sigma = \pm 1`$, and (c) gives $`\sigma^3 = \sigma = \epsilon_*`$. So $`t'_p \equiv \epsilon_* X'`$. ∎

(The sign of the cube relation (c) is what fixes the sign of $`t'_p`$ once the square is known.)

**Checks** (`s5_theta.py`, 39 primes $`p \equiv 1 \pmod{18}`$, $`p < 1600`$; $`t_p`$, $`t'_p`$ exact from Rosu's sums; $`B`$, $`B'`$ mod $`p`$ from RVZ's recursion):

| Claim | Holds | Control |
|---|---|---|
| T1 $`m!^3\bar\pi_1 \equiv -1`$ | 39 of 39 | $`+1`$: 0 |
| T2 $`A \equiv (3/p)\bar\pi_1`$ | 39 of 39 | $`A = \bar\pi_1`$: 17 |
| T3 $`t^3A^2 \equiv \bar\pi_1B^3/(81 s)`$, $`t \ne 0`$ | 20 of 20; $`B \equiv 0`$ where $`t = 0`$: 19 of 19 | $`s \to -s`$: 0 |
| T4 $`t'^3 \equiv -\bar\pi_1B'^3/(81 s)`$, $`t' \ne 0`$ | 35 of 35; $`B' \equiv 0`$ where $`t' = 0`$: 4 of 4 | sign: 0 |
| T5 $`27tt' \equiv BB'`$, all $`p`$ | 39 of 39 | $`-BB'`$: 0 of 17 |
| T6 $`\varepsilon = (s'/p)`$ (N4) | 39 of 39 | $`(s/p)`$: 17 |
| T7 (15) as stated | 39 of 39 | $`s`$ for $`s'`$: 0 of 20 |
| T8 (21), second line as stated | 39 of 39 | no $`\varepsilon`$: 18 of 35 (fails at the 17 with $`\varepsilon = -1`$) |
| T9 N1: $`t^2 \equiv X^2`$, $`t \ne 0`$ | 20 of 20 | |
| T10 $`(t/X)^3 = 1`$ | 39 of 39 | |
| $`B_{(p-1)/9} \equiv 0`$, so (21) needs N2 | 19 of 39 | |

**Why the single line stops at a cube root of unity, and why N1 is not circular.** $`t_p \equiv \delta X`$ with $`\delta = h_{\rm true}/h_{\rm formula}`$, where $`h`$ is the period of Lemma 4c. $`\delta`$ depends on the pair $`(E, P)`$, i.e. on $`p`$, not on $`B`$. At the 19 primes with $`B \equiv 0`$ both sides of (15) are 0 and the same $`\delta`$ is what (21) needs. N1 supplies $`\delta = 1`$ where it is visible; the product $`t_pt'_p`$ transfers it to (21). Nothing I have proves $`\delta = 1`$ at the other 19 primes.

## 6. Mod $`p^2`$ (stretch)

Notation: $`\tilde w`$ the cube root of 1 mod $`p^2`$ lifting $`w`$, $`\rho = \bar\pi_1(\tilde w)`$, $`\tilde s = 2\tilde w + 1`$, $`\tilde B = B_{p(p-1)/9}`$, $`\tilde B' = B_{p(p-1)/18}`$.

**Theorem 6.1 (theta side, mod $`p^2`$, assuming N0).**

```math
\begin{aligned}
\text{(C3')}\quad & 27\,t_pt'_p \equiv \rho^{1-p}\,\tilde B\tilde B' \pmod{p^2}, \\
\text{(C1')}\quad & t_p^3 \equiv \rho^{1-2p}\tilde B^3/(81\tilde s), \\
\text{(C2')}\quad & t'^3_p \equiv -\rho^{2-p}\tilde B'^3/(81\tilde s).
\end{aligned}
```

*Proof.* Same as §5 with: $`\chi(k) \equiv k^{2pm} \pmod{\mathfrak P^2}`$ (cube roots of unity: $`(\omega^e)^p = \omega^e`$), so $`f_\chi \equiv D^{pm}f \pmod{\mathfrak P^2}`$; weight repair by $`E_{p(p-1)} \equiv 1 \pmod{p^2}`$ ($`v_p(2k/B_k) = 2`$ at $`k = p(p-1)`$); Lemma 1 and the Corollary of "The theta lines of (18)" mod $`p^2`$. Values: $`E_{p(p-1)} \equiv E_{p-1}^p \pmod{p^2}`$ as $`q`$-series, so $`E_{p(p-1)}(\mathfrak E) \equiv A^p \equiv ((3/p)\rho)^p \pmod{\mathfrak P^2}`$, since $`x \equiv y \pmod p`$ gives $`x^p \equiv y^p \pmod{p^2}`$. And $`24^{3pm}\rho_{\rm alg}^{3pm} = 12^{p(p-1)} \equiv 1`$. Then (C1'): $`81 \tilde s\,t^3 = \rho(\eta_\chi/\eta)^3 \equiv \rho\tilde B^3/\rho^{2p}`$. (C3'): $`27tt' = \rho\,\eta_\chi\eta_{\bar\chi}/\eta^2 \equiv \rho\tilde B\tilde B'/\rho^p`$. ∎

**Theorem 6.2 (assuming Step 5 and N3).** The lines of (18) for (15) and (21) hold mod $`\bar\pi_1^2`$:

```math
\begin{aligned}
t_p &\equiv -\Gamma_p(\tfrac23)\,\tilde s'^{\,(p(p-1)-9)/3}\,\tilde B\,\rho^{2(p-1)^2/3}, \\
\varepsilon\,t'_p &\equiv -\tilde s'^{\,(p(p-1)-18)/6}\,\tilde B'\,\rho^{(p-1)^2/3}\big/\bigl(-\Gamma_p(\tfrac23)\bigr), \qquad \tilde s' = -\tilde s.
\end{aligned}
```

*Proof.*
1. N3: $`\Gamma_p(\tfrac23)^3\rho = 1`$. (Gross–Koblitz gives $`g = -\pi^m\Gamma_p(\tfrac13)`$, so $`g^3 = p\,\Gamma_p(\tfrac13)^3`$; with $`g^3 = -p\bar\pi_1`$ this is $`\Gamma_p(\tfrac13)^3 = -\bar\pi_1`$; and $`\Gamma_p(\tfrac13)\Gamma_p(\tfrac23) = -1`$ since $`(2p+1)/3`$ is odd.)
2. Cube the first line. Using $`\tilde s'^{p(p-1)} = 1`$ and $`\rho^{p(p-1)} = 1 \pmod{p^2}`$, its cube is $`-\Gamma_p^3\tilde s'^{-9}\tilde B^3\rho^{2-2p}`$. By (C1') and $`\tilde s'^9 = -81\tilde s`$, the two cubes are equal iff $`\Gamma_p(\tfrac23)^3\rho = 1`$.
3. So $`t_p \equiv \tilde\delta X_2`$ with $`\tilde\delta^3 = 1 \pmod{p^2}`$. Reduction $`\mu_3(\mathbb Z/p^2) \to \mu_3(\mathbb F_p)`$ is injective ($`p \nmid 3`$) and $`\tilde\delta \equiv 1 \pmod p`$ by Step 5. So $`\tilde\delta = 1`$. The same for $`t'_p`$. ∎

The mod $`p^2`$ lines inherit the status of Step 5: proved assuming N1 for (15), and N1 or N2 for (21).

**Checks** (`s6_p2.py`, 10 primes $`p \le 307`$):

| Claim | Holds | Control |
|---|---|---|
| N3 $`\Gamma_p(\tfrac23)^3\rho \equiv 1 \pmod{p^2}` | 10 of 10 | $`m!^3\rho \equiv -1`$: 0 |
| (C3') | 10 of 10 | exponent $`1-2p`$: 0 of 3 informative |
| (C1'), $`t \ne 0`$ | 5 of 5 | exponent $`1-p`$: 0 |
| (C2'), $`t' \ne 0`$ | 7 of 7 | exponent $`2-2p`$: 0 |
| (15) mod $`p^2`$ | 10 of 10 | $`\rho \to 1`$: 0 of 4 informative; $`m!`$ for $`-\Gamma_p`$: 0 of 5 |
| (21) mod $`p^2`$ | 10 of 10 | exponent of $`\rho`$ changed: 0 of 7 |

"Informative" means $`\rho^{p-1} \not\equiv 1 \pmod{p^2}`$ and the checked quantity is nonzero. The "no $`\varepsilon`$" control passes at 6 of 7, because $`\varepsilon = 1`$ at those primes.

## 7. Scripts

All in `work/`; run with `uv run --with cypari2 --with mpmath --with numpy python work/<name>.py`. `RUN_ALL.sh` runs the ones marked ✓; `tp_table.py` builds the cache `tp_cache.json` of exact $`t_p, t'_p, B, B'`$ (39 primes $`< 1600`$, about 8 minutes) and is not rerun.

| Script | Step | Pass count | Control count |
|---|---|---|---|
| `s1_level.py` ✓ | 1 | 21 of 21; box 4 of 4; index and $`\mu`$ 21 of 21 | 0, 0, 0 |
| `s1b_formal.py` ✓ | 1 | 81,702 of 81,702 | 0; 27,234 |
| `s1c_numeric.py` ✓ | 1 | 8 of 8; 8 of 8 | 0 |
| `t_rosu64.py` ✓ | 1 | 12 of 12 | 0; 0 |
| `s2_coeff.py` ✓ | 2 | 12 of 12, six checks | 0 each |
| `s2_mod.py` ✓ | 2 | 5 of 5; 3 of 3 | 0; 0; 0 of 1 |
| `s3_auto.py` ✓ | 3 | 8; 8; 24 of 24 | 0 of 16, 0 of 16 |
| `s3_dedekind.py` ✓ | 3 | 8 of 8 | 0 |
| `v_norm.py` ✓ | 3 | 21 of 21; 40 of 40; $`\rho_{\rm alg} = 1/2`$ | 11; 1; false |
| `v_hasse.py` ✓ | 4 | 14 of 14; 5 of 5; 12 of 12; 12 of 12 | 6; 3; 5 |
| `s5_theta.py` ✓ | 4, 5 | see §5 | see §5 |
| `s6_p2.py 330` ✓ | 6 | see §6 | see §6 |
| `t_rvz_norm.py`, `t_ident.py`, `t_alg.py`, `t_hasse.py` | exploration, superseded by `v_norm.py`, `v_hasse.py` | | |
| `explore1.py`, `explore2.py`, `explore3.py` | exploration | | |

`explore3.py` computes $`\tilde E_{k,\psi}(\mathfrak E)^3`$ numerically. At $`p = 7`$ it is in $`K`$ ($`(27/7)(1 + 3\omega)`$ for $`E_{2,\chi}`$, denominators small). At $`p = 19`$ it is not recognized with denominators below $`10^{20}`$, so it gives no information there.

## 8. Not proved, and what would close it

1. **The cube root of unity in the period** (Step 4, Lemma 4c). Needs $`t(P)^{2m}`$ to one more order at $`\mathfrak P`$, i.e. the reduction at $`\mathfrak P`$ of $`\prod_{a \in (\mathbb F_p^\times)^3} f(aP)`$, a cubic Matthews formula, together with the relation between the real cube root $`p^{1/3}`$ and the prime $`\mathfrak P`$ (RVZ: "the correct choice of the 6th root of $`p`$ will be explained later"). Or: the Katz $`p`$-adic $`L`$-function interpolation of RVZ §3 at $`k = (p+2)/3`$ gives N2 directly.
2. **(21) at the 19 of 39 primes with $`B_{(p-1)/9} \equiv 0`$.** Cube level is proved, so $`\varepsilon\,t'_p \equiv \delta' X'`$ with $`\delta'^3 = 1`$; $`\delta' = 1`$ needs N2 or item 1. It holds at all 19 numerically (T8).
3. **N4**, $`\varepsilon = (s'/p)`$: the Hilbert symbol $`(\sqrt{-3}, \pi_1)`$ in $`\mathbb Q_2(\omega)`$. Checked at 39 of 39 primes.
4. **N0** is cited as in the existing proof of (5); the comparison step is not independently verified. Only its cube and product consequences are tested, end to end, by T3–T5 and §6. The check of $`\tilde E(\mathfrak E)^3 \in K`$ at $`p = 19`$ was inconclusive (end of §7).
5. What the theta side adds to RVZ is the cube relation (b), which fixes the sign of $`t_p`$ once RVZ's square is known, and the product relation (a), which carries it to (21) without any cube root. What it does not add is the phase of the single-line period (item 1).
