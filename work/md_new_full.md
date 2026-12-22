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
- Step 2, the eigenvalues at 3 and 5, in place of the comparison with PARI's $`g_\pm`$: $`T(p^2) G_\pm - a_p G_\pm`$ lies in $`S_{3/2}(\Gamma_0(4d^2), 1)`$, and its fourth power in $`M_6(\Gamma_0(4d^2), (-1/\cdot))`$, as $`\theta^{12}`$ has multiplier $`(-1/\cdot)`$. By Sturm's theorem it vanishes once its coefficients do up to $`\tfrac18 [\mathrm{SL}_2(\mathbb Z) : \Gamma_0(4d^2)]`$, which is 1,419 at 43 and 3,417 at 67. The script counts $`G_\pm`$ to $`m = 25 \cdot 1{,}420`$ at 43 and $`25 \cdot 3{,}418`$ at 67 and finds $`T(9) G_\pm = a_3 G_\pm`$ and $`T(25) G_\pm = a_5 G_\pm`$ to the bound, with $`a_3 = a_5 = 0`$. Controls: one coefficient raised by 1 in a combination, and the eigenvalue $`a_p + 2`$, fail at both primes. Also $`G_\pm \vert U(4)`$, the series $`n \mapsto G_\pm(4n)`$, has the same eigenvalues to the same bounds. It lies in $`S_{3/2}(\Gamma_0(4d^2), 1)`$ by the lemma below.
- Step 3, weight 2. $`M_2(\Gamma_0(2d^2))`$, Eisenstein series included, has a joint eigenspace of $`T(3) = a_3`$ and $`T(5) = a_5`$ of dimension 2, spanned by $`f(z)`$ and $`f(2z)`$: at 43 by PARI's `mfinit([3698, 2], 4)` (dimension 517, 8 min), where $`f(z)`$ and $`f(2z)`$ lie in it to the Sturm bound; at 67 by the plus modular symbols of $`\Gamma_0(8978)`$ (`msinit`, dimension 1,141, 74 s) and the Eisenstein space (next paragraph). With $`a_p + 2`$ the dimension is not 2. The symbols bound the dimension of the joint eigenspace of $`S_2`$ from above by the rank of the stacked $`T(p) - a_p`$ mod 1,000,003, as their entries are integers (checked). That is the Eichler–Shimura isomorphism of Hecke modules $`H_1(X_0(N), \mathbb C) \cong S_2 \oplus \overline{S_2}` (Stein, *Modular Forms: A Computational Approach*, Appendix A.2, (A.2.1), and Theorem 3.4), in which complex conjugation swaps the two summands, so the plus part is $`S_2`$ as a Hecke module. That PARI's cuspidal plus symbols are that part is not read from a source: step `symbols` finds the same dimension and the same characteristic polynomials of $`T(3)`$ and $`T(5)`$ as on $`S_2`$ at $`d = 11`$ and 19, and at 43 both routes give 2. **The route by symbols is data, not a proof.** At 67 it is the only route.
- Step 3, the Eisenstein part at 67. $`E_2(\Gamma_0(8978))`$ from `mfinit([8978, 2], 3)` has dimension 135, the number of cusps less 1, and $`T(3)`$ is invertible on it, as $`a_3 = 0`$ (control: $`T(3) - 4`$ is singular, as $`4 = 1 + 3`$ is the eigenvalue of the Eisenstein series). So a form of $`M_2`$ with $`T(3) = 0`$ lies in $`S_2`$.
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

$`U(4)`$ commutes with $`T(p^2)`$ for odd $`p`$, as $`(-4n/p) = (-n/p)`$. At $`d = 11`$ PARI's $`S_{3/2}(\Gamma_0(484))`$ is mapped into itself by $`U(4)`$ (rank test to $`m = 400`$, past the Sturm bound 396 of $`\Gamma_0(1936)`$), as the lemma says.

| step at $`d = 43`$ | status | time | peak memory |
|---|---|---|---|
| `counts`, with the reference $`g_\pm`$ to $`m = 1{,}000`$ (201 s of it) | passes | TIME43C | MEM43C |
| level, `inert_190_level.py` | passes | TIME43L | MEML |
| `hecke`, weight 2, `mfinit` and modular symbols | passes | 474 s (6 s by symbols) | 1,275 MB |
| `classes` | passes | 1 s | 86 MB |

| step at $`d = 67`$ | status | time | peak memory |
|---|---|---|---|
| `counts` | passes | TIME67C | MEM67C |
| level | passes | TIME67L | MEML |
| `hecke`, weight 2, by symbols and the Eisenstein space | passes, data route | 74 s | 1,776 MB |
| `classes` | passes | 4 s | 241 MB |

## At d = 163

The level holds at $`d = 163`$ too: `inert_190_level.py --d 163` checks all 2,300 classes of the genus and the transformation of one form numerically, see [inert_190_level_163.txt](../results/inert_190_level_163.txt). (190) is **not proved** at 163, for one reason: the weight 2 side. $`M_2(\Gamma_0(53138))`$ has a plus space of modular symbols of dimension about 6,700, and `msinit(53138, 2, 1)` overflows a 4 GB PARI stack after 22 s, peak 3,860 MB. The combinations at $`d = 163`$ (267 and 533 forms, `inert_190_proof.py --d 163 --step classes`, 985 s, 5,958 MB) pass the 16 constants of Step 5, which assume Step 4. The count side now needs $`T(9)`$ and $`T(25)`$ only to the Sturm bound of $`\Gamma_0(106276)`$, about 20,000 times 25 coefficients, not run.

