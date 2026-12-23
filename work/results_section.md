| step | what it checks | control (fails) |
|---|---|---|
| `S_4` | $`R_\Gamma`$ of Step 5(e) is a 2-cocycle on $`V \rtimes S_3`$ and no coboundary, nor is $`R_\Gamma + \mathrm{sgn} \cup \mathrm{sgn}`$, for both $`\Omega`$ | its two terms alone, and $`c^* = \xi`$, are no cocycles |
| `nu` | in $`L_w = \mathbb Q_2(\sqrt[3]{2})`$, at the 2,816 classes $`u \bmod w^{14}`$ with $`\xi - u^2`$ a square: $`f(\nu) = [u \text{ a unit}]`$ (2,048 nonunits, 768 units) | |
| `local` | at each $`d`$: 2 has $`e = 3`$ in $`L`$, $`-d \equiv 5 \pmod 8`$; at 200 random $`x`$, $`(-d, x)_{L_w} = (-1)^{v_w(x)} = (-d, Nx)_{\mathbb Q_2}`$ | $`(-1, x)_{L_w}`$ against $`(-1)^{v_w}`$; $`(a, x)_{L_w}`$ against $`(Na, Nx)`$ at random $`a \in L`$ |
| `classes` | at each $`d`$: 32 classes of $`L_w^\times/\square`$, 4 of square norm with discriminant valuations 0, 2, 6, 6; the image of $`E(\mathbb Q_2)/2`$ is the class of valuation 2; no nonsquare unramified $`x`$ of square norm | 207 to 234 of 3,000 random $`x \in L`$ are nonsquare and unramified (none of square norm) |
| `eps` | at each $`d`$: $`\varepsilon_d = 0`$ at all 48 of $`(\Omega, \tau, \gamma_\varphi, \gamma_t)`$ with $`\gamma_t`$ of order 4; $`R_\Gamma(\gamma, \gamma) = 0`$ at the 12 $`\gamma`$ at $`\infty`$; a class $`x`$ of $`L(S_0, 2)`$ of Step 6 for $`d = 11`$ (25), $`43, 67, 163`$ (24), none for $`d = 19`$ | $`\gamma_t`$ of order 2: $`\varepsilon_d = 1`$ at 24 of 48 |
| `data` | `ellrank` at $`\le 12`$ twists per class ($`\le 36`$ at $`r = 4`$), $`r_2 + s = r`$ | |
| `alpha` | a basis with $`\xi`$ trivial at 2 and $`\alpha`$ at every entry; $`v_{\mathfrak P}(\alpha)`$ has one parity at the two primes; $`(-d, \alpha)_{\mathfrak P} = (-1)^{v_{\mathfrak P}(\alpha)}`$ | |
| `fit` | $`b_2`$ from the fit equals $`[v_{\mathfrak P}(\alpha) \text{ odd}]`$ at every entry; the same for $`2\alpha`$ (parity flips) and, at $`k = 1`$, for all 64 solutions $`\alpha`$ | $`(-1, \alpha)_{\mathfrak P}`$, $`(d, \alpha)_{\mathfrak P}`$, $`(2, \alpha)_{\mathfrak P}`$ in place of $`(-d, \alpha)_{\mathfrak P}`$; $`b_2 + 1`$ |
| `stretch` | every ordered basis of the plane with an $`\alpha`$, at $`r = 2`$: type A, B1, B2; $`F_{\mathfrak P}/L_w`$ ramified ($`(e, f) = (6, 1)`$) exactly where $`\xi`$ is not trivial at 2; B1 and B2: $`b_2 = [(\alpha, z_0)_{\mathfrak P} = -1]`$ with $`N(z_0) = -d`$ in $`L_w`$; B1: the form of part 4; B2: the form with $`\nu`$, $`u`$ a nonunit | B2: $`\varepsilon = 1`$; $`z_0 t_0`$ with $`(\xi, t_0)_{L_w} = -1`$; $`u`$ a unit; the formula of part 4 applied to $`\alpha`$; the parity of $`v_{\mathfrak P}(\alpha)`$ |

Run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 1 --Q 200 --allalpha --stretch --workers 3` (282 s), then `--k 2 --pairs259 --nmax 4000 --nmax4 8000 --stretch` (262 s), then `--k 3 --r4 3 --stretch` (618 s); each block of the output is headed by its command. The sets are all inert $`q \le 200`$ with $`r \ge 2`$ at $`k = 1`$ (this holds the 9 pairs of (256), at $`d = 19`$), the 47 pairs of (259) at $`k = 2`$, and the 219 sets of (262) at $`k = 3`$.

| $`k`$ | sets | entries | twists | $`b_2 = 1`$ at the stored $`\alpha`$ | $`2\alpha`$: parity and $`b_2`$ flip, $`b_2 = 1`$ at | all solutions $`\alpha`$, $`b_2`$ = parity | $`(-1, \alpha)_{\mathfrak P}`$ / $`(d, \alpha)_{\mathfrak P}`$ / $`(2, \alpha)_{\mathfrak P}`$ fail at | `ellrank(F)` fallbacks |
|---|---|---|---|---|---|---|---|---|
| 1 | 48 | 48 | 1,152 | 0 | 48 of 48 | 3,072 of 3,072 | 19 / 19 / 26 entries | 0 |
| 2 | 47 | 97 | 1,409 | 0 | 97 of 97 | | 46 / 46 / 58 | 0 |
| 3 | 219 | 294 | 5,551 | 0 | 294 of 294 | | 137 / 137 / 140 | 0 |

At every entry $`v_{\mathfrak P}(\alpha)`$ has one parity at the two primes, $`(-d, \alpha)_{\mathfrak P} = (-1)^{v_{\mathfrak P}(\alpha)}`$, and the fit is unique in both classes. The controls $`b_2 + 1`$ fail at every entry. The three Hilbert-symbol controls fail only where the symbol is $`-1`$, which is why the stored $`\alpha`$ was a weak test.

The bases of each plane at $`r = 2`$ ($`k = 1, 2, 3`$ added; 510 of the 1,734 ordered bases have no $`\alpha`$):

| type at 2 | bases with $`\alpha`$ | $`b_2 = 1`$ | $`F_{\mathfrak P}/L_w`$ | parity of $`v_{\mathfrak P}(\alpha)`$ gives $`b_2`$ at | $`[(\alpha, z_0)_{\mathfrak P} = -1]`$ gives $`b_2`$ at |
|---|---|---|---|---|---|
| A | 522 | 0 of 522 stored; both values for $`2\alpha`$ | split | 522 of 522 | 522 of 522 (part 3) |
| B1 | 318 | 160 | ramified at all 318 | 158 of 318 | 318 of 318 (part 4) |
| B2 | 384 | 214 | ramified at all 384 | 170 of 384 | 384 of 384 (part 5) |

At the 384 bases of B2 the constant $`\varepsilon = 1`$ agrees with $`b_2`$ at none, and neither does $`z_0 t_0`$ in place of $`z_0`$ (0 of 384 each): the exactness of $`N(z_0) = -d`$ is needed. The form of part 4 applied to $`\alpha`$ itself, which has a nonsquare norm, agrees at 170 of 384, as the parity does. The form with $`\nu`$, $`u`$ a nonunit, agrees at 384 of 384 (no basis without a $`u`$); with $`u`$ a unit it was tried at the 106 bases where one was found in 12,000 draws and disagrees at all 106, as Step 7 predicts. In all 702 bases of types B1 and B2, $`F_{\mathfrak P}/L_w`$ is ramified, as part 2 proves, so $`v_{\mathfrak P}(\alpha) = v_w(N\alpha)`$ is even and the parity formula gives 0: it fails at the 160 + 214 bases with $`b_2 = 1`$.
