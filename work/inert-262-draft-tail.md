## The check

[inert_262.py](../laws/inert_262.py), output [inert_262.txt](../results/inert_262.txt), run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_262.py [--d ...] [--k 3] [--Q 60] [--r4 N] [--nmax 8000] [--nmax4 16000] [--bsd] [--tame] [--sample N] [--skip N] [--limit N] [--workers 3]`. Each block of the output file is headed by its command. Each step has a control, a mutant that must fail.

| step | what it checks | control (fails) |
|---|---|---|
| `hyp` | H1 to H4 at each set | a cubic with a root in $`\mathbb Q_2`$; a cubic with three real roots; $`d = 7`$; $`q`$ split in $`K`$; a class of odd valuation at $`\mathfrak q_1`$; $`n \mapsto dn`$ for $`n \mapsto -dn`$ |
| `group` | $`G_T`$ from the Engine of (261) at $`s = 1`$; $`r`$, $`v`$, $`w`$; $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$ at each $`T`$ and at $`S_0 = \{2, d\}`$ | the same test without the places of $`T`$ and $`\infty`$ finds classes |
| `data` | `ellrank` at every twist with $`n \le`$ bound; $`r_2 + s = r`$ at all; `ellrank(F)` after a PARI error, counted | $`r + 2`$ in place of $`r`$ |
| `alpha` | each entry: a basis $`(\xi, \xi')`$ and $`\alpha`$, by linear algebra over $`\mathbb F_2`$ on the classes of norms in $`L(S, 2)`$; $`N(\alpha) \equiv \xi'`$ by `nffactor`; $`v_{\mathfrak P}(\alpha)`$ even outside $`S`$; symbols by `nfislocalpower` | $`\alpha p`$ for a prime $`p \notin S`$; a second solution of the norm equation gives the same law with symbols that differ by a function of $`x(p) + x(1)`$ |
| `fit` | one $`M_c`$ per class; separable $`f + g_1 + g_2 + g_3`$ (claim 1); affine (claim 2); the law with $`M`$ and $`N'_p`$ at every twist | one data bit flipped; $`M`$ flipped; $`N_p`$ dropped; one class value flipped; $`f(1)`$ flipped |
| `val` | Proposition C: $`a_{q_t} = [v_{\mathfrak Q}(\alpha) \text{ odd}] + \tau`$ equals the fitted $`b_{2+t}`$; the three base matrices predict all 32 classes and the law holds at the twists of the other 29; $`b_2`$ against the Hilbert symbol where $`\xi`$ is trivial at 2; $`\ell_q`$ ramified | $`\tau`$ dropped; the parity at the primes of degree 2; one base matrix flipped |
| `case` | the least number of primes of case B2 over the bases of the plane is 1 exactly where $`v = 1`$, $`w = 3`$ ($`r = 2`$) | the rule $`w \ge 2`$ |
| `tame` | the 24 runs of the case B2 computation of Proposition C | $`\omega`$ dropped; $`\varphi`$ trivial on $`V`$; $`t^{-1}`$ for $`t^{-q}`$ |
| `bsd` | the corollary against PARI's $`L`$, `ellbsd` and the local terms | $`k + 1`$ in place of $`k + 1 + r`$; $`k + 1 + r`$ at $`s \lt r`$ |

`ellrank([ellrankinit(E), F])` is called first and `ellrank(F)` after a PARI error ([bug 2738](https://pari.math.u-bordeaux.fr/cgi-bin/bugreport.cgi?bug=2738)); no twist is skipped.
