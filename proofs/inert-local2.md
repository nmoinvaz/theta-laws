# Proof: the local term at 2 in the laws (256), (259) and (262)

The laws (256), (259) and (262) fix the coefficient $`b_2`$ of $`x_2 = [n \equiv \pm 3 \pmod 8]`$ in each entry of $`M_c`$ by a Hilbert symbol where $`\xi`$ is trivial at 2, and checked it as data. This page proves the formula from the definition of the local term $`\Phi_2`$, and gives the formula where $`\xi'`$ is trivial at 2 and $`\xi`$ is not. The finite steps are in [inert_local2.py](../laws/inert_local2.py), output in [inert_local2.txt](../results/inert_local2.txt). Notation of [inert-262.md](inert-262.md), [inert-259.md](inert-259.md) and [inert-255.md](inert-255.md). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`L = \mathbb Q(E[2])`$, $`V = E[2]`$, $`T`$ a set of $`k`$ primes inert in $`K`$, $`S = \{2, d\} \cup T`$, and $`D = -m`$ in the family of $`T`$. Take an entry of $`M_c`$, a basis $`(\xi, \xi')`$ of its plane in $`\mathrm{Sel}_2`$, represented by elements of $`L^\times`$ of square norm, $`F = L(\sqrt\xi)`$ and $`\alpha \in F(S, 2)`$ with $`N_{F/L}(\alpha) = \xi'`$ exactly. Let $`\psi_K`$ be the character of $`K`$, $`\omega = (1 + \sqrt{-d})/2`$, $`c^* = (1 + \omega)\xi`$, $`b`$ the cochain with $`db = \xi \cup \xi'`$ built from $`\alpha`$ in Step 5 of (255), and

```math
M^* = \psi_K \cup b + c^* \cup \xi', \qquad a_2 = \mathrm{inv}_2(M^*_2) = \Phi_2(D, D^*) .
```

By Steps 2 and 3 of (262), $`a_2`$ is the coefficient of $`x_2`$ in $`M_c(i, j)`$, relative to the symbols $`N_p(\alpha)`$. Let $`w`$ be the prime of $`L`$ over 2 and $`L_w`$ its completion.

## Statement

**Theorem.**

1. $`2`$ is totally ramified in $`L`$, so $`[L_w : \mathbb Q_2] = 3`$ with residue degree 1, and $`\mathbb Q_2(\sqrt{-d})/\mathbb Q_2`$ is unramified. For $`x \in L_w^\times`$, $`(-d, x)_{L_w} = (-1)^{v_w(x)}`$.
2. (type A) If $`\xi`$ is a square in $`L_w`$, then $`F \otimes L_w = L_w \times L_w`$, with two primes $`\mathfrak P, \mathfrak P'`$ of $`F`$ over $`w`$ of residue degree 1 and ramification index 3. Then $`v_{\mathfrak P}(\alpha) \equiv v_{\mathfrak P'}(\alpha) \pmod 2`$ and
   $`b_2 = a_2 = [(-d, \alpha)_{\mathfrak P} = -1] = [v_{\mathfrak P}(\alpha) \text{ odd}]`$.
3. (type B1) If $`\xi'`$ is a square in $`L_w`$ and $`\xi`$ is not, let $`\eta \in L_w`$ with $`\eta^2 = N_{F/L}(\alpha)`$. Then $`b_2 = a_2 = [v_w(\mathrm{Tr}_{F/L}(\alpha) + 2\eta) \text{ odd}]`$ (the valuation does not depend on the sign of $`\eta`$). If $`F_{\mathfrak P}/L_w`$ is unramified this is again $`[v_{\mathfrak P}(\alpha) \text{ odd}]`$.

**Data (type B2).** Where neither $`\xi`$ nor $`\xi'`$ is a square in $`L_w`$, the same expression with $`\alpha`$ replaced by $`\alpha \nu`$ gives $`b_2`$ at every entry checked (range below), with $`\nu = \xi + u \sqrt\xi`$, $`\xi = u^2 + v^2`$ in $`L_w`$ and $`u`$ a nonunit. This is not proved.

**Corollary.** For every entry there is a basis of its plane with $`\xi`$ a square at 2: the map $`\mathrm{Sel}_2 \to H^1(\mathbb Q_2, V)`$ has image in a line, so it has a kernel on a plane. Where $`\alpha`$ exists for that basis (H6 of (262)), $`b_2`$ is given by the Hilbert symbol of part 2, and the coefficients of $`x_2, \dots, x_{2+k}`$ of $`M_c`$ are all local, by this page and Proposition C of (262). The data of (256) (9 pairs), (259) (97 entries) and (262) (294 entries) are instances.

**Not tested by the earlier data.** With the $`\alpha`$ that the script of (262) picks, $`v_{\mathfrak P}(\alpha)`$ is even at every entry, so $`b_2 = 0`$ and the Hilbert symbol is $`+1`$ at all 294 entries: the check compared 0 with 0, and the same holds for the machinery of (262) at the 97 entries of the pairs of (259) and at the 48 sets with $`k = 1`$. [inert_local2.py](../laws/inert_local2.py) repeats it with $`2\alpha`$, which flips the parity, and at $`k = 1`$ with all 64 solutions $`\alpha`$ of the norm equation at each set, which give both values. (256) tested all 64 $`\alpha`$ at its 9 pairs. The own solver of (259) was not run.

## Step 1: the prime over 2

$`G_{\mathbb Q_2}`$ acts on $`V`$ through $`S_3 = \mathrm{Gal}(\tilde L/\mathbb Q)`$, $`\tilde L`$ the Galois closure of $`L`$, whose quadratic subfield is $`K`$ (Step 2 of [inert-254.md](inert-254.md)). The cubic of $`L`$ has no root in $`\mathbb Q_2`$ (H1), so the image is transitive on the three roots. $`-d \equiv 5 \pmod 8`$ is a nonsquare unit, so $`K_2 = \mathbb Q_2(\sqrt{-d})`$ is the unramified quadratic extension and the image is not inside $`A_3`$. So it is $`S_3`$. The inertia group $`I`$ lies in $`A_3`$ as $`K_2`$ is unramified, and $`S_3/I`$ is cyclic, so $`I = A_3`$. It is transitive on the roots, so $`L_w/\mathbb Q_2`$ is totally ramified of degree 3. This is part 1 except the last sentence: $`L_w(\sqrt{-d})/L_w`$ is the unramified quadratic extension, whose norm group is the elements of even valuation, so $`(-d, x)_{L_w} = (-1)^{v_w(x)}`$. The script checks the three symbol identities used below at 200 random $`x \in L`$ for each $`d`$.

## Step 2: cochains adapted to 2

Fix a prime of $`\bar{\mathbb Q}`$ over $`w`$, $`G_2 \subset G_{\mathbb Q}`$ its decomposition group and $`G_w = G_2 \cap G_L = \mathrm{Gal}(\bar{\mathbb Q}_2/L_w)`$. As $`[G_2 : G_w] = 3 = [G_{\mathbb Q} : G_L]`$, every coset of $`G_L`$ meets $`G_2`$. Take representatives $`s_1, s_2, s_3 \in G_2`$, with $`g s_i = s_{g(i)} h_i(g)`$. By Step 5 of (255), for $`y_1, y_2`$ the characters of $`L(\sqrt\xi)/L`$ and $`L(\sqrt{\xi'})/L`$ (the $`\theta`$-coordinates of $`\xi, \xi'`$), and $`b'_L = b_L + y_1 y_2`$ on $`G_L`$,

```math
y_k(h_i(g)) = \xi_k(g)_{g(i)}, \qquad b(g) = \sum_{i=1}^3 b'_L(h_i(g)), \qquad db = \xi \cup \xi' ,
```

for any choice of representatives. For $`g \in G_2`$, $`h_i(g) = s_{g(i)}^{-1} g s_i \in G_w`$.

**Independence.** The symbols $`N_p = b(\varphi_p^3)`$ at $`p \mid D'`$ do not depend on the representatives (Step 5 of (255): $`\varphi^3`$ fixes every coset), and neither does $`M_c(i, j) = t(D) + \sum_{p \mid n} N_p`$. Theorem B of (262), whose proof is valid for each choice of representatives, writes $`M_c(i, j) = A + b_1 x_1 + a_2 x_2 + \sum_t a_{q_t} x_{2 + t}`$, with $`a_2 = \mathrm{inv}_2 M^*_2`$ for the $`b`$ at hand. The $`x_k`$ are independent affine functions on the classes, so the coefficients are unique: $`a_2`$ does not depend on the representatives, and ones in $`G_2`$ can be used. The coefficients $`a_{q_t}`$ of Proposition C use other representatives, adapted to $`q_t`$, in the same way.

## Step 3: type A

Let $`\xi`$ be a square in $`L_w`$. Then $`y_1`$ is trivial on $`G_w`$, so $`\xi(g)_{g(i)} = y_1(h_i(g)) = 0`$ for $`g \in G_2`$: $`\xi|_{G_2} = 0`$ as a cochain, and $`c^*|_{G_2} = 0`$. So $`db|_{G_2} = \xi \cup \xi'|_{G_2} = 0`$, $`b_2 := b|_{G_2}`$ is a character, and $`M^*_2 = \psi_K \cup b_2`$.

On $`G_w`$, $`y_1 = 0`$, so $`b'_L = b_L`$ and $`db_L = y_2 \cup y_1 = 0`$: $`b_L|_{G_w}`$ is a character. For $`g \in G_w`$, $`g`$ fixes $`\sqrt\xi`$, hence $`F`$, acting on it through the embedding $`F \to L_w`$ of a prime $`\mathfrak P`$ of $`F`$ over $`w`$, and $`g\sqrt\alpha = (-1)^{b_L(g)} \sqrt\alpha`$. So $`b_L|_{G_w} = \kappa_\alpha`$, the Kummer character $`g \mapsto g\sqrt{\alpha_{\mathfrak P}} / \sqrt{\alpha_{\mathfrak P}}`$ of $`\alpha_{\mathfrak P} \in F_{\mathfrak P} = L_w`$.

**Lemma (transfer of a Kummer character).** For $`x \in L_w^\times`$ and $`g \in G_2`$, $`\sum_i \kappa_x(h_i(g)) = \kappa_{N_{L_w/\mathbb Q_2}(x)}(g)`$.

*Proof.* Put $`u_i = s_i(\sqrt x)`$. Then $`s_{g(i)} (h_i(g) \sqrt x) = g s_i(\sqrt x) = g(u_i)`$ and $`s_{g(i)}(\sqrt x) = u_{g(i)}`$, so $`\kappa_x(h_i(g)) = g(u_i)/u_{g(i)}`$ as signs. The product over $`i`$ is $`g(\prod u_i)/\prod u_i`$, as $`g`$ permutes the indices. The $`s_i`$ restrict to the three embeddings of $`L_w`$ into $`\bar{\mathbb Q}_2`$, so $`\prod u_i`$ is a square root of $`\prod s_i(x) = N_{L_w/\mathbb Q_2}(x)`$. $`\square`$

So $`b_2 = \kappa_\beta`$ with $`\beta = N_{L_w/\mathbb Q_2}(\alpha_{\mathfrak P})`$. $`\psi_K \cup \kappa_\beta`$ is the cup product of the Kummer characters of $`-d`$ and $`\beta`$, so $`\mathrm{inv}_2 = [(-d, \beta)_{\mathbb Q_2} = -1]`$, and by Step 1, as $`v_2(N x) = v_w(x)`$ ($`L_w/\mathbb Q_2`$ has residue degree 1),

```math
a_2 = [(-d, N\alpha_{\mathfrak P})_{\mathbb Q_2} = -1] = [(-d, \alpha_{\mathfrak P})_{L_w} = -1] = [v_{\mathfrak P}(\alpha) \text{ odd}] .
```

The two primes agree: $`v_{\mathfrak P}(\alpha) + v_{\mathfrak P'}(\alpha) = v_w(\xi')`$, which is even as $`N_{L/\mathbb Q}(\xi')`$ is a square and $`v_2(N x) = v_w(x)`$. With Step 2, $`b_2 = a_2`$. This is part 2. $`\square`$

## Step 4: type B1

Let $`\xi'`$ be a square in $`L_w`$ and $`\xi`$ not. Then $`y_2 = 0`$ on $`G_w`$, so $`\xi'|_{G_2} = 0`$ as a cochain, $`c^* \cup \xi'|_{G_2} = 0`$, $`db|_{G_2} = 0`$ and $`M^*_2 = \psi_K \cup b_2`$ with $`b_2 = \mathrm{Ver}(b_L|_{G_w})`$ and $`b_L|_{G_w}`$ a character, as before. Now $`F_{\mathfrak P} = L_w(\rho)`$ is a quadratic extension, $`\rho^2 = \xi`$, with generator $`\sigma`$ of its group, $`\alpha \sigma(\alpha) = N(\alpha) = \eta^2`$ with $`\eta \in L_w`$ the image of the fixed square root $`\sqrt{\xi'}`$. By Hilbert 90, $`\alpha/\eta = z/\sigma z`$ with $`z = 1 + \alpha/\eta`$ (if $`z \ne 0`$), so

```math
\alpha = \frac{\eta\, N(z)}{\sigma(z)^2}, \qquad \beta := \eta N(z) = \eta\,(1 + \alpha/\eta)(1 + \eta/\alpha) = \mathrm{Tr}(\alpha) + 2\eta .
```

Let $`\delta = \sqrt\beta`$, so $`\sqrt\alpha = \pm \delta/\sigma(z)`$. For $`g \in G_w`$ with $`y_1(g) = 0`$, $`g`$ fixes $`z`$ and $`\sigma(z)`$, and $`g\sqrt\alpha/\sqrt\alpha = g(\delta)/\delta`$. For $`y_1(g) = 1`$, $`g`$ acts as $`\sigma`$ on $`F_{\mathfrak P}`$, so $`g(\sqrt\alpha) \sqrt\alpha = g(\delta)\delta / (z\, \sigma(z)) = g(\delta)\delta/N(z)`$, which is $`(-1)^{b_L(g)} \eta`$ by the definition of $`b_L`$ (the product $`g(\sqrt\alpha)\sqrt\alpha`$ does not depend on the sign of $`\sqrt\alpha`$). As $`\delta^2 = \eta N(z)`$, $`g(\delta)/\delta = (-1)^{b_L(g)}`$ in both cases. So $`b_L|_{G_w} = \kappa_\beta`$, and by the Lemma and Step 1, $`a_2 = [v_w(\beta) \text{ odd}]`$. Replacing $`\eta`$ by $`-\eta`$ multiplies $`\beta`$ by a class with $`(\mathrm{Tr}\,\alpha + 2\eta)(\mathrm{Tr}\,\alpha - 2\eta) = (\alpha - \sigma\alpha)^2 = s^2 \xi`$, $`s \in L_w`$, of even valuation, so the parity does not change. If $`F_{\mathfrak P}/L_w`$ is unramified, $`\beta = \alpha \cdot (\text{square of } F_{\mathfrak P})`$ has $`v_w(\beta) = v_{\mathfrak P}(\beta) \equiv v_{\mathfrak P}(\alpha)`$. This is part 3. $`\square`$

If $`F_{\mathfrak P}/L_w`$ is ramified, $`v_{\mathfrak P}(\alpha) = v_w(N\alpha)`$ is even, so the parity of $`v_{\mathfrak P}(\alpha)`$ carries no information, and $`(u, \alpha)_{\mathfrak P} = (u, N\alpha)_{L_w}`$ is $`+1`$ for every $`u \in \mathbb Q_2^\times`$. In all the data below $`F_{\mathfrak P}/L_w`$ is ramified whenever $`\xi`$ is not a square in $`L_w`$, so the formula of part 2 gives $`b_2 = 0`$ there and fails where $`b_2 = 1`$.

## Step 5: type B2, a reduction and the data

If $`\xi_2, \xi'_2`$ are both nonzero, they are equal in $`H^1(\mathbb Q_2, V)`$, as the image of $`\mathrm{Sel}_2`$ there lies in a line, and with representatives in $`G_2`$ they are equal as cochains. Let $`q`$ be the quadratic form on $`V`$ with $`q(v) = 1`$ for $`v \ne 0`$. It is invariant under $`S_3`$ and its polar form is the Weil pairing, so $`q(\xi(gg')) = q(\xi(g)) + q(\xi(g')) + (\xi \cup \xi)(g, g')`$, that is $`\xi \cup \xi = d(q \circ \xi)`$. So $`\tilde b = b|_{G_2} + q \circ \xi`$ is a character of $`G_2`$, and

```math
M^*_2 = \psi_K \cup \tilde b + R, \qquad R = \psi_K \cup (q \circ \xi) + c^* \cup \xi ,
```

where the cocycle $`R`$ depends on $`\xi|_{G_2}`$ only. So $`a_2 = [(-d, \tilde\beta) = -1] + \mathrm{inv}_2 R`$, with $`\tilde\beta`$ the Kummer class of $`\tilde b`$. This reduces the question to $`\tilde\beta`$ and to one constant per $`d`$, and does not give them. [inert_local2.py](../laws/inert_local2.py) tests, as data, that $`b_2`$ is the expression of part 3 for $`\alpha\nu`$, with $`\nu = \xi + u\sqrt\xi`$, $`\xi = u^2 + v^2`$ in $`L_w`$ and $`u`$ a nonunit of $`L_w`$ ($`\xi`$ is a sum of two squares in $`L_w`$ as $`(-1, \xi)_{L_w} = (-1, N\xi)_{\mathbb Q_2} = 1`$). Here $`F_{\mathfrak P}(\sqrt\nu)/L_w`$ is cyclic of degree 4, and $`N(\alpha\nu)`$ is a square in $`L_w`$, so the Hilbert 90 argument of Step 4 applies to $`\alpha\nu`$.

## The check

[inert_local2.py](../laws/inert_local2.py) uses the machinery of [inert_262.py](../laws/inert_262.py). For each set $`T`$ it runs `ellrank` at the first twists of the two classes $`x = 0`$ and $`x = e_2`$, fits $`M_c`$ there (unique at all sets) and takes $`b_2 = M_{e_2}(i, j) + M_0(i, j)`$.

| step | what it checks | control (fails) |
|---|---|---|
| `local` | at each $`d`$: 2 has $`e = 3`$ in $`L`$, $`-d \equiv 5 \pmod 8`$; at 200 random $`x`$, $`(-d, x)_{L_w} = (-1)^{v_w(x)} = (-d, Nx)_{\mathbb Q_2}`$ | $`(-1, x)_{L_w}`$ against $`(-1)^{v_w}`$; $`(a, x)_{L_w}`$ against $`(Na, Nx)`$ at random $`a \in L`$ |
| `data` | `ellrank` at $`\le 12`$ twists per class ($`\le 36`$ at $`r = 4`$), $`r_2 + s = r`$ | |
| `alpha` | a basis with $`\xi`$ trivial at 2 and $`\alpha`$ at every entry; $`v_{\mathfrak P}(\alpha)`$ has one parity at the two primes; $`(-d, \alpha)_{\mathfrak P} = (-1)^{v_{\mathfrak P}(\alpha)}`$ | |
| `fit` | $`b_2`$ from the fit equals $`[v_{\mathfrak P}(\alpha) \text{ odd}]`$ at every entry; the same for $`2\alpha`$ (parity flips) and, at $`k = 1`$, for all 64 solutions $`\alpha`$ | $`(-1, \alpha)_{\mathfrak P}`$, $`(d, \alpha)_{\mathfrak P}`$, $`(2, \alpha)_{\mathfrak P}`$ in place of $`(-d, \alpha)_{\mathfrak P}`$; $`b_2 + 1`$ |
| `stretch` | every ordered basis of the plane with an $`\alpha`$, at $`r = 2`$: type A, B1, B2; the formula of part 3 at B1; the B2 guess | the parity of $`v_{\mathfrak P}(\alpha)`$ at B1 and B2 |

Run as `uv run --with numpy --with sympy --with cypari2 python laws/inert_local2.py --k 1 --Q 200 --allalpha --stretch --workers 3`, then `--k 2 --pairs259 --nmax 4000 --nmax4 8000 --stretch`, then `--k 3 --r4 3 --stretch`; each block of the output is headed by its command. The sets are all inert $`q \le 200`$ with $`r \ge 2`$ at $`k = 1`$ (this holds the 9 pairs of (256), at $`d = 19`$), the 47 pairs of (259) at $`k = 2`$, and the 219 sets of (262) at $`k = 3`$.

| $`k`$ | sets | entries | twists | $`b_2 = 1`$ at the stored $`\alpha`$ | $`2\alpha`$: parity and $`b_2`$ flip, $`b_2 = 1`$ at | all solutions $`\alpha`$, $`b_2`$ = parity | $`(-1, \alpha)_{\mathfrak P}`$ / $`(d, \alpha)_{\mathfrak P}`$ / $`(2, \alpha)_{\mathfrak P}`$ fail at | `ellrank(F)` fallbacks |
|---|---|---|---|---|---|---|---|---|
| 1 | 48 | 48 | 1,152 | 0 | 48 of 48 | 3,072 of 3,072 | 19 / 19 / 26 entries | 0 |
| 2 | 47 | 97 | 1,409 | 0 | 97 of 97 | | 46 / 46 / 58 | 0 |
| 3 | 219 | 294 | 5,551 | 0 | 294 of 294 | | 137 / 137 / 140 | 0 |

At every entry $`v_{\mathfrak P}(\alpha)`$ has one parity at the two primes, $`(-d, \alpha)_{\mathfrak P} = (-1)^{v_{\mathfrak P}(\alpha)}`$, and the fit is unique in both classes. The controls $`b_2 + 1`$ fail at every entry. The three Hilbert-symbol controls fail only where the symbol is $`-1`$, which is why the stored $`\alpha`$ was a weak test.

The bases of each plane at $`r = 2`$ ($`k = 1, 2, 3`$ added; 510 of the 1,734 ordered bases have no $`\alpha`$):

| type at 2 | bases with $`\alpha`$ | $`b_2 = 1`$ | $`F_{\mathfrak P}/L_w`$ | parity of $`v_{\mathfrak P}(\alpha)`$ gives $`b_2`$ at | the formula gives $`b_2`$ at |
|---|---|---|---|---|---|
| A | 522 | 0 of 522 stored; both values for $`2\alpha`$ | split | 522 of 522 | 522 of 522 (part 2) |
| B1 | 318 | 160 | ramified at all 318 | 158 of 318 | 318 of 318 (part 3) |
| B2 | 384 | 214 | ramified at all 384 | 170 of 384 | 384 of 384 (data, $`\alpha\nu`$) |

In all 702 bases of types B1 and B2, $`F_{\mathfrak P}/L_w`$ is ramified, so $`v_{\mathfrak P}(\alpha) = v_w(N\alpha)`$ is even and the parity formula gives 0: it fails at the 160 + 214 bases with $`b_2 = 1`$. The $`\alpha`$ of B2 has no $`u`$ missing (0 of 384).

The $`\alpha`$ found depends on the basis of $`F(S, 2)`$ that `bnfinit` returns, which can differ between machines, and with it the symbols $`N_p`$ and the fitted $`b_2`$ of types B1 and B2. A rerun on another machine gave $`b_2 = 1`$ at 161 and 204 bases in place of 160 and 214, the parity right at 157 and 180 in place of 158 and 170, and the three Hilbert-symbol controls failing at 20 / 20 / 26, 45 / 45 / 59 and 148 / 148 / 142 entries. The formulas held at all 522, 318 and 384 bases in both runs, so they were tested at two choices of $`\alpha`$.

## What the proof rests on

- Theorem A and B of (262) and its Step 2 and 3, with H1 to H6; the cochain-level locality of $`\Phi_v`$ and the independence of the representatives (Step 2 above) are the only new uses of them.
- The Weil pairing definition of the Cassels–Tate pairing (PS, §12.2, with Proposition 34), as in (262).
- Steps 5 of (255) for $`b = \mathrm{Cor}\, b'_L`$ with arbitrary representatives.
- The cup product of two Kummer characters of $`\mathbb Q_2`$ is the Hilbert symbol, whose norm-group form gives $`(-d, x) = (-1)^{v(x)}`$ for the unramified quadratic extension. Used without a reference, as in (256) and (259).
- Data: the existence of $`\alpha`$ at each entry (H6); the fitted $`b_2`$ from `ellrank`; type B2.
- Not done: type B2 in closed form; why the stored $`\alpha`$ always has $`v_{\mathfrak P}(\alpha)`$ even.
