# Proof: the local term at 2 in the laws (256), (259) and (262)

The laws (256), (259) and (262) fix the coefficient $`b_2`$ of $`x_2 = [n \equiv \pm 3 \pmod 8]`$ in each entry of $`M_c`$ by a Hilbert symbol where $`\xi`$ is trivial at 2, and checked it as data. This page proves the formula from the definition of the local term $`\Phi_2`$ in all three cases for the pair of classes at 2 (type A, B1, B2 below), as one Hilbert symbol, and shows that $`F_{\mathfrak P}/L_w`$ is ramified wherever $`\xi`$ is not trivial at 2. The finite steps are in [inert_local2.py](../laws/inert_local2.py), output in [inert_local2.txt](../results/inert_local2.txt). Notation of [inert-262.md](inert-262.md), [inert-259.md](inert-259.md) and [inert-255.md](inert-255.md). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`L = \mathbb Q(E[2])`$, $`V = E[2]`$, $`T`$ a set of $`k`$ primes inert in $`K`$, $`S = \{2, d\} \cup T`$, and $`D = -m`$ in the family of $`T`$. Take an entry of $`M_c`$, a basis $`(\xi, \xi')`$ of its plane in $`\mathrm{Sel}_2`$, represented by elements of $`L^\times`$ of square norm, $`F = L(\sqrt\xi)`$ and $`\alpha \in F(S, 2)`$ with $`N_{F/L}(\alpha) = \xi'`$ exactly. Let $`\psi_K`$ be the character of $`K`$, $`\omega = (1 + \sqrt{-d})/2`$, $`c^* = (1 + \omega)\xi`$, $`b`$ the cochain with $`db = \xi \cup \xi'`$ built from $`\alpha`$ in Step 5 of (255), and

```math
M^* = \psi_K \cup b + c^* \cup \xi', \qquad a_2 = \mathrm{inv}_2(M^*_2) = \Phi_2(D, D^*) .
```

By Steps 2 and 3 of (262), $`a_2`$ is the coefficient of $`x_2`$ in $`M_c(i, j)`$, relative to the symbols $`N_p(\alpha)`$. Let $`w`$ be the prime of $`L`$ over 2, $`L_w`$ its completion, $`F_w = F \otimes_L L_w`$ and $`N \colon F_w \to L_w`$ the norm.

## Statement

**Theorem.**

1. $`2`$ is totally ramified in $`L`$, so $`[L_w : \mathbb Q_2] = 3`$ with residue degree 1, and $`L_w \cong \mathbb Q_2(\sqrt[3]{2})`$. $`\mathbb Q_2(\sqrt{-d})/\mathbb Q_2`$ is unramified. For $`x \in L_w^\times`$, $`(-d, x)_{L_w} = (-1)^{v_w(x)}`$.
2. (ramification) Let $`x \in L^\times`$ have square norm. If $`x`$ is not a square in $`L_w`$, then $`L_w(\sqrt x)/L_w`$ is ramified. So for $`\xi`$ of an entry, $`F_w = L_w \times L_w`$ if $`\xi`$ is a square in $`L_w`$, and otherwise $`F_w = F_{\mathfrak P}`$ is a field, quadratic over $`L_w`$ with $`e = 2`$, $`f = 1`$, and $`\mathfrak P`$ the only prime of $`F`$ over 2. $`L_w^\times/L_w^{\times 2}`$ has 32 classes, 4 of square norm, and the image of $`E^{(D)}(\mathbb Q_2)/2`$ is the one nonzero class $`\lambda`$ of square norm whose extension has discriminant valuation 2 (the two others have 6).
3. (type A) If $`\xi`$ is a square in $`L_w`$, then $`F_w = L_w \times L_w`$, with two primes $`\mathfrak P, \mathfrak P'`$ of $`F`$ over $`w`$ of residue degree 1 and ramification index 3. Then $`v_{\mathfrak P}(\alpha) \equiv v_{\mathfrak P'}(\alpha) \pmod 2`$ and
   $`b_2 = a_2 = [(-d, \alpha)_{\mathfrak P} = -1] = [v_{\mathfrak P}(\alpha) \text{ odd}]`$.
4. (type B1) If $`\xi'`$ is a square in $`L_w`$ and $`\xi`$ is not, let $`\eta \in L_w`$ with $`\eta^2 = N_{F/L}(\alpha)`$. Then $`b_2 = a_2 = [v_w(\mathrm{Tr}_{F/L}(\alpha) + 2\eta) \text{ odd}]`$ (the valuation does not depend on the sign of $`\eta`$).
5. (type B2) If neither $`\xi`$ nor $`\xi'`$ is a square in $`L_w`$, then $`\xi' = \xi s^2`$ with $`s \in L_w`$, $`F_{\mathfrak P}(\sqrt\alpha)/L_w`$ is cyclic of degree 4, and $`b_2 = a_2 = [(\alpha, z_0)_{F_{\mathfrak P}} = -1]`$ for any $`z_0 \in F_{\mathfrak P}`$ with $`N(z_0) = -d`$ in $`L_w`$.
6. (one formula) In all three types, $`b_2 = a_2 = [(\alpha, z_0)_{F_w} = -1]`$ with $`z_0 \in F_w^\times`$ such that $`N(z_0) = -d`$ in $`L_w`$, and $`z_0 = (-d, 1)`$ in type A (in types B1 and B2 such $`z_0`$ exist and the symbol does not depend on the choice). In type A this is $`[(-d, \alpha_{\mathfrak P})_{L_w} = -1]`$, in type B1 it is the form of part 4. In type B2 write $`\nu = \xi + u\rho`$ with $`\rho^2 = \xi = u^2 + v^2`$ in $`L_w`$, $`u \in \mathcal O_{L_w}`$, and $`\eta' \in L_w`$ with $`\eta'^2 = N(\alpha\nu)`$. Then $`b_2 = [v_w(\mathrm{Tr}(\alpha\nu) + 2\eta') \text{ odd}] + [u \text{ a unit}]`$. So the form with $`\nu`$ holds without correction exactly when $`u`$ is a nonunit.

The formula of part 6 is

```math
b_2 = a_2 = \bigl[(\alpha, z_0)_{F_w} = -1\bigr] .
```

**Scope.** $`b_2`$ is local at every entry of (256), (259) and (262) for every basis $`(\xi, \xi', \alpha)`$ of the plane for which $`\alpha`$ exists, whatever its type at 2: it is $`[(\alpha, z_0)_{F_w} = -1]`$, computed from $`\alpha`$ at the prime over 2. This is proved here. What is not local, and stays data at each entry: the constant $`A`$ and the coefficient $`b_1`$ of $`x_1`$. Every plane has a basis with an $`\alpha`$, by [inert-h6.md](inert-h6.md). The data of (256) (9 pairs, inside the 48 sets with $`k = 1`$), (259) (97 entries) and (262) (294 entries) are instances.

**Corollary.** For every entry there is a basis of its plane with $`\xi`$ a square at 2: the map $`\mathrm{Sel}_2 \to H^1(\mathbb Q_2, V)`$ has image in a line, so it has a kernel on a plane. By Step 4 of [inert-h6.md](inert-h6.md) such a basis can be taken with an $`\alpha`$, at every entry of every set. So $`b_2`$ is given by the Hilbert symbol of part 3 at every entry, and the coefficients of $`x_2, \dots, x_{2+k}`$ of $`M_c`$ are all local, by this page and Proposition C of (262).

**Not tested by the earlier data.** With the $`\alpha`$ that the script of (262) picks, $`v_{\mathfrak P}(\alpha)`$ is even at every entry, so $`b_2 = 0`$ and the Hilbert symbol is $`+1`$ at all 294 entries: the check compared 0 with 0, and the same holds for the machinery of (262) at the 97 entries of the pairs of (259) and at the 48 sets with $`k = 1`$. [inert_local2.py](../laws/inert_local2.py) repeats it with $`2\alpha`$, which flips the parity, and at $`k = 1`$ with all 64 solutions $`\alpha`$ of the norm equation at each set, which give both values. (256) tested all 64 $`\alpha`$ at its 9 pairs. The own solver of (259) was not run.

## Step 1: the prime over 2 and its ramification

$`G_{\mathbb Q_2}`$ acts on $`V`$ through $`S_3 = \mathrm{Gal}(\tilde L/\mathbb Q)`$, $`\tilde L`$ the Galois closure of $`L`$, whose quadratic subfield is $`K`$ (Step 2 of [inert-254.md](inert-254.md)). The cubic of $`L`$ has no root in $`\mathbb Q_2`$ (H1), so the image is transitive on the three roots. $`-d \equiv 5 \pmod 8`$ is a nonsquare unit, so $`K_2 = \mathbb Q_2(\sqrt{-d})`$ is the unramified quadratic extension and the image is not inside $`A_3`$. So it is $`S_3`$. The inertia group $`I`$ lies in $`A_3`$ as $`K_2`$ is unramified, and $`S_3/I`$ is cyclic, so $`I = A_3`$. It is transitive on the roots, so $`L_w/\mathbb Q_2`$ is totally ramified of degree 3. $`L_w(\sqrt{-d})/L_w`$ is the unramified quadratic extension, whose norm group is the elements of even valuation, so $`(-d, x)_{L_w} = (-1)^{v_w(x)}`$. The script checks the three symbol identities used below at 200 random $`x \in L`$ for each $`d`$.

**The field $`L_w`$.** Let $`\pi`$ be a uniformizer of $`L_w`$ and $`u = 2/\pi^3`$, a unit of $`\mathcal O_{L_w}`$. The residue field is $`\mathbb F_2`$, so $`u \in 1 + \pi\mathcal O`$. This group is pro-2 and 3 is a unit of $`\mathbb Z_2`$, so $`s \mapsto s^3`$ is bijective on it: $`u = s^3`$, and $`(\pi s)^3 = 2`$. So $`L_w = \mathbb Q_2(\sqrt[3]{2})`$ for every $`d`$. Then $`|L_w^\times/L_w^{\times 2}| = 2^{3+2} = 32`$ and, as $`N_{L_w/\mathbb Q_2}(a) = a^3`$ on $`\mathbb Q_2`$ and the degree is odd, $`N \colon L_w^\times/\square \to \mathbb Q_2^\times/\square`$ is onto, with kernel of order 4. The classes in the kernel have even valuation. By the discriminant of $`L_w(\sqrt x)/L_w`$ (`classes` in the script) the three nonzero ones have valuations 2, 6, 6; a representative of the first is $`-3t^2 - 4t - 3`$ with $`t^3 = 2`$. $`H^1(\mathbb Q_2, V)`$ is the group of the kernel (Shapiro, as $`V \subset \mathrm{Ind}\, \mathbb F_2`$ with $`H^0(\mathbb F_2) \to H^0(\mathrm{Ind})`$ bijective), of order 4. The image of $`E^{(D)}(\mathbb Q_2)/2`$ has order $`|E^{(D)}(\mathbb Q_2)[2]| \cdot 2 = 2`$, one nonzero class $`\lambda`$. The script (the Engine of [inert_261.py](../laws/inert_261.py)) finds, for each $`d`$ and each of the four classes of $`D`$, that it is the same class, and it is the one of valuation 2.

**Lemma (ramification).** Let $`x \in L_w^\times`$ with $`N_{L_w/\mathbb Q_2}(x)`$ a square. If $`L_w(\sqrt x)/L_w`$ is unramified, then $`x`$ is a square.

*Proof.* The only unramified quadratic extension of $`L_w`$ is $`L_w(\sqrt{-d})`$, so $`x \in \{1, -d\} \cdot L_w^{\times 2}`$. $`N(-d\, y^2) = (-d)^3 N(y)^2`$ is a nonsquare in $`\mathbb Q_2`$, as $`-d \equiv 5 \pmod 8`$. So $`x \in L_w^{\times 2}`$. $`\square`$

An element $`\xi \in L^\times`$ of square norm has $`N_{L_w/\mathbb Q_2}(\xi) = N_{L/\mathbb Q}(\xi)`$ as $`L \otimes \mathbb Q_2 = L_w`$, so the lemma applies: $`F_w = F_{\mathfrak P}`$ is a ramified quadratic extension of $`L_w`$ (of discriminant valuation 2 for the classes of $`\mathrm{Sel}_2`$ at 2), with $`e = 2`$, $`f = 1`$ over $`L_w`$. This is part 2. Where it can fail: only without the norm condition, e.g. $`x = -d`$. The script finds 173 to 234 of 3,000 random $`x \in L`$ (per $`d`$) with $`L_w(\sqrt x)`$ unramified and nonsquare, none of square norm, and at every basis of the stretch below $`F_{\mathfrak P}/L_w`$ has $`(e, f) = (6, 1)`$ over $`\mathbb Q_2`$ exactly where $`\xi`$ is not trivial at 2.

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

The two primes agree: $`v_{\mathfrak P}(\alpha) + v_{\mathfrak P'}(\alpha) = v_w(\xi')`$, which is even as $`N_{L/\mathbb Q}(\xi')`$ is a square and $`v_2(N x) = v_w(x)`$. With Step 2, $`b_2 = a_2`$. This is part 3. $`\square`$

## Step 4: type B1

Let $`\xi'`$ be a square in $`L_w`$ and $`\xi`$ not. Then $`y_2 = 0`$ on $`G_w`$, so $`\xi'|_{G_2} = 0`$ as a cochain, $`c^* \cup \xi'|_{G_2} = 0`$, $`db|_{G_2} = 0`$ and $`M^*_2 = \psi_K \cup b_2`$ with $`b_2 = \mathrm{Ver}(b_L|_{G_w})`$ and $`b_L|_{G_w}`$ a character, as before. Now $`F_{\mathfrak P} = L_w(\rho)`$ is a quadratic extension, $`\rho^2 = \xi`$, with generator $`\sigma`$ of its group, $`\alpha \sigma(\alpha) = N(\alpha) = \eta^2`$ with $`\eta \in L_w`$ the image of the fixed square root $`\sqrt{\xi'}`$. By Hilbert 90, $`\alpha/\eta = z/\sigma z`$ with $`z = 1 + \alpha/\eta`$ (if $`z \ne 0`$), so

```math
\alpha = \frac{\eta\, N(z)}{\sigma(z)^2}, \qquad \beta := \eta N(z) = \eta\,(1 + \alpha/\eta)(1 + \eta/\alpha) = \mathrm{Tr}(\alpha) + 2\eta .
```

Let $`\delta = \sqrt\beta`$, so $`\sqrt\alpha = \pm \delta/\sigma(z)`$. For $`g \in G_w`$ with $`y_1(g) = 0`$, $`g`$ fixes $`z`$ and $`\sigma(z)`$, and $`g\sqrt\alpha/\sqrt\alpha = g(\delta)/\delta`$. For $`y_1(g) = 1`$, $`g`$ acts as $`\sigma`$ on $`F_{\mathfrak P}`$, so $`g(\sqrt\alpha) \sqrt\alpha = g(\delta)\delta / (z\, \sigma(z)) = g(\delta)\delta/N(z)`$, which is $`(-1)^{b_L(g)} \eta`$ by the definition of $`b_L`$ (the product $`g(\sqrt\alpha)\sqrt\alpha`$ does not depend on the sign of $`\sqrt\alpha`$). As $`\delta^2 = \eta N(z)`$, $`g(\delta)/\delta = (-1)^{b_L(g)}`$ in both cases. So $`b_L|_{G_w} = \kappa_\beta`$, and by the Lemma and Step 1, $`a_2 = [v_w(\beta) \text{ odd}]`$. Replacing $`\eta`$ by $`-\eta`$ multiplies $`\beta`$ by a class with $`(\mathrm{Tr}\,\alpha + 2\eta)(\mathrm{Tr}\,\alpha - 2\eta) = (\alpha - \sigma\alpha)^2 = s^2 \xi`$, $`s \in L_w`$, of even valuation, so the parity does not change. This is part 4. $`\square`$

**The symbol form.** For $`z_0 \in F_{\mathfrak P}`$ with $`N(z_0) = -d`$ (it exists: $`(\xi, -d)_{L_w} = 1`$, as $`\xi`$ has even valuation, and $`-d`$ is then a norm from $`F_{\mathfrak P}`$), $`(\alpha, z_0)_{F_{\mathfrak P}} = (\eta N(z), z_0)_{F_{\mathfrak P}} = (\beta, N z_0)_{L_w} = (\beta, -d)_{L_w} = (-1)^{v_w(\beta)}`$, by $`\alpha = \beta\, \sigma(z)^{-2}`$ and $`(a, z_0)_{F_{\mathfrak P}} = (a, N z_0)_{L_w}`$ for $`a \in L_w`$. So $`a_2 = [(\alpha, z_0)_{F_{\mathfrak P}} = -1]`$. The same computation holds for any $`\alpha' \in F_{\mathfrak P}`$ whose norm is a square in $`L_w`$, with no use of a global $`\xi'`$. $`z_0`$ does not matter: another one is $`z_0 u/\sigma u`$, and $`(\alpha, u/\sigma u) = (\alpha \sigma\alpha, u)_{F_{\mathfrak P}} = (N\alpha, N u)_{L_w}`$, which is 1 for a square $`N\alpha`$ and, in type B2 below, $`(\xi', N u)_{L_w} = (\xi, N u)_{L_w} = 1`$, as $`N u`$ is a norm from $`L_w(\sqrt\xi)`$.

## Step 5: type B2

Let $`\xi`$ and $`\xi'`$ be nonsquares in $`L_w`$.

**(a) The two classes agree.** $`H^1(\mathbb Q_2, V) \to H^1(G_w, \mathbb F_2) = L_w^\times/\square`$ is injective (Step 1). The image of $`\mathrm{Sel}_2`$ in $`H^1(\mathbb Q_2, V)`$ lies in the line of order 2 of the image of $`E^{(D)}(\mathbb Q_2)/2`$, so both nonzero classes are $`\lambda`$: $`y_1 = y_2 =: y`$ on $`G_w`$ and $`\xi' = \xi s^2`$, $`s \in L_w^\times`$. With representatives in $`G_2`$, $`\xi_k(g)_{g(i)} = y(h_i(g))`$ for both, so $`\xi|_{G_2} = \xi'|_{G_2}`$ as cochains. Replacing $`s`$ by $`-s`$, $`\sqrt{\xi'} = \rho s`$ in $`F_{\mathfrak P}`$, $`\rho = \sqrt\xi`$.

**(b) A cyclic quartic character.** Let $`H = G_{F_{\mathfrak P}}`$, of index 2 in $`G_w`$, $`y`$ its character. The set $`\{r_0, r_1, r_2, r_3\} = \{\sqrt\alpha,\ \rho s/\sqrt\alpha,\ -\sqrt\alpha,\ -\rho s/\sqrt\alpha\}`$ is permuted by $`G_w`$. An element $`g \in H`$ fixes $`\rho s`$, so sends $`r_k \mapsto \pm r_k`$ with one sign. An element $`g \notin H`$ sends $`\rho \mapsto -\rho`$: if $`g r_0 = r_1`$ then $`g r_1 = -\rho s/(\rho s/\sqrt\alpha) = r_2`$ and $`g r_2 = r_3`$; if $`g r_0 = r_3`$ the cycle runs backwards. So $`G_w`$ acts through rotations of the 4-cycle $`r_0 \to r_1 \to r_2 \to r_3`$, that is through a character $`c \colon G_w \to \mathbb Z/4`$. It is onto: $`N(\alpha) = \xi'`$ is not a square in $`L_w`$, so $`\alpha`$ is not a square in $`F_{\mathfrak P}`$ and $`F_{\mathfrak P}(\sqrt\alpha)/L_w`$ is cyclic of degree 4. By the definition of $`b_L`$ (Step 5 of (255): $`g\sqrt\alpha = (-1)^{b_L(g)}\sqrt{\xi'}/\sqrt\alpha`$ for $`y(g) = 1`$),

```math
c = y + 2\, b_L \pmod 4 \quad (y \text{ read as } 0 \text{ or } 1) , \qquad b'_L = b_L + y_1 y_2 = b_L + y \text{ on } G_w .
```

**(c) The class of $`b + q \circ \xi`$.** Let $`q`$ be the quadratic form on $`V`$ with $`q(v) = 1`$ for $`v \ne 0`$, invariant under $`S_3`$ with polar form the Weil pairing. In the coordinates of Step 5 of (255), $`V`$ is the sum-zero part of $`\mathbb F_2^3`$ and $`q(v) = \tfrac12 \sum_j v_j`$ for the integer weight. For $`g \in G_2`$ the integer $`\sum_i y(h_i(g)) = \sum_j \xi(g)_j`$ is even, equal to $`2 q(\xi(g))`$, so

```math
\sum_i c(h_i(g)) = 2\, q(\xi(g)) + 2 \sum_i b_L(h_i(g)) \pmod 4, \qquad \text{and} \qquad \sum_i y(h_i(g)) \equiv 0 \pmod 2 .
```

As $`b(g) = \sum_i (b_L + y)(h_i(g)) = \sum_i b_L(h_i(g))`$, this is $`2 (b(g) + q(\xi(g)))`$ in $`2\mathbb Z/4`$:

```math
b|_{G_2} + q \circ \xi = \tfrac12\, (c \circ \mathrm{Ver}) =: \tilde b ,
```

a character of $`G_2`$ ($`\mathrm{Ver} \colon G_2 \to G_w^{ab}`$ the transfer, $`g \mapsto \prod_i h_i(g)`$). (This is the identity $`\xi \cup \xi = d(q \circ \xi)`$ with $`d(b + q\circ\xi) = 0`$, made exact.) Then, since $`\xi' = \xi`$ on $`G_2`$,

```math
M^*_2 = \psi_K \cup \tilde b + R, \qquad R = \psi_K \cup (q \circ \xi) + c^* \cup \xi ,
```

with $`R`$ a 2-cocycle ($`d M^* = 0`$ and $`\tilde b`$ is a character) that depends on $`\xi|_{G_2}`$ only.

**(d) The symbol.** Local class field theory (used without a reference, as in (256) and (259)): $`\mathrm{Ver}`$ is the inclusion $`\mathbb Q_2^\times \to L_w^\times`$; $`\mathrm{inv}(\psi_a \cup \phi) = \phi(\mathrm{rec}(a))`$ for the Kummer character $`\psi_a`$ of $`a`$ and a character $`\phi`$; and $`\mathrm{rec}_{L_w}(N_{F_{\mathfrak P}/L_w} z) = \mathrm{rec}_{F_{\mathfrak P}}(z)`$ in $`G_w^{ab}`$. With $`\psi_K = \psi_{-d}`$,

```math
\mathrm{inv}_2(\psi_K \cup \tilde b) = \tfrac12\, c\bigl(\mathrm{rec}_{L_w}(-d)\bigr) = \tfrac12\, c\bigl(\mathrm{rec}_{L_w}(N z_0)\bigr) = \tfrac12 \cdot 2\,[(\alpha, z_0)_{F_{\mathfrak P}} = -1] ,
```

as $`c`$ restricted to $`H`$ is $`2\kappa_\alpha`$, and $`\kappa_\alpha(\mathrm{rec}_{F_{\mathfrak P}} z_0) = [(\alpha, z_0) = -1]`$. Here $`N(z_0) = -d`$ exactly, not up to squares: $`-d t^2`$ in place of $`-d`$ changes $`c(\mathrm{rec}(-d))`$ by $`2y(t)`$, and the symbol by $`(\xi, t)_{L_w}`$, which is $`-1`$ for some $`t`$ (the control of the script). So

```math
a_2 = \bigl[(\alpha, z_0)_{F_{\mathfrak P}} = -1\bigr] + \varepsilon, \qquad \varepsilon := \mathrm{inv}_2 R \in \mathbb F_2 .
```

Where $`\xi'`$ is trivial at 2 (type A, B1) $`R`$ is replaced by 0 and the same formula holds with $`\varepsilon = 0`$ (Steps 3 and 4). $`\square`$

**(e) What $`R`$ is.** $`\rho \colon G_2 \to \Gamma = V \rtimes \mathrm{Aut}(V) \cong S_4`$, $`g \mapsto (\xi(g), \bar g)`$ is a homomorphism, as $`\xi`$ is a cocycle, and $`R = \rho^* R_\Gamma`$ with

```math
R_\Gamma\bigl((v, A), (v', A')\bigr) = \mathrm{sgn}(A)\, q(v') + e\bigl((1 + \Omega) v, A v'\bigr) ,
```

where $`\Omega \in \mathrm{Aut}(V)`$ is the action of $`\omega`$, of order 3 ($`1 + \omega = \omega^2`$ on $`V`$). The script checks on $`\Gamma`$ that $`R_\Gamma`$ is a 2-cocycle and no coboundary, nor is $`R_\Gamma + \mathrm{sgn} \cup \mathrm{sgn}`$, for both cube roots $`\Omega`$, so that $`\varepsilon`$ is the obstruction to lifting $`\rho`$ to the central extension $`\hat\Gamma`$ of $`\Gamma`$ by $`\mathbb F_2`$ with cocycle $`R_\Gamma`$. It is not zero for a formal reason. Two cocycles in the class $`\lambda`$ give $`V`$-conjugate $`\rho`$, so $`\varepsilon`$ depends on $`\lambda`$, on the $`G_2`$-module $`V`$ and on the choice of $`\Omega`$ only. $`V`$ is absolutely irreducible, so a $`G_2`$-isomorphism between two such modules is unique, and it carries $`\Omega`$ to one of the two elements of order 3 and $`q`$, $`e`$, $`\mathrm{sgn}`$ to themselves. That module is the same for all $`d`$ (the irreducible one through $`\mathrm{Gal}(\mathbb Q_2(\sqrt[3]{2}, \zeta_3)/\mathbb Q_2) \cong S_3`$), and $`\lambda`$ is the class of discriminant valuation 2: **$`\varepsilon`$ is two bits, one for each element $`\Omega`$ of order 3 in $`\mathrm{Aut}(V)`$, the same for all $`d`$, $`T`$ and entries.**

## Step 6: the constant, $`\varepsilon = 0`$

Take $`d \in \{11, 43, 67, 163\}`$. The script finds a class $`x`$ in $`L(S_0, 2)`$, $`S_0 = \{2, d\}`$ (a product of the generators $`-1`$, the fundamental unit and the generators of the primes over 2 and $`d`$), with $`N_{L/\mathbb Q}(x)`$ a square, $`L_w(\sqrt x)/L_w`$ of discriminant valuation 2 (so $`x_2 = \lambda`$) and odd valuation at the prime $`\mathfrak d`$ of $`L`$ over $`d`$ of ramification index 2: $`d = 11`$ (class 25), $`43, 67, 163`$ (class 24), in the numbering of the output. It gives a cocycle $`\xi_x \colon G_{S_0 \cup \{\infty\}} \to V`$ and $`\rho_x \colon G_{\mathbb Q} \to \Gamma`$ unramified outside $`\{2, d, \infty\}`$, and a global class $`\rho_x^*[R_\Gamma] \in H^2(\mathbb Q, \mathbb F_2)`$ whose local components are the pullbacks by the $`\rho_{x, v}`$. By reciprocity, $`\sum_v \mathrm{inv}_v = 0`$.

- At $`p \notin \{2, d, \infty\}`$, $`\rho_x`$ is unramified, its image is cyclic, and it lifts to $`\hat\Gamma`$ (lift the Frobenius): $`\mathrm{inv}_p = 0`$.
- At $`\infty`$, complex conjugation maps to an element $`\gamma`$ of order 2 over a transposition, and the class is $`R_\Gamma(\gamma, \gamma)`$ ($`H^2(\mathbb Z/2, \mathbb F_2) = \mathbb F_2`$). It is $`0`$ at the 2 such $`\gamma`$ over each of the 3 transpositions $`\tau`$, for both $`\Omega`$ (12 in all; and by hand: $`\gamma = (v, A)`$, $`Av = v`$, $`\mathrm{sgn}(A) = 1`$, so $`R_\Gamma = q(v) + e(\Omega^2 v, v) = 1 + 1`$ for $`v \ne 0`$ and 0 for $`v = 0`$).
- At $`d`$, $`\rho_x`$ factors through the tame quotient $`\langle \varphi, t \mid \varphi t \varphi^{-1} = t^d \rangle`$ ($`d \ge 11`$: the wild inertia is pro-$`d`$ and maps to 1 in $`\Gamma`$ and in $`\hat\Gamma`$, whose orders are prime to $`d`$). The inertia acts on $`V`$ through a transposition $`\tau`$ ($`K`$ is ramified at $`d`$), the decomposition group inside $`S_3`$ is $`\langle \tau \rangle`$, so $`\bar\rho(\varphi) \in \{1, \tau\}`$. The image of $`t`$ has order 4: the extension $`L_{\mathfrak d}(\sqrt x)/L_{\mathfrak d}`$ is ramified as $`v_{\mathfrak d}(x)`$ is odd, so the ramification index of the $`S_4`$-extension at $`d`$ is $`2 \cdot 2`$. $`\rho_x`$ lifts to $`\hat\Gamma`$ iff $`\hat\varphi \hat t \hat\varphi^{-1} \hat t^{-d} = 1`$ for lifts (which does not depend on them, $`d`$ being odd). The script computes this word for every pair $`(\gamma_\varphi, \gamma_t)`$ with $`\gamma_t`$ of order 4 over $`\tau`$, $`\gamma_\varphi \gamma_t \gamma_\varphi^{-1} = \gamma_t^d`$: it is 1 at all 48 (both $`\Omega`$, three $`\tau`$, all $`\gamma_\varphi`$). So $`\mathrm{inv}_d = 0`$. (Control: for $`\gamma_t`$ of order 2 the word is $`z \ne 1`$ at 24 of 48, so the order 4 is used.)

Hence $`\mathrm{inv}_2 = \varepsilon = 0`$ for the class $`\rho_{x, 2}`$, which is the $`\rho`$ of $`\lambda`$. The terms at $`d`$ and at $`\infty`$ were found for both $`\Omega`$, and $`R_\Gamma`$ is a cocycle for both, so this holds for both $`\Omega`$, not only for the action of $`\omega`$ at this $`d`$. Both bits of Step 5(e) are 0, so $`\varepsilon = 0`$ for every $`d`$. This includes $`d = 19`$, at which $`L(S_0, 2)`$ has no class of valuation 2 at 2 (its three classes have valuations 6, 6 and 0). $`\square`$

This proves part 5, and with Steps 3 and 4 part 6 except the form with $`\nu`$.

## Step 7: the form with $`\nu`$, and why $`u`$ is a nonunit

For $`\alpha`$ of type B2 let $`\xi = u^2 + v^2`$ in $`L_w`$ with $`u \in \mathcal O_{L_w}`$ (it is a sum of two squares as $`(-1, \xi)_{L_w} = (-1, N\xi)_{\mathbb Q_2} = 1`$), $`\rho = \sqrt\xi`$, $`\nu = \xi + u\rho \in F_{\mathfrak P}`$. $`N(\nu) = \xi^2 - u^2\xi = \xi v^2`$, so $`N(\alpha\nu) = \xi' \xi v^2 = (\xi s v)^2`$ is a square in $`L_w`$ and Step 4 applies to $`\alpha\nu`$ (it is local: it needs no global class). The symbol is multiplicative, so

```math
[(\alpha, z_0) = -1] = [(\alpha\nu, z_0) = -1] + f(\nu), \quad f(\nu) := [(\nu, z_0)_{F_{\mathfrak P}} = -1], \quad [(\alpha\nu, z_0) = -1] = [v_w(\mathrm{Tr}(\alpha\nu) + 2\eta') \text{ odd}] .
```

Now $`\nu = \xi(1 + u/\rho)`$ and $`f(\xi) = (\xi, -d)_{L_w} = 1`$, so $`f(\nu) = f(1 + u/\rho)`$. This is a statement about $`L_w = \mathbb Q_2(\sqrt[3]{2})`$ and the one class $`\lambda`$ only. The symbol depends on $`\nu`$ modulo $`F_{\mathfrak P}^{\times 2}(1 + \mathfrak P^{13})`$, as $`1 + \mathfrak P^{13}`$ ($`13 = 2 \cdot 6 + 1`$) consists of squares, and $`v_{\mathfrak P}(\nu) = v_w(\xi - u^2) \le 4`$ below, as $`N(\rho + u) = u^2 - \xi`$. So $`u`$ modulo $`w^9`$ fixes $`f(\nu)`$, and the condition that $`\xi - u^2`$ is a square. It is a finite check. The script enumerates the 16,384 classes of $`u \in \mathcal O/w^{14}`$ (more than needed), keeps those with $`\xi - u^2`$ a square (2,816; $`v_w(\xi - u^2) \le 4`$ at all of them), and finds

| $`u`$ | classes | $`f(\nu)`$ |
|---|---|---|
| nonunit | 2,048 | 0 at all |
| unit | 768 | 1 at all |

(`nu` in the script, with $`N(z_0) = -3`$ in place of $`-d`$: $`d/3`$ is a square $`t^2`$ of $`\mathbb Q_2`$ and $`(\nu, t)_{F_{\mathfrak P}} = (\xi, t)_{L_w} = (N\xi, t)_{\mathbb Q_2} = 1`$; the class of $`\xi`$ is any representative, as $`\xi \mapsto \xi t^2`$ maps $`u \mapsto ut`$, $`\nu \mapsto t^2\nu`$.) So $`b_2 = [v_w(\mathrm{Tr}(\alpha\nu) + 2\eta') \text{ odd}]`$ exactly when $`u`$ is a nonunit, and is off by 1 for a unit $`u`$: that is why $`u`$ must be a nonunit. A unit $`u`$ has $`v`$ a nonunit, as $`\xi`$ is a unit and the residue field is $`\mathbb F_2`$. This is the last part of part 6. $`\square`$

## The check

[inert_local2.py](../laws/inert_local2.py) uses the machinery of [inert_262.py](../laws/inert_262.py). For each set $`T`$ it runs `ellrank` at the first twists of the two classes $`x = 0`$ and $`x = e_2`$, fits $`M_c`$ there (unique at all sets) and takes $`b_2 = M_{e_2}(i, j) + M_0(i, j)`$.

| step | what it checks | control (fails) |
|---|---|---|
| `S_4` | $`R_\Gamma`$ of Step 5(e) is a 2-cocycle on $`V \rtimes S_3`$ and no coboundary, nor is $`R_\Gamma + \mathrm{sgn} \cup \mathrm{sgn}`$, for both $`\Omega`$ | its two terms alone, and $`c^* = \xi`$, are no cocycles |
| `nu` | in $`L_w = \mathbb Q_2(\sqrt[3]{2})`$, at the 2,816 classes $`u \bmod w^{14}`$ with $`\xi - u^2`$ a square: $`f(\nu) = [u \text{ a unit}]`$ (2,048 nonunits, 768 units) | |
| `local` | at each $`d`$: 2 has $`e = 3`$ in $`L`$, $`-d \equiv 5 \pmod 8`$; at 200 random $`x`$, $`(-d, x)_{L_w} = (-1)^{v_w(x)} = (-d, Nx)_{\mathbb Q_2}`$ | $`(-1, x)_{L_w}`$ against $`(-1)^{v_w}`$; $`(a, x)_{L_w}`$ against $`(Na, Nx)`$ at random $`a \in L`$ |
| `classes` | at each $`d`$: 32 classes of $`L_w^\times/\square`$, 4 of square norm with discriminant valuations 0, 2, 6, 6; the image of $`E(\mathbb Q_2)/2`$ is the class of valuation 2; no nonsquare unramified $`x`$ of square norm | 173 to 234 of 3,000 random $`x \in L`$ are nonsquare and unramified (none of square norm) |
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

The $`\alpha`$ found depends on the basis of $`F(S, 2)`$ that `bnfinit` returns, which can differ between machines, and with it the symbols $`N_p`$ and the fitted $`b_2`$ of types B1 and B2. A rerun on another machine gave $`b_2 = 1`$ at 161 and 204 bases in place of 160 and 214, the parity right at 157 and 180 in place of 158 and 170, and the three Hilbert-symbol controls failing at 20 / 20 / 26, 45 / 45 / 59 and 148 / 148 / 142 entries. The formulas held at all 522, 318 and 384 bases in both runs, so they were tested at two choices of $`\alpha`$.

## What the proof rests on

- Theorem A and B of (262) and its Step 2 and 3, with H1 to H6; the cochain-level locality of $`\Phi_v`$ and the independence of the representatives (Step 2 above) are the only new uses of them.
- The Weil pairing definition of the Cassels–Tate pairing (PS, §12.2, with Proposition 34), as in (262).
- Step 5 of (255) for $`b = \mathrm{Cor}\, b'_L`$ with arbitrary representatives.
- Local class field theory, used without a reference, as in (256) and (259): the cup product of two Kummer characters of $`\mathbb Q_2`$ is the Hilbert symbol, and for the unramified quadratic extension the symbol with $`-d`$ is $`(-1)^{v}`$; the transfer is the inclusion; $`\mathrm{rec}`$ commutes with norms. Hilbert reciprocity for a class of $`H^2(\mathbb Q, \mathbb F_2)`$ (Step 6).
- Finite computations: $`R_\Gamma`$ on $`S_4`$ (Step 5(e)); the relation words at $`d`$ and the classes $`x`$ of $`L(S_0, 2)`$ (Step 6); the table of Step 7; the classes of $`L_w^\times/\square`$ and the line of the image at 2 (Step 1).
- Lean, over $`\Gamma = V \rtimes \mathrm{Aut}(V)`$ with both $`\Omega`$ of order 3: $`R_\Gamma`$ is a 2-cocycle, no coboundary, nor is $`R_\Gamma + \mathrm{sgn} \cup \mathrm{sgn}`$, and its two terms alone and $`c^* = \xi`$ are no cocycles, in [InertLocal2S4.lean](../lean/ThetaLaws/Ternary/InertLocal2S4.lean); the relation word of Step 6 is trivial at every pair $`(\gamma_\varphi, \gamma_t)`$ with $`\gamma_t`$ of order 4 for $`d = 11, 19, 43, 67, 163`$, is not at 12 of the 24 pairs of order 2 per $`\Omega`$, and $`R_\Gamma(\gamma, \gamma) = 0`$ at the 6 elements $`\gamma`$ of order 2 over a transposition, in [InertLocal2Words.lean](../lean/ThetaLaws/Ternary/InertLocal2Words.lean). Not in Lean: the classes $`x`$ of $`L(S_0, 2)`$, the table of Step 7 and the local fields.
- The word of Step 6 at every $`d \equiv 3 \pmod 8`$, in [InertLocal2Mod8.lean](../lean/ThetaLaws/Ternary/InertLocal2Mod8.lean): each lift $`\hat t`$ over a transposition has $`\hat t^8 = 1`$ for both $`\Omega`$, and $`\gamma_t^8 = 1`$, so $`\gamma_t^d`$ and $`\hat t^d`$ depend on $`d \bmod 8`$. The 48 pairs and the word are those of $`d = 3`$, which gives the 24 trivial words at order 4 and 12 nontrivial of 24 at order 2 per $`\Omega`$ at every such $`d`$. The modulus 8 is needed: at $`d = 5, 7`$ the word is nontrivial at all 24 pairs of order 4.
- The existence of $`\alpha`$ for a basis of each plane with $`\xi`$ trivial at 2: [inert-h6.md](inert-h6.md).
- Data: the fitted $`b_2`$ from `ellrank`, which the formulas are compared with.
- Not done: $`A`$ and $`b_1`$ from local data; why the stored $`\alpha`$ of type A always has $`v_{\mathfrak P}(\alpha)`$ even (in types B1 and B2 it is even for every $`\alpha`$, as $`v_{\mathfrak P}(\alpha) = v_w(N\alpha)`$ and $`N\alpha`$ has even valuation).
