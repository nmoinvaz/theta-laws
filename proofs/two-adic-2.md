# Proofs: the 2-adic laws, part 2

This page continues [two-adic.md](two-adic.md), with its notation, lemmas and sections. The scripts are in [two_adic/](two_adic), and their output is in [proofs_two_adic.txt](../results/proofs_two_adic.txt) and [proofs_two_adic-pushout2.txt](../results/proofs_two_adic-pushout2.txt).

| Law | New status | Rests on |
|---|---|---|
| (82) | proved, citing Fisher, Cassels, Burungale–Flach and Burungale–Tian | Lemma 13, Section 10, [fisher2.py](two_adic/fisher2.py), [pushout2.py](two_adic/pushout2.py) |

## 10. The next power over Q(√−2)

**(82).** Let $`p \equiv 1 \pmod 8`$ be in class B, with $`k = 1`$ and $`u = 1`$. As in Lemma 13 and (81), $`E_D: y^2 = x(x^2 + 4Dx + 2D^2)`$ with $`D = x\lambda`$ a square at $`\nu = \sqrt{-2}`$, $`x = \pm 1`$ and $`T = (0, 0)`$. Write $`\pi`$ for the action of $`\nu`$ on $`E_D`$, whose kernel is $`\langle T \rangle`$.

*Ш.* In class B the matrix of (80) is $`\hat R_0 = \mathrm{diag}(1, 0)`$, so Lemma 13 gives $`\mathrm{Sel}_\pi = \langle -1, \nu \rangle`$, with $`-1`$ the image of $`T`$. In the notation of (81), $`r + m = 1`$. By Cassels the finite part is $`M \times M`$, so either $`r = 1`$ and $`Ш[2^\infty] = 0`$, or $`r = 0`$ and $`Ш[2^\infty] \cong \mathcal O_2/\pi^a`$ with $`a \ge 2`$ even. Where $`L \ne 0, v_2(V_1) = 2 + a/2`$. If $`r = 0`$ then $`L \ne 0`$ by Burungale–Tian, and if $`r = 1`$ then $`L = 0`$ by Burungale–Flach. So $`V_1 \equiv 8 \pmod{16}`$ exactly where $`r = 0`$ and $`a = 2`$.

*Fisher's pairing.* [Fisher](https://arxiv.org/abs/1509.03234), Theorem 2.1, for the isogeny $`\pi`$ of $`E_D`$ to itself: let $`S_m \subset S_1 = \mathrm{Sel}_\pi`$ be the image of $`\mathrm{Sel}_2`$ at $`m = 2`$ and of $`\mathrm{Sel}_{2\pi}`$ at $`m = 3`$. Then $`\Theta_2(\xi, \eta) = \langle \xi_2, \eta \rangle`$ on $`S_2 \times S_2`$, for any lift $`\xi_2 \in \mathrm{Sel}_2`$ of $`\xi`$, has left kernel $`S_3`$ and right kernel containing $`-1`$. $`\Theta_1`$ is alternating on $`S_1`$ and kills $`-1`$, so $`S_2 = S_1`$. By his exact sequences, $`S_3/\langle -1 \rangle`$ is $`\pi^2 Ш[\pi^3] \subset Ш[\pi]`$ when $`r = 0`$, which is 0 exactly where $`a = 2`$. So $`V_1 \equiv 8 \pmod{16}`$ exactly where $`\Theta_2(\nu, \nu) = -1`$.

*The formula.* Fisher, Sections 3, 5 and 7: for $`x \in \mathrm{Sel}_2`$ with covering $`C`$ and $`\eta \in \mathrm{Sel}_\pi`$, $`\langle x, \eta \rangle = \prod_v (f(P_v), \eta)_v`$ with $`P_v \in C(K_v)`$ and $`f`$ a pushout function of $`T`$ on $`C`$. Take $`\xi_1 = \nu`$, and parametrize the conic of $`C_1`$ by $`U + iV = (-1 + i(1 - \nu))(l + im)^2`$. Then

```math
\begin{aligned}
&C_1: r^2 = \nu s^4 + 4Ds^2t^2 - \nu D^2t^4, \quad (s^2 : t^2 : r) = (DW : V : -2D(l^2 + m^2)), \qquad V = (1 - \nu)(l^2 - m^2) - 2lm, \quad W = (1 + \nu)(l^2 - m^2) - 2lm \\
&C_2: DW(l, m) = \xi s^2, \quad V(l, m) = \xi t^2, \qquad x = \nu DW/V, \qquad f = L_A/L_B
\end{aligned}
```

with $`L_A, L_B`$ the tangent planes of the cones $`DW = \xi s^2, V = \xi t^2`$ at points over $`K`$. The $`\xi`$ with $`C_2`$ everywhere locally soluble form a coset of $`\mathrm{Sel}_\pi`$ in $`\langle -1, \nu, \lambda \rangle`$, so $`\xi = \lambda`$ or $`\xi = 1`$ is one.


*The pushout.* Fisher calls $`f \in K(C)`$ a pushout function (§3) if $`\mathrm{div}\, f = 2b`$ with $`b`$ representing the class of $`T`$ in $`\mathrm{Pic}^0(C) \cong E_D`$. Changing $`f`$ by a constant or a square in $`K(C)^\times`$ keeps this, and does not change $`\prod_v (f(P_v), \eta)_v`$, by Hilbert reciprocity. $`L_A/L_B`$ is one, by his §7 on $`C = C_2`$:

- $`C_2 \subset \mathbb P^3`$ is a non-singular quadric intersection, as the binary quartic $`\det(uA + wB)`$ of its pencil has distinct roots (proof of his Theorem 7.2). Here it is $`\xi^2 uw R(u, w)`$ with $`R = -2\nu D^2u^2 - 8Duw + 2\nu w^2`$, of discriminant $`32D^2`$. Its four singular fibres are cones over conics $`\Gamma_i`$, and the cones $`DW = \xi s^2`$ and $`V = \xi t^2`$ are those at $`w = 0`$ and $`u = 0`$.
- Projection from the vertex of the cone over $`\Gamma_i`$ gives $`\mathrm{pr}_i : C_2 \to \Gamma_i`$ of degree 2, with fibre $`a_i`$. The tangent plane $`\ell`$ along the ruling over $`P \in \Gamma_i`$ has $`\mathrm{div}(\ell/l) = 2\,\mathrm{pr}_i^* P - H`$, with $`H`$ the hyperplane section $`l = 0`$, so $`2a_i \sim H`$. The $`\Gamma_i`$ form a torsor under $`E_D[2]`$, and the nonzero points of $`E_D[2]`$ correspond, Galois-equivariantly, to the partitions of the four cones into two pairs, $`a_i - a_j`$ representing the point of the partition that pairs $`\Gamma_i`$ with $`\Gamma_j`$ (§7, first paragraph).
- The partition $`\{\Gamma_A, \Gamma_B\}, \{\Gamma_3, \Gamma_4\}`$ is fixed by Galois, as $`\Gamma_A`$ and $`\Gamma_B`$ are defined over $`K`$. So it is a point of $`E_D(K)`$ of order 2, which is $`T`$: $`x^2 + 4Dx + 2D^2`$ has no root in $`K`$, as $`\sqrt 2 \notin K`$. The other two cones are conjugate over $`K(\sqrt 2)`$.
- His Lemma 7.1, with $`P_1 = A \in \Gamma_A(K)`$ and $`P_2 = B \in \Gamma_B(K)`$, gives that $`L_A L_B`$ is a pushout form: $`\mathrm{div}(L_A L_B/l^2) = 2(a_A + a_B - H)`$, and $`a_A + a_B - H \sim a_A - a_B`$ represents $`T`$.

So $`L_A/L_B = (L_A L_B/l^2)(l/L_B)^2`$ is a pushout function of $`T`$, and $`f(P_v)`$ and $`L_A L_B(P_v)`$ have the same square class. Fisher's §10 states the same test: if $`\mathrm{div}\, f = 2b`$, $`f`$ is not a constant times a square, and the Jacobian has one rational point $`T`$ of order 2, then $`f`$ is a pushout function of $`T`$. His §5, where his binary forms $`f, g`$ are our $`DW, V`$, gives this function on $`C_2`$ as $`f_3 = (\alpha q_1 + \beta q_2 + \gamma s)/\psi^2`$. Its numerator is the tangent plane of the first cone at the point $`(c : d) = (1 : 0)`$ of its conic, and $`\psi^2`$ is a constant times that of the second cone at $`(\theta : \psi) = (1 : 0)`$.

[pushout2.py](two_adic/pushout2.py) checks the quartic, symbolically in $`D`$ and $`\xi`$. It also checks that the Jacobian of $`y^2 = uwR(u, w)`$ has $`j = 8000`$, as $`E_D`$ does, and that $`x^2 - 2`$ is irreducible over $`K`$. Symbolically in $`\beta`$ and at $`x = \pm 1`$, it checks that the cone points of the table below lie on their cones, and that the planes fisher2.py uses are the tangent planes there.

*Only ν counts.* At $`\mathfrak p`$ and $`\bar{\mathfrak p}`$, both $`-1`$ and $`\nu`$ are squares, as $`(\nu/\mathfrak p) = (2/p)_4 = 1`$. At other odd places $`C_2`$ has good reduction, since $`D, \xi`$ are units and the discriminants of $`V, W`$ and their resultant are powers of 2. Where the cone points are primitive, $`L_A`$ and $`L_B`$ reduce to tangent planes, so $`\mathrm{div}\, f = 2\mathcal A_1 - 2\mathcal A_2`$ on the smooth model, and $`f(P_v)`$ is a unit times a square. So $`\Theta_2(\nu, \nu) = (X, \nu)_\nu`$ with $`X = L_AL_B(P_\nu)`$, for $`\xi`$ in the soluble coset. The same with $`\eta = -1`$, the image of $`T`$, gives $`(X, -1)_\nu = 1`$ there.

*The cone points.* $`L = K(\sigma)`$ with $`\sigma^2 = \nu`$, and $`L' = K(\sigma')`$ with $`\sigma'^2 = -\nu`$, are both $`\mathbb Q((-2)^{1/4})`$, of class number 1, and $`\mathfrak p`$ splits in both. $`V`$ is $`1 - \nu`$ times the norm of $`l - \varepsilon m`$ from $`L`$, and $`W`$ is $`1 + \nu`$ times that of $`l - \varepsilon' m`$ from $`L'`$, with $`\varepsilon = (1 + \nu\sigma)/(1 - \nu)`$ and $`\varepsilon' = (1 + \nu\sigma')/(1 + \nu)`$. Let $`\beta, \beta'`$ generate primes over $`\mathfrak p`$ of $`L, L'`$, and $`u' = \sigma'^3 + \sigma'^2 - 1`$, of norm $`-1`$.

| $`\xi`$ | point on $`DW = \xi s^2`$ | point on $`V = \xi t^2`$ |
|---|---|---|
| $`\lambda = N(\beta)`$ | $`(1, x, \nu)`$ | $`(\nu z_0 - z_1, -(1 - \nu)z_1, \nu(1 - \nu))`$, $`z_0 + z_1\sigma = \beta(1 - \sigma)`$ |
| $`1, \lambda = N(\beta')`$ | $`(\nu z_0 - z_1, -(1 + \nu)z_1, \nu\lambda(1 + \nu))`$, $`z_0 + z_1\sigma' = \beta'(1 + \sigma')u'^{[x = -1]}`$ | $`(1, 1, \nu)`$ |

A common odd prime of the coordinates other than $`\mathfrak p`$ would be $`1 - \nu`$ in the first row, and $`1 + \nu`$ in the second. It would divide $`z_0 - z_1`$ or $`z_0 + z_1`$, which is $`z`$ mod the prime $`1 + \sigma`$ or $`1 - \sigma'`$ over it. There $`z \equiv 2\beta`$ or $`2\beta' u'^{[x = -1]}`$, a unit. So the points are primitive away from 2 and $`\mathfrak p`$, and so are the planes, as the conics are smooth there.

*Reciprocity.* $`(\sigma/\mathfrak P) \equiv \sigma^{(p-1)/2} = (-2)^{(p-1)/8} \pmod{\mathfrak P}`$, which is $`-(2/p)_8`$ in class B, where $`p \equiv 9 \pmod{16}`$. The product of $`(\sigma, \beta)_w`$ over the places of $`L`$ is 1, and only $`\mathfrak P`$ and the place $`w`$ over 2 count, so $`(\sigma/\mathfrak P) = (\sigma, \beta)_w`$. The same holds in $`L'`$ with $`\sigma'`$ and $`\beta'`$, as $`\sigma'^4 = -2`$.

So (82) follows from two identities: $`(X, -\nu)_\nu = (\sigma, \beta)_w`$ in the first row and $`(X, \nu)_\nu = (\sigma', \beta')_w`$ in the second. If the second row is the soluble coset, its identity is $`\Theta_2(\nu, \nu) = (\sigma/\mathfrak P)`$. If the first is, $`(X, -1)_\nu = 1`$ turns its identity into the same. Either way $`\Theta_2(\nu, \nu) = -(2/p)_8`$, which is (82). Each side depends only on $`\beta`$ or $`\beta'`$ at $`w`$, and $`(X, \pm\nu)_\nu`$ does not depend on $`P_\nu`$, as $`\pm\nu`$ lies in the local image. fisher2.py checks both identities at every class of $`\beta \in \mathcal O_w^*`$ with $`N(\beta) \equiv 9 \pmod{16}`$, in 2-adic arithmetic with tracked precision. It splits a class until every square class it uses is fixed, and takes one point $`P_\nu`$ for the whole class. Both identities hold at all 32,768 classes in each row, split to precision $`\nu^9`$. ∎

As a check, the script runs both rows at the 595 class B primes below 100,000 at the same $`\mathfrak p`$, with $`\beta, \beta'`$ from bnfisprincipal, and confirms that the cone points are primitive away from 2 and $`\mathfrak p`$. At each prime $`(X, -1)_\nu = 1`$ in exactly one row, as it must be in the soluble one. The other symbol, $`(X, \nu)_\nu`$ in the first row and $`(X, -\nu)_\nu`$ in the second, matches the law in exactly one row at each prime.
