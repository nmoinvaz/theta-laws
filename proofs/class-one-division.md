# Proof: the division values on Gross's curves, law (187)

The statement is on [inert-2.md](../docs/inert-2.md#division-values), and the notation is on [notation.md](../docs/notation.md). The proof is that of (160) on [sqrt-2.md](sqrt-2.md#law-160), applied to the product over all three 2-torsion points, so it needs nothing on how $`\lambda`$ acts on $`E[2]`$.

Let $`d \in \{7, 11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, and $`E = A(d)`$ with minimal model $`y^2 + a_1xy + a_3y = x^3 + \cdots`$ and $`\Delta = -d^3`$. Let $`\wp`$ be the Weierstrass function of its period lattice $`\Omega\,\mathcal O_K`$, so $`\wp = x + b_2/12`$, $`\wp' = 2y + a_1x + a_3`$ and $`\wp'^2 = 4f(\wp)`$ with $`f(X) = \prod_e (X - e)`$ monic. On the model $`Y^2 = f(X)`$, $`X = \wp`$, $`Y = \wp'/2`$, the invariant differential is $`dz`$, as Step 1 of (160) needs. Let $`\lambda = (a + c\sqrt{-d})/2`$ be primitive of odd squarefree norm $`n`$ prime to $`d`$, with $`(2a/d) = 1`$, $`m = (n - 1)/2`$, $`H`$ a half of $`E[\lambda] \setminus 0`$, $`B(X) = \prod_{P \in H} (X - \wp(P))`$ and $`R_e = \prod_P (\wp(P) - e)`$. The claim is $`\lambda^3 \prod_P \wp'(P)^2 = (d \cdot ac/n)\, (d\sqrt{-d})^m`$.

**Step 1, the fourth power.** $`\lambda`$ is prime to 2, so it permutes the three points $`T_e`$: $`\lambda T_e = T_{\sigma(e)}`$. Step 1 of (160) at each $`e`$ gives $`B(e)^4 = f'(e)^{2m+1}/(f'(\sigma e)\, \lambda^4)`$, and over the three $`e`$ the factors $`f'(\sigma e)`$ cancel one $`f'(e)`$ each. As $`\prod_P \wp'(P)^2 = 4^m \prod_e R_e`$, $`\prod_e B(e) = (-1)^m \prod_e R_e`$ and $`\prod_e f'(e) = -\mathrm{disc} f = -\Delta/16`$,

```math
\Bigl(\lambda^3 \prod_P \wp'(P)^2\Bigr)^4 = 4^{4m} \Bigl(\frac{\Delta}{16}\Bigr)^{2m} = \Delta^{2m}.
```

**Step 2, the field.** $`\wp`$ and $`\wp'^2 = 4x^3 + b_2x^2 + 2b_4x + b_6`$ are defined over $`\mathbb Q`$, and $`\mathrm{Gal}(\bar K/K)`$ permutes $`(E[\lambda] \setminus 0)/\pm`$, so the product lies in $`K`$. With $`\sqrt\Delta = d\sqrt{-d} \in K`$ and $`\pm 1`$ the only fourth roots of unity in $`K`$, $`\lambda^3 \prod_P \wp'(P)^2 = s\, (d\sqrt{-d})^m`$ with $`s = \pm 1`$.

**Step 3, a prime $`\lambda`$.** Let $`n = p`$ be prime. $`E`$ has good reduction at $`p`$, and its Grössencharakter is $`\psi((\alpha)) = (2a/d)\, \alpha`$ ([Gross](https://link.springer.com/book/10.1007/BFb0096754)), so $`\psi((\lambda)) = \lambda`$. By Deuring, $`[\lambda](t) \equiv t^p \pmod p`$ in the parameter $`t = -x/y`$ of the minimal model, and as in Step 3 of (160), $`t(P_0)^{p-1} = -\lambda\,(1 + \delta)`$ with $`\delta \in \mathfrak P`$. As $`\wp' = -2t^{-3}(1 + O(t))`$, $`\prod_P \wp'(P)^2 \equiv 4^m (m!)^{-6}\, t(P_0)^{-3(p-1)}`$, and

```math
\lambda^3 \prod_P \wp'(P)^2 \equiv -\frac{2^{p-1}}{(m!)^6} \equiv (-1)^m \pmod{\mathfrak P},
```

by Wilson's $`(m!)^2 \equiv (-1)^{m+1}`$. Let $`b \equiv \sqrt{-d} \pmod\lambda`$, so $`b \equiv -a/c`$. Then $`(d\sqrt{-d})^m \equiv (db/p)`$, and $`s = (-1)^m (db/p) = (d/p)\,(-b/p) = (d \cdot ac/p)`$.

**Step 4, composite $`n`$.** Let $`\lambda = \lambda_1\lambda'`$ as in Step 4 of (160). There $`\wp(P_1 + P') \equiv \wp(P')`$ modulo $`\mathfrak P_1`$, so $`\wp'(P_1 + P')^2 = 4f(\wp(P_1 + P')) \equiv \wp'(P')^2`$. The product over $`E[\lambda']`$ is a unit at $`\lambda_1`$, as $`P'`$ meets no $`T_e`$ modulo $`\mathfrak P_1`$, and so is $`d\sqrt{-d}`$, as $`n`$ is prime to $`d`$. With $`m - m_1 - m' = (p_1 - 1)(n' - 1)/2`$, as in (186), $`s(\lambda) = s(\lambda_1)\, s(\lambda')`$, and by induction $`s = (d \cdot ac/n)`$, the Jacobi symbol. ∎

For $`-\lambda`$, $`\psi((-\lambda)) = \lambda`$ and the sign changes: $`\lambda^3 \prod_P \wp'(P)^2 = (2a/d)\, (d \cdot ac/n)\, (d\sqrt{-d})^m`$ for either sign.

**The closed form.** $`(d/n) = \chi_{-4}(n)`$, as $`-d`$ is a square mod $`n`$. At $`a = 2x`$, $`c = 2y`$, $`n = x^2 + dy^2`$ and $`(x/d) = (2a/d) = 1`$; Step 5 of (186) carries over to every $`d \equiv 3 \pmod 4`$: at $`y`$ odd and $`x = 2^k x'`$, $`(x'/n) = (x'/d) = (2/d)^k`$, and $`(2/n)(2/d)`$ is $`-1`$ at $`x \equiv 2`$ and $`1`$ at $`x \equiv 0 \pmod 4`$. So $`(xy/n) = \chi_{-4}(x + y)`$, and $`s = \chi_{-4}(n)\, \chi_{-4}(x + y) = \chi_{-4}(x - y)`$. At $`a`$, $`c`$ odd, $`d \equiv 3 \pmod 8`$ and $`(a/d) = (2/d) = -1`$. From $`n \equiv d t_1^2 \pmod a`$ with $`t_1 = c(a + 1)/2`$, $`(a/n) = (-1)^{[a \equiv n \equiv 3]} (d/\lvert a \rvert) = (-1)^{[a \equiv n \equiv 3]}\, \chi_{-4}(a)\, (a/d)`$, and from $`n \equiv t_2^2 \pmod c`$ with $`t_2 = a(c + 1)/2`$, $`(c/n) = (-1)^{[c \equiv n \equiv 3]}`$, all mod 4. So $`s = -\chi_{-4}(a)`$ at $`n \equiv 1`$ and $`\chi_{-4}(c)`$ at $`n \equiv 3 \pmod 4`$.

At $`d = 7`$, 2 splits, $`\lambda`$ fixes each $`T_e`$, and (187) is the product of the three lines of (186): on (186)'s model $`y = 4\wp'`$, and $`s = \chi_{-4}(x - y) = \chi_{-4}(n)\, \chi_{-4}(x + y)`$.

[cm_division.py](../laws/cm_division.py) checks (187) at all 4,832 pairs $`(n, \lambda)`$ below 3,000 over the six fields, 1,258 prime $`n`$ and 541 composite; $`a_p = a\, (2a/d)`$ at the split primes below 20,000; and the closed form at 22,582 coprime $`(a, c)`$. Each control fails: $`\bar\lambda`$ for $`\lambda`$, $`s = 1`$, $`a_p = -a\, (2a/d)`$, and $`(2a/d) = -1`$ in the closed form.

[ClassOne/Law187.lean](../lean/ThetaLaws/ClassOne/Law187.lean) proves the closed form at every $`d \equiv 3 \pmod 4`$, the case of $`a`$, $`c`$ odd at $`d \equiv 3 \pmod 8`$, with the laws of the Jacobi symbol as hypotheses. The formal group, Deuring's theorem and the Grössencharakter are cited.
