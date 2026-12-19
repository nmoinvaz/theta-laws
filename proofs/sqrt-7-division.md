# Proof: the division values over Q(√−7), law (186)

The statement is on [sqrt-7.md](../docs/sqrt-7.md#division-values), and the notation is on [notation.md](../docs/notation.md). The proof is that of (160) on [sqrt-2.md](sqrt-2.md#law-160), over $`\mathcal O_K = \mathbb Z[\theta]`$, $`\theta = (1 + \sqrt{-7})/2`$, at all three 2-torsion points.

Let $`E: y^2 = f(x)`$ with $`f(X) = X^3 - 35X - 98 = (X - 7)(X^2 + 7X + 14)`$. Its 2-torsion points are $`T_e = (e, 0)`$ for $`e = 7`$, $`\sqrt{-7}\,\theta = (-7 + \sqrt{-7})/2`$ and its conjugate $`\bar e`$. Let $`\lambda = x + y\sqrt{-7}`$ be primitive of odd squarefree norm $`n`$ with $`(x/7) = 1`$, $`m = (n - 1)/2`$, $`H`$ a half of $`E[\lambda] \setminus 0`$, $`B(X) = \prod_{P \in H} (X - x(P))`$ and $`R_e = \prod_P (x(P) - e) = (-1)^m B(e)`$. Let $`c_7 = 4\sqrt{-7}`$, $`c_e = \bar\theta^2\sqrt{-7}`$ and $`c_{\bar e} = \theta^2\sqrt{-7}`$. The claim is $`\lambda R_e = \chi_{-4}(x + y)\, c_e^m`$ at each $`e`$.

**Step 1, the fourth power.** Step 1 of (160) holds on any $`y^2 = f(x)`$: if $`\lambda T_e = T_{e'}`$, then $`B(e)^4 = f'(e)^{2m+1}/(f'(e')\, \lambda^4)`$. Here $`\lambda = (x - y) + 2y\theta`$ with $`x - y`$ odd, so $`\lambda \equiv 1`$ modulo $`\theta`$ and $`\bar\theta`$, the two primes over 2. As $`E[2] = E[\theta] \oplus E[\bar\theta]`$ with each factor $`\mathcal O_K/(\theta) = \mathbb F_2`$, $`\lambda`$ fixes $`E[2]`$ pointwise, $`e' = e`$, and

```math
(\lambda R_e)^4 = f'(e)^{2m}, \qquad f'(7) = 112 = -(4\sqrt{-7})^2, \qquad f'(e) = 3e^2 - 35 = 7 - 21\theta = -7\bar\theta^4 = (\bar\theta^2\sqrt{-7})^2.
```

So $`(\lambda R_e)^4 = c_e^{4m}`$ at all three $`e`$, $`f'(\bar e)`$ being the conjugate of $`f'(e)`$.

**Step 2, the field.** $`\mathrm{Gal}(\bar K/K)`$ permutes $`(E[\lambda] \setminus 0)/\pm`$ and fixes $`e`$, so $`R_e \in K`$. The fourth roots of unity in $`K`$ are $`\pm 1`$, so $`\lambda R_e = s_e\, c_e^m`$ with $`s_e = \pm 1`$.

**Step 3, a prime $`\lambda`$.** Let $`n = p`$ be prime. $`E`$ is 49a1: $`c_4`$ and $`c_6`$ are $`2^4`$ and $`2^6`$ times those of $`y^2 + xy = x^3 - x^2 - 2x - 1`$. Its Grössencharakter is $`\psi((\alpha)) = (a/7)\, \alpha`$ for $`\alpha = (a + b\sqrt{-7})/2`$, as on [sqrt-7.md](../docs/sqrt-7.md), so $`\psi((\lambda)) = (2x/7)\, \lambda = \lambda`$. By Deuring the Frobenius at $`(\lambda)`$ is $`[\lambda]`$, so in the parameter $`t = -x/y`$ over $`\mathbb Z_p`$, $`[\lambda](t) = \lambda t + \cdots \equiv t^p \pmod p`$. As in Step 3 of (160), $`t(P_0)^{p-1} = -\lambda\,(1 + \delta)`$ with $`\delta`$ in the prime $`\mathfrak P`$ above $`\lambda`$, and

```math
\lambda \prod_P x(P) \equiv -\frac{1}{(m!)^2} \equiv (-1)^m \pmod{\mathfrak P}.
```

Each $`x(P)`$ has a pole at $`\mathfrak P`$, so $`R_e/\prod_P x(P) = \prod_P (1 - e/x(P)) \equiv 1`$, and $`\lambda R_e \equiv (-1)^m`$ at each $`e`$. Let $`b \equiv \sqrt{-7} \pmod\lambda`$. Then $`c_7^m \equiv 2^{p-1} b^m \equiv (b/p)`$ and $`c_e^m \equiv \bar\theta^{p-1} b^m \equiv (b/p)`$, as $`\bar\theta`$ is a unit mod $`\lambda`$. So $`s_e = (-1)^m (b/p) = (-b/p)`$ at all three $`e`$.

**Step 4, composite $`n`$.** Let $`\lambda = \lambda_1 \lambda'`$ with $`\lambda_1`$ prime of norm $`p_1`$, both $`\equiv \square \pmod{\sqrt{-7}}`$, so $`E[\lambda] = E[\lambda_1] \oplus E[\lambda']`$. As in Step 4 of (160), the classes of $`H`$ are those of $`E[\lambda_1]`$, those of $`E[\lambda']`$, and $`\pm(P_1 + P')`$, with $`x(P_1 + P') - e \equiv x(P') - e`$ modulo $`\mathfrak P_1`$. $`R'_e`$ and $`c_e`$ are units at $`\lambda_1`$, of norms prime to $`p_1`$, so

```math
s_e(\lambda)\, c_e^m = \lambda R_e \equiv (\lambda_1 R_{e,1})(\lambda' R'_e)\, R_e'^{\,p_1 - 1} \equiv s_e(\lambda_1)\, s_e(\lambda')\, c_e^{m_1 + m'} \pmod{\lambda_1},
```

and $`m - m_1 - m' = (p_1 - 1)(n' - 1)/2`$ gives $`c_e^{m - m_1 - m'} \equiv 1`$. So $`s_e(\lambda) = s_e(\lambda_1)\, s_e(\lambda')`$, and by induction $`s_e = (-b/n)`$, the Jacobi symbol, with $`b \equiv \sqrt{-7} \equiv -x/y \pmod n`$. That is $`s_e = (xy/n)`$.

**Step 5, the closed form.** At $`(x/7) = 1`$, $`(xy/n) = \chi_{-4}(x + y)`$. At $`y`$ even, $`n \equiv 1 \pmod 4`$: $`(x/n) = (7y^2/|x|) = (7/|x|) = (|x|/7)\, \chi_{-4}(|x|) = \chi_{-4}(x)`$, and with $`y = 2^k y'`$, $`(y'/n) = (x^2/|y'|) = 1`$ and $`(2/n) = -1`$ exactly at $`y \equiv 2 \pmod 4`$, where $`n \equiv 5 \pmod 8`$. At $`y`$ odd, $`n \equiv 3 \pmod 4`$: $`(y/n) = \chi_{-4}(y)`$, and with $`x = 2^k x'`$, $`(x'/n) = (|x'|/7)\, \mathrm{sign}(x') = (x'/7) = 1`$ and $`(2/n) = -1`$ exactly at $`x \equiv 2 \pmod 4`$, where $`n \equiv 3 \pmod 8`$. ∎

For $`-\lambda`$, $`\psi((-\lambda)) = \lambda`$, and the sign is $`-(xy/n)`$: $`\lambda R_e = (x/7)\, (xy/n)\, c_e^m`$ for either sign of $`\lambda`$.

[sqrt7_division.py](../laws/sqrt7_division.py) checks the three products at all 1,024 pairs $`(n, \lambda)`$ below 5,000, primes and composite, with $`(n, \lambda)`$ and $`(n, \bar\lambda)`$ both counted; $`\psi((\lambda)) = \lambda`$ as $`a_p = 2x`$ at the 1,126 split primes below 20,000; and Step 5 at 16,050 coprime $`(x, y)`$. Each control fails: $`\bar\lambda`$ for $`\lambda`$, no $`\chi_{-4}(x + y)`$, $`\theta^2`$ for $`\bar\theta^2`$, $`-2x`$ for $`a_p`$, and $`(x/7) = -1`$ in Step 5.

[Sqrt7/Law186.lean](../lean/ThetaLaws/Sqrt7/Law186.lean) proves Step 5 at every $`x \equiv 1, 2, 4 \pmod 7`$ and $`y \ne 0`$ with $`\gcd(x, y) = 1`$ and $`n`$ odd, with the laws of the Jacobi symbol as hypotheses. The formal group, Deuring's theorem and the Grössencharakter are cited.
