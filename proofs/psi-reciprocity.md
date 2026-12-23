# Proof: quadratic reciprocity for the Frobenius generators, law (232)

The statement is on [several-primes.md](../docs/several-primes.md#two-primes), and the notation is on [notation.md](../docs/notation.md). The proof is Hilbert's reciprocity law, which turns (232) into an identity between two bimultiplicative forms at 2, and a finite check of that identity.

Let $`d \in \{7, 11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, and $`E = A(d)`$, whose Grössencharakter is $`\psi((\alpha)) = (2a/d)\, \alpha`$ for $`\alpha = (a + c\sqrt{-d})/2`$ prime to $`2d`$ ([Gross](https://link.springer.com/book/10.1007/BFb0096754)). For a split prime $`p \gt 3`$, $`\psi(\mathfrak p)`$ is the generator of $`\mathfrak p`$ with $`(2a/d) = 1`$. As $`\alpha \equiv a/2 \pmod{\sqrt{-d}}`$ and $`(4/d) = 1`$, $`(2a/d) = (\alpha/\sqrt{-d})`$, so $`\psi(\mathfrak p)`$ is a square mod $`\sqrt{-d}`$.

**Step 1, the global step.** Let $`\alpha = \psi(\mathfrak p)`$ and $`\beta = \psi(\mathfrak q)`$ for split primes $`p \ne q`$. Write $`(x, y)_v`$ for the quadratic Hilbert symbol of $`K_v`$. At an odd place $`v`$ where $`x`$ is a unit and $`y`$ a uniformizer, $`(x, y)_v = (x/v)`$. At an odd place where both are units it is 1. $`K`$ has no real place. So $`\prod_v (\alpha, \beta)_v = 1`$ gives

```math
\Bigl(\frac{\alpha}{\mathfrak q}\Bigr) \Bigl(\frac{\beta}{\mathfrak p}\Bigr) = H(\alpha, \beta), \qquad H(x, y) = \prod_{v \mid 2} (x, y)_v.
```

The same for $`(\sqrt{-d}, \alpha)`$ has two odd places. At $`\mathfrak p`$ the symbol is $`(\sqrt{-d}/\mathfrak p)`$. At $`(\sqrt{-d})`$ it is $`(\alpha/\sqrt{-d}) = 1`$. So

```math
\Bigl(\frac{\sqrt{-d}}{\mathfrak p}\Bigr) = S(\alpha), \qquad S(x) = \prod_{v \mid 2} (\sqrt{-d}, x)_v.
```

With $`p = N\alpha`$, $`(-1)^{(p-1)(q-1)/4} = (N\alpha, N\beta)_{\mathbb Q_2}`$, and $`\chi(x) = (Nx - 1)/2 \bmod 2`$, (232) becomes

```math
H(\alpha, \beta) = (N\alpha, N\beta)_{\mathbb Q_2}\, S(\alpha)^{\chi(\beta)}\, S(\beta)^{\chi(\alpha)}.
```

**Step 2, the forms.** Let $`V = (\mathcal O_K \otimes \mathbb Z_2)^\times/\text{squares}`$. Each factor above depends only on the classes of $`\alpha`$ and $`\beta`$ in $`V`$, and each is multiplicative in each argument. $`H`$ and $`(N\cdot, N\cdot)_{\mathbb Q_2}`$ are Hilbert symbols. $`S`$ is a character, and $`\chi`$ is $`\chi_{-4} \circ N`$, a character to $`\mathbb Z/2`$, so $`S(\alpha)^{\chi(\beta)}`$ is multiplicative in both. So the ratio $`D`$ of the two sides is a bimultiplicative map $`V \times V \to \{\pm 1\}`$, and (232) at $`(p, q)`$ says $`D = 1`$ at the classes of $`\psi(\mathfrak p)`$ and $`\psi(\mathfrak q)`$.

**Step 3, the classes.** A unit $`\equiv 1 \pmod 8`$ is a square, so the class of $`\alpha`$ depends on $`\alpha \bmod 8`$. At $`d = 7`$, 2 splits, $`z_7 \equiv 3`$ and $`6 \pmod 8`$ in the two embeddings, and $`V = ((\mathbb Z/8)^\times)^2`$ has 16 classes. Where 2 is inert, $`K_2 = \mathbb Q_2(\sqrt 5)`$ is unramified. Its units are $`\mu_3 \times (1 + 2\mathcal O)`$, the squares of $`1 + 2\mathcal O`$ are $`1`$ and $`5 \pmod 8`$, and $`V`$ has 8 classes. $`\alpha^3`$ has the class of $`\alpha`$ and lies in $`1 + 2\mathcal O`$.

**Step 4, the check.** [psi_reciprocity.py](../laws/psi_reciprocity.py) takes every split prime below 1,000. At each field the generators $`\psi(\mathfrak p)`$ fall in every class of $`V`$, each at two primes or more. (232) holds at every ordered pair of distinct primes: 6,320, 6,642, 6,806, 6,972, 7,832 and 4,970 pairs. So $`D = 1`$ at every pair of classes, which is all of $`V \times V`$, and (232) holds at every pair of split primes. ∎

**Lemma, the normalized generators.** Let $`\mathfrak n`$ be prime to $`2d`$ with $`N\mathfrak n \equiv 3 \pmod 4`$, and $`\pi^*_{\mathfrak n}`$ its generator normalized as in (230): $`u \equiv 1 \pmod 4`$ at $`d = 7`$; where 2 is inert, $`v \equiv 1 \pmod 4`$, or $`u \equiv 1 \pmod 4`$ where $`v`$ is even. Then $`\pi^*_{\mathfrak n} = (\sqrt{-d}/\mathfrak n)\, \psi(\mathfrak n)`$, with $`\psi(\mathfrak n)`$ the generator that is a square mod $`\sqrt{-d}`$.

*Proof.* With $`\alpha = \pi^*_{\mathfrak n}`$, Step 1 for $`(\sqrt{-d}, \alpha)`$ gives $`(\alpha/\sqrt{-d}) = (\sqrt{-d}/\mathfrak n)\, S(\alpha)`$, with the Jacobi symbol over the primes of $`\mathfrak n`$. $`S`$ depends only on $`\alpha \bmod 8`$, by Step 3. [psi_reciprocity.py](../laws/psi_reciprocity.py) lists the classes mod 8 of normalized elements of norm $`\equiv 3 \pmod 4`$: 4 at $`d = 7`$ and 12 at each field where 2 is inert. It finds a prime $`p \equiv 3 \pmod 4`$ below 1,000 with $`\pi^*_{\mathfrak p}`$ in each, where $`(\pi^*_{\mathfrak p}/\sqrt{-d}) = (\sqrt{-d}/\mathfrak p)`$, so $`S = 1`$ on every such class. So $`(\alpha/\sqrt{-d}) = (\sqrt{-d}/\mathfrak n)`$, and $`\alpha = (\alpha/\sqrt{-d})\, \psi(\mathfrak n)`$. ∎

At primes $`\equiv 1 \pmod 4`$ the two agree at $`d = 7`$ but not where 2 is inert: there they agree at 123 of the 188 primes below 1,000. So the normalization of (230) is not multiplicative, while $`(\sqrt{-d}/\mathfrak n)\, \psi(\mathfrak n)`$ is, and the product of the normalized generators fails in (231).

The general law in imaginary quadratic fields, for elements $`\equiv 1 \pmod 4`$, is classical; [arXiv 1711.10557](https://arxiv.org/pdf/1711.10557) quotes it from [Lemmermeyer](https://doi.org/10.1007/978-3-662-12893-0). (232) is its form for the generators that $`E`$ fixes, which are normalized at $`\sqrt{-d}`$ rather than at 2, so the 2-adic factors become the symbols of $`\sqrt{-d}`$.

## Lean

- Step 3 is proved in core Lean at every precision ([PsiClasses.lean](../lean/ThetaLaws/PsiClasses.lean)): a unit $`\equiv 1 \pmod 8`$ is a square mod $`2^N`$ for every $`N`$ in $`\mathbb Z_2`$ and in $`\mathbb Z_2[\omega]`$, $`\omega = (1 + \sqrt 5)/2`$, by a Hensel step that holds in any commutative ring. For units $`x, y`$, $`xy`$ is a square exactly when its residue mod 8 is a square residue. $`V`$ has 4 classes at $`\mathbb Z_2`$, so 16 at $`d = 7`$, and 8 where 2 is inert: of the 48 residues of units mod 8 in $`\mathbb Z[\omega]`$, 6 are squares, and 8 residues are pairwise inequivalent and cover.
- Steps 1, 2 and 4 are proved from named hypotheses in core Lean ([PsiReciprocity.lean](../lean/ThetaLaws/PsiReciprocity.lean)), mod 2. Step 1: from the product formula and the local values at odd places, $`\prod_{v \mid 2} (\alpha, \beta)_v = (\alpha/\mathfrak q)(\beta/\mathfrak p)`$ and $`\prod_{v \mid 2} (\sqrt{-d}, \alpha)_v = (\sqrt{-d}/\mathfrak p)`$, so (232) is equivalent to $`H(\alpha, \beta) = (N\alpha, N\beta)_{\mathbb Q_2}\, S(\alpha)^{\chi(\beta)} S(\beta)^{\chi(\alpha)}`$. Step 2: bimultiplicative symbols and characters give a bimultiplicative ratio $`D`$ that takes the same value at $`x`$ and $`y`$ when $`xy`$ is a square. Step 4: if every class of $`V`$ holds a checked pair, (232) holds at every pair of distinct split primes. The covering by the 16 and 8 classes is the one of PsiClasses.lean. The product formula, the local values, the bimultiplicativity of the symbols and the check of [psi_reciprocity.py](../laws/psi_reciprocity.py) are hypotheses.
