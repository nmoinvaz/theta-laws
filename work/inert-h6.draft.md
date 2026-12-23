# Proof: the norm equation of (256), (259) and (262) at every set of primes (H6)

The finite steps are in [inert_h6.py](../laws/inert_h6.py), output in [inert_h6.txt](../results/inert_h6.txt). Notation of [inert-255.md](inert-255.md), [inert-259.md](inert-259.md) and [inert-262.md](inert-262.md). PS is Poonen and Stoll, [arXiv:math/9911267](https://arxiv.org/abs/math/9911267). MR is Mazur and Rubin, [arXiv:0904.3709](https://arxiv.org/abs/0904.3709).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`K = \mathbb Q(\sqrt{-d})`$, $`L = \mathbb Q(E[2])`$, $`V = E[2]`$, $`T`$ a finite set of odd primes inert in $`K`$, $`S = \{2, d\} \cup T`$, and $`H^1(G_S, V) = L(S, 2)_{N = \square}`$ the classes of $`L(S, 2)`$ with square norm. For $`\xi \in L(S, 2)`$ let $`F_\xi = L(\sqrt\xi)`$. The families are those of (255) ($`T = \emptyset`$), (256), (259) and (262), with $`D`$ a nonsquare unit at $`d`$ for $`k = |T|`$ even and a square for $`k`$ odd, and $`G_T = \mathrm{Sel}_2(E^{(D)})`$, one group for the whole family.

**H6.** For every plane of $`G_T`$ there is a basis $`(\xi, \xi')`$ and $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ in $`L^\times / L^{\times 2}`$.

## Statement

**Theorem.** Let $`T`$ be any finite set of odd primes inert in $`K`$, $`D`$ in its family, and $`\xi, \xi' \in G_T`$.

1. For any $`\xi, \xi' \in H^1(G_S, V)`$ there is $`\alpha \in F_\xi(S, 2)`$ with $`N_{F_\xi/L}(\alpha) \equiv \xi'`$ exactly where the Hilbert symbols $`(\xi, \xi')_w`$ are 1 at the places $`w`$ of $`L`$ over $`2`$, $`d`$, $`T`$ and $`\infty`$.
2. For $`\xi, \xi' \in G_T`$ the symbols are 1 at every place but the two over $`d`$. There they are both $`-1`$ if $`\xi`$ and $`\xi'`$ are both nonzero at $`d`$, and both 1 otherwise. So $`\alpha`$ exists exactly where $`\xi`$ and $`\xi'`$ are not both nonzero at $`d`$, that is, not both of odd valuation at the unramified prime of degree 1 of $`L`$ over $`d`$.
3. Every plane of $`G_T`$ has a basis $`(\xi, \xi')`$ with $`\alpha`$. So H6 holds at every $`T`$.

The class group of $`F_\xi`$ plays no part. It decides only whether $`\alpha`$ can be taken among the $`S`$-units of $`F_\xi`$.

**Consequence.** (255), (256), (259) and (262) hold with H6 proved at every set; see the last section.

## Step 1: the sequence

...
