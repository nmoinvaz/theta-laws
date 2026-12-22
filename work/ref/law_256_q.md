# (256) uniform in $`q`$: what the data give

Draft. The finite steps are in [inert_256_q.py](../laws/inert_256_q.py), output in [inert_256_q.txt](../results/inert_256_q.txt). Notation as in [proof_257.md](proof_257.md) and [proof_256.md](proof_256.md).

Let $`d`$ be one of 11, 19, 43, 67, 163, $`q`$ an inert prime with $`P_E \in 2E(\mathbb F_q)`$ (rank 2 by (257)), $`\xi_E`$ the Kummer class of $`P_E`$, $`F = L(\sqrt{\xi_E})`$, and $`\mathrm{Gal}(F/L) = \langle \sigma \rangle`$. $`F`$ does not depend on $`q`$: sextic, class number 1 at all five $`d`$, signature $`[2, 2]`$. $`q = \mathfrak q_1 \mathfrak q_2`$ in $`L`$ with degrees 1 and 2, and both split in $`F`$ because $`\xi_E`$ vanishes at $`q`$: $`q`$ has two primes $`\mathfrak Q_1, \mathfrak Q_1'`$ of degree 1 and two, $`\mathfrak Q, \mathfrak Q'`$, of degree 2 in $`F`$.

## Statement (data, 48 pairs $`(d, q)`$, $`q \le 200`$, all twists with $`m \le 5 \cdot 10^5`$)

There is $`\alpha_q \in F^\times`$ and a prime $`\mathfrak P_p`$ of degree 3 of $`F`$ over each cell prime $`p`$ with

```math
[s(qn) = 2] \equiv \kappa(q) + \sum_{p \mid n} \Bigl[\, \alpha_q \text{ is a nonsquare mod } \mathfrak P_p \Bigr] \pmod 2 ,
```

for every $`D = -qn`$ or $`-4qn`$ of the family, with $`\kappa(q) = [s = 2]`$ at $`n = 1`$. $`\alpha_q`$ is derived from $`(d, q)`$ in three steps, with no use of `ellrank` except the base cases:

1. $`\xi_2`$ is a class of $`G_q = \mathrm{Sel}_2`$ other than $`\xi_E`$ (the local images at 2, $`d`$, $`q`$).
2. $`\alpha \in F(\{2, d, q\}, 2)`$ with $`N_{F/L}(\alpha) \equiv \xi_2 \bmod L^{\times 2}`$ and even valuation at $`\mathfrak Q_1, \mathfrak Q_1'`$. There are 32 such classes at each of the 48 pairs. Their symbol vectors at the cell primes fall in 4 groups, differing by $`(-1/p)`$, $`(2/p)`$ and their product.
3. The group of symbol vectors for which $`\kappa_c`$ is the same in the eight classes of the family (the base cases of [proof_256.md](proof_256.md), Step 7) has one element at each pair. $`\kappa`$ is that value.

The group chosen contains an $`\alpha`$ of least conductor of $`F(\sqrt\alpha)/F`$ among all 32, at all 48 pairs. This is not a rule that picks the group: at $`d = 43`$ the elements of least conductor include two groups.

## Shape: $`B(p, q) + A_q(p)`$

At every pair, $`\alpha_q`$ has odd valuation at exactly one of $`\mathfrak Q, \mathfrak Q'`$, both choices being in the same group, and even valuation at $`\mathfrak Q_1, \mathfrak Q_1'`$. Since $`\mathrm{Cl}(F) = 1`$, $`\alpha_q = \pi_q u_q`$ with $`\pi_q`$ a generator of that prime and $`u_q \in F(\{2, d\}, 2)`$, a group of rank 7 that does not depend on $`q`$. So

```math
S_q(p) = B(p, q) + A_q(p), \qquad B(p, q) = \Bigl(\frac{\pi_q}{\mathfrak P_p}\Bigr), \quad A_q(p) = \Bigl(\frac{u_q}{\mathfrak P_p}\Bigr) .
```

$`B`$ is a quadratic residue symbol in $`F`$ between a prime over $`p`$ and a generator of a prime over $`q`$. $`F(\sqrt{\alpha_q})/F`$ is ramified only at that one prime over $`q`$, at the primes over 2 and, at some $`q`$ at $`d = 43`$ and 163, over $`d`$. At $`d = 11`$ the symbols of the 7 basis elements of $`F(\{2, d\}, 2)`$ at $`\mathfrak P_p`$, with the constant, span 5 dimensions.

| Test (at $`d = 11`$, 9 values of $`q`$; the other $`d`$ were not run) | result |
|---|---|
| the $`S_q`$ as vectors on 181 common cell primes | rank 9 of 9: no finite-dimensional space holds them |
| $`S_q`$ plus the symbol of $`\pi_q`$, for either generator | lies in the 5-dimensional space of the symbols of $`F(\{2, d\}, 2)`$, with no constant term, at all 9 |
| the coefficients of that expression on the basis | supported on 2 of the 7 basis elements; they depend on the choice of $`\pi_q`$ (units) and on $`q`$ |

## What is proved, and what is not

Proved, from [proof_257.md](proof_257.md) and the group step of [proof_256.md](proof_256.md): at each $`(d, q)`$ of the table, $`\mathrm{Sel}_2(E^{(D)}) = G_q`$ is one group of rank 2 for the whole family, and Steps 3 to 5 of [proof_256.md](proof_256.md) give, for $`D, D_0`$ of the family in the same class of the eight and for any $`\alpha`$ of step 2,

```math
t(D) + t(D_0) \equiv \#\{p \mid D' : \mathfrak P_p \text{ inert in } F(\sqrt\alpha)\} \pmod 2 , \qquad D' = D/D_0 .
```

Those steps need $`Ш^1_S(V) = Ш^1_S(\mathbb Z/2) = 0`$ for $`S = \{2, d, q, \infty\}`$ and the $`\alpha`$ above. The script checks the first at each of the 48 pairs and finds the second. For a general $`q`$ both are open: no argument that they hold for all $`q`$.

Data only: (a) that $`\kappa_c`$ is constant over the eight classes (the group in step 3 exists and is unique); (b) that $`\alpha_q`$ has the valuation pattern above; (c) the law at the 21,876 twists.

## What I could not do

- **$`A_q`$ is not one Frobenius condition.** It varies with $`q`$ in a finite set (the symbols of $`F(\{2, d\}, 2)`$), and it depends on the generator $`\pi_q`$ chosen, so only the sum $`B + A_q`$ is canonical. I found no rule for $`A_q`$ other than solving the norm equation of step 2. By the proof, it is determined by the local classes of the norm of $`\pi_q`$ at 2 and $`d`$, so by $`\mathrm{Frob}_q`$ in a finite extension of $`L`$, but I did not compute that extension and test it.
- **$`\kappa(q)`$.** One test of my own, on the 48 values: $`\kappa`$ against $`q \bmod 8`$, "2 divides the conductor of $`F(\sqrt{\alpha_q})/F`$" and "$`d`$ divides it", and all three together with $`d`$: every class holds both values of $`\kappa`$. As Nathan found, $`\kappa(q)`$ is no function of the simple invariants.
- A symmetric form: $`B(p, q)`$ is not a Legendre symbol in $`\mathbb Q`$, in $`K`$ or in $`L`$. It uses the prime of degree 3 of $`F`$ over $`p`$, and $`F`$ is not Galois over $`K`$ (see [sha-inert.md](../docs/sha-inert.md)).

## Controls (at all 48 pairs, all fail)

| Replace $`\alpha_q`$ by | law fails at |
|---|---|
| $`u_q`$ only (no $`B`$) | about half the twists |
| $`\alpha_{q'}`$ of the next $`q'`$ | about half |
| another group of symbol vectors of step 2 | about half |
| the same with $`\kappa + 1`$ | all twists |
