# κ(q) of (256) from the formula, at scale

The constant $`\kappa(q) = [s(q^*) = 2]`$ of the law (256) is the bit of `ellrank` at the twist $`n = 1`$ of the $`q`$-family. [inert-base.md](inert-base.md) writes it as a sum of local terms. This page states the formula, says what it covers, and gives the data of [inert_kappa.py](../laws/inert_kappa.py) ([output](../results/inert_kappa.txt)), which evaluates it with no `ellrank` at every inert $`q`$ with $`P_E \in 2E(\mathbb F_q)`$ up to $`10^7`$ at $`d = 11`$ and $`5 \cdot 10^6`$ at the other four $`d`$, and compares it with `ellrank` at random $`q`$. Notation of [inert-base.md](inert-base.md), [inert-256.md](inert-256.md) and [inert-257.md](inert-257.md).

Let $`d \in \{11, 19, 43, 67, 163\}`$, $`E`$ the curve of conductor $`d^2`$, $`q`$ a prime inert in $`K = \mathbb Q(\sqrt{-d})`$ with $`P_E \in 2E(\mathbb F_q)`$, $`q^* = q`$ if $`q \equiv 3 \bmod 4`$ and $`4q`$ otherwise, $`S = \{2, d, q\}`$, $`G_q = \mathrm{Sel}_2(E^{(-q^*)}) = \{0, \xi_E, \xi', \xi_E \xi'\}`$, $`F = L(\sqrt{\xi_E})`$ (it does not depend on $`q`$), $`\alpha \in F(S, 2)`$ with $`N_{F/L}(\alpha) \equiv \xi'`$, and $`H \in E(\mathbb F_q)`$ with $`2H = P_E`$.

## The formula

```math
\kappa(q) = \ell_2(-q) + [\alpha \lt 0] + \bigl[(-q, \alpha)_{\mathfrak Q_1} (-q, \alpha)_{\mathfrak Q_2} = -1\bigr] + [H \notin 2E(\mathbb F_q)] .
```

$`\ell_2(D) = [(\alpha, z_D)_{F_w} = -1]`$ with $`N(z_D) = D`$ in $`L_w`$ (it depends on $`D`$ through its class mod squares, so on $`q \bmod 8`$), $`\mathfrak Q_i`$ the prime of $`F`$ over the prime of $`L`$ of degree $`i`$ over $`q`$ aligned with $`H`$, and the last term is for $`\lambda_q(\xi') = 1`$, which holds at every such $`q`$ (both classes $`\xi'`$, $`\xi_E \xi'`$ are nonzero at $`q`$, as the script checks). The value does not depend on $`\alpha`$ or on $`H`$.

**Scope.** Corollary 4 of [inert-base.md](inert-base.md) is proved for every such $`q`$, with $`\epsilon_{-1} = 0`$ now a theorem (Proposition 5 there). Its inputs are the facts of (257) and (261) ($`G_q`$, $`\lambda`$), H1 to H4 at every inert $`q`$, and an $`\alpha`$ for each pair (H6, [inert-h6.md](inert-h6.md)). The script finds $`\alpha`$ by PARI's `bnfsunit` on $`F`$ (not certified) and, in the runs marked below, checks it exactly: `nffactor` for $`N(\alpha) \equiv \xi'` and `idealfactor` for the even valuation outside $`S`$. The aligned primes and the half $`H`$ come from the duplication quartic of $`E`$ mod $`q`$ and residues of $`\sqrt{\xi_E}`$ ([inert-base.md](inert-base.md), Step 4). So the formula is a theorem at each $`q`$ of the table, and the numbers are the value of an exact computation; they are not predictions.

## What the script does

| step | per $`q`$ |
|---|---|
| $`P_E \in 2E(\mathbb F_q)`$ | $`E(\mathbb F_q)`$ is cyclic of order $`q + 1`$ (Lemma Q), so this is $`\tfrac{q+1}{2} P_E = O`$ |
| $`\xi'`$ | the Engine of [inert_261.py](../laws/inert_261.py) with the two primes of $`L`$ over $`q`$ only: the class of $`G_q`$ other than $`0, \xi_E`$ |
| $`\alpha`$ | `bnfsunit` of $`F`$ for the primes over 2, $`d`$, $`q`$; the norms in $`L(S, 2)`$; $`\mathbb F_2`$-linear algebra |
| $`H`$, $`\mathfrak Q_i`$ | the roots of $`x^4 - 2A_4x^2 - 8A_6x + A_4^2 - 4X_P(x^3 + A_4x + A_6)`$ mod $`q`$, the sign of the residue of $`\sqrt{\xi_E}/(rw)`$ against $`((X_H - t)^2 - f'(t))/(2Y_H)`$ |
| terms | `nfhilbert` at the primes over 2, $`q`$, the sign at the real places |

For $`q \equiv 1 \bmod 4`$ the two halves $`H`$, $`H + T_1`$ differ in $`[H \notin 2E(\mathbb F_q)]`$ and in the alignment, and give the same $`\kappa`$. The script takes the half $`H \in 2E(\mathbb F_q)`$ of odd order, so the last term is 0 there. For $`q \equiv 3 \bmod 4`$ both halves have the same flag $`[P_E \notin 4E(\mathbb F_q)]`$.

## The data

__DATA__
