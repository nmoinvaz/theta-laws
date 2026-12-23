## The Jacobi symbol

[JacobiModel.lean](../lean/ThetaLaws/Congruent/JacobiModel.lean) builds `Jacobi.model : Jacobi`, a Jacobi symbol $`(a/n)`$ for odd $`n \gt 0`$ with every field of [Jacobi.lean](../lean/ThetaLaws/Congruent/Jacobi.lean) proved. It contains a proof of quadratic reciprocity in core Lean, so every theorem that takes `(S : Jacobi)` holds for a real symbol. `Jacobi.model` uses only `propext`, `Classical.choice` and `Quot.sound`.

The route is Gauss's lemma and Eisenstein's lattice count. Each step is in its own file:

```
Congruences/Prime.lean              Euclid's lemma, Fermat's little theorem
Congruent/Legendre.lean             (a/p) by Euler's criterion; Euler, product, period, (-1/p)
Congruent/ListSum.lean              sums over lists, the swap of a double sum
Congruent/Gauss.lean                Gauss's lemma; Eisenstein's form, a odd
Congruent/Lattice.lean              the lattice count
Congruent/Reciprocity.lean          (2/p); (q/p)(p/q) for distinct odd primes
Congruent/JacobiModel.lean          the product over the prime factors; Jacobi.model
```

- The Legendre symbol is defined by Euler's criterion. The criterion is then a theorem, from Fermat's little theorem, and `leg_unique` says that a value in $`\{-1, 0, 1\}`$ congruent to $`a^{(p-1)/2}`$ is the symbol. Multiplicativity, periodicity and $`(-1/p)`$ follow, with no count of squares.
- Gauss's lemma: $`x \mapsto \min(ax \bmod p, p - ax \bmod p)`$ permutes $`[1, (p-1)/2]`$, by the injectivity argument of the proof of Fermat's little theorem. Comparing the products gives $`(a/p) = (-1)^\mu`$. Comparing the sums gives $`\mu \equiv \sum \lfloor ax/p \rfloor \pmod 2`$ for odd $`a`$.
- With $`a = 2`$, $`\mu = h - \lfloor h/2 \rfloor`$ for $`h = (p-1)/2`$, and $`(2/p) = 1`$ exactly when $`p \equiv \pm 1 \pmod 8`$. For distinct odd primes the lattice count $`\sum \lfloor qx/p \rfloor + \sum \lfloor py/q \rfloor = \frac{p-1}{2} \cdot \frac{q-1}{2}`$ gives reciprocity. Zolotarev's lemma was not used, since core Lean has no sign of a permutation.
- `jac a n` divides out `minFac n` with a fuel of `n` steps, so `decide` evaluates it. `jac_prime_mul` says $`(a/pk) = (a/p)(a/k)`$ for any prime $`p`$, whichever prime factor is divided out first. Each field is an induction on the prime factors of $`n`$ (`odd_ind`). Reciprocity for odd coprime $`m`$ and $`n`$ is first proved for $`n`$ prime, by induction on $`m`$, and then for $`n`$ by induction on its factors.
- `jac_examples` checks by `decide` the values $`(2/15) = 1`$, $`(7/15) = -1`$ and $`(-1/21) = 1`$ of [jacobi.py](../proofs/multiplier/jacobi.py), and ten more, with the zeros at $`\gcd(a, n) \gt 1`$.

Theorems that now hold unconditionally in their `Jacobi` hypothesis:

| Folder | File | Theorems at `Jacobi.model` |
|---|---|---|
| Congruent | [JacobiLaws.lean](../lean/ThetaLaws/Congruent/JacobiLaws.lean) | `law2_symbol`, `law2_multiplier`, `law3_even_symbol`, `law3_even_multiplier`, `law8_multiplier`, `law8_half`, `law16_dn`, `second_supp`, `t_residue` |
| Sqrt2 | [JacobiLaws.lean](../lean/ThetaLaws/Sqrt2/JacobiLaws.lean) | the symbols, multipliers and phases of (157)–(160), (163) and (164) |
| Sqrt7 | [JacobiLaws.lean](../lean/ThetaLaws/Sqrt7/JacobiLaws.lean) | `qr7`, `seven_sym`, `law186_symbol` |
| ClassOne | [JacobiLaws.lean](../lean/ThetaLaws/ClassOne/JacobiLaws.lean) | `d_sym`, `neg_d`, `symbol_xy`, `law187_even`, `law187_odd` |
| top | [AtkinLehnerJacobi.lean](../lean/ThetaLaws/AtkinLehnerJacobi.lean) | the lemmas of Atkin–Lehner symbols; `quartic_eq` and `law220` without their Euler hypothesis |
| Ternary | [JacobiLaws.lean](../lean/ThetaLaws/Ternary/JacobiLaws.lean) | `JacobiReciprocity`, `SecondSupplement` and `EulerCriterion` |

Where hypotheses remain:

- These theorems keep their arithmetic hypotheses. Where a theorem also takes a cited law, such as (232), Piccolo's criterion or the Atkin–Lehner transformation, that stays a hypothesis.
- `Law26Hyp` still has biquadratic reciprocity.
- `QSym` and `WSym` are not modeled, so the theorems that take them keep those hypotheses. `GSym.model` in [SymbolModels.lean](../lean/ThetaLaws/Congruent/SymbolModels.lean) builds the quadratic symbol of $`\mathbb Z[i]`$ at a primary $`\pi`$ of norm $`\equiv 1 \pmod 4`$ with $`\gcd(\mathrm{Re}\,\pi, \mathrm{Im}\,\pi) = 1`$, as the Jacobi symbol of $`\mathrm{Re}\,\alpha + r\,\mathrm{Im}\,\alpha`$ with $`r \equiv -x/y \pmod n`$.
