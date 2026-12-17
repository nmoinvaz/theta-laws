# Lean

[lean/](../lean) checks the steps of the proofs that are ours in core Lean 4, without Mathlib, on the toolchain of [lean-toolchain](../lean/lean-toolchain). Each cited theorem enters as a named hypothesis of the Lean theorem, with its source in the docstring, so a theorem proves its step given the results it cites. `cd lean && lake build` checks every library. Each library's results file lists `#print axioms` for its main theorems: none uses `sorryAx`, and `Lean.ofReduceBool` marks a use of `native_decide`.

The labels are those of the proof pages: formalized, formalized with hypotheses, partly formalized, and not formalized.

## Law (19)

[ThetaLaws.lean](../lean/ThetaLaws.lean) maps each theorem to its step of [cubic.md](../proofs/cubic.md): the norms and parities of the Poisson step, its phase, the $`(-2/N\beta)`$ weights, the constants $`c_\varphi`$, the orbit sums, and Hecke's Fourier coefficients term by term up to $`M = 200`$. Hecke's limit and expansion and Poisson summation are hypotheses.

## Congruences and root numbers

[Congruences.lean](../lean/ThetaLaws/Congruences.lean) maps each theorem to its step, and [lean_congruences.txt](../results/lean_congruences.txt) has the axioms and build times. No theorem uses `native_decide`; the class checks use `decide +kernel`.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (39) | the four lines from (48) and (29), [hexagonal-congruences.md](../proofs/hexagonal-congruences.md) | formalized with hypotheses | (48), citing Hida–Tilouine and Betina–Hsieh; (29), citing Waldspurger in Purkait's form; the Chowla–Selberg value of $`\Omega`$; a period factor prime to $`p`$ |
| (40) | the first line | formalized with hypotheses | the same, and (42), citing Rodriguez Villegas–Zagier |
| (46) | the first two lines squared | formalized with hypotheses | the same, Euler's criterion and quadratic reciprocity |
| (131)–(133), (136) | Proposition T of [root-numbers.md](../proofs/root-numbers.md) | formalized with hypotheses | Tate's local constants, Hecke's triviality on $`K^*`$, Neukirch on tame symbols |
| (131), (136) | Lemma C and every class at $`d = 11, 19, 43, 67, 163`$: 5,760 cases | formalized with hypotheses | the symbol at 2, citing Neukirch and Hensel; the Gram matrix of PARI's `nfhilbert` at each field, entered |
| (131) at $`d = 7`$, (132), (133) | the class checks | not formalized | each needs its own model of the places over 2 |
| (127) | Proposition Q of [root-numbers-higher.md](../proofs/root-numbers-higher.md) | partly formalized: the pairing, not the check of 2,048 triples or Lemmas J and P | — |
| (130) | Proposition S | partly formalized: the induction | the check of 414,305,280 cases |
| (53), (58), (62), (63) | the table and $`(\ast)`$ of Corollary Q, [congruences.md](../proofs/congruences.md), at the five fields where 2 is inert | formalized with hypotheses; not at $`d = 7`$ or 2 | the symbol at 2; $`\zeta_E^2 = -1`$ of Lemma A |
| (56) | Lemma K, the table of $`\kappa_d`$ | formalized with hypotheses | Hecke's trick; the kernel polynomial of PARI's `ellisomat`, entered |
| (52)–(63) | the last step of Theorem C, Wilson's pairing, and Corollary Q squared | formalized with hypotheses | (4.13) of Betina–Hsieh at both characters; Lemma H; $`\varepsilon(0, \lambda)^2`$; Wilson's theorem |

Where the formal statements are weaker:

- The class checks prove identities among exponents of $`\zeta_8`$. Tate's evaluation of each local phase, the phase of an exact Gauss sum, and Gauss's sign at $`\sqrt{-d}`$ are built into the computation, not derived.
- Proposition T and the class checks are separate theorems, which Lean does not join.

## Weights

[Weights.lean](../lean/ThetaLaws/Weights.lean) maps each theorem to its step and says where each statement is weaker than its page, and [lean_weights.txt](../results/lean_weights.txt) has the axioms and build times. A valuation $`v(x) \ge m`$ is `Dv b m x`, $`x \in b^m R`$, in any commutative ring $`R`$ that stands for $`\mathfrak D`$. No theorem uses `native_decide`.

| Law | Step | Status | Hypotheses |
|---|---|---|---|
| (59)–(61) at inert $`p`$ | the arithmetic of [inert-p.md](../proofs/inert-p.md): the weights $`r_e = k_{e'}`$, $`e \mapsto -pe`$ without fixed points, $`\sum_e (r_e - 1) = (p^2 - 1)f/2`$, coverage exactly at $`p > 2n`$ and, for Rubin's Theorem 4 alone, $`p > 3n`$, the estimates of Lemma R and the exponents of Theorem R | formalized, at every prime $`p \ge 5`$ and every $`n`$ | none; Rubin's theorems are not formalized |
| (134), (135), (137) | Lemma 2 and Theorem 1 of [weights-2-adic.md](../proofs/weights-2-adic.md) | formalized with hypotheses | Hida–Tilouine Theorem 5.1, (5.6a) and Lemmas 0 and 1, as the inclusion–exclusion they give |
| (137) | Lemmas 0, 3 and E, and the units $`\bar\alpha(1 - \alpha) \bmod 8`$ | formalized | the table of (123), entered |
| (152) | Lemma 5 and Theorem 2 | formalized with hypotheses | Hida–Tilouine Theorem II at $`p = 2`$; $`\mathfrak D`$ a discrete valuation ring with uniformizer 2 |
| (152) | the law in a run | formalized with hypotheses | the above, and $`\nabla^3 Z_0 \equiv 0 \pmod{16}`$ from steps.py |
| (152) | Lemmas 4 and 6, Theorem 3 | partly formalized: the conductor parities only | — |
| (148) | Steps 1, 2, 3, 5 and 6 of Theorem W, [weights-p-adic.md](../proofs/weights-p-adic.md) | formalized; Step 4, Lemma H, partly | the curves' coefficients, entered |
| (148), (138), (142) | the laws from Theorem W | formalized with hypotheses | Theorem W, Hida–Tilouine Theorem II with Tate and Lemma H |
| (48), (49) at split $`p`$ | the avatars, the local factor, the periods and the sign | formalized with hypotheses | Tate (3.2.6.2), Betina–Hsieh (4.13), Euler's criterion, the sign of the Gauss sum |

Lean found one display false, $`1 - \alpha/2`$ at $`j = 0`$ on weights-2-adic.md, off by a factor 2, and the residue of $`X_7`$ on weights-p-adic.md, off in sign. Both are fixed; neither changes a law.
