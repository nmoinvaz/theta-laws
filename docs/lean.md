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
