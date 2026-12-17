import ThetaLaws.TwoAdic.F2
import ThetaLaws.TwoAdic.F2Rank
import ThetaLaws.TwoAdic.Floor
import ThetaLaws.TwoAdic.Inert
import ThetaLaws.TwoAdic.InertData
import ThetaLaws.TwoAdic.Psi11
import ThetaLaws.TwoAdic.Psi19
import ThetaLaws.TwoAdic.Psi43
import ThetaLaws.TwoAdic.Psi67
import ThetaLaws.TwoAdic.Psi163
import ThetaLaws.TwoAdic.Lemma7
import ThetaLaws.TwoAdic.Lemma14
import ThetaLaws.TwoAdic.Lemma15
import ThetaLaws.TwoAdic.Lemma15Cases
import ThetaLaws.TwoAdic.Laws15
import ThetaLaws.TwoAdic.Zeta8Data
import ThetaLaws.TwoAdic.Zeta8
import ThetaLaws.TwoAdic.Redei2Data
import ThetaLaws.TwoAdic.Redei2

/-!
# The finite parts of the 2-adic proofs

Core Lean only, no Mathlib. `proofs/two-adic.md` proves the 2-adic laws from the BSD formula of Burungale–Flach, the
2-converse of Burungale–Tian, Schaefer's local orders and the Cassels–Tate pairing, with Python scripts that reduce
each Selmer group to finitely many local cases and check every case with PARI. This library checks the finite part:
the Selmer functions, the claims at every case, and the steps from them to the laws. The cited theorems stay
hypotheses, fields of a structure named after their source (`Cited`, and the `pari`, `schaefer`, `reciprocity`
fields of each setting).

Classes mod squares are bit vectors (`F2.lean`). Tables PARI computes (Hilbert symbols, classes, local images) are
data (`InertData.lean`, `Zeta8Data.lean`, `Redei2Data.lean`, from the exporters in `lean/scripts/`), checked for
consistency in Lean and tied to the true local data by a hypothesis `pari`. Over `ℚ(√−2)` at `√−2` Lean recomputes
the classes and the Hilbert symbol itself and only checks PARI's values. Every check is kernel `decide`
(`decide +kernel`); no `native_decide`, no `sorry`, no `axiom`.

## Formalized, by step of the proof

**Rank over `𝔽₂`** (`F2Rank.lean`):

* `rank_spec`: for rows below `2ⁿ`, `rank ≤ n` and the kernel in `𝔽₂ⁿ` has `2^(n − rank)` vectors, so `rank` is
  the dimension of the row space. `kerCount_halve`: a row with a pivot bit, clear in the other rows, halves the
  kernel.

**Theorem 1, Lemmas 5 and 6, the floor laws (123)–(125)** (`Floor.lean`):

* `Cited`: the hypotheses `burungaleFlach` (Theorem 1), `cassels` (Lemma 5) and `burungaleTian` (Lemma 6).
* `floor_law`, `at_floor_iff`, `past_floor`: where `L = 0`, `ρ ≥ 1`; where `L ≠ 0`, `v₂(V_u) ≥ f + ρ`, equal to `f`
  exactly at `ρ = 0`.

**The Selmer function `Ψ` of Lemmas 14 and 15** (`Inert.lean`, `Psi11.lean` … `Psi163.lean`):

* `psi`: `Ψ(c, b, s, X, w, τ)` of `inert1.py`, the dimension of the preimage of the local images under the ten
  generators.
* `tables11_ok` … `tables163_ok`: the entered tables pass `InertTables.ok` (symmetric, nondegenerate, `σ`-invariant
  symbol; isotropic images; unit classes of `σε` are `σ` of those of `ε`).
* `psi_tab11` … `psi_tab163`: Lean's `Ψ` equals `inert1.py`'s `Psi.dim` at all 16,384 cases of each field.

**Lemma 7 and (72), (73), (103)–(107) at `n = 0`** (`Lemma7.lean`, `inert0.py`):

* `psi0_printed`: Lean's `Ψ₀` gives the `ρ` that `inert0.py` prints at all 320 cases.
* `lemma7_cases`, `lemma7`: `dim Sel₂` is even and is 0 exactly where the rule of the table holds.
* `law72_n0`: at `n = 0`, `v₂(V_u) = c` exactly where the rule holds; elsewhere `L = 0` or `v₂(V_u) > c`.
* `psi0_64`: at `d = 43, 163`, `u = 1`, `k₃` even, `σ = −1`, `ρ = 2`, the one-root case of (64).

**Lemma 14, (64) and (74)** (`Lemma14.lean`, `inert1.py`):

* `galois_on_roots`, `quartic_of_roots`: the roots `±√υ₁ ± √υ₂ ± √υ₃` of `g` and the Galois action on them.
* `frob_ok_43`, `frob_ok_163`: no root exactly where the Frobenius mask is not 1.
* `lemma14_cases_43`, `lemma14_cases_163`, `rho_values_43`, `rho_values_163`: at all 16,384 cases, `Ψ` is even and
  is 0 exactly where `g` has no root and, at `k₃` even, `w = 1`; the values of `ρ` are those printed.
* `lemma14_43`, `lemma14_163`, `law74_one_split_43`, `law74_one_split_163`: the lemma and (74), (64) at `n = 1`.

**Lemma 15, (69)–(71), (75), (76), (88)–(92)** (`Lemma15.lean`, `Lemma15Cases.lean`, `Laws15.lean`, `inert2.py`):

* `psi_even11` … `psi_even163`: `Ψ` is even at every case.
* `law69_11`, …, `law92_163` (`signCheck`): `inert2.solve`'s line as printed, and its sign `ν` at every case and
  every generator `εϖ`; `dom70_11`, `dom88_11`, …, `dom90_163` (`ruleCheck`): the plain rules.
* `signLawHolds_of`, `ruleHolds_of`: what the checks say about `psi`.
* `law69_law_11`, …, `law92_law_163`, `law88_11`, …, `law90_163`: each law with one `ν` per field, from
  `Lemma15Setting` and the floor law.

**(81)** (`Zeta8.lean`, `zeta8.py`):

* `zeta8_ok`, `zeta8_dims`: the tables over `ℚ(ζ₈)` pass; Lean's `dimSel` is `zeta8.dim_sel` at every case.
* `claim81_cases`, `counts81_printed`: in class A, `dim Sel₂ = 3` exactly where `((1 + ζ)/𝔓) = −1`, at every `ζ`,
  and 5 or even elsewhere; in class B, 3; the counts printed.
* `law81_sel`, `law81_module`: the claim at a prime, and `dim Sel₂ = 3 ⟺ V₁ ≡ 8 (mod 16)` from the module structure.

**Lemma 13, the facts at `√−2`** (`Redei2.lean`, part 1 of `redei2.py`):

* `redei2_pari`, `unit_classes`: Lean's classes (from residues mod `4√−2`) and symbol (from `ℚ₂` by the projection
  formula and Steinberg) agree with PARI at all 16 classes.
* `images_sqrt2`: at all 16 classes of `D`, the points exist and span `W(D) = ⟨−1, w⟩`, isotropic, with `w` as claimed.
* `facts_sqrt2`, `rows_sqrt2`: `η`, the unit cells, Lemma 1's classes, and the row `(d, w) = 0`.

## Weaker than the written proof

* The reductions to `Ψ₀`, `Ψ`, `dimSel` (the descent, Schaefer's orders, reciprocity) are the hypotheses
  `schaefer`, `reciprocity` and the rules of each setting; Lean checks the functions and the cases.
* The tables over the inert fields and `ℚ(ζ₈)` are data; `pari` says they are the true local data.
* Lemma 3 (`dim Sel₂ = t + 2ρ`) enters the law theorems as the argument `lemma3`.
* Lemma 13 at general `k` (the assembly into `R_s`, `R̂_z`) and Lemmas 11 and 12 are not formalized.

## Disagreements with the Python

None. The case count per field, `128 · 4 · 2 · 2 · 4 · 2 = 16,384`, now matches `inert1.py`, `inert2.py` and
`two-adic.md`, and the values agree at every case.
-/
