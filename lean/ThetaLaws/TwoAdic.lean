import ThetaLaws.TwoAdic.F2
import ThetaLaws.TwoAdic.F2Rank
import ThetaLaws.TwoAdic.Floor
import ThetaLaws.TwoAdic.Lemma9
import ThetaLaws.TwoAdic.Laws108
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
import ThetaLaws.TwoAdic.Lemma13
import ThetaLaws.TwoAdic.Model13
import ThetaLaws.TwoAdic.Field2
import ThetaLaws.TwoAdic.Form
import ThetaLaws.TwoAdic.FormReduce
import ThetaLaws.TwoAdic.Core
import ThetaLaws.TwoAdic.Frob
import ThetaLaws.TwoAdic.Transpose
import ThetaLaws.TwoAdic.RankBridge
import ThetaLaws.TwoAdic.Shear
import ThetaLaws.TwoAdic.Redei7Data
import ThetaLaws.TwoAdic.Redei7
import ThetaLaws.TwoAdic.Lemma11Cases
import ThetaLaws.TwoAdic.Lemma11
import ThetaLaws.TwoAdic.Redei7Dual
import ThetaLaws.TwoAdic.Lemma11DualA
import ThetaLaws.TwoAdic.Lemma11DualB
import ThetaLaws.TwoAdic.Lemma11Dual
import ThetaLaws.TwoAdic.Lemma11Sign
import ThetaLaws.TwoAdic.Laws11
import ThetaLaws.TwoAdic.Model11
import ThetaLaws.TwoAdic.Law68
import ThetaLaws.TwoAdic.Model68
import ThetaLaws.TwoAdic.Redei3Data
import ThetaLaws.TwoAdic.Redei3
import ThetaLaws.TwoAdic.Lemma12Cases
import ThetaLaws.TwoAdic.Lemma12
import ThetaLaws.TwoAdic.Laws12
import ThetaLaws.TwoAdic.Model12
import ThetaLaws.TwoAdic.ModelInert

/-!
# The finite parts of the 2-adic proofs

Core Lean only, no Mathlib. `proofs/two-adic.md` proves the 2-adic laws from the BSD formula of Burungale–Flach, the
2-converse of Burungale–Tian, Schaefer's local orders and the Cassels–Tate pairing, with Python scripts that reduce
each Selmer group to finitely many local cases and check every case with PARI. This library checks the finite part:
the Selmer functions, the claims at every case, and the steps from them to the laws. The cited theorems stay
hypotheses, fields of a structure named after their source (`Cited`, and the `pari`, `schaefer`, `reciprocity`
fields of each setting).

Classes mod squares are bit vectors (`F2.lean`). Tables PARI computes (Hilbert symbols, classes, local images) are
data (`InertData.lean`, `Zeta8Data.lean`, `Redei2Data.lean`, `Redei7Data.lean`, `Redei3Data.lean`, from the
exporters in `lean/scripts/`), checked for consistency in Lean and tied to the true local data by a hypothesis
`pari` or `schaefer`. Over `ℚ(√−2)` at `√−2` Lean recomputes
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

**Lemma 9 and (120), (121), (126), (128), (129)** (`Lemma9.lean`):

* `QiCited`: the descent sequence with the structure of `Ш[(1+i)^∞]` over `ℤ₂[i]` (`structureDVR`), `cassels`, and
  `burungaleTian` with Lemma 9 (2).
* `lemma9`: where `L ≠ 0`, `v₂|Ш| ≥ 2⌊σ/2⌋`, equal to 0 exactly at `σ = 1`; where `L = 0`, `σ ≥ 2`.
* `law121`, `law126`, `law128`: the laws from Theorem 1, from the BSD line of Section 6, and from Ш a square.
* `laws_qi_consistent`: `QiCited` at `σ = 1`, at `σ = 3` with `Ш[2^∞] = (𝒪/(1+i))²`, and at `L = 0`.

**(108), (109): from `σ` to `L + diag s` and `L`** (`Laws108.lean`), at any number `k` of primes:

* `xs`, `mv`, `xs_swap`, `xs_single`, `mv_xor`: sums and matrix products over `𝔽₂`.
* `addDiag_one`, `ker_As`: zero row sums give `(L + diag s) 𝟏 = s`, so `ker (L + diag s | s) = {0, (𝟏, 1)}`
  exactly where `ker(L + diag s) = 0`.
* `ker_Lm`: with `L` symmetric and `Σ mᵢ = 1`, `ker (L | m) = {0, (𝟏, 0)}` exactly where `ker L = {0, 𝟏}`.
* `law108`, `law109`: with Theorem 1 and Lemma 10 read at `σ = 1`, `v₂(V_u)` is at the floor, with `V_u ≠ 0`,
  exactly there.
* `ker_As_control`, `ker_Lm_control`: without `A 𝟏 = s`, or without symmetry, the step fails.
* `law108_consistent`, `law109_consistent`: the hypotheses hold with both answers of each law.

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

**Lemma 13 at every `k`, and (77)–(80)** (`Lemma13.lean`, `Model13.lean`):

* `Data13.selM`: the Selmer matrix, from the tame symbols at the `𝔭_i` (`tame`, the generators' Legendre symbols)
  and the Hilbert symbols at `√−2` of `Redei2.lean`.
* `matKer_zeroCol`, `matKer_unitRow`, `matKer_peel`, `matKer_rows`: a zero column doubles the kernel, unit rows fix
  coordinates, and the same rows up to zero rows give the same kernel.
* `lemma13_eta`, `lemma13_border`: the kernel is twice that of `R_s` at `w = η` and of `R̂_z` at
  `w = √−2 η^{z + c}`; `lemma13_eta_dim`, `lemma13_border_dim`: `dim Sel_√−2 = 1 + corank`.
* `law77_78`, `law79`, `law80`: the value is at the floor exactly where the matrix is invertible.
* `law77_78_consistent`, `law79_consistent`, `law80_consistent`: models at one prime with each answer, (80) at both
  `z`; `selM_direct`: the matrix counted directly agrees; `law77_control`: `R_{α+β}` for `R_β` gives the other answer.

**The border moves, over `𝔽₂` and `𝔽₄`** (`Field2.lean`, `Form.lean`, `FormReduce.lean`, `Core.lean`, `Frob.lean`,
`Transpose.lean`, `RankBridge.lean`):

* `Fld2`: a finite field of characteristic 2, with instances `Bool` and `F4` (`f4_mul_table` is `heegner26.MUL`).
* `Form`, `Real`, `Valid`, `kerN`: a bordered matrix as in `redei7.Form` and `redei3.Form`, and its realization at
  any `k` by bits on the primes and a core with the form's row and column sums; `kerN` counts the kernel.
* `Move.sound`, `runMoves_sound`: each border move keeps `|ker| · |K|^zero`: row and column operations, adding all
  prime rows to a border row or all `x`-columns to a border column, deleting a corner pivot whose row or column is 0
  off the corner, and deleting a zero column, which alone changes the count.
* `reduceForm_sound`, `equivalent_sound`, `checkCase_sound`: the scripts' reduction and equivalence search, run as
  checked moves, so a passing case gives `|ker F| = |K|^dz |ker R|` at every realization.
* `frob_kerN`: squaring every entry keeps the count. `matKer_transpose`, `kerN_transpose`: `|ker M| = |ker Mᵀ|` for
  square `M`. `matKer_rank`, `kerN_rank`: over `𝔽₂` the kernel has `2^(n − rank)` elements.
* `coreA_rows`, `coreA_cols`, `coreA_transpose`: the core with given off-diagonal entries and row sums.

**Lemma 11, (83), (84), (85), (93)–(102), (118) at `d = 7`** (`Redei7.lean`, `Lemma11Cases.lean`, `Lemma11.lean`,
`Redei7Dual.lean`, `Lemma11DualA.lean`, `Lemma11DualB.lean`, `Lemma11Dual.lean`, `Shear.lean`, `Lemma11Sign.lean`,
`Laws11.lean`, `Model11.lean`, `redei7.py`, `schaefer7.py`):

* `page7`, `selmer7`, `cases7`: `page_form`, `selmer_form` and the 160 cases of `part3`, from `Redei7Data.lean`.
* `lemma11_cases`: every case passes at the `iso` `part3` takes, with `1 − δ` more zero columns on the Selmer side.
* `Bits7.valid`, `lemma11_count`: every form is realized by the core `c_ij + m_it_j` with row sums `s`, its column
  sums by `c_ij + c_ji = a_ia_j + a'_ia'_j`; so at every `k`, `|ker S| = 2^(1 − δ) |ker R|`.
* `lemma11_dual_cases`, `lemma11_dual`: the 320 cases of `dual`, and at every `k` equal kernels for the `iso` matrix
  with `t = a` and the transposed `1 − iso` matrix with `t = a'`.
* `lemma11`: from `Lemma11Setting`, `dim Sel_(z₇) = dim Sel_(z̄₇)`, `dim Sel₂ = 2 dim Sel_(z₇)` and
  `dim Sel_(z₇) + δ = 1 + k + q − rank R`.
* `redei7_law`: with `Cited` and `lemma3`, `ρ = k + q − δ − rank R`; the value is at the floor exactly where
  `rank R = k + q − δ`, and elsewhere `L = 0` or `v₂ ≥ f + ρ`. `cases7_laws`: the lines are (83), (84), (93)–(102).
* `kerN_shear`, `kerN_shear7`, `lemma11_sign`: changing `t` adds `m δᵀ` to the core and shears the column of `−1`,
  so at every `k` the Selmer kernel at the line's `t` is the kernel at `t = a` and at `t = a'`.

**(68): (83) and (84) at two primes** (`Law68.lean`, `Model68.lean`):

* `kerN_ker0`, `ker0_congr`, `ker0_real2`: with no border `R` is the core `M`, and at `k = 2` it is invertible
  exactly where `det M = τ₀τ₁ + τ₀c₁₀ + τ₁c₀₁ = 1`. `rank_two_iff`, `law_two`: so with `redei7_law` the value is at
  the floor exactly there, and elsewhere `L = 0` or `v₂ ≥ f + 1`.
* `law68_first`, `law68_second`, `law68_third`, `law68_fourth`: the four lines, from `τ` and Hilbert reciprocity
  (`recip`).
* `law68_first_consistent`, `law68_second_consistent`, `law68_third_consistent`, `law68_fourth_consistent`: models
  at two primes, every line but the third with both answers. `law68_first_control`, `law68_third_control`: `(λ_q/𝔭)` for `(λ_p/𝔮)`, and the third
  line without `π_𝔫 ≡ 1`, fail.

**Lemma 12, (111)–(115), (118) over `ℚ(√−3)`** (`Redei3.lean`, `Lemma12Cases.lean`, `Lemma12.lean`, `Laws12.lean`,
`redei3.py`):

* `page3`, `selmer3`, `cases3`: `page_form`, `selmer_form` and the 56 cases of `part3` over `𝔽₄`, from
  `Redei3Data.lean`.
* `lemma12_cases`, `cases3_frob`: every case passes, 28 of them after `x ↦ x²`, with one zero column more.
* `Bits3.valid`, `lemma12_count`: the core `c_ij` with row sums `s` realizes every form, by
  `c_ij + c_ji = m_jℓ_i + m_iℓ_j + m_im_j`; so at every `k`, `|ker S| = 4 |ker M|`.
* `lemma12`, `redei3_law`: from `Lemma12Setting`, `CitedY` and `lemma3`, `|ker M| = 4^ρ`; the value is at the floor
  `g` exactly where `M` (or `M̂`) is invertible, and elsewhere `L = 0` or `v₂(Y_u) ≥ g + 2ρ`. `cases3_laws`: the
  lines are (111)–(115).

**The hypotheses can hold** (`Model11.lean`, `Model12.lean`, `ModelInert.lean`): each law theorem's hypotheses are
met together, with `Cited` or `CitedY` at every floor, so none is vacuous.

* `redei7_law_consistent`, `redei3_law_consistent`: at every case of Lemmas 11 and 12, one prime with the case's
  bits.
* `law72_consistent`: Lemma 7 at every field and class; `Ψ₀` is even at all of them.
* `law74_consistent_43`, `law74_consistent_163`: Lemma 14 at every class.
* `lemma15_laws_consistent`: each law of `Laws15.lean`, at each field, has a setting in its domain with `Ψ` even.
* `law81_consistent`, `law81_module_consistent`: (81) in class A with `dim Sel₂ = 5` and 3 and in class B, and the
  module step with `L ≠ 0` and `L = 0`.

## Weaker than the written proof

* The reductions to `Ψ₀`, `Ψ`, `dimSel` (the descent, Schaefer's orders, reciprocity) are the hypotheses
  `schaefer`, `reciprocity` and the rules of each setting; Lean checks the functions and the cases.
* The tables over the inert fields and `ℚ(ζ₈)` are data; `pari` says they are the true local data.
* Lemma 3 (`dim Sel₂ = t + 2ρ`) enters the law theorems as the argument `lemma3`.
* In Lemmas 11 and 12, that each Selmer group is the kernel of its matrix (the image at each `𝔭_i`, reciprocity,
  Schaefer's orders and the point search at 2, 7 and `√−3`) is the hypothesis `schaefer` of `Lemma11Setting` and
  `Lemma12Setting`; the splitting `Sel₂ = Sel_(z₇) ⊕ Sel_(z̄₇)` and the `𝔽₄`-structure are `split` and `f4`.
* The floor `f` or `g` of each line enters through `Cited` and `CitedY`, as in Lemma 15.
* In Lemma 13, the Legendre symbols at the `𝔭_i` (`(−1/p)`, `(2/p)` at `p ≡ 3 (mod 8)`, `(√−2/𝔭) = (2/p)₄`,
  `((−2 + √2)/p) = (2/p)₄(−4/p)₈`), the classes of `λ_j` at `√−2` from their cells, reciprocity for `(λ_j, √−2)`,
  and the line's `ux` and class of `D` (Lemma 1) enter as data and the fields of `Symbols13`; that the Selmer group
  is the kernel of `selM` is `schaefer`, and `dim Sel_√−2 = 1 ⟺ ρ = 0` is the argument `descent`.
* In (68), the reading of `p_i mod 4` as `m_i`, of `π_𝔫 mod 4` as `Σa`, `Σa'`, and of `λ_i mod 4` as `a_i` is not
  formalized; the theorems take the bits.
* Lemma 10 (`σ' = σ`, from the local images at `1 + i`) is the hypothesis `lemma10` of `law108` and `law109`,
  and `law121` is stated with `σ`. Their kernel forms are read as `det(L + diag s) = 1` and `rank L = k − 1` in
  `Laws108Det.lean` (`law108_det`, `law109_rank`), with `det` and `rank` defined by elimination.

## Disagreements with the Python

None. The case count per field, `128 · 4 · 2 · 2 · 4 · 2 = 16,384`, now matches `inert1.py`, `inert2.py` and
`two-adic.md`, and the values agree at every case. Lean's page and Selmer forms equal Python's at all 160 cases of
`redei7.part3` and all 56 of `redei3.part3`, and every case of `part3` and `dual` passes in Lean as in Python.
-/
