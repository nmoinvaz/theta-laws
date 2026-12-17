import ThetaLaws.Pairing.Zn
import ThetaLaws.Pairing.Lw
import ThetaLaws.Pairing.Model
import ThetaLaws.Pairing.Local82
import ThetaLaws.Pairing.Check82
import ThetaLaws.Pairing.Bridge82
import ThetaLaws.Pairing.Cone82
import ThetaLaws.Pairing.Octic
import ThetaLaws.Pairing.Law82
import ThetaLaws.Pairing.Law67

/-!
# The pairing laws (82) and (67)

Core Lean only, no Mathlib. `proofs/two-adic-2.md`, Section 10, proves (82) with Fisher's pairing for the
`√−2`-isogeny, Cassels, Burungale–Flach and Burungale–Tian, and a 2-adic check in `fisher2.py`. This library
formalizes the parts that are ours: the finite check, the algebra of the cone points, the reciprocity step and the
deductions that combine the cited results. The cited theorems are hypotheses, fields of structures named after
their source. Every finite check is `decide` or `decide +kernel`; no `native_decide`, no `sorry`, no `axiom`.
Law (67), `proofs/two-adic.md` Section 8 with Cassels's pairing, is formalized the same way except its finite check
(see the section on (67) below).

`ℤ[√−2]` is integer pairs (`Zn.lean`). `K_ν = ℚ₂(√−2)` is an abstract ring `𝒪` with `ν² = −2` (`Model.lean`),
known through its residues mod `ν^k` and the fields of `Local`: Hensel's lemma (from O'Meara 63:1), the Hilbert
symbol's symmetry and multiplicativity (Serre III), and the two finite Hilbert criteria below.

## Formalized, by step of the proof

**The Hilbert criteria** (`Zn.lean`, `Lw.lean`): entered as bit masks, recomputed in Lean.

* `masks_ok`, `mask_counts`: the unit squares mod `ν⁵` (2 of 16) and the norms from `K_ν(√±ν)` (8 of 16 each) are the
  three masks.
* `lMask_ok`, `lMask_count`: the unit norms `x² − σy² mod σ⁹` of `L_w`, `σ² = ±ν`, are the mask, 128 of 256. The
  witnesses for the converse are entered as data and checked.

**The cone points** (`Cone82.lean`), *The cone points*:

* `cone_I_A`, `cone_I_B`, `cone_II_A`, `cone_II_B`: the four points of the table lie on their cones.
* `plane_I_coeffs`, `plane_II_coeffs`: the tangent planes at the `β`-dependent points are `ν` times the forms used
  below.
* `prim_I_point`, `prim_I_plane`, `prim_II_point`, `prim_II_plane`: point and plane have no common factor `1 ∓ ν`
  unless `3 ∣ N(λ)`. This is the step "`z ≡ 2β` mod the prime over `1 ∓ ν`", done in `ℤ[ν]`.

**The finite check** (`Local82.lean`, `Check82.lean`): both identities at every class.

* `cands_ok`: the four exact points per row (entered as data from a search) lie on the fixed cone, with the other form
  `ν² r` and the fixed plane `ν⁴ p`, `r, p` units.
* `checkI_1` … `checkI_15`, `checkII_1` … `checkII_15`: at all 32,768 classes of `(b₀, b₁) mod ν⁸` per row, `b₀` a unit,
  the 8,192 with `N(β) ≡ 9 (mod 16)` have `xλ` a unit square mod `ν⁵`, a candidate whose radicand has a unit root mod
  `ν¹⁰`, a plane `ν^(1+v) Y'` with `v ≤ 3`, and `(X, −ν)_ν = (σ, β)_w` (row I) or `(X, ν)_ν = (σ', β')_w` (row II).
* `control_fails`: row (I) with `(X, ν)_ν` for `(X, −ν)_ν` fails.

**From the residues to `K_ν`** (`Bridge82.lean`):

* `checkI_all`, `checkII_all`: the chunks cover every class, so no class of `𝒪_w*` is missed.
* `identityI`, `identityII`: for every `β ∈ 𝒪_w*` with `N(β) ≡ 9 (mod 16)` there is `P ∈ C₂(K_ν)` with `X ≠ 0` and the
  identity. Formalized with the hypotheses of `Local`.

**Reciprocity** (`Octic.lean`):

* `octic_step`: `r⁴ ≡ −2 (mod p)`, `p ≡ 9 (mod 16)` give `r^((p−1)/2) ≡ −2^((p−1)/8)`.
* `sigma_symbol`: `(σ/𝔓) = −(2/p)₈`, with `SymbolsAtP` (Euler's criterion, the octic symbol) as hypotheses.
* `sigma_eq_w`: `(σ/𝔓) = (σ, β)_w`, with `ReciprocityL` (Hilbert reciprocity in `L`) as hypothesis.

**Ш and the case split** (`Law82.lean`):

* `nu_inS3_iff`: from `FisherKernel` (Fisher, Theorem 2.1), `ν ∈ S₃ ⟺ Θ₂(ν, ν) = 1`.
* `sha_iff`: `V₁ ≡ 8 (mod 16) ⟺ Θ₂(ν, ν) = −1`, with `ShaInputs` (Lemma 13, Cassels, Burungale–Flach,
  Burungale–Tian, Fisher's exact sequences).
* `theta_eq`: `Θ₂(ν, ν) = −(2/p)₈` in either soluble row, with `FisherFormula` (Fisher §3, §5, §7 and the page's
  reduction to `ν`).
* `law82`: `V₁(𝔭) ≡ 8 (mod 16) ⟺ (2/p)₈ = 1`.

## Hypotheses, and what they stand for

* `Local` (`Model.lean`): the 2-adic field `K_ν`. `hensel` is the local square theorem (O'Meara 63:1); `hil_symm`,
  `hil_mul`, `hil_neg` are Serre III.1.1 Proposition 2 and III.2.2 Theorem 2; `hil_unit` and `hilL_unit` are the
  definition of the Hilbert symbol with the local square theorem, in the finite form of the masks. `red`, `lift`,
  `red_emb`, `red_cong` describe the residue maps; `mul_ne_zero` and `inv` say `𝒪` is a domain with units invertible.
* `FisherKernel`: Fisher, Theorem 2.1 ([arXiv:1509.03234](https://arxiv.org/abs/1509.03234)).
* `ShaInputs`: Lemma 13 of two-adic.md, Cassels (Lemma 5), Burungale–Flach Corollary 1, Burungale–Tian Theorem 1.1,
  Fisher's exact sequences.
* `FisherFormula`: Fisher, Sections 3, 5 and 7, with the page's *Only ν counts*. **It contains the claim that
  `L_A/L_B` is a pushout function of `T` on `C₂`, the step that could not be traced in Fisher's paper.**
* `SymbolsAtP`: Euler's criterion in `𝔽_p` and the definition of `(2/p)₈`.
* `ReciprocityL`: Hilbert reciprocity in `L` and `L'` (O'Meara 71:18), with the symbol trivial away from `𝔓` and `w`.

## Weaker than the written proof

* `K_ν` is not constructed: `Local` is a structure of facts about it, so the results hold for any model of those facts.
  The finite criteria `hil_unit`, `hilL_unit` are hypotheses, not derived from the definition of the Hilbert symbol.
* The global objects (the curves `E_D`, the Selmer groups, `Θ₂`, `V₁`) are not defined. `Prime82` carries `β, β'` and
  `λ` with their norms, and the law is stated about the values `Θ₂(ν, ν)`, `V₁` and `(2/p)₈` that the hypotheses
  constrain.
* Primitivity is proved only at `1 ∓ ν`; that this is the one odd prime other than `𝔭` to check (it is the only odd
  prime dividing the last coordinate) is the page's argument, not formalized. The good reduction of `C₂` at odd
  places is inside `FisherFormula`.
* The planes are the tangent planes scaled to be primitive away from 2 and `𝔭`: `L_A` of row (I) is the tangent plane
  divided by `2xλ`, the others are halved. The page allows any such scaling.

## Law (67) (`Law67.lean`), `proofs/two-adic.md`, Section 8

Partly formalized: everything but the finite check of `cassels7.py`.

* `Ring67.e2_eq`, `Ring67.e3_eq`: `−sz⁴ = −10 − z` and `sz̄⁴ = −11 + z`, the constants `cassels7.py` uses.
* `Ring67.point_on_H1`, `Ring67.point_on_H3`, `Ring67.L1L3_at_point`, `Ring67.beta'_eq`: `(z̄²σ, σ, 0, 1)` is on
  `D_Λ` and gives `L₁L₃ = sβ'γ`, with `β' = 2β₀ − β` (*Reciprocity*).
* `norm_gamma`: `N(γ) = 2⁶3⁴`. `quartic_step`: `(σ/𝔓) ≡ (s/𝔭)₄ (mod p)`.
* `pairing_eq`: `⟨Λ, Λ'⟩ = (s/𝔭)₄ (z₇/𝔭)`, with `CasselsFormula67` (Cassels 1998 §7 as stated by Wang §2.2 and
  Lemma 2, and Fisher 2022 §1), `Reciprocity67` (the tame symbol at `𝔭` and Hilbert reciprocity in `K` and `M`) and
  `LocalIdentity67`.
* `sha67_iff`: `W ≡ 4 (mod 8) ⟺ ⟨Λ, Λ'⟩ = −1`, with `Sha67` (Cassels, Lemmas 5 and 8, Burungale–Tian,
  Burungale–Flach and (123)).
* `law67`: `W(p) ≡ 4 (mod 8) ⟺ (√−7/𝔭)₄ = −(z₇/𝔭)`.

**Not formalized**: `LocalIdentity67`, the identity `A_v = R_v` at both places over 2 that `cassels7.py` checks, and
the points of `D_Λ, D_Λ'` over `ℚ₂` that put `Λ, Λ'` in `Sel₂`. A Lean check needs two new local models (`M_w` is
ramified over `ℚ₂` at `z₇` and unramified at `z̄₇`), a finite criterion for `(γσ, β)_w` in each, and points of
`D_Λ(ℚ₂)` over a 2-adic `z` that fix `v₂(L₁L₃)` at a bounded depth.

## Agreement with the Python check

fisher2.py splits classes of `β` to `ν⁹` and finds a local point per class (32,768 class-B classes per row). Lean uses
exact points of the fixed cone and a Hensel root of the other form, which fixes every symbol at `ν⁸` (8,192 class-B
classes per row). Both find the identities at every class, in both rows; there is no disagreement.
-/

#print axioms ThetaLaws.Pairing.law82
#print axioms ThetaLaws.Pairing.theta_eq
#print axioms ThetaLaws.Pairing.sha_iff
#print axioms ThetaLaws.Pairing.nu_inS3_iff
#print axioms ThetaLaws.Pairing.identityI
#print axioms ThetaLaws.Pairing.identityII
#print axioms ThetaLaws.Pairing.checkI_all
#print axioms ThetaLaws.Pairing.checkII_all
#print axioms ThetaLaws.Pairing.control_fails
#print axioms ThetaLaws.Pairing.cands_ok
#print axioms ThetaLaws.Pairing.masks_ok
#print axioms ThetaLaws.Pairing.mask_counts
#print axioms ThetaLaws.Pairing.lMask_ok
#print axioms ThetaLaws.Pairing.lMask_count
#print axioms ThetaLaws.Pairing.cone_I_A
#print axioms ThetaLaws.Pairing.cone_I_B
#print axioms ThetaLaws.Pairing.cone_II_A
#print axioms ThetaLaws.Pairing.cone_II_B
#print axioms ThetaLaws.Pairing.plane_I_coeffs
#print axioms ThetaLaws.Pairing.plane_II_coeffs
#print axioms ThetaLaws.Pairing.prim_I_point
#print axioms ThetaLaws.Pairing.prim_I_plane
#print axioms ThetaLaws.Pairing.prim_II_point
#print axioms ThetaLaws.Pairing.prim_II_plane
#print axioms ThetaLaws.Pairing.octic_step
#print axioms ThetaLaws.Pairing.sigma_symbol
#print axioms ThetaLaws.Pairing.sigma_eq_w
#print axioms ThetaLaws.Pairing.law67
#print axioms ThetaLaws.Pairing.pairing_eq
#print axioms ThetaLaws.Pairing.sha67_iff
#print axioms ThetaLaws.Pairing.quartic_step
#print axioms ThetaLaws.Pairing.norm_gamma
#print axioms ThetaLaws.Pairing.Ring67.e2_eq
#print axioms ThetaLaws.Pairing.Ring67.e3_eq
#print axioms ThetaLaws.Pairing.Ring67.point_on_H1
#print axioms ThetaLaws.Pairing.Ring67.point_on_H3
#print axioms ThetaLaws.Pairing.Ring67.L1L3_at_point
