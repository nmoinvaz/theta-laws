import ThetaLaws.Pairing.Zn
import ThetaLaws.Pairing.Lw
import ThetaLaws.Pairing.Model
import ThetaLaws.Pairing.Local82
import ThetaLaws.Pairing.Check82
import ThetaLaws.Pairing.Bridge82
import ThetaLaws.Pairing.Cone82
import ThetaLaws.Pairing.Odd82
import ThetaLaws.Pairing.Octic
import ThetaLaws.Pairing.Law82
import ThetaLaws.Pairing.Law67
import ThetaLaws.Pairing.Two
import ThetaLaws.Pairing.Local67
import ThetaLaws.Pairing.Check67
import ThetaLaws.Pairing.Bridge67
import ThetaLaws.Pairing.Points67
import ThetaLaws.Pairing.Models

/-!
# The pairing laws (82) and (67)

Core Lean only, no Mathlib. `proofs/two-adic-2.md`, Section 10, proves (82) with Fisher's pairing for the
`√−2`-isogeny, Cassels, Burungale–Flach and Burungale–Tian, and a 2-adic check in `fisher2.py`. This library
formalizes the parts that are ours: the finite check, the algebra of the cone points, the reciprocity step and the
deductions that combine the cited results. The cited theorems are hypotheses, fields of structures named after
their source. Every finite check is `decide` or `decide +kernel`; no `native_decide`, no `sorry`, no `axiom`.
Law (67), `proofs/two-adic.md` Section 8 with Cassels's pairing, is formalized the same way, with its finite check
over `ℤ₂` (see the section on (67) below).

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
* `primI_point_odd`, `primI_plane_odd`, `primII_point_odd`, `primII_plane_odd` (`Odd82.lean`): the point and its
  tangent plane, halved, are primitive at every odd prime element of `ℤ[ν]` but `𝔭`, unless `3 ∣ N(λ)`. A prime
  dividing the last coordinate `ν(1 − ν)`, `νλ(1 + ν)`, `−λν(1 − ν)` or `−νλ(1 + ν)` divides `λ` or is an associate of
  `1 ∓ ν`, which the theorems above exclude.
* `disc_res_VW` (`Odd82.lean`): the discriminants of `V, W` are `±ν⁷` and their resultant `−ν¹⁰`, the finite part of
  *Only ν counts*; the good reduction of `C₂` it gives at the odd places stays inside `FisherFormula`.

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
* Primitivity at the odd places is stated for prime elements of `ℤ[ν]` (`IsPrimeZn`); that `ℤ[ν]` is a principal
  ideal domain, so that every odd place is such an element, is not formalized. The good reduction of `C₂` at odd
  places is inside `FisherFormula`.
* The planes are the tangent planes scaled to be primitive away from 2 and `𝔭`: `L_A` of row (I) is the tangent plane
  divided by `2xλ`, the others are halved. The page allows any such scaling.
* For (67), `ℤ₂` and `M_w` are not constructed either: `Z2Place`, `AtZ` and `AtZb` are structures of facts, and the
  criterion `hilW_unit` for `(γσ, β)_w` is a hypothesis. `AtTwo67` ties the signs of `Signs67` to these models:
  `A_v` is taken at any point of `D_Λ(ℚ₂)`, which is how the page and Cassels's formula use it, and `β` at `w` is
  given by its coordinates, not as the image of a global `β`.

## Law (67), `proofs/two-adic.md`, Section 8

**The algebra** (`Law67.lean`):

* `Ring67.e2_eq`, `Ring67.e3_eq`: `−sz⁴ = −10 − z` and `sz̄⁴ = −11 + z`, the constants `cassels7.py` uses.
* `Ring67.point_on_H1`, `Ring67.point_on_H3`, `Ring67.L1L3_at_point`, `Ring67.beta'_eq`: `(z̄²σ, σ, 0, 1)` is on
  `D_Λ` and gives `L₁L₃ = sβ'γ`, with `β' = 2β₀ − β` (*Reciprocity*).
* `norm_gamma`: `N(γ) = 2⁶3⁴`. `quartic_step`: `(σ/𝔓) ≡ (s/𝔭)₄ (mod p)`.
* `pairing_eq`: `⟨Λ, Λ'⟩ = (s/𝔭)₄ (z₇/𝔭)`, with `CasselsFormula67` (Cassels 1998 §7 as stated by Wang §2.2 and
  Lemma 2, and Fisher 2022 §1), `Reciprocity67` (the tame symbol at `𝔭` and Hilbert reciprocity in `K` and `M`) and
  `LocalIdentity67`.
* `sha67_iff`: `W ≡ 4 (mod 8) ⟺ ⟨Λ, Λ'⟩ = −1`, with `Sha67` (Cassels, Lemmas 5 and 8, Burungale–Tian,
  Burungale–Flach and (123)).
* `law67_of_identity`: the law, with `LocalIdentity67` as a hypothesis.

**The local identity `A_v = R_v` at the places over 2** (`Two.lean`, `Local67.lean`, `Check67.lean`,
`Bridge67.lean`). Both completions of `K` are `ℚ₂`; `ℤ₂` is an abstract ring known through `Z2Place`. At `z₇`,
`z ≡ 38 (mod 64)`, `s ≡ 3 (mod 8)` and `M_w = ℚ₂(σ)` is ramified, `β = b₀ + b₁σ`; at `z̄₇`, `z ≡ 27 (mod 64)`,
`s ≡ 5 (mod 8)` and `M_w` is unramified, `β = b₀ + b₁ω`, `ω = (1 + σ)/2`. As `λ ≡ 1 (mod 4)`,
`(x, λ) = (−1)^(v(x) ω(λ))`, so `A_v` needs only `v(L₁L₃)`, and only where `λ ≡ 5 (mod 8)`.

* `P67.wMask_ok`, `P67.wMask_group`: the unit norms `x² − (γσ/4)y²` (at `z₇`) and `x² − γσy²` (at `z̄₇`) mod 8 of
  `M_w(√γσ)`, recomputed from `γσ mod 32`, are the two masks, subgroups of index 2 of the units mod 8 (16 of 32 and 24
  of 48).
* `P67.cands_ok`: four points `(t, z₂)` per place (entered as data from a search) have `z₂² + e₂t²` a square class
  `4^j t₁²` mod 64 and `L₃ ≡ 2^v₃ o₃`, `o₃` odd, at the precision Hensel's lemma leaves.
* `P67.checkZ`, `P67.checkZb`: at all `64² = 4,096` classes of `(b₀, b₁) mod 64` per place, the 2,048 at `z₇` and 1,536
  at `z̄₇` with `λ ≡ 1 (mod 4)` have a candidate with `λ(z₂² − st²) ≡ 4^j t₃²`, `2L₁ ≡ 2^a o₁` with `o₁` odd, and
  `(−1)^((1 + a + v₃) ω(λ)) = (2z, λ)(β₀, −sλ)(γσ, β)_w` from the residues. `P67.nClasses_eq` counts the classes.
* `P67.control_z`, `P67.control_zb`: without `(γσ, β)_w` the identity fails.
* `Z2Place.core`, `AtZ.identity`, `AtZb.identity`: for every `β ∈ 𝒪_w*` with `λ ≡ 1 (mod 4)` and `β₀ ≠ 0`, `D_Λ` has a
  point over `ℚ₂` with `L₁L₃ ≠ 0`, and there `A_v = R_v`.
* `localIdentity67`: `LocalIdentity67` from `AtTwo67`.
* `law67`: `W(p) ≡ 4 (mod 8) ⟺ (√−7/𝔭)₄ = −(z₇/𝔭)`, with `Sha67`, `CasselsFormula67`, `Reciprocity67` and
  `AtTwo67`.

Hypotheses of the local identity:

* `Z2Place` (`Two.lean`): `ℤ₂` with a root `z` of `y² − y + 2`. `hensel` is the local square theorem (Serre II.3.3,
  Theorem 4); `hil_val` is Serre's formula for the Hilbert symbol of `ℚ₂` (Serre III.1.2, Theorem 1); `val` says every
  nonzero element is `2^a` times a unit; `red`, `lift`, `red_int`, `red_cong` describe the residue maps.
* `AtZ`, `AtZb` (`Bridge67.lean`): `z_red` names the place by `z mod 64`, and `hilW_unit` is the criterion for
  `(γσ, β)_w` on units, from the definition of the Hilbert symbol, the local square theorem in `M_w` and the
  ramification of `M_w(√γσ)/M_w`, in the finite form of the masks. At `z̄₇`, `zinv` is `1/z = N(ω)`.
* `AtTwo67`: `β` at both places, `λ ≡ 1 (mod 4)` and `β₀ ≠ 0` there, `R_v` as the product of its symbols, and `A_v`
  as `(L₁L₃(P_v), λ)_v` at any point `P_v ∈ D_Λ(ℚ₂)` with `L₁L₃(P_v) ≠ 0`, as Cassels's formula takes it.

**The points of `D_Λ'`** (`Points67.lean`), *Selmer group*: `Λ'` is soluble at the places over 2.

* `P67.candsD_ok`, `P67.checkD`: two points `(t, z₃)` per place, with `z₃² + e₃t²` a square class mod 64, and one of
  them with `λ(z₃² + st²)` a square class at each of the 16 classes `λ mod 64` with `λ ≡ 1 (mod 4)`.
* `AtZ.pointD'`, `AtZb.pointD'`: `D_Λ'` has a point over `ℚ₂` with `t ≠ 0` for every `λ ≡ 1 (mod 4)`, at both places.
  The points of `D_Λ` come with the local identity.

## Agreement with the Python check

fisher2.py splits classes of `β` to `ν⁹` and finds a local point per class (32,768 class-B classes per row). Lean uses
exact points of the fixed cone and a Hensel root of the other form, which fixes every symbol at `ν⁸` (8,192 class-B
classes per row). Both find the identities at every class, in both rows; there is no disagreement.

cassels7.py splits classes of `β` until its points fix every square class, to `2^10`, 17,672 classes at `z₇` and
48,072 at `z̄₇`, and finds `A_v R_v (γσ, β)_w = 1` at all of them. Lean fixes everything at `2^6` (2,048 and 1,536
classes with `λ ≡ 1 (mod 4)`): it uses `(x, λ) = (−1)^(v(x) ω(λ))` and exact points with a Hensel root of
`λ(z₂² − st²)`. Both find `A_v = R_v` at every class, at both places; there is no disagreement.
cassels7.py finds a point of `D_Λ'` at each class of `λ ≡ 1 (mod 4)` mod `2^8`; Lean at each class mod 64, from two
points per place. Both find a point everywhere.

## The hypotheses can hold (`Models.lean`)

A theorem whose hypotheses contradict each other says nothing, and a clean build cannot tell. `Models.lean` gives
the structures that carry only numbers values that meet every field at once:

* `Models.sha_both`: `FisherKernel` and `ShaInputs` in the cases `r = 1`; `r = 0`, `a = 2`; and `r = 0`, `a = 4`.
  Both sides of `sha_iff` occur.
* `Models.symbols73`, `Models.reciprocity73`: `SymbolsAtP` at the class B prime `p = 73`, and `ReciprocityL` at its
  `(σ/𝔓) = −1`.
* `Models.law67_both`: `Signs67`, `Sha67`, `CasselsFormula67`, `Reciprocity67` and `LocalIdentity67` with both
  answers of law (67).
* `Models.ring67F11`: `Ring67` in `𝔽₁₁`, `z = 5`, `σ = 3`.

`Local`, `Z2Place`, `AtZ` and `AtZb` describe `ℤ₂[√−2]`, `ℤ₂` and their Hilbert symbols, which core Lean does not
construct. Their cited fields hold in the real fields: `proofs/two_adic/criteria.py` reads `nuMask`, `mnuMask`,
`lMask` and `wMask` from this library and finds them equal to PARI's Hilbert symbols at every class and several lifts
of each. It also checks Serre's formula behind `hil_val` and both Hensel congruences; a corrupted copy of each
fails. `fisher2.py` checks the remaining link of `Inputs82`, `(σ, β)_w = (σ/𝔓)`, at the class B primes.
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
#print axioms ThetaLaws.Pairing.primI_point_odd
#print axioms ThetaLaws.Pairing.primI_plane_odd
#print axioms ThetaLaws.Pairing.primII_point_odd
#print axioms ThetaLaws.Pairing.primII_plane_odd
#print axioms ThetaLaws.Pairing.disc_res_VW
#print axioms ThetaLaws.Pairing.octic_step
#print axioms ThetaLaws.Pairing.sigma_symbol
#print axioms ThetaLaws.Pairing.sigma_eq_w
#print axioms ThetaLaws.Pairing.law67
#print axioms ThetaLaws.Pairing.localIdentity67
#print axioms ThetaLaws.Pairing.AtZ.identity
#print axioms ThetaLaws.Pairing.AtZb.identity
#print axioms ThetaLaws.Pairing.Z2Place.core
#print axioms ThetaLaws.Pairing.P67.checkZ
#print axioms ThetaLaws.Pairing.P67.checkZb
#print axioms ThetaLaws.Pairing.P67.nClasses_eq
#print axioms ThetaLaws.Pairing.P67.control_z
#print axioms ThetaLaws.Pairing.P67.control_zb
#print axioms ThetaLaws.Pairing.P67.cands_ok
#print axioms ThetaLaws.Pairing.P67.wMask_ok
#print axioms ThetaLaws.Pairing.P67.wMask_group
#print axioms ThetaLaws.Pairing.law67_of_identity
#print axioms ThetaLaws.Pairing.AtZ.pointD'
#print axioms ThetaLaws.Pairing.AtZb.pointD'
#print axioms ThetaLaws.Pairing.P67.checkD
#print axioms ThetaLaws.Pairing.P67.candsD_ok
#print axioms ThetaLaws.Pairing.pairing_eq
#print axioms ThetaLaws.Pairing.sha67_iff
#print axioms ThetaLaws.Pairing.quartic_step
#print axioms ThetaLaws.Pairing.norm_gamma
#print axioms ThetaLaws.Pairing.Ring67.e2_eq
#print axioms ThetaLaws.Pairing.Ring67.e3_eq
#print axioms ThetaLaws.Pairing.Ring67.point_on_H1
#print axioms ThetaLaws.Pairing.Ring67.point_on_H3
#print axioms ThetaLaws.Pairing.Ring67.L1L3_at_point
#print axioms ThetaLaws.Pairing.Models.sha_both
#print axioms ThetaLaws.Pairing.Models.symbols73
#print axioms ThetaLaws.Pairing.Models.reciprocity73
#print axioms ThetaLaws.Pairing.Models.law67_both
#print axioms ThetaLaws.Pairing.Models.shaNeg
#print axioms ThetaLaws.Pairing.Models.shaPos
#print axioms ThetaLaws.Pairing.Models.ring67F11
