import ThetaLaws.Congruences.Prime
import ThetaLaws.Congruences.ModP
import ThetaLaws.Congruences.Hexagonal
import ThetaLaws.Congruences.PropT
import ThetaLaws.Congruences.RootInert
import ThetaLaws.Congruences.Higher
import ThetaLaws.Congruences.SignsInert
import ThetaLaws.Congruences.Kappa
import ThetaLaws.Congruences.TheoremC
import ThetaLaws.Congruences.PropTEval
import ThetaLaws.Congruences.RootSplit
import ThetaLaws.Congruences.Local2
import ThetaLaws.Congruences.RootRam
import ThetaLaws.Congruences.RootEis
import ThetaLaws.Congruences.Quartic
import ThetaLaws.Congruences.PropQ
import ThetaLaws.Congruences.Models
import ThetaLaws.Congruences.Axioms

/-!
# The algebra and finite checks behind the congruences and root numbers

Core Lean only, no Mathlib, and no law-(19) module. Each proof page cites deep theorems; here they are explicit
hypotheses, named after their sources, and Lean certifies the algebra that combines them. A real number is an
element of a field `R` of characteristic 0, standing for `ℝ`, and `x ≡ y (mod p)` between such numbers is `CongP`:
`x - y` is `p` times a rational with denominator prime to `p`.

## Shared

* `IsPrime`, `IsPrime.dvd_mul`, `IsPrime.int_dvd_mul`: primes and Euclid's lemma (`Prime.lean`).
* `fermat_nat`, `fermat_int`, `fermat_int_unit`: Fermat's little theorem, by Ivory's permutation argument.
* `CongP`, `PInt`, `PUnit`, `congP_int`, `CongP.fermat`, `CongP.fermat_one` (`ModP.lean`): congruences mod `p`
  between `p`-integral reals, which between integers are `p ∣ m - n`; and `c^p ≡ c` for a `p`-unit `c`.

## `proofs/hexagonal-congruences.md`: (39), (40) and (46) at split `p` (`Hexagonal.lean`)

Hypotheses, for each theorem as it needs them:

* `hidaTilouine_betinaHsieh_48`: (48) for `E : y² = x³ + 1` or its twist by `-4`, `-8` or `8`, with that curve's
  own period, as weights-p-adic.md proves it from Hida–Tilouine, Theorem II, and Betina–Hsieh (4.13).
* `waldspurger_purkait_29`: a line of (29), as twists-29.md proves it from Waldspurger via Purkait, Cor. 5.2.
* `rodriguezVillegasZagier_42`: a line of (42), as rvz-twists.md proves it from Rodriguez Villegas–Zagier.
* `birch_maninDrinfeld_period`: the twist's period is `c` times `Ω/√3` or `Ω/√6`, `c` a `p`-unit. The page
  takes these periods up to `ℚ^×` from Birch and Manin–Drinfeld; PARI gives `c = 1`, or `1/2` for one convention
  of `Ω⁻(E^{(8)})`, so `c` is a `p`-unit at every `p ≥ 3`.
* `irelandRosen_euler2`, `irelandRosen_euler3_reciprocity`: `4^m = 2^{(p-1)/2} ≡ (2/p)` and
  `3^{2m} ≡ (3/p) = (p/3)`, Euler's criterion, the supplement for 2 and quadratic reciprocity.
* `Reals.om_eq`: `6πθ₄(√-3)²/√(9 + 6√3)` is the real period `Ω`, the note to (29) (Chowla–Selberg).

By step of the proof page:

* **Periods**: `rescale`. (48) does not see a factor `c` prime to `p` in the period, as `c^p ≡ c`.
* **(39), the reduction of each `X_χ` to `V`**: `X_eq_V` (`X_1 = 3^{-t} V_{E, Ω}`,
  `X_{-4} = 3^{-t} V_{E^{(-4)}, Ω/√3}`, `X_{-8} = 3^{-t} V_{E^{(-8)}, Ω/√6}`) and `X8_eq_V`
  (`X_8 = 3^{-(3p-1)/4} V_{E^{(8)}, Ω/√6}`).
* **(39), the right sides from (29)**: `rhs29_p`, `rhs29_mp`, `rhs29_m2p`.
* **(39)**: `law39_X1`, `law39_Xm4`, `law39_Xm8`, `law39_X8`, the four lines; `law39_X8` includes
  `3^{-(3p-1)/4} ≡ 3^{(p-3)/4}`.
* **(40), first line**: `law40`, from (39) and (42), and `law40_of_48_29_42`, from (48), (29) and (42) alone.
  The statement is `p ∣ 4^m (I(2p) - J(2p))² - 6 (3 - (2p/3)) 3^m u(m)²`.
* **(46), first two lines squared**: `law46_sq1`, `law46_sq2`, the congruences of the page's two bullets;
  `lambda1_sq`, the note `Λ₁² ≡ 2 (3 - (p/3)) (2/p) 3^m`; `law46_lines_squared`, the squares of the two lines;
  and `law46_of_48_29_42`, all of it from the cited laws.

Where the formal statements are weaker than the page:

* The real numbers are elements of an abstract field of characteristic 0, not `ℝ`. `√(2p)` is written `√2 √p`,
  and the identifications `E^{(-4)} ⊗ (p) ≅ E^{(-p)}` and `L(ψ^{2k-1} ⊗ χ_D, k) = L(ψ_{E^{(D)}}^{2k-1}, k)` are
  built into how the hypotheses are stated.
* `p ≥ 5` is assumed, as (48) needs `p ∤ 6N`. The page does not check that the rational factor `c` of the period
  is prime to `p`; it is a hypothesis here.
* The signs `(2/p)Δ(μ)`, `(p/3)Δ(μ)`, the third line of (46) and the second line of (40) are not formalized; the
  page has no proof of them.

## `proofs/root-numbers.md`: Proposition T, Lemma C and the class checks

* **Proposition T**: `PropT.propT` (`PropT.lean`). The identity of local phases, with the primes of `𝔫` indexed
  by `i < k`, from hypotheses for each step: `tate_3_5_4` (the root number is the product of the local phases,
  [Tate (3.2.5), (3.2.6.1), (3.5.2), (3.5.4)] and Lemma R), `tate_3_2_6_3` (the constant at `𝔭ᵢ`),
  `hecke_triviality` (`Φ^u` trivial on `πᵢ ∈ K^*`, with [Neukirch VI (8.1)]), `neukirch_tame` ([Neukirch V (3.4)]),
  `tate_eps_eta` (`ε(η, 1/2) = 1`, [Tate (3.1.2), (3.5.4)]). `pairs_cancel` is the step where each `(πᵢ/𝔭_l)`
  appears twice.
* **Lemma C at 2**, inert fields: `RootInert.Inert.Symbol2.eq_hil`. A quadratic Hilbert symbol `(·,·)₂`, as a
  function of `2^α y` with `y` mod 8 (`Symbol2`: [Neukirch V (3.2)] and Hensel, [Neukirch II (5.5)], and
  `pari_nfhilbert`, the Gram matrix from PARI's `nfhilbert`), is the Gram form of the coordinates that the check
  computes. `checkWith_congr`: the check sees the symbol only at those classes. Bimultiplicativity is stated for
  classes of units; on all codes it is contradictory, as the code 0 absorbs products. `symbol2_nonempty`: the Gram
  form of `Inert.model` satisfies `Symbol2`, so the hypotheses are consistent.
* **(131) and (136) at `d = 11, 19, 43, 67, 163`**: `RootInert.law131_inert`. At all 48 classes mod 8, 8 units and
  `j = 0, 1, 2` (1,152 cases per field), Proposition T's right side, with Tate's local constants and exact Gauss
  sums in `ℤ[ζ₈]`, is the law's. `law131_control`: without `(-1)^{[d ∣ N(D)]}` it holds at 288 of 1,152, as in
  `local.py`. Entered: the five Gram matrices. Recomputed: the characters `ε_u`, `e`, `w`, the conductors, every
  Gauss sum, and the comparison.

Where the formal statements are weaker than the page: Proposition T takes the local phases as given elements of a
commutative ring, and the class check is an identity of exponents of `ζ₈` with the evaluation of each phase by
Tate's formula written into `lhsWith`. The Gauss sum at `√-d` enters by its value `((2/d) i)^e`, which rests on
Gauss's sign [IR, Ch. 6 §4].

`PropTEval.lean` evaluates Proposition T's right side at any place: conductors, `ψ_v`, exact Gauss sums in
`ℤ[ζ₂₄]`, and the phases as `ζ₂₄^k ρ^m`, `ρ = z₇/|z₇|` of infinite order.

* **(131) and (136) at `d = 7`**: `RootSplit.law131_d7`. Two places over 2, `(z₇)` and `(z̄₇)`, and `√-7`. At all
  48 classes of `π` mod `8√-7` and 16 units, 768 cases at `j = 0` and 1,536 at `j = 1, 2`, the right side is the
  law's, with `z₇/|z₇|` carried as `ρ`. Hypothesis `Sym7`: Serre's formula at the places over 2 [Serre, III.1.2]
  and the tame formula at `√-7` [Neukirch V (3.4)]. The Gauss sum at `√-7` is computed in `ℤ[ζ₇]` and compared
  with `±7 G₇`, `G₇ = i√7` by Gauss's sign. `law131_d7_control`: without `(-1)^{[√-7 ∣ D]}` 192 and 384 hold,
  without `(z₇/z̄₇)^s` 480 and 960, three times `local.py`'s counts.
* **(132) at `d = 2`**: `RootRam.law132`, and **(133) at `d = 1`**: `RootRam.law133_i`. The ramified place over 2,
  with `Local2.Two.Symbol2` (Lemma C for any `𝒪 = ℤ[x]`), at all 32 classes; controls 16, 28 and 28 as in
  `local.py`. `symbol2_nonempty`: models exist.
* **(133) at `d = 3`**: `RootEis.law133_sqrt3`, at 2 and `√-3`, 384 cases, with `NeukirchTame` at `√-3`, and
  `lemmaE_finite`, the checks of `chi0.py` on `F` of Lemma E. Control 360 and 192 as in `local.py`.

Entered tables: the Gram matrices at `d = 1, 2, 3` (PARI's `nfhilbert`), the `ε_E` basis values at `d = 2`, the
`c_u` tables of (133), and the `χ` and `η` tables at `d = 7` and `d = 3`, which `decide` recomputes.

## `proofs/root-numbers-higher.md`: (127) and (130) (`Higher.lean`)

* **Propositions Q and S, the pairs**: `Higher.pairs_symbol`. Over the primes with odd exponent,
  `Π_j Π_{l ≠ j} (π_l/π_j)₂ = Π_{j < l} (π_l/π_j)₂ (π_j/π_l)₂`, the step before the product formula turns each pair
  into a Hilbert symbol.
* **Proposition S, the induction**: `Higher.propS_induction`. The finite check of `sextic_root.py` implies
  `A(u, X) Λ = 1` at every `D`. The check enters as the hypotheses `sexticRoot_one`, `sexticRoot_odd`,
  `sexticRoot_even`, with `H` multiplicative and trivial on squares.
* **(127), the 2,048 triples**: `Quartic.law127_finite` (`Quartic.lean`). For each `m, n < 4` and `P` mod 32 the
  conductor and the Gauss sum of `Φ_D` at `1 + i` are computed exactly in `ℚ(ζ₅₁₂)` and
  `e_𝔮² = i^m ζ₈^n (u, P)_{𝔮,2} (-1)^{log₂ c + k}` holds. Hypotheses: `Symbol4`, the quartic symbol at `1 + i`
  (bimultiplicative on units mod 32, PARI's values on generators by the product formula); `RootRam.F1.Symbol2`; and
  `pari_elllocalred`, the bit `log₂ c + k` of Tate's algorithm (entered: 128 masks). `quartic_control`: 1,280 and
  640 without each factor. `primary_sq`: the quadratic symbol of two primary units mod 8 is 1.
* **Lemmas J and P and Proposition Q, first claim**: `PropQ.lemmaJ_jacobi` (the `ℤ[i]` step: `-χ(-1)J` is primary,
  divisible by `π` and of norm `p`, so it is `π`), `lemmaJ_gauss`, `lemmaJ_sign`, `lemmaP_split`, `lemmaP_inert`,
  `propQ` (`PropQ.lean`). The Ireland–Rosen facts on Gauss and Jacobi sums, the Legendre and Jacobi symbol laws, and
  Tate's formula for the local constant are hypotheses. `primary_pairs` is the finite part of `pairs_trivial`.
* Not formalized: the 414,305,280 cases of `sextic_root.py`, Lemmas E and S, and the first claim of
  Proposition S.

## `proofs/congruences.md`: the 2-adic identities and `κ_d`

* **Corollary Q's table and (∗), at `d = 11, 19, 43, 67, 163`**: `RootInert.signs_inert` (`SignsInert.lean`). At
  all 48 unit classes mod 8: `e₂(η ω_{1/2}) = -i ζ_E²` where `N x ≡ 3`, `e₂(η ω_{1/2}) (√-d, x)₂ = (2/d) ζ_E²` where
  `N x ≡ 1 (mod 4)`, and `μ(x) = -ζ_E² (√-d, x)₂`, for every `Symbol2`, given `ζ_E² = -1` (`lemmaA_zetaE_sq`,
  Lemma A). `signs_control`: with `+i` for `-i` none holds. `d = 7` and `d = 2` are not formalized.
* **Lemma K**: `Kappa.lemmaK`, `Kappa.kappa_table` (`Kappa.lean`). `κ_d = G₂^* G₄/G₆` in `ℚ` at all seven `d`, from
  the models and the kernel polynomials, with `zagier_hecke` (Hecke's trick) and `pari_ellisomat` (the kernel
  polynomial; entered: its degree and `x^{n-1}` coefficient) as hypotheses. `c4_c6` checks `c₄, c₆` against PARI,
  and `c6_sign` gives `sgn c₆ = ζ_E²`, the last step of (56).

## `proofs/congruences.md`: Theorem C, Proposition P and Corollary Q (`TheoremC.lean`)

* **Theorem C, the last step**: `TheoremC.theoremC`. In a commutative ring with an ideal `I` for `p𝔇`, (4.13) of
  [BH] at `λ_A` and `λ_B` (`betinaHsieh_4_13`, with the page's list of factors) and the two Euler factors
  `≡ E_φ` give `(-1)^{m-1} (m-1)! Ω_p^{m-1} R_m/2 ≡ λ_𝔭(2ϑ) ε(0, λ_𝔭)^{-1} L(φ, 1)/c_E`.
* **Wilson's pairing**: `TheoremC.reflection`, `x! (p-1-x)! ≡ -(-1)^x`, from Wilson's theorem as the hypothesis
  `wilson`; `half_sq`, `((p-1)/2)!² ≡ -(-1/p)`; `orbit_factorials`, the factorials of Proposition P.
* **Corollary Q, the square**: `TheoremC.corollaryQ_sq`, from Theorem C, `wilson_half`, Lemma H (`lemmaH`) and
  `ε(0, λ_𝔭)²` (`tate_gauss_sq`).
* Not formalized: the measure itself and the derivation of the factors of (4.13), Lemma W, (‡), the laws of
  Proposition P, Theorem D, and the substitutions after Corollary Q's square, which combine it with Proposition T
  and the 2-adic identities above.

## The hypotheses can hold (`Models.lean`)

A theorem whose hypotheses contradict each other says nothing, and a clean build cannot tell.

* `Models.symbol4`: a `Symbol4`. A pairing bimultiplicative on units mod 32 is fixed by its values on `i`, `3i`,
  `1 + 2i` and `1 + i`, and mod 4 the orders 4, 8, 16 of the units put no condition on them. So four rows of `S4`
  define it, and the rows of `-1 = i²` and `i` must follow; they do. `Models.chi`, the three exponents mod 4, is a
  character on all 262,144 pairs of units (`decide +kernel`). `Models.law127_hyps`: with `RootRam.F1.Symbol2`, the
  hypotheses of `law127_finite` hold together.
* `Models.sym7`, `Models.law131_d7_model`: `Sym7` at Serre's and the tame formula. `Models.law133_hyps`: a
  `Symbol2` at `d = 3` with `NeukirchTame` at the tame formula.
* `Models.theoremC_model`: Theorem C's hypotheses in `ℚ` with the zero ideal.
* `Hexagonal.Reals` is not modelled: core Lean has no field of characteristic 0 with `√2`. It holds in `ℝ`, where
  nothing ties `sq` to `9 + 6√3`, so `om = 6πθ²/sq` meets `om_eq`.

The other cited facts are arguments of the theorems, not structures, and are not checked here.

`Axioms.lean` prints the axioms of each main theorem: only `propext`, `Classical.choice` and `Quot.sound`. No
theorem uses `sorry` or `native_decide`; the class checks use `decide +kernel`.
-/
