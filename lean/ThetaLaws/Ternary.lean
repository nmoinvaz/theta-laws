import ThetaLaws.Ternary.Sums
import ThetaLaws.Ternary.Prime
import ThetaLaws.Ternary.Orbit
import ThetaLaws.Ternary.Biquadratic
import ThetaLaws.Ternary.Forms45
import ThetaLaws.Ternary.Twists45
import ThetaLaws.Ternary.Twists29
import ThetaLaws.Ternary.Theta31
import ThetaLaws.Ternary.Periods28
import ThetaLaws.Ternary.Integral28
import ThetaLaws.Ternary.Reading31
import ThetaLaws.Ternary.Count31
import ThetaLaws.Ternary.Moduli28
import ThetaLaws.Ternary.Lattice
import ThetaLaws.Ternary.RvzCount
import ThetaLaws.Ternary.RvzValue
import ThetaLaws.Ternary.RvzQi
import ThetaLaws.Ternary.RvzQ3
import ThetaLaws.Ternary.RvzF
import ThetaLaws.Ternary.RvzH
import ThetaLaws.Ternary.RvzP
import ThetaLaws.Ternary.RvzLaws
import ThetaLaws.Ternary.Descent27
import ThetaLaws.Ternary.Models
import ThetaLaws.Ternary.Inert190
import ThetaLaws.Ternary.Inert190At19
import ThetaLaws.Ternary.Inert255
import ThetaLaws.Ternary.Inert256

/-!
# The finite arithmetic of the ternary-form proofs

Core Lean only, no Mathlib. `proofs/twists-28.md`, `proofs/twists-29.md` and `proofs/twists-45.md` prove laws on
`hexagonal.md` and `sqrt-7.md` through Waldspurger's theorem and reciprocity laws, and `proofs/rvz-twists.md`
proves (41)–(44) through Rodriguez Villegas–Zagier's method, `proofs/inert-190.md` proves (190) at
`d = 11` and 19 through Waldspurger's corollary, and `proofs/inert-255.md` proves (255) in its Cassels–Tate
form at `d = 43` and 163. Those cited theorems stay
hypotheses: arguments named after their source, with the paper and theorem number in their docstrings. This
library proves the parts that are the proofs' own: the counts, the class tables and the algebra that joins the
cited results.

## Formalized, by step of the proof

**`twists-28.md`, Step 3, the first line of (26)** (`ThetaLaws/Ternary/Orbit.lean`, `Biquadratic.lean`):

* `sum3_even`, `cnt3_orbits`: the sign changes fold a sum over `[-B, B]³` onto the octant, with weights 1, 2, 4
  and 8 for orbits with three, two, one and no zero coordinates.
* `two_squares_unique`: `p = a² + b²` with `a` odd and `a, b > 0` in one way, from Euclid's lemma.
* `TwoSquares.count_1_4`, `count_1_9`, `count_4_9`, `count_1_16`, `count_9_16`: the binary counts
  `N_x, N_y, N_z`.
* `TwoSquares.J_mod8`, `TwoSquares.K_mod4`, `TwoSquares.parity`: `J ≡ 4 [3 ∣ a] (mod 8)`, `K ≡ 0 (mod 4)`, so
  `(J - 2K)/4 ≡ [3 ∣ a] (mod 2)`, at every prime `p ≡ 1 (mod 12)`.
* `ZI.irred_neg3`, `ZI.primary_neg3`, `ZI.irred_of_norm`, `ZI.primary_assoc`: `-3` is a primary prime of norm 9,
  and `±(a + bi)` gives a primary prime of norm `p`.
* `f9_step`: `π² ≡ ±1 (mod 3)` as `3` divides `b` or `a`.
* `quartic_neg3`: with biquadratic reciprocity, `(-3/p)₄ = -1` exactly when `3 ∣ a`; `(9 - 1)/4 = 2` is even.
* `v_symbol`, `quartic_eq_two_h`: `(-3/p)₄ = (h/p)(v/p) = (2h/p)` for `p = h² + 3v²`.
* `law26_first_line`, `law26_first_line_M`: the first line of (26), given Step 2.
* `law26_control`: `J(13) = 12`, `K(13) = 4` and the two symbols at `p = 13`.

Hypotheses, in `Law26Hyp`: `EulerCriterion`, `JacobiReciprocity`, `SecondSupplement` (Ireland and Rosen,
Ch. 5) and `BiquadraticReciprocity` (Ireland and Rosen, Ch. 9, §9, Theorem 2); `BiquadraticNeg3.lean` proves the case
the theorems use, and `law26_first_line_proved` has no such hypothesis. Step 2,
`M_p/√c₂ = ±(J - 2K)/4`, is the hypothesis `step2` of `law26_first_line_M`; `step2_first` proves its square.

**`twists-45.md`, Steps 3–7, law (45)** (`ThetaLaws/Ternary/Forms45.lean`, `Twists45.lean`):

* `Q4`, `Q7`, `Q12`, `Q13`, `rQ`, `thetaS`, `thetaI`, `Θ`: Dombrowsky's forms and `Θ(d)`, by counting over
  `[-d, d]³`. `box_all` shows that box holds every solution, and `Q4_sos` … `Q13_sos`, `rQ4_box` … `rQ13_box`
  shrink it for `d ≤ 94`. `cnt3_even`, `two_thetaS`, `two_thetaI`: the counts are even, so `Θ(d) ∈ ℤ`.
* `cls`, `allClasses`, `cls_mem`, `leg7_two`: Step 3, the 16 classes from `d mod 8` and `(d/7)`, and
  `(2p/7) = (p/7)`.
* `table45_ok`: Step 4's table. At the 16 representatives `Θ(d)` is recomputed and nonzero,
  `Λ = r√(d/D)/(2r₀)`, `κ = Λ/Θ²` and `κ = kappaC(cls d)` hold exactly, and the 16 classes are distinct.
  `table45_first_line`: `κ = ½(3 - (d/7))` on the first 8.
* `kappa_all`: `Λ(d) = κ Θ(d)²` at every squarefree `d > 0` prime to 7, the all-class constant.
* `law45_first_line`: the first line of (45), both equalities, every prime `p ≡ 3 (mod 4)` other than 7.
* `step5_exponents`, `chi2_three_mod4`, `step5`: Step 5's exponents, `(2/p) = -(-1)^m`, and
  `7^{m+1} Z² ≡ 2^{6m+3} L ⟹ Z² ≡ (p/7)(-7)^m L (mod p)`.
* `step6_sigma_odd`, `step6_third`, `step6_fourth`: Step 6, `σ² ≡ (-7)^m` and the squared third and fourth
  lines.
* `step7_table`, `kappaC_51`, `law51_lvalue`, `law51_squared`: Step 7, `κ = 2(3 + (d/7))/k²` on the classes of
  `d ≡ 1 (mod 4)`, and (51) squared from the square-root identity, with its converse.

Hypotheses: `Waldspurger45` (Purkait, Corollary 5.2, with the membership of Steps 1–2 and Serre's classes),
`ModSym45` (the 16 values of `r` from PARI's modular symbols, with RVZ's period), `Reciprocity7` and
`SecondSupplement` (Ireland and Rosen, Ch. 5), (48) as the argument `h48` of `step5`, and `SquareRoot51` (the
open square-root identity of sqrt-7.md).

**`twists-29.md`, Steps 3–4, law (29)** (`ThetaLaws/Ternary/Twists29.lean`):

* `I`, `I_box`, `J_box'`, `K_box'`: the counts `I`, `J`, `K`, over boxes shown to hold every solution at `n ≤ 86`.
* `cls29`, `classes29a`, `classes29b`, `cls29_mem_a`, `cls29_mem_b`: the 4 classes of the first line and the 12
  of the second.
* `table29_ok`: Step 4's tables. `J - 2K` at `d = 5, 13, 17` and `I - J` at the 12 `n` are counted, each row's
  law is an exact equality of rationals, and the rows fill the classes once each.
* `law29_first`, `law29_first_counts`, `law29_one`: the first line at every squarefree `d ≡ 1 (mod 4)` prime to 3,
  with `w(d)`, and with `J(d) - 2K(d)` at `d > 1`; `J(1) - 2K(1) = -2`.
* `law29_second`: the second line at every squarefree `n > 0` prime to 3 with `n ≢ 3 (mod 4)`.

Hypotheses: `Waldspurger29` (Purkait, Corollary 5.2, with Steps 1–2 and Serre's classes), `Step1w` (Step 1's
`w(d) = J(d) - 2K(d)` at `d > 1` and `w(1) = 2/3`, from PARI with Sturm's bound) and `ModSym29` (the 16 values of
`r` from PARI's modular symbols).

**`twists-28.md`, Step 1, the second line of (31)** (`ThetaLaws/Ternary/Theta31.lean`, `Reading31.lean`):

* `th`, `mulS`, `prod3`, `count`, `lhs31`, `rhs31`, `wantL`, `wantR`: theta series and their products to `q^N`.
* `step1_sides_400`, `step1_left_400`, `step1_right_400`: part 1 of `check28.py`, the two sides equal to `q^400`
  and each equal to its reading as counts.
* `Tri`, `P1`, `P2`: the coefficients of the two sides at `qⁿ`, as numbers of representations. `sumZ_reindex`,
  `sum3_reindex`, `tri_scale`: `θ_{s² a}` counts `a x²` with `s ∣ x`.
* `P1_reading`, `P2_reading`: the four bullets at every `n`; the right side by its weights on the 216 residues
  mod 6 (`Wfin_res`).
* `step1_sturm_range`: the two sides agree at `n ≤ 36`.
* `law31_second`: `J'(m) - 3K'(m) = J(2m) - I(2m)` at every `m ≡ 1 (mod 3)`, under `Sturm31F` (Shimura's
  `θ_t ∈ M_{1/2}(4t, (t/·))` and Sturm's bound 36).
* `getD_mulS`, `th_sum`, `sum3_swap13`, `count_eq` (`Count31.lean`): the entry of the list `count a b c N` at
  `n ≤ N` is `Tri a b c n`, the number of representations.
* `wantL_entry`, `wantR_entry`, `step1_counts_400`: so the three checks to `q^400` give
  `J'(m) - 3K'(m) = J(2m) - I(2m)` at every `m ≡ 1 (mod 3)` with `2m ≤ 400`, with no hypothesis.

**`twists-28.md`, Steps 2 and 4** (`ThetaLaws/Ternary/Periods28.lean`, `Integral28.lean`), over any ordered field
`R` standing for `ℝ`:

* `Roots`, `Roots.t_sq`, `Roots.f_eq`, `Roots.u_t3`: `3^{1/2} = (3^{1/4})²`, `12^{1/4} = √2 · 3^{1/4}` and
  `√(2 + √3) · 3^{3/4} = √(9 + 6√3)`, from the defining equations and signs.
* `step2_first`, `step2_second`: `M_p² = c₂ (J - 2K)²/16` and `(M'_p)² = (I(2p) - J(2p))²/64`, from the cited
  formulas in `Step2Hyp`; `step2_third`, `step2_fourth`: the third and fourth lines squared.
* `J_two_mod8`, `I_two_mod8`, `step2_integral`: `J - 2K ≡ 0 (mod 4)` and `I(2p) ≡ J(2p) ≡ 0 (mod 8)`.
* `period_minus`, `step4_first`, `step4_second`: Step 4, each squared line of (30) and (31) against `Z₁`, `Z₂`
  and `Z₃`.

Hypotheses: `Step2Hyp` (the first lines of (9) and (10) with `M_p`, `M'_p` from `congruent-hexagonal.md`, (29)
at `p` and `2p`, the periods `Ω⁺`, `Ω⁻` and the theta constant relation).

**`twists-28.md`, Step 4, the complex moduli** (`ThetaLaws/Ternary/Moduli28.lean`), with `ℂ` as `R × R`:

* `modulus_Q`: `|Q_q|² = √n` from (7), `Q_q² = ρ g` with `|ρ| = 1` and `|g|² = n`.
* `unit_line_iff`: a line holds up to a factor of modulus 1 exactly when its squared form holds.
* `step4_first_moduli`, `step4_second_moduli`: (30), first line, up to its factors of modulus 1, holds exactly when
  `Z₁(n)`; (30), second line, and (31), first line, exactly when `Z₂(n)` and `Z₃(n)`.

Hypotheses: (7) as `h7`, `hρ`, `hg`; (29) at `n` and `2n` and the periods, as in `step4_first` and
`step4_second`.

**`rvz-twists.md`, Step 2 and Lemma B of Theorem F, (41)–(44)** (`ThetaLaws/Ternary/Lattice.lean`,
`RvzCount.lean`, `RvzValue.lean`, `RvzQi.lean`, `RvzQ3.lean`). `𝒪_K = ℤ[ω]` is `ℤ²` with `ω² = dl ω - c0` for
`ℚ(√-7)`, `ℚ(i)` and `ℚ(√-3)` (`F7`, `F4`, `F3`).

* `rsum`, `rsum_sub`, `thetaO`, `thetaO_ideal`, `rsum_unit`: `Σ_{Q(v) = N} W(v)` over a box shown to hold every
  solution, invariant under a norm-preserving bijection; `Θ_{𝒪}(tw)` and its sublattices `π𝒪_K`, by
  `β ↦ πβ`, and the unit substitution `β ↦ uβ`.
* `step2_RVZ`, `step2_41`, `step2_44a`, `step2_44b`, `step2_43a`, `step2_43b`, `step2_43c`, `step2_42a` …
  `step2_42d`, `step2_42_sum`, `step2_42_cross`: the lemma of Step 2 at every `N`, each `Φ` as
  `Σ a_t Θ_{𝒪}(t w)` with the table's `a_t`, and `Φ₂ + Φ₄ = 2Θ_{𝒪}(4w)` and `Re Φ_× = Θ_{𝒪}(4w)` for (42) at
  `χ = 1`. The weights are checked on residues mod 4.
* `HeckeSum`, `certify`: Lemma B from a certificate. With `D = c₁ W_θ - c₂ W_L` and
  `Y = (1 - z) Σ_{e < E} z^e D(π^e ·) + z^E D(0)`, `z Y(πβ) = Y(β) - (1 - z) D(β)`; if also the unit average
  of `Y` at `β` prime to `π` vanishes, `S(D) = 0`. Both are checks on `α mod 8`.
* `Hecke7`, `Hecke4`, `Hecke3`, `zeta_two`, `zeta_four`, `zeta_unit`, `LWu_period`: Hecke's sum with
  `z = ε_K(π) f₀(π)` and `φ_u = ε_K(u) f₀(u)`, reduced to integers of `𝒪_K` at `p mod 4` or `p mod 3`.
* `lemmaB_RVZ`, `lemmaB_41`, `lemmaB_44a`, `lemmaB_44b`, `lemmaB_43a`, `lemmaB_43b`, `lemmaB_43c`,
  `lemmaB_42a`, `lemmaB_42b`, `lemmaB_42c`, `lemmaB_42d`, `lemmaB_42sum`: `S_θ = κ L` at every `p`, with the
  table's `κ` (4, 0 or 2 by `p mod 4` over `ℚ(i)`; `4/3`, and 4 or 0 by `p mod 3`, over `ℚ(√-3)`), and
  `κ_+` (0 at `p ≡ 1 (mod 3)`, 4 otherwise) for `Φ₂ + Φ₄` in (42) at `χ = 1`.
* `theoremF`, `thmF_RVZ`, `thmF_41`, `thmF_44a`, `thmF_44b`, `thmF_43a`, `thmF_43b`, `thmF_43c`, `thmF_42a`,
  `thmF_42b`, `thmF_42c`, `thmF_42d` (`RvzF.lean`): Step 5, Theorem F at every row and its `p`, from Lemma B.

Hypotheses: `Hecke7`, `Hecke4`, `Hecke3`, Hecke's continuation of `S_s(𝒪_K, ε_K W)` to `s = 0` (RVZ (16) and
Hecke), as linearity and the substitutions `α = πβ` and `α = uβ` on weights periodic mod 8; `FHyp`, Steps 1
and 3 of Theorem F (RVZ (23) and (9); Hecke's Eisenstein series and RVZ (16), with Step 2). The identity
`L(ψ^{2k-1} ⊗ χ, k) = S(𝒪_K, W_L)` of the setting is how `theoremF`'s `L` is read.

**`rvz-twists.md`, Lemmas H and P and the laws** (`RvzH.lean` over a field standing for `ℂ`; `RvzP.lean` and
`RvzLaws.lean` over an ordered field standing for `ℝ`):

* `lemmaH_even`, `lemmaH_odd`, `lemmaH_vanish`, `lemmaH_sq`, `lemmaH_sq_odd`: Lemma H. `θ_{(2h)} = (-8)^h ∂^h f` for
  `θ₃`, `θ₂`, `θ₄`, and `θ_{(2h+1)}[1/2; 1/2] = 2(-8)^h ∂^h η³`, from a theta series as a linear sum over
  `n ∈ ℤ + μ`; the other parities vanish under `n ↦ -n`; and the squares at real points.
* `Sextic`, `lam_sqrt7`, `lam_zprime`, `lam_i`, `lam_sqrt3`, `lam_z3`: each `λ = θ₂⁴/θ₃⁴` of Lemma P is a root of the
  sextic for its `j`, with `λ(1 - λ) = 1/256, 16, 1/4, 1/16, 1`.
* `pos_pow_inj`: positive roots are unique. `P7Hyp`, `P4Hyp`, `P3Hyp` and their theorems `theta_sq`, `eta_cube`,
  `zprime`, `ztheta`, `theta4`, `omega`, `modulus`: P7, P4 and P3.
* `geom`, `id41`, `id44a`, `id44b`, `id43a`, `id43b`, `id43c`, `id42a`, `id42b`, `id42c`, `id42one`: the constants
  of each law.
  Both sides are products of powers with exponents linear in `m`, so each identity follows from `m = 0` and one
  common ratio.
* `law41`, `law44a`, `law44b`, `law43a`, `law43b`, `law43c`, `law42a`, `law42b`, `law42c`, `law42_zero`: (41), both
  lines of (44), the three lines of (43), the lines of `X_{-4}`, `X_{-8}` and `X_8` in (42), and `L = 0` from the
  zeros row. Each applies `theoremF` to its row, with Lemma B's `κ`, Lemma H squared, `T_f` by its definition and
  Lemma P.
* `law42_one`, `law42_one_zero`: the line of `X_1` in (42). At `h ≢ 2 (mod 3)`, `theoremF` on the sum row with
  `κ_+ = 4`, Lemma H at `θ₂` and `θ₄`, and Step 3's product give `g(h) ḡ(h)/(6 · 36^h) = ε_h X_1(2h+1)`. At
  `h ≡ 2`, `κ_+ = 0` forces `θ₂`'s derivative to vanish, so `g(h) = 0`, and the zeros row gives `L = 0`.

Hypotheses: in Lemma H, `H_{2h}(x) = (-4)^h h! L_h^{-1/2}(x²)` and its odd form (RVZ, below (10)), RVZ (9) at weights
1/2 and 3/2, Jacobi's `Σ n e^{πin²z + πin} = iη³`, and the parity of `H_p` and `e_n`; in Lemma P, Jacobi's
identities, `θ₃(τ) = e^{-πi/12} η((τ+1)/2)²/η(τ)` in modulus, the `SL₂(ℤ)` invariance of `Im(τ)^{1/2} |η(τ)|²`,
Chowla–Selberg's values and the real periods; in the laws, `theoremF`'s row and Lemma B's `S_θ = κ L`, the square
roots `√D`, `√D'` and `√(2y)` of the row, at `z'` and `z₃` the reality of `Z₄(m)` and `v(m)`, and for `X_1` the
real part of RVZ (23) at `a = 2` (Step 3), with `cos φ_h = ε_h √3/2`.

**`twists-28.md`, Step 5, the first line of (27)** (`ThetaLaws/Ternary/Descent27.lean`, with data from
`lean/scripts/descent27_tables.py` in `Descent27Data.lean`):

* `Local`, `cong`: `ℤ_q` as a commutative ring with residues mod `q^k`, inverses of elements prime to `q` and
  Hensel's lemma for square roots.
* `Quart`, `quart`, `Point`, `point_iff`: the quartics of the two descents, and a point with `M` or `e` prime to
  `q` as one with `e = 1` or with `M = 1` and `q ∣ e`.
* `refute`, `refute_sound`, `leaf`: a tree of residue classes of `m`, each closed by a value that is no square mod
  `q^j`, leaves no point. `certOK`, `cert_sound`: a value `≡ q^(2j) t²` gives one, by Hensel's lemma.
* `check2`, `check3`, `image_of_check`, `image_at_two`, `image_at_three`: the images at 2 and 3, from 384 and 48
  certificates and the trees at the 32 classes of `p ≡ 1 (mod 4)` mod `2^7` and the 3 of `p ≡ 1 (mod 3)` mod `3^2`.
  `check2_control`, `check2_control_p`: the check fails with 2 added to the image at 2, or with `p` taken out.
* `selmer`, `selClasses_card`: the Lemma, `Sel^φ(E') = ⟨−3⟩` and `Sel^φ̂(E'') = ⟨3⟩` where `τ = −1`, both with
  `p` where `τ = 1`.
* `law27_first_line`, `law27`: the Theorem, `M'_p` odd exactly where `τ = −1`.

Hypotheses: the fields of `Local` (Serre, *A Course in Arithmetic*, II.3.3, Theorems 3 and 4), the images at `p`
and `∞` from the Lemma's proof (`Places`), and in `Bsd27` the exact sequence of the 2-isogeny, Coates–Wiles,
Burungale–Tian (Theorem 1.1), Burungale–Flach (Corollary 2), Rubin's finiteness of Ш and the first line of (10).

**`inert-190.md`, Step 5, law (190) at `d = 11`** (`ThetaLaws/Ternary/Inert190.lean`):

* `Qp_bounds`, `Qm_bounds`: sums of squares bound each coordinate of a point of `Q₊ = n` or `Q₋ = n`, so a box
  holds every point.
* `Sp_box`, `Sm_box`: `S±(n)` is its sum over the box of each row.
* `table190_ok`: at one `m` in each of the 16 classes, the count `S`, the class, and `Λ = c± S²`, by
  `decide +kernel`; the 16 rows meet every class once.
* `law190`: `Λ(m) = c±(m) S±(7m)²` at every fundamental `-m` with `11 ∤ m`.
* `law190_consistent`: `Λ = c± S²` satisfies both hypotheses.

Hypotheses: `Waldspurger190` (Waldspurger's Corollaire 2 in the form of Pacetti and Tornaría, Theorem 4.12, with
Steps 1–3 of `inert-190.md`) and `ModSym190` (the 16 values of `Λ` from PARI's modular symbols).

**`inert-190.md`, Step 5, law (190) at `d = 19`** (`ThetaLaws/Ternary/Inert190At19.lean`):

* `Q19a_bounds` … `Q19h_bounds`: sums of squares bound each coordinate of a point of each of the eight forms.
* `TForm.S_box`, `gOf_box`: each count, and so `g±(m)`, is its sum over the boxes of each row.
* `table19_ok`: at one `m` in each of the 16 classes, the class and `Λ = c± g²` with `g` from the counts
  `S_Q(3m)` of three or five forms, by `decide +kernel`; the 16 rows meet every class once.
* `law190_19`: `Λ(m) = c±(m) g±(m)²` at every fundamental `-m` with `19 ∤ m`.
* `law190_19_consistent`: `Λ = c± g²` satisfies both hypotheses.

Hypotheses: `Waldspurger19` (Waldspurger's Corollaire 2 with Steps 1–3 of `inert-190.md` at `d = 19`) and
`ModSym19` (the 16 values of `Λ` from PARI's modular symbols).

**`inert-255.md`, Steps 5 and 7, law (255) at `d = 43` and 163** (`ThetaLaws/Ternary/Inert255.lean`):

* `group_ok`, `hcos_stab`: `Γ₀ = (V ⊕ V) ⋊ S₃` as 96 numbers, with identity, inverses and closure, and each
  `hᵢ(g)` in the stabilizer of the coordinate 0.
* `cup_eq_cor`: Step 5, `ξ₁ ∪ ξ₂ = Cor(y₁ ∪ y₂)` at all 9,216 pairs of `Γ₀`, by `decide +kernel`.
  `cup_control`: both sides take the value 1.
* `twist_square`: two members of the family in one class at 2 have `mm₀` a square in `ℚ₂`.
* `step7`, `law255_43`, `law255_163`: the twisting formula and one base case per class give `t ≡ 1 + n` at every
  member of the family.
* `law255_consistent`: the hypotheses at each `d` hold together.

Hypotheses: `Twist255` (Steps 3–6 of `inert-255.md`: Poonen–Stoll's definition of the pairing, Poitou–Tate
duality, reciprocity, and the field `P_d` from PARI), `Base43` and `Base163` (`ellrank`'s `s` and the count at the
base cases, from PARI).

**`inert-256.md`, Step 7, law (256) at 15 pairs `(d, q)`** (`ThetaLaws/Ternary/Inert256.lean`):

* `cls8`: the eight classes, the class at 2 of (255) and the Euler symbol of `-n` mod `q`. `euler_mul`: the
  symbol is multiplicative mod `q`. `euler_sq`: it is 1 or `q - 1`, from Fermat's little theorem.
* `twist_q`: two members of the family in one class at `q` have `(nn₀)^((q-1)/2) ≡ 1 (mod q)`, so `D' = D/D₀`
  is a square at `q` by Euler's criterion.
* `step7`: the twisting formula and one base case per class with `t + n ≡ κ` give `t + n ≡ κ` at every member.
* `table_d_q`: the eight base cases of each pair lie in the eight classes and give one `κ`, by `decide +kernel`.
* `law256_d_q`: `t + n ≡ t(-q*)` at every member, with `q* = q` or `4q` a base case with `n = 0`.
* `consistent_d_q`: the hypotheses at each pair hold together.

Hypotheses: `Twist256` (Steps 3–6 of `inert-256.md`, with `q` in `S`) and `Base256` (`ellrank`'s `s` and the count
at the base cases, from PARI). Step 5 is `Inert255.cup_eq_cor`.

## Not formalized

* The cited theorems of Step 2 of `twists-28.md`: Waldspurger's theorem through (9), (10) and (29).
* Steps 1–2 of `twists-45.md`: the modularity of `θ_Q` and the Hecke computations, done in PARI.
* The period algebra of Step 5, which turns (48) into `7^{m+1} Z² ≡ 2^{6m+3} Λ`; it is real-number algebra.
* `σ² = -2(-7)^m` at `(p/7) = -1`, which lives in `𝔽_{p²}`; `step6_fourth` takes it as a hypothesis.

**The hypotheses can hold** (`ThetaLaws/Ternary/Models.lean`). A theorem whose hypotheses contradict each other says
nothing, and a clean build cannot tell:

* `Models.eulerCriterion`: Euler's criterion, the first field of `Law26Hyp`, proved from Fermat's little theorem. The
  other three, with `Reciprocity7`, are classical laws; `proofs/twists-28/reciprocity.py` tests each formal
  statement over a range and finds no counterexample, while a corrupted copy of each fails.
* `Models.law45_consistent`: `Λ = κ(cls d) Θ(d)²` satisfies `Waldspurger45` and `ModSym45` together, so the 16
  modular-symbol values agree with Waldspurger's relation.
* `Models.law29_consistent`: `w(1) = 2/3`, `w(d) = J(d) - 2K(d)`, `Λ₊ = c₂ w²/(4(3 - (d/3)))` and
  `Λ₋ = (I - J)²/(4(3 - (n/3)))` satisfy `Waldspurger29`, `Step1w` and `ModSym29` together.
* `Models.theoremF_model`: an `FHyp` over `ℚ`, with Theorem F's value.
* `Models.lemmaH_even_model`, `Models.lemmaH_odd_model`, `Models.lemmaH_vanish_model`: Lemma H's hypotheses over `ℚ`.
* `Models.places27`, `Models.bsd27Odd`, `Models.bsd27Even`, `Models.bsd27Zero`, `Models.law27_consistent`: the
  inputs of (27) at `τ = −1` and in both cases at `τ = 1`, with both answers.
* Not built in Lean: `Roots`, `Step2Hyp`, `P7Hyp`, `P4Hyp` and `P3Hyp` need a real closed field, which core Lean
  lacks. `P7Hyp`, `P4Hyp` and `P3Hyp` hold in `ℝ` at the theta and eta values; part E of
  `proofs/rvz-twists/checks.py` checks the `λ`, Chowla–Selberg's values and the conclusions to 50 digits. `Roots` and `Step2Hyp` hold in `ℝ`: each
  root is the positive root of a positive number, and Step 2's relations solve in turn for `th₃` (from `theta`),
  `Ω⁺`, `Ω⁻`, `L₁`, `L₂`, `c₂` and `g`. `HeckeSum` holds at `S = 0`. `Sturm31F` is an identity that
  `proofs/twists-28/check28.py` tests to `q^400`. `SquareRoot51` is an open identity. `Descent27.Local` holds in
  `ℤ₂` and `ℤ₃`, and `proofs/twists-28/descent27.py` checks the images it gives against a direct search.
-/

namespace ThetaLaws.Ternary

#print axioms law26_first_line
#print axioms law26_first_line_M
#print axioms law26_control
#print axioms table45_ok
#print axioms kappa_all
#print axioms law45_first_line
#print axioms step5
#print axioms step6_sigma_odd
#print axioms step6_third
#print axioms step6_fourth
#print axioms step7_table
#print axioms law51_lvalue
#print axioms law51_squared
#print axioms table29_ok
#print axioms law29_first
#print axioms law29_first_counts
#print axioms law29_one
#print axioms law29_second
#print axioms step1_sides_400
#print axioms step1_left_400
#print axioms step1_right_400
#print axioms P1_reading
#print axioms P2_reading
#print axioms step1_sturm_range
#print axioms law31_second
#print axioms count_eq
#print axioms step1_counts_400
#print axioms step2_first
#print axioms step2_second
#print axioms step2_third
#print axioms step2_fourth
#print axioms step2_integral
#print axioms step4_first
#print axioms step4_second
#print axioms modulus_Q
#print axioms unit_line_iff
#print axioms step4_first_moduli
#print axioms step4_second_moduli

namespace Rvz

#print axioms rsum_sub
#print axioms thetaO_ideal
#print axioms rsum_unit
#print axioms step2_RVZ
#print axioms step2_41
#print axioms step2_44a
#print axioms step2_44b
#print axioms step2_43a
#print axioms step2_43b
#print axioms step2_43c
#print axioms step2_42a
#print axioms step2_42b
#print axioms step2_42c
#print axioms step2_42d
#print axioms step2_42_sum
#print axioms step2_42_cross
#print axioms certify
#print axioms lemmaB_RVZ
#print axioms lemmaB_41
#print axioms lemmaB_44a
#print axioms lemmaB_44b
#print axioms lemmaB_43a
#print axioms lemmaB_43b
#print axioms lemmaB_43c
#print axioms lemmaB_42a
#print axioms lemmaB_42b
#print axioms lemmaB_42c
#print axioms lemmaB_42d
#print axioms lemmaB_42sum
#print axioms theoremF
#print axioms thmF_RVZ
#print axioms thmF_41
#print axioms thmF_44a
#print axioms thmF_44b
#print axioms thmF_43a
#print axioms thmF_43b
#print axioms thmF_43c
#print axioms thmF_42a
#print axioms thmF_42b
#print axioms thmF_42c
#print axioms thmF_42d
#print axioms lemmaH_even
#print axioms lemmaH_odd
#print axioms lemmaH_vanish
#print axioms lemmaH_sq
#print axioms lemmaH_sq_odd
#print axioms lam_sqrt7
#print axioms lam_zprime
#print axioms lam_i
#print axioms lam_sqrt3
#print axioms lam_z3
#print axioms pos_pow_inj
#print axioms P7Hyp.theta_sq
#print axioms P7Hyp.eta_cube
#print axioms P7Hyp.zprime
#print axioms P7Hyp.ztheta
#print axioms P4Hyp.theta4
#print axioms P4Hyp.eta_cube
#print axioms P4Hyp.omega
#print axioms P3Hyp.eta_cube
#print axioms P3Hyp.modulus
#print axioms P3Hyp.omega
#print axioms law41
#print axioms law44a
#print axioms law44b
#print axioms law43a
#print axioms law43b
#print axioms law43c
#print axioms law42a
#print axioms law42b
#print axioms law42c
#print axioms law42_zero
#print axioms law42_one
#print axioms law42_one_zero

end Rvz

#print axioms Descent27.image_at_two
#print axioms Descent27.image_at_three
#print axioms Descent27.check2_control
#print axioms Descent27.check2_control_p
#print axioms Descent27.selmer
#print axioms Descent27.selClasses_card
#print axioms Descent27.law27_first_line
#print axioms Descent27.law27
#print axioms Models.eulerCriterion
#print axioms Models.law45_consistent
#print axioms Models.law29_consistent
#print axioms Models.theoremF_model
#print axioms Models.lemmaH_even_model
#print axioms Models.lemmaH_odd_model
#print axioms Models.lemmaH_vanish_model
#print axioms Models.law27_consistent
#print axioms Qp_bounds
#print axioms Qm_bounds
#print axioms table190_ok
#print axioms law190
#print axioms law190_consistent
#print axioms Q19a_bounds
#print axioms table19_ok
#print axioms law190_19
#print axioms law190_19_consistent
#print axioms Inert255.group_ok
#print axioms Inert255.hcos_stab
#print axioms Inert255.cup_eq_cor
#print axioms Inert255.cup_control
#print axioms Inert255.twist_square
#print axioms Inert255.step7
#print axioms Inert255.law255_43
#print axioms Inert255.law255_163
#print axioms Inert255.law255_consistent
#print axioms Inert256.euler_mul
#print axioms Inert256.cls8_lt
#print axioms Inert256.euler_sq
#print axioms Inert256.euler_mod
#print axioms Inert256.neg_mul_mod
#print axioms Inert256.twist_q
#print axioms Inert256.step7
#print axioms Inert256.twist_model
#print axioms Inert256.table_11_13
#print axioms Inert256.law256_11_13
#print axioms Inert256.consistent_11_13
#print axioms Inert256.table_19_13
#print axioms Inert256.law256_19_13
#print axioms Inert256.consistent_19_13
#print axioms Inert256.table_43_19
#print axioms Inert256.law256_43_19
#print axioms Inert256.consistent_43_19
#print axioms Inert256.table_67_11
#print axioms Inert256.law256_67_11
#print axioms Inert256.consistent_67_11
#print axioms Inert256.table_163_5
#print axioms Inert256.law256_163_5
#print axioms Inert256.consistent_163_5
#print axioms Inert256.table_11_19
#print axioms Inert256.law256_11_19
#print axioms Inert256.consistent_11_19
#print axioms Inert256.table_11_29
#print axioms Inert256.law256_11_29
#print axioms Inert256.consistent_11_29
#print axioms Inert256.table_19_31
#print axioms Inert256.law256_19_31
#print axioms Inert256.consistent_19_31
#print axioms Inert256.table_19_53
#print axioms Inert256.law256_19_53
#print axioms Inert256.consistent_19_53
#print axioms Inert256.table_43_37
#print axioms Inert256.law256_43_37
#print axioms Inert256.consistent_43_37
#print axioms Inert256.table_43_71
#print axioms Inert256.law256_43_71
#print axioms Inert256.consistent_43_71
#print axioms Inert256.table_67_41
#print axioms Inert256.law256_67_41
#print axioms Inert256.consistent_67_41
#print axioms Inert256.table_67_79
#print axioms Inert256.law256_67_79
#print axioms Inert256.consistent_67_79
#print axioms Inert256.table_163_11
#print axioms Inert256.law256_163_11
#print axioms Inert256.consistent_163_11
#print axioms Inert256.table_163_23
#print axioms Inert256.law256_163_23
#print axioms Inert256.consistent_163_23

end ThetaLaws.Ternary
