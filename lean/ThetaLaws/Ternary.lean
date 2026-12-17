import ThetaLaws.Ternary.Sums
import ThetaLaws.Ternary.Prime
import ThetaLaws.Ternary.Orbit
import ThetaLaws.Ternary.Biquadratic
import ThetaLaws.Ternary.Forms45
import ThetaLaws.Ternary.Twists45
import ThetaLaws.Ternary.Twists29

/-!
# The finite arithmetic of the ternary-form proofs

Core Lean only, no Mathlib. `proofs/twists-28.md`, `proofs/twists-29.md` and `proofs/twists-45.md` prove laws on
`hexagonal.md` and `sqrt-7.md` through Waldspurger's theorem and reciprocity laws. Those cited theorems stay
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
Ch. 5) and `BiquadraticReciprocity` (Ireland and Rosen, Ch. 9, §9, Theorem 2). Step 2,
`M_p/√c₂ = ±(J - 2K)/4`, is the hypothesis `step2` of `law26_first_line_M`.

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

## Not formalized

* Step 2 of `twists-28.md`: Waldspurger's theorem through (9), (10) and (29).
* Steps 1–2 of `twists-45.md`: the modularity of `θ_Q` and the Hecke computations, done in PARI.
* The period algebra of Step 5, which turns (48) into `7^{m+1} Z² ≡ 2^{6m+3} Λ`; it is real-number algebra.
* `σ² = -2(-7)^m` at `(p/7) = -1`, which lives in `𝔽_{p²}`; `step6_fourth` takes it as a hypothesis.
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

end ThetaLaws.Ternary
