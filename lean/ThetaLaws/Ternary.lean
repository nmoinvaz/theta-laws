import ThetaLaws.Ternary.Sums
import ThetaLaws.Ternary.Prime
import ThetaLaws.Ternary.Orbit
import ThetaLaws.Ternary.Biquadratic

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

## Not formalized

* Step 2 of `twists-28.md`: Waldspurger's theorem through (9), (10) and (29).
-/

namespace ThetaLaws.Ternary

#print axioms law26_first_line
#print axioms law26_first_line_M
#print axioms law26_control

end ThetaLaws.Ternary
