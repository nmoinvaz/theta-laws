import ThetaLaws.TwistDef
import ThetaLaws.TwistP7A
import ThetaLaws.TwistP7B
import ThetaLaws.TwistP7C
import ThetaLaws.TwistP13A
import ThetaLaws.TwistP13B
import ThetaLaws.TwistP13C
import ThetaLaws.TwistP19A
import ThetaLaws.TwistP19B
import ThetaLaws.TwistP19C
import ThetaLaws.TwistP73A
import ThetaLaws.TwistP73B
import ThetaLaws.TwistP73C
import ThetaLaws.TwistConst

/-!
# The Fourier coefficients of the twisted expansion

The same as `Expansion.lean` for `E'`, the sum over `β ≡ 1 (mod 2√-3)` weighted by `(-2/Nβ)`. The weight
`c'(j, k) = (-2/Nβ) [β ≡ 1 mod 2√-3]` is periodic mod 24, so Hecke's expansion runs over `ζ₂₄`. This file
models `ℤ[ζ₂₄] = ℤ[x]/(x⁸ - x⁴ + 1)` and checks, for `M ≤ 200` and every line, the proof's

`(2√3ν/π) E' = a' + (-1/p) ηα'`, with `a' = conj[Θ_K(8z/3) - A(2z/3)]` and `α' = conj A_χ(z/6)`.
-/

namespace ThetaLaws

/-- The twisted expansion `(2√3ν/π) E' = a' + (-1/p) ηα'`, coefficient by coefficient, for `M ≤ 200` at
every line of `p ≡ 7 (mod 24)`. One theorem per class of `p` keeps the kernel's cache small. -/
theorem expansion_twist_7 : checkTwAll 7 200 := by
  obtain ⟨a1, a2, a3⟩ := twist_7_a
  obtain ⟨b1, b2, b3⟩ := twist_7_b
  obtain ⟨c1, c2, c3⟩ := twist_7_c
  simp only [checkTwAll, List.all_cons, List.all_nil, Bool.and_true, a1, a2, a3, b1, b2, b3,
    c1, c2, c3]

/-- the same at `p ≡ 13 (mod 24)` -/
theorem expansion_twist_13 : checkTwAll 13 200 := by
  obtain ⟨a1, a2, a3⟩ := twist_13_a
  obtain ⟨b1, b2, b3⟩ := twist_13_b
  obtain ⟨c1, c2, c3⟩ := twist_13_c
  simp only [checkTwAll, List.all_cons, List.all_nil, Bool.and_true, a1, a2, a3, b1, b2, b3,
    c1, c2, c3]

/-- the same at `p ≡ 19 (mod 24)` -/
theorem expansion_twist_19 : checkTwAll 19 200 := by
  obtain ⟨a1, a2, a3⟩ := twist_19_a
  obtain ⟨b1, b2, b3⟩ := twist_19_b
  obtain ⟨c1, c2, c3⟩ := twist_19_c
  simp only [checkTwAll, List.all_cons, List.all_nil, Bool.and_true, a1, a2, a3, b1, b2, b3,
    c1, c2, c3]

/-- the same at `p ≡ 1 (mod 24)` -/
theorem expansion_twist_73 : checkTwAll 73 200 := by
  obtain ⟨a1, a2, a3⟩ := twist_73_a
  obtain ⟨b1, b2, b3⟩ := twist_73_b
  obtain ⟨c1, c2, c3⟩ := twist_73_c
  simp only [checkTwAll, List.all_cons, List.all_nil, Bool.and_true, a1, a2, a3, b1, b2, b3,
    c1, c2, c3]

/-- with `cTw_periodic`, every prime `p ≡ 1 (mod 3)` and every line -/
theorem expansion_twist :
    checkTwAll 7 200 ∧ checkTwAll 13 200 ∧ checkTwAll 19 200 ∧ checkTwAll 73 200 :=
  ⟨expansion_twist_7, expansion_twist_13, expansion_twist_19, expansion_twist_73⟩

theorem expansion_twist_constant :
    [7, 13, 19, 73].all fun p => constTwOK none p && [2, 5, 8, 11, 14, 17, 20, 23].all fun x =>
      constTwOK (some x) p :=
  twist_const

/-- the control: with `-η` for `η` the check fails at `M = 4` -/
theorem expansion_twist_control : coefTw (some 2) 7 4 ≠ (-1 : Int) • expectedTw (some 2) 7 4 :=
  twist_ctl

end ThetaLaws
