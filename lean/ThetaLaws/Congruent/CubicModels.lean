import ThetaLaws.Congruent.Law1112Cubic

/-!
# The cubic symbol, cubic reciprocity and `ε` at concrete primes

The settings `S7`, `S13`, `S19`, `S31` are primary primes `2 + 3ω`, `-4 - 3ω`, `5 + 3ω` and `5 + 6ω` of norm `7`,
`13`, `19` and `31`. The hypotheses of `CubicTwo.chi_two_iff`, `x27_iff` and `CubicRecip.cubic_reciprocity` hold at
them, and the symbols take the values the theorems predict: `2` is a cube mod `π` at `p = 31 = 2² + 27` and not at
`7`, `13` and `19`. `eps13` and `eps73` apply `Law1112.eps_reading` to `modelC13` and `modelC73` of
`Law1112Classical.lean`, with `q = 1 - 3ω` and `q = 1 + 9ω`, `u = ω²`. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CubicModels

open ThetaLaws.Congruences ThetaLaws.Congruent ThetaLaws.Congruent.CModel ThetaLaws.Congruent.Law1112 GW

def S7 : CModel.Setting := ⟨2, 3, 7, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
def S13 : CModel.Setting := ⟨-4, -3, 13, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
def S19 : CModel.Setting := ⟨5, 3, 19, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
def S31 : CModel.Setting := ⟨5, 6, 31, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩

theorem two_cube_31 : S31.chi (ofInt 2) = 1 := by decide
theorem two_not_cube_7 : S7.chi (ofInt 2) ≠ 1 := by decide
theorem two_not_cube_13 : S13.chi (ofInt 2) ≠ 1 := by decide
theorem two_not_cube_19 : S19.chi (ofInt 2) ≠ 1 := by decide

theorem x27_31 : ∃ x y : Int, ((S31.p : Nat) : Int) = x * x + 27 * (y * y) :=
  (CubicTwo.x27_iff S31 (by decide)).1 two_cube_31

theorem not_x27_7 : ¬ ∃ x y : Int, ((S7.p : Nat) : Int) = x * x + 27 * (y * y) :=
  fun h => two_not_cube_7 ((CubicTwo.x27_iff S7 (by decide)).2 h)

/-- cubic reciprocity at `(7, 13)`, where the common value is not 1 -/
theorem recip_7_13 : S13.chi S7.pi = S7.chi S13.pi :=
  CubicRecip.cubic_reciprocity S7 S13 (by decide) (by decide) (by decide)

theorem recip_7_13_value : S13.chi S7.pi ≠ 1 := by decide

theorem recip_13_19 : S19.chi S13.pi = S13.chi S19.pi :=
  CubicRecip.cubic_reciprocity S13 S19 (by decide) (by decide) (by decide)

theorem recip_7_31 : S31.chi S7.pi = S7.chi S31.pi :=
  CubicRecip.cubic_reciprocity S7 S31 (by decide) (by decide) (by decide)

/-- `p = 13`: `q* = 3 + 4ω`, `q = ω² q* = 1 - 3ω`, `ε = ω`, and `ε = ω^1 = 2^4` in `ℤ/13` -/
theorem eps13 : rho modelC13.om (conj ⟨-1, -1⟩) = modelC13.om ^ 1 :=
  eps_reading modelC13 (q := ⟨1, -3⟩) (qs := ⟨3, 4⟩) (u := ⟨-1, -1⟩) (by decide) (by decide)
    (by decide) (by decide) rfl 1 (by decide)

/-- `p = 73`: `q* = -9 - 8ω`, `q = ω² q* = 1 + 9ω`, `ε = ω`, and `ε = ω^1 = 2^{24}` in `ℤ/73` -/
theorem eps73 : rho modelC73.om (conj ⟨-1, -1⟩) = modelC73.om ^ 1 :=
  eps_reading modelC73 (q := ⟨1, 9⟩) (qs := ⟨-9, -8⟩) (u := ⟨-1, -1⟩) (by decide) (by decide)
    (by decide) (by decide) rfl 1 (by decide)

theorem prime13 : IsPrime 13 := isPrime_of_bdd (by decide) (by decide)
theorem prime73 : IsPrime 73 := isPrime_of_bdd (by decide) (by decide)

/-- `cubic_two_proved` at `p = 13`: `q = 1 - 3ω = ω² q*`, `q* = 3 + 4ω`, and `(2/q)₃ = ω²` -/
theorem two13 : (CSym.model (π := ⟨1, -3⟩) prime13 (by decide) (by decide)).χ (ofInt 2) = ⟨-1, -1⟩ :=
  CubicTwo.cubic_two_proved (qs := ⟨3, 4⟩) (u := ⟨-1, -1⟩) prime13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem two13_value : (CSym.model (π := ⟨1, -3⟩) prime13 (by decide) (by decide)).χ (ofInt 2) = ⟨-1, -1⟩ := by decide

/-- `p = 73`: `q = 1 + 9ω = ω² q*`, `q* = -9 - 8ω`, and `(2/q)₃ = ω²` -/
theorem two73 : (CSym.model (π := ⟨1, 9⟩) prime73 (by decide) (by decide)).χ (ofInt 2) = ⟨-1, -1⟩ :=
  CubicTwo.cubic_two_proved (qs := ⟨-9, -8⟩) (u := ⟨-1, -1⟩) prime73 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem two73_value : (CSym.model (π := ⟨1, 9⟩) prime73 (by decide) (by decide)).χ (ofInt 2) = ⟨-1, -1⟩ := by decide

end ThetaLaws.Congruent.CubicModels

#print axioms ThetaLaws.Congruent.CubicModels.S7
#print axioms ThetaLaws.Congruent.CubicModels.S13
#print axioms ThetaLaws.Congruent.CubicModels.S19
#print axioms ThetaLaws.Congruent.CubicModels.S31
#print axioms ThetaLaws.Congruent.CubicModels.two_cube_31
#print axioms ThetaLaws.Congruent.CubicModels.two_not_cube_7
#print axioms ThetaLaws.Congruent.CubicModels.two_not_cube_13
#print axioms ThetaLaws.Congruent.CubicModels.two_not_cube_19
#print axioms ThetaLaws.Congruent.CubicModels.x27_31
#print axioms ThetaLaws.Congruent.CubicModels.not_x27_7
#print axioms ThetaLaws.Congruent.CubicModels.recip_7_13
#print axioms ThetaLaws.Congruent.CubicModels.recip_7_13_value
#print axioms ThetaLaws.Congruent.CubicModels.recip_13_19
#print axioms ThetaLaws.Congruent.CubicModels.recip_7_31
#print axioms ThetaLaws.Congruent.CubicModels.eps13
#print axioms ThetaLaws.Congruent.CubicModels.eps73
#print axioms ThetaLaws.Congruent.CubicModels.prime13
#print axioms ThetaLaws.Congruent.CubicModels.prime73
#print axioms ThetaLaws.Congruent.CubicModels.two13
#print axioms ThetaLaws.Congruent.CubicModels.two13_value
#print axioms ThetaLaws.Congruent.CubicModels.two73
#print axioms ThetaLaws.Congruent.CubicModels.two73_value
