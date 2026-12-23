import ThetaLaws.Congruent.CubicModels

/-!
# The supplement at 3 of cubic reciprocity: the formula, checked at 14 primes

For `π = a + bω` primary (`a = 3m - 1`, `b = 3n`) of prime norm `p`, the supplement is

  `((1 - ω)/π)₃ = ω^{2m}`  and  `(3/π)₃ = ω^{2n}`

(`3 = -ω²(1 - ω)²`, so the two are equivalent given `(ω/π)₃ = ω^{(p-1)/3}`, `CSymModel.chi_omega`,).

**This file does not prove the supplement.** It states it as `Supp S`, for the symbol of `CSymModel.lean`, and checks it by `decide`
at the primary primes of norm `p ≡ 1 (mod 3)`, `p ≤ 127`: `p = 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127`, with
`m` taking both signs and `n` the values 1 to 4. A mutant (`ω^{m}` for `ω^{2m}`) fails at `p = 7`. What is left is a proof for every `π`:
by the Gauss-sum route of `CubicRecip.lean` it needs `J(χ, χ) = π` modulo 9. The coefficient of `X` in `g³ = π D` gives `-π = 1 + 3B + 6C`,
where `B = -χ(2) - 1` is computable from `J(χ̄, χ) = -1` and `C` is a sum of `χ(xyw)` over unordered triples of distinct `x, y, w` with
`x + y + w = 1`. `C` modulo 3 is missing: the library has `J ≡ -1 (mod 3)` and `J ≡ χ(2) (mod 2)` and no relation modulo 9.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CubicSupp

open ThetaLaws.Congruences ThetaLaws.Congruent ThetaLaws.Congruent.CModel ThetaLaws.Congruent.Law1112 GW

/-- `ω^k` -/
def omPow (k : Int) : GW := if k % 3 = 0 then ⟨1, 0⟩ else if k % 3 = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

/-- the supplement at `1 - ω` and at 3 for the primary `π = (3m - 1) + 3nω` -/
abbrev Supp (S : CModel.Setting) (m n : Int) : Prop :=
  S.chi ⟨1, -1⟩ = omPow (2 * m) ∧ S.chi (ofInt 3) = omPow (2 * n)
def T7 : CModel.Setting := ⟨2, 3, 7, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp7 : Supp T7 (1) (1) := by decide
def T13 : CModel.Setting := ⟨-1, 3, 13, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp13 : Supp T13 (0) (1) := by decide
def T19 : CModel.Setting := ⟨5, 3, 19, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp19 : Supp T19 (2) (1) := by decide
def T31 : CModel.Setting := ⟨5, 6, 31, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp31 : Supp T31 (2) (2) := by decide
def T37 : CModel.Setting := ⟨-4, 3, 37, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp37 : Supp T37 (-1) (1) := by decide
def T43 : CModel.Setting := ⟨-1, 6, 43, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp43 : Supp T43 (0) (2) := by decide
def T61 : CModel.Setting := ⟨5, 9, 61, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp61 : Supp T61 (2) (3) := by decide
def T67 : CModel.Setting := ⟨2, 9, 67, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp67 : Supp T67 (1) (3) := by decide
def T73 : CModel.Setting := ⟨8, 9, 73, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp73 : Supp T73 (3) (3) := by decide
def T79 : CModel.Setting := ⟨-7, 3, 79, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp79 : Supp T79 (-2) (1) := by decide
def T97 : CModel.Setting := ⟨11, 3, 97, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp97 : Supp T97 (4) (1) := by decide
def T103 : CModel.Setting := ⟨11, 9, 103, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp103 : Supp T103 (4) (3) := by decide
def T109 : CModel.Setting := ⟨5, 12, 109, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp109 : Supp T109 (2) (4) := by decide
def T127 : CModel.Setting := ⟨-7, 6, 127, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩
theorem supp127 : Supp T127 (-2) (2) := by decide
/-- the mutant `ω^m` in place of `ω^{2m}` fails at `p = 7` (`m = 1`) -/
theorem mutant_exponent : T7.chi ⟨1, -1⟩ ≠ omPow 1 := by decide

/-- and `ω^n` in place of `ω^{2n}` at `p = 7` (`n = 1`) -/
theorem mutant_exponent3 : T7.chi (ofInt 3) ≠ omPow 1 := by decide

end ThetaLaws.Congruent.CubicSupp

#print axioms ThetaLaws.Congruent.CubicSupp.supp7
#print axioms ThetaLaws.Congruent.CubicSupp.supp13
#print axioms ThetaLaws.Congruent.CubicSupp.supp19
#print axioms ThetaLaws.Congruent.CubicSupp.supp31
#print axioms ThetaLaws.Congruent.CubicSupp.supp37
#print axioms ThetaLaws.Congruent.CubicSupp.supp43
#print axioms ThetaLaws.Congruent.CubicSupp.supp61
#print axioms ThetaLaws.Congruent.CubicSupp.supp67
#print axioms ThetaLaws.Congruent.CubicSupp.supp73
#print axioms ThetaLaws.Congruent.CubicSupp.supp79
#print axioms ThetaLaws.Congruent.CubicSupp.supp97
#print axioms ThetaLaws.Congruent.CubicSupp.supp103
#print axioms ThetaLaws.Congruent.CubicSupp.supp109
#print axioms ThetaLaws.Congruent.CubicSupp.supp127
#print axioms ThetaLaws.Congruent.CubicSupp.mutant_exponent
#print axioms ThetaLaws.Congruent.CubicSupp.mutant_exponent3
