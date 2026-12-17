import ThetaLaws.Pairing.Law82
import ThetaLaws.Pairing.Octic
import ThetaLaws.Pairing.Law67

/-!
# The hypotheses can hold

A theorem whose hypotheses contradict each other says nothing, and a clean build cannot tell. Here the structures
that carry only numbers get values that meet every field at once:

* `FisherKernel` and `ShaInputs`, in the three cases of Lemma 13: `r = 1`; `r = 0`, `a = 2`; `r = 0`, `a = 4`. Both
  sides of `sha_iff` occur.
* `SymbolsAtP` at the class B prime `p = 73`, with `ReciprocityL` at its `(σ/𝔓)`.
* `Signs67`, `Sha67`, `CasselsFormula67`, `Reciprocity67` and `LocalIdentity67`, the inputs of
  `law67_of_identity`, with both answers of the law.
* `Ring67` in `𝔽₁₁`.

`Local`, `Z2Place`, `AtZ` and `AtZb` describe `ℤ₂[√−2]`, `ℤ₂` and their Hilbert symbols, which core Lean does not
construct; `proofs/two_adic/criteria.py` checks their cited criteria against PARI.
-/

namespace ThetaLaws.Pairing.Models

open ThetaLaws.Pairing

/-! ## Fisher's pairing and Ш, law (82) -/

/-- the pairing `(ξ, η) ↦ −1` exactly when both have a `ν` part -/
def thetaNu : FisherKernel where
  theta ξ η := if ξ.2 && η.2 then -1 else 1
  inS3 ξ := ξ.2 = false
  pm := by intro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide
  mul_right := by
    intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  left_kernel := by
    intro ⟨e, a⟩
    cases e <;> cases a
    all_goals first
      | exact ⟨fun _ ⟨c, d⟩ => by cases c <;> cases d <;> decide, fun _ => rfl⟩
      | exact ⟨fun h => absurd h (by decide), fun h => absurd (h (false, true)) (by decide)⟩
  right_kernel := by intro ⟨a, b⟩; cases a <;> cases b <;> decide

/-- the trivial pairing -/
def thetaOne : FisherKernel where
  theta _ _ := 1
  inS3 _ := True
  pm := fun _ _ => Or.inl rfl
  mul_right := fun _ _ _ => rfl
  left_kernel := fun _ => ⟨fun _ _ => rfl, fun _ => trivial⟩
  right_kernel := fun _ => rfl

/-- `r = 1`: `L = 0` -/
def shaRank1 : ShaInputs thetaOne where
  r := 1
  a := 0
  V1 := 0
  cassels := by decide
  bsd0 := fun h => absurd h (by decide)
  bsd1 := fun _ => rfl
  exact0 := fun h => absurd h (by decide)
  exact1 := fun _ => trivial

/-- `r = 0`, `Ш[2^∞] ≅ 𝒪/π²`: `v₂(V₁) = 3` -/
def shaA2 : ShaInputs thetaNu where
  r := 0
  a := 2
  V1 := 8
  cassels := by decide
  bsd0 := fun _ => ⟨1, by decide, by decide⟩
  bsd1 := fun h => absurd h (by decide)
  exact0 := fun _ => ⟨fun h => absurd (show nuE.2 = false from h) (by decide), fun h => absurd h (by decide)⟩
  exact1 := fun h => absurd h (by decide)

/-- `r = 0`, `Ш[2^∞] ≅ 𝒪/π⁴`: `v₂(V₁) = 4` -/
def shaA4 : ShaInputs thetaOne where
  r := 0
  a := 4
  V1 := 16
  cassels := by decide
  bsd0 := fun _ => ⟨1, by decide, by decide⟩
  bsd1 := fun h => absurd h (by decide)
  exact0 := fun _ => ⟨fun _ => by decide, fun _ => trivial⟩
  exact1 := fun h => absurd h (by decide)

/-- both sides of `sha_iff` occur -/
theorem sha_both :
    (shaA2.V1 % 16 = 8 ∧ thetaNu.theta nuE nuE = -1) ∧
      (shaA4.V1 % 16 ≠ 8 ∧ thetaOne.theta nuE nuE ≠ -1) ∧
      (shaRank1.V1 % 16 ≠ 8 ∧ thetaOne.theta nuE nuE ≠ -1) := by
  decide

/-! ## The symbols at `𝔓`, law (82) -/

/-- `p = 73 ≡ 9 (mod 16)`, `2^((p−1)/4) ≡ 1`, `31⁴ ≡ −2`: `(σ/𝔓) = −1`, `(2/p)₈ = 1` -/
def symbols73 : SymbolsAtP 73 where
  r := 31
  hr := by decide
  sigma := -1
  sigma_pm := by decide
  euler := by decide
  oct := 1
  oct_pm := by decide
  oct_def := by decide

theorem class_b_73 : 73 % 16 = 9 ∧ 2 ^ 18 % 73 = 1 := by decide

/-- Hilbert reciprocity in `L` at `(σ/𝔓) = −1`: `(σ, β)_w = −1` -/
def reciprocity73 : ReciprocityL symbols73.sigma where
  atP := -1
  atW := -1
  rest := 1
  product := by decide
  rest_one := rfl
  tame := rfl

/-! ## Law (67) -/

/-- `⟨Λ, Λ'⟩ = −1`: `(s/𝔭)₄ = 1 = −(z/𝔭)` -/
def signsNeg : Signs67 where
  pairing := -1
  Az := 1
  Azb := -1
  Ap := 1
  Rz := 1
  Rzb := -1
  twoB0 := 1
  gam := 1
  sig := 1
  zsym := -1
  quart := 1
  pm := by decide

/-- `⟨Λ, Λ'⟩ = 1`: `(s/𝔭)₄ = 1 = (z/𝔭)` -/
def signsPos : Signs67 where
  pairing := 1
  Az := 1
  Azb := 1
  Ap := 1
  Rz := 1
  Rzb := 1
  twoB0 := 1
  gam := 1
  sig := 1
  zsym := 1
  quart := 1
  pm := by decide

theorem cassels_neg : CasselsFormula67 signsNeg := ⟨by decide⟩
theorem cassels_pos : CasselsFormula67 signsPos := ⟨by decide⟩
theorem reciprocity_neg : Reciprocity67 signsNeg := ⟨by decide, by decide, by decide⟩
theorem reciprocity_pos : Reciprocity67 signsPos := ⟨by decide, by decide, by decide⟩
theorem identity_neg : LocalIdentity67 signsNeg := ⟨by decide, by decide⟩
theorem identity_pos : LocalIdentity67 signsPos := ⟨by decide, by decide⟩

/-- `r = 0`, `|Ш| = 4`, `W = 4` -/
def shaNeg : Sha67 signsNeg where
  r := 0
  shaLen := 2
  W := 4
  kernel_neg := fun _ => ⟨rfl, rfl⟩
  kernel_pos := fun h => absurd h (by decide)
  bt := fun _ => by decide
  bsd := fun _ => ⟨1, by decide, by decide⟩

/-- `r = 0`, `|Ш| = 16`, `W = 8` -/
def shaPos : Sha67 signsPos where
  r := 0
  shaLen := 4
  W := 8
  kernel_neg := fun h => absurd h (by decide)
  kernel_pos := fun _ => Or.inr (by decide)
  bt := fun _ => by decide
  bsd := fun _ => ⟨1, by decide, by decide⟩

/-- the inputs of `law67_of_identity` hold with both answers of the law -/
theorem law67_both :
    (shaNeg.W % 8 = 4 ∧ signsNeg.quart = -signsNeg.zsym) ∧ (shaPos.W % 8 ≠ 4 ∧ signsPos.quart ≠ -signsPos.zsym) := by
  decide

/-- `ℤ[z₇, σ]` maps to `𝔽₁₁`: `z = 5`, `σ = 3` -/
def ring67F11 : Ring67 where
  R := Fin 11
  z := 5
  sigma := 3
  hz := by decide
  hs := by decide

end ThetaLaws.Pairing.Models
