/-!
# Law (262): Lemma 2, a free basis of the plane `Y = φ^⊥` at `k = 3`

`inert-262.md`, Lemma 2, part 2, at `k = 3`, `a = 1`, `v = 1`. A vector of `𝔽₂³` is a bitmask below 8, `φ ≠ 0` is the
vector `φ(ξ_E)` of weight `w`, and `Y = {y : φ · y = 0}`. `IsBasis φ y₁ y₂` says that `y₁, y₂ ∈ Y` are nonzero and
distinct and that every vector of `Y` is `0, y₁, y₂` or `y₁ + y₂`: a basis of `Y`. A basis is *free* if the supports of
`y₁, y₂` are disjoint (`y₁ &&& y₂ = 0`). `lemma2_k3` proves that for every `φ ≠ 0`, `Y` has a free basis exactly when
`w ≤ 2`. `plane` shows that `Y` has 4 elements for every `φ ≠ 0`, so it is a plane, and `w3_no_free` and `w2_free`,
`w1_free` give the three cases of the page with the vectors named. `mutant_*` show that the statement fails with the
bound `w ≤ 1` and `w ≤ 3`, and with disjointness dropped (a basis exists at `w = 3`). `Inert262Lemma2Gen.lean`
has the statement for every `k`.
-/

namespace ThetaLaws.Ternary.Inert262Lemma2

/-- the weight of a vector of `𝔽₂³` -/
def wt (φ : Nat) : Nat := φ % 2 + φ / 2 % 2 + φ / 4 % 2

/-- `φ · y` -/
def dot (φ y : Nat) : Nat := wt (φ &&& y) % 2

/-- `y₁, y₂` is a basis of `Y = φ^⊥` -/
def IsBasis (φ y₁ y₂ : Nat) : Prop :=
  y₁ < 8 ∧ y₂ < 8 ∧ dot φ y₁ = 0 ∧ dot φ y₂ = 0 ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₁ ≠ y₂ ∧
    ∀ y, y < 8 → dot φ y = 0 → y = 0 ∨ y = y₁ ∨ y = y₂ ∨ y = y₁ ^^^ y₂

/-- the plane has a basis with disjoint supports -/
def HasFree (φ : Nat) : Prop := ∃ y₁, y₁ < 8 ∧ ∃ y₂, y₂ < 8 ∧ IsBasis φ y₁ y₂ ∧ y₁ &&& y₂ = 0

instance (φ y₁ y₂ : Nat) : Decidable (IsBasis φ y₁ y₂) := by unfold IsBasis; infer_instance

instance (φ : Nat) : Decidable (HasFree φ) := by unfold HasFree; infer_instance

/-- `Y` has four elements, a plane, when `φ ≠ 0` -/
theorem plane : ∀ φ, φ < 8 → φ ≠ 0 → ((List.range 8).filter fun y => dot φ y == 0).length = 4 := by decide

/-- Lemma 2, part 2, at `k = 3`, `v = 1` -/
theorem lemma2_k3 : ∀ φ, φ < 8 → φ ≠ 0 → (HasFree φ ↔ wt φ ≤ 2) := by decide

theorem w3_no_free : ¬ HasFree 7 := by decide

theorem w2_free : IsBasis 6 1 6 ∧ 1 &&& 6 = 0 := by decide

theorem w1_free : IsBasis 1 2 4 ∧ 2 &&& 4 = 0 := by decide

/-- at `w = 3` the three nonzero vectors of `Y` are `011, 101, 110` and any two overlap -/
theorem w3_plane : ∀ y, y < 8 → dot 7 y = 0 → y = 0 ∨ y = 3 ∨ y = 5 ∨ y = 6 := by decide

theorem w3_overlap : ∀ y₁, y₁ < 8 → ∀ y₂, y₂ < 8 → (dot 7 y₁ = 0 ∧ dot 7 y₂ = 0 ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ y₁ ≠ y₂) →
    y₁ &&& y₂ ≠ 0 := by decide

/-- mutant: the bound `w ≤ 1` fails, `w = 2` has a free basis -/
theorem mutant_bound_1 : ¬ ∀ φ, φ < 8 → φ ≠ 0 → (HasFree φ ↔ wt φ ≤ 1) := by decide

/-- mutant: the bound `w ≤ 3` fails, `w = 3` has none -/
theorem mutant_bound_3 : ¬ ∀ φ, φ < 8 → φ ≠ 0 → (HasFree φ ↔ wt φ ≤ 3) := by decide

/-- mutant: without disjointness every plane has a basis, also at `w = 3` -/
theorem mutant_no_disjoint : ∃ y₁ y₂, IsBasis 7 y₁ y₂ ∧ y₁ &&& y₂ ≠ 0 := ⟨3, 5, by decide⟩

end ThetaLaws.Ternary.Inert262Lemma2

#print axioms ThetaLaws.Ternary.Inert262Lemma2.lemma2_k3
#print axioms ThetaLaws.Ternary.Inert262Lemma2.plane
#print axioms ThetaLaws.Ternary.Inert262Lemma2.mutant_bound_1
