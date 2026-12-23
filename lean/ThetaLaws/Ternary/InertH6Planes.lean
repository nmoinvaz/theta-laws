import ThetaLaws.Ternary.InertH6

/-!
# H6: the planes

`proofs/inert-h6.md`, Step 4 and part 3 of the Theorem. `G` is any `𝔽₂`-space (`F2Vec`), with `ν` and the localization at
2, `τ`, linear maps to `𝔽₂` (`Lin`). A plane is `Plane a b` with `a`, `b`, `a + b` its three nonzero elements, and
`IsBasis P ξ ξ'` says that `ξ, ξ'` are two distinct nonzero elements of `P` and span it. Finiteness of `G` is not used.

* `exists_basis`: **every plane has a basis `(ξ, ξ')` with `ν ξ ν ξ' = 0`**, since the sum of `ν` over the three nonzero
  elements is 0, so some pair has a zero.
* `exists_basis_tau`: **every plane has a basis with `ν ξ ν ξ' = 0` and `τ ξ = 0`**: the kernel of `τ` meets the plane in a
  nonzero `ξ`, and one of the other two elements has `ν = 0` where `ν ξ = 1`.
* `h6_planes`: with `InertH6.part2` and part 1, every plane has a basis `(ξ, ξ')` with `α`, and one in which `ξ` is
  trivial at 2. `ν` is `ind d` of `InertH6`, which must be linear on `G`.

The `mutant_*` theorems, on `𝔽₂²`, show that the ordered pair of two classes with `ν = 1` has no `α` (the plane has a
basis with `ν ξ ν ξ' = 1`), that a first claim's basis can have `ξ` nontrivial at 2, that a nonlinear `τ` leaves a plane with
no basis trivial at 2 (`τ = 1` at every nonzero element), and that the same holds for a nonlinear `ν`.
-/

namespace ThetaLaws.Ternary.InertH6Planes

open ThetaLaws.Ternary.InertH6

/-- an `𝔽₂`-space -/
class F2Vec (G : Type) where
  zero : G
  add : G → G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero

namespace F2Vec

variable {G : Type} [F2Vec G]

theorem add_zero (a : G) : add a (zero : G) = a := by rw [add_comm, zero_add]

theorem add_cancel (a b : G) : add a (add a b) = b := by rw [← add_assoc, add_self, zero_add]

theorem eq_of_add_eq_zero {a b : G} (h : add a b = zero) : a = b := by
  have := add_cancel a b
  rw [h, add_zero] at this
  exact this

/-- a linear map to `𝔽₂` -/
def Lin (f : G → Bool) : Prop := ∀ x y, f (add x y) = xor (f x) (f y)

/-- a plane with nonzero elements `a`, `b`, `a + b` -/
structure Plane (G : Type) [F2Vec G] where
  a : G
  b : G
  ha : a ≠ zero
  hb : b ≠ zero
  hab : a ≠ b

/-- the three nonzero elements of the plane -/
def Plane.e (P : Plane G) : Nat → G
  | 0 => P.a
  | 1 => P.b
  | _ => add P.a P.b

/-- `x` lies in the plane -/
def Plane.mem (P : Plane G) (x : G) : Prop := x = zero ∨ x = P.a ∨ x = P.b ∨ x = add P.a P.b

/-- two nonzero distinct elements of `P` that span it -/
def IsBasis (P : Plane G) (ξ ξ' : G) : Prop :=
  P.mem ξ ∧ P.mem ξ' ∧ ξ ≠ zero ∧ ξ' ≠ zero ∧ ξ ≠ ξ' ∧ ∀ x, P.mem x → x = zero ∨ x = ξ ∨ x = ξ' ∨ x = add ξ ξ'

theorem Plane.e_ne_zero (P : Plane G) {i : Nat} (hi : i < 3) : P.e i ≠ zero := by
  match i, hi with
  | 0, _ => exact P.ha
  | 1, _ => exact P.hb
  | 2, _ => exact fun h => P.hab (eq_of_add_eq_zero h)

theorem Plane.e_inj (P : Plane G) {i j : Nat} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) : P.e i ≠ P.e j := by
  have hc : add P.a P.b ≠ P.a := fun h => P.hb (by
    have := add_cancel P.a P.b
    rw [h, add_self] at this
    exact this.symm)
  have hd : add P.a P.b ≠ P.b := fun h => P.ha (by
    have := add_cancel P.b P.a
    rw [add_comm P.b P.a, h, add_self] at this
    exact this.symm)
  match i, j, hi, hj, hij with
  | 0, 1, _, _, _ => exact P.hab
  | 1, 0, _, _, _ => exact fun h => P.hab h.symm
  | 0, 2, _, _, _ => exact fun h => hc h.symm
  | 2, 0, _, _, _ => exact hc
  | 1, 2, _, _, _ => exact fun h => hd h.symm
  | 2, 1, _, _, _ => exact hd
  | 0, 0, _, _, h => exact absurd rfl h
  | 1, 1, _, _, h => exact absurd rfl h
  | 2, 2, _, _, h => exact absurd rfl h

theorem Plane.e_add (P : Plane G) {i j : Nat} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) :
    add (P.e i) (P.e j) = P.e (3 - i - j) := by
  have h1 : add P.a (add P.a P.b) = P.b := add_cancel _ _
  have h2 : add P.b (add P.a P.b) = P.a := by rw [add_comm P.a P.b]; exact add_cancel _ _
  match i, j, hi, hj, hij with
  | 0, 1, _, _, _ => rfl
  | 1, 0, _, _, _ => exact add_comm _ _
  | 0, 2, _, _, _ => exact h1
  | 2, 0, _, _, _ => rw [add_comm]; exact h1
  | 1, 2, _, _, _ => exact h2
  | 2, 1, _, _, _ => rw [add_comm]; exact h2
  | 0, 0, _, _, h => exact absurd rfl h
  | 1, 1, _, _, h => exact absurd rfl h
  | 2, 2, _, _, h => exact absurd rfl h

theorem Plane.mem_iff (P : Plane G) (x : G) : P.mem x ↔ x = zero ∨ ∃ i, i < 3 ∧ x = P.e i := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨0, by omega, h⟩
    · exact Or.inr ⟨1, by omega, h⟩
    · exact Or.inr ⟨2, by omega, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · match i, hi with
      | 0, _ => exact Or.inr (Or.inl h)
      | 1, _ => exact Or.inr (Or.inr (Or.inl h))
      | 2, _ => exact Or.inr (Or.inr (Or.inr h))

/-- two distinct nonzero elements `e i`, `e j` form a basis -/
theorem Plane.basis {P : Plane G} {i j : Nat} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) : IsBasis P (P.e i) (P.e j) := by
  refine ⟨(P.mem_iff _).mpr (Or.inr ⟨i, hi, rfl⟩), (P.mem_iff _).mpr (Or.inr ⟨j, hj, rfl⟩), P.e_ne_zero hi,
    P.e_ne_zero hj, P.e_inj hi hj hij, fun x hx => ?_⟩
  rcases (P.mem_iff x).mp hx with h | ⟨m, hm, h⟩
  · exact Or.inl h
  · by_cases hmi : m = i
    · subst hmi; exact Or.inr (Or.inl h)
    · by_cases hmj : m = j
      · subst hmj; exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ?_))
        rw [P.e_add hi hj hij, h]
        congr 1
        omega

/-- the values of a linear `f` at `e 0, e 1, e 2` -/
def vals (x y : Bool) : Nat → Bool
  | 0 => x
  | 1 => y
  | _ => xor x y

theorem Plane.lin_e (P : Plane G) {f : G → Bool} (hf : Lin f) (i : Nat) (hi : i < 3) :
    f (P.e i) = vals (f P.a) (f P.b) i := by
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => exact hf _ _

theorem bool_nu : ∀ x y : Bool, ∃ i j : Nat, i < 3 ∧ j < 3 ∧ i ≠ j ∧ (vals x y i && vals x y j) = false := by
  intro x y
  cases x <;> cases y
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, 2, by decide⟩

theorem bool_nu_tau : ∀ x y s t : Bool, ∃ i j : Nat, i < 3 ∧ j < 3 ∧ i ≠ j ∧ (vals x y i && vals x y j) = false ∧
    vals s t i = false := by
  have : ∀ x y s t : Bool, ∃ i, i < 3 ∧ ∃ j, j < 3 ∧ i ≠ j ∧ (vals x y i && vals x y j) = false ∧
      vals s t i = false := by decide
  intro x y s t
  obtain ⟨i, hi, j, hj, h⟩ := this x y s t
  exact ⟨i, j, hi, hj, h⟩

/-- **Step 4: every plane has a basis `(ξ, ξ')` with `ν ξ ν ξ' = 0`** -/
theorem exists_basis (P : Plane G) {ν : G → Bool} (hν : Lin ν) :
    ∃ ξ ξ', IsBasis P ξ ξ' ∧ (ν ξ && ν ξ') = false := by
  obtain ⟨i, j, hi, hj, hij, h⟩ := bool_nu (ν P.a) (ν P.b)
  refine ⟨P.e i, P.e j, P.basis hi hj hij, ?_⟩
  rw [P.lin_e hν i hi, P.lin_e hν j hj]
  exact h

/-- **Step 4: and with `ξ` trivial at 2**, for `τ` the localization at 2 -/
theorem exists_basis_tau (P : Plane G) {ν τ : G → Bool} (hν : Lin ν) (hτ : Lin τ) :
    ∃ ξ ξ', IsBasis P ξ ξ' ∧ (ν ξ && ν ξ') = false ∧ τ ξ = false := by
  obtain ⟨i, j, hi, hj, hij, h, h2⟩ := bool_nu_tau (ν P.a) (ν P.b) (τ P.a) (τ P.b)
  refine ⟨P.e i, P.e j, P.basis hi hj hij, ?_, ?_⟩
  · rw [P.lin_e hν i hi, P.lin_e hν j hj]; exact h
  · rw [P.lin_e hτ i hi]; exact h2

/-- **H6 at every plane**: with the symbols of `InertH6`, part 1 and a linear `ν = ind d`, every plane has a basis
`(ξ, ξ')` with `α`, and one with `α` and `ξ` trivial at 2 -/
theorem h6_planes {W V : Type} {D : Data W V G} (H : Hyp D) {Alpha : G → G → Prop}
    (part1 : ∀ ξ ξ', Alpha ξ ξ' ↔ ∀ w, D.sym w ξ ξ' = false) (hb : ∃ w, D.kind w = .db)
    (hν : Lin D.nu) {τ : G → Bool} (hτ : Lin τ) (P : Plane G) :
    (∃ ξ ξ', IsBasis P ξ ξ' ∧ Alpha ξ ξ') ∧ (∃ ξ ξ', IsBasis P ξ ξ' ∧ Alpha ξ ξ' ∧ τ ξ = false) := by
  have key : ∀ ξ ξ', (D.nu ξ && D.nu ξ') = false → Alpha ξ ξ' := fun ξ ξ' h =>
    (alpha_iff H part1 hb ξ ξ').mpr (fun ⟨n1, n2⟩ => by simp [n1, n2] at h)
  obtain ⟨ξ, ξ', hB, h⟩ := exists_basis P hν
  obtain ⟨η, η', hB2, h2, h3⟩ := exists_basis_tau P hν hτ
  exact ⟨⟨ξ, ξ', hB, key _ _ h⟩, ⟨η, η', hB2, key _ _ h2, h3⟩⟩

end F2Vec

open F2Vec

/-! ## Mutants, on `𝔽₂²` -/

instance (p : Bool × Bool → Prop) [∀ x, Decidable (p x)] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p (a, b)) ⟨fun h ⟨a, b⟩ => h a b, fun h a b => h (a, b)⟩


instance : F2Vec (Bool × Bool) where
  zero := (false, false)
  add := fun x y => (xor x.1 y.1, xor x.2 y.2)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide

instance (f : Bool × Bool → Bool) : Decidable (Lin f) := by unfold Lin; infer_instance

instance (P : Plane (Bool × Bool)) (ξ ξ' : Bool × Bool) : Decidable (IsBasis P ξ ξ') := by
  unfold IsBasis Plane.mem; infer_instance

/-- the plane `𝔽₂²` -/
def plane2 : Plane (Bool × Bool) where
  a := (true, false)
  b := (false, true)
  ha := by decide
  hb := by decide
  hab := by decide

/-- the first coordinate: linear -/
def nu1 : Bool × Bool → Bool := fun x => x.1

/-- the second coordinate: linear -/
def tau2 : Bool × Bool → Bool := fun x => x.2

theorem nu1_lin : Lin nu1 := by decide
theorem tau2_lin : Lin tau2 := by decide

/-- the ordered pair of two classes with `ν = 1`: `((1,0), (1,1))` is a basis of the plane with `ν ξ ν ξ' = 1`, so not
every basis works -/
theorem mutant_ordered_pair : ∃ ξ ξ', IsBasis plane2 ξ ξ' ∧ (nu1 ξ && nu1 ξ') = true :=
  ⟨(true, false), (true, true), by decide, by decide⟩

/-- the basis of the first claim can have `ξ` nontrivial at 2: `((0,1), (1,0))` has `ν ξ ν ξ' = 0` and `τ ξ = 1`, so
the second claim is stronger -/
theorem mutant_not_trivial_at_2 : ∃ ξ ξ', IsBasis plane2 ξ ξ' ∧ (nu1 ξ && nu1 ξ') = false ∧ tau2 ξ = true :=
  ⟨(false, true), (true, false), by decide, by decide, by decide⟩

/-- the second claim, on the same plane, with the basis `((1,0), (0,1))` -/
theorem second_claim_example : ∃ ξ ξ', IsBasis plane2 ξ ξ' ∧ (nu1 ξ && nu1 ξ') = false ∧ tau2 ξ = false :=
  ⟨(true, false), (false, true), by decide, by decide, by decide⟩

/-- `1` at every nonzero element: not linear -/
def allOne : Bool × Bool → Bool := fun x => decide (x ≠ (false, false))

theorem allOne_not_lin : ¬ Lin allOne := by decide

/-- **the localization at 2 must be linear**: with `τ = allOne` no basis of the plane has `ξ` trivial at 2 -/
theorem mutant_tau_nonlinear : ∀ ξ ξ', IsBasis plane2 ξ ξ' → allOne ξ = true := by decide

/-- **`ν` must be linear**: with `ν = allOne` every basis of the plane has `ν ξ ν ξ' = 1` -/
theorem mutant_nu_nonlinear : ∀ ξ ξ', IsBasis plane2 ξ ξ' → (allOne ξ && allOne ξ') = true := by decide

end ThetaLaws.Ternary.InertH6Planes

#print axioms ThetaLaws.Ternary.InertH6Planes.F2Vec.exists_basis
#print axioms ThetaLaws.Ternary.InertH6Planes.F2Vec.exists_basis_tau
#print axioms ThetaLaws.Ternary.InertH6Planes.F2Vec.h6_planes
#print axioms ThetaLaws.Ternary.InertH6Planes.mutant_ordered_pair
#print axioms ThetaLaws.Ternary.InertH6Planes.mutant_not_trivial_at_2
#print axioms ThetaLaws.Ternary.InertH6Planes.second_claim_example
#print axioms ThetaLaws.Ternary.InertH6Planes.allOne_not_lin
#print axioms ThetaLaws.Ternary.InertH6Planes.mutant_tau_nonlinear
#print axioms ThetaLaws.Ternary.InertH6Planes.mutant_nu_nonlinear
