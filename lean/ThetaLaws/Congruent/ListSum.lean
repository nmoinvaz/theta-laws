/-!
# Sums over lists of naturals

Small facts about `lsum`, the sum of a list of naturals, used by the proofs of Gauss's lemma and of the
lattice count behind quadratic reciprocity (`ThetaLaws.Congruent.Gauss`, `ThetaLaws.Congruent.Lattice`). See
the section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

/-- the sum of a list of naturals -/
def lsum : List Nat → Nat
  | [] => 0
  | x :: l => x + lsum l

theorem lsum_append (l₁ l₂ : List Nat) : lsum (l₁ ++ l₂) = lsum l₁ + lsum l₂ := by
  induction l₁ with
  | nil => simp [lsum]
  | cons x l ih => simp only [List.cons_append, lsum, ih]; omega

theorem lsum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : lsum l₁ = lsum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lsum_map_add {α : Type} (f g : α → Nat) (l : List α) :
    lsum (l.map (fun x => f x + g x)) = lsum (l.map f) + lsum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, lsum, ih]; omega

theorem lsum_map_congr {α : Type} {f g : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    lsum (l.map f) = lsum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, lsum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem lsum_map_const {α : Type} (c : Nat) (l : List α) : lsum (l.map (fun _ => c)) = c * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, lsum, ih, List.length_cons]; rw [Nat.mul_succ]; omega

theorem lsum_map_even {α : Type} {f : α → Nat} {l : List α} (h : ∀ x ∈ l, f x % 2 = 0) :
    lsum (l.map f) % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, lsum]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem lsum_range'_succ (f : Nat → Nat) (n : Nat) :
    lsum ((List.range' 1 (n + 1)).map f) = lsum ((List.range' 1 n).map f) + f (n + 1) := by
  rw [List.range'_concat, List.map_append, lsum_append]
  simp only [List.map_cons, List.map_nil, lsum]
  rw [show 1 + 1 * n = n + 1 by omega]; omega

/-- the number of `y ∈ [1, B]` with `y ≤ c` is `min c B` -/
theorem lsum_le_count (c : Nat) : ∀ B : Nat,
    lsum ((List.range' 1 B).map (fun y => if y ≤ c then 1 else 0)) = min c B
  | 0 => by simp [lsum]
  | B + 1 => by
    rw [lsum_range'_succ, lsum_le_count c B]
    by_cases h : B + 1 ≤ c <;> simp only [h, ↓reduceIte] <;> omega

/-- swapping the order of a double sum -/
theorem lsum_swap {α β : Type} (f : α → β → Nat) (l₁ : List α) (l₂ : List β) :
    lsum (l₁.map (fun x => lsum (l₂.map (f x)))) = lsum (l₂.map (fun y => lsum (l₁.map (fun x => f x y)))) := by
  induction l₁ with
  | nil => simp only [List.map_nil, lsum]; rw [lsum_map_congr (g := fun _ => 0) (fun _ _ => rfl), lsum_map_const]; simp
  | cons x l ih =>
    simp only [List.map_cons, lsum]
    rw [ih, ← lsum_map_add]

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.lsum_append
#print axioms ThetaLaws.Congruent.lsum_perm
#print axioms ThetaLaws.Congruent.lsum_map_add
#print axioms ThetaLaws.Congruent.lsum_map_congr
#print axioms ThetaLaws.Congruent.lsum_map_const
#print axioms ThetaLaws.Congruent.lsum_map_even
#print axioms ThetaLaws.Congruent.lsum_range'_succ
#print axioms ThetaLaws.Congruent.lsum_le_count
#print axioms ThetaLaws.Congruent.lsum_swap
