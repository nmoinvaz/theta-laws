/-!
# Vectors over `𝔽₂` and their sums

`Vec n = Fin n → Bool` is `𝔽₂ⁿ`, with `^^` as the sum. `xsum n f` is the sum of `f i` over `Fin n`, defined by
recursion on `n`. This is the shared base of `Inert262Affine.lean` (the affine step of (262) at every `k`) and
`Inert261Gen.lean` (the bordered matrix of (261) at every size). It has the vector `cons`/`tail` split, the algebra of
`xsum` (sum of `xor`, `and` distributed over the sum, the double sum swapped, a sum with one nonzero term) and the
`Fin` case split. Nothing here refers to a page.
-/

namespace ThetaLaws.Ternary.F2Sum

abbrev Vec (n : Nat) := Fin n → Bool

def zero (n : Nat) : Vec n := fun _ => false

/-- `b` followed by `v` -/
def cons {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) := fun i =>
  match i with
  | ⟨0, _⟩ => b
  | ⟨j + 1, h⟩ => v ⟨j, Nat.lt_of_succ_lt_succ h⟩

def tail {n : Nat} (x : Vec (n + 1)) : Vec n := fun i => x i.succ

@[simp] theorem cons_zero {n : Nat} (b : Bool) (v : Vec n) : cons b v 0 = b := rfl

@[simp] theorem cons_succ {n : Nat} (b : Bool) (v : Vec n) (i : Fin n) : cons b v i.succ = v i := rfl

@[simp] theorem tail_cons {n : Nat} (b : Bool) (v : Vec n) : tail (cons b v) = v := rfl

theorem cons_eta {n : Nat} (x : Vec (n + 1)) : cons (x 0) (tail x) = x := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, _⟩ => rfl

theorem vec_zero_eq {x y : Vec 0} : x = y := funext fun i => i.elim0

theorem zero_cons (n : Nat) : zero (n + 1) = cons false (zero n) := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, _⟩ => rfl

theorem fin_cases {n : Nat} (i : Fin (n + 1)) : i = 0 ∨ ∃ j : Fin n, i = j.succ := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨j + 1, h⟩ => exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, rfl⟩

theorem succ_ne_zero' {n : Nat} (j : Fin n) : j.succ ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this

theorem succ_inj' {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j := Fin.succ_inj.mp h

/-- the sum of `f i` over `i : Fin n` -/
def xsum : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => (f 0 ^^ xsum n (fun i => f i.succ))

@[simp] theorem xsum_zero (f : Fin 0 → Bool) : xsum 0 f = false := rfl

theorem xsum_succ {n : Nat} (f : Fin (n + 1) → Bool) : xsum (n + 1) f = (f 0 ^^ xsum n (fun i => f i.succ)) := rfl

theorem xsum_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) : xsum n f = xsum n g := by
  have : f = g := funext h
  rw [this]

theorem xsum_false (n : Nat) : xsum n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xsum_succ]; simp [ih]

theorem xsum_xor (n : Nat) (f g : Fin n → Bool) : xsum n (fun i => f i ^^ g i) = (xsum n f ^^ xsum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xsum_succ, xsum_succ, xsum_succ, ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f 0 <;> cases g 0 <;> cases xsum n (fun i => f i.succ) <;> cases xsum n (fun i => g i.succ) <;> rfl

theorem xsum_and_left (n : Nat) (b : Bool) (f : Fin n → Bool) : xsum n (fun i => b && f i) = (b && xsum n f) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [xsum_succ, xsum_succ, ih (fun i => f i.succ)]
    cases b <;> simp

theorem xsum_and_right (n : Nat) (b : Bool) (f : Fin n → Bool) : xsum n (fun i => f i && b) = (xsum n f && b) := by
  have := xsum_and_left n b f
  simp only [Bool.and_comm] at this ⊢
  exact this

theorem xsum_swap (a k : Nat) (g : Fin a → Fin k → Bool) :
    xsum a (fun i => xsum k (fun j => g i j)) = xsum k (fun j => xsum a (fun i => g i j)) := by
  induction a with
  | zero =>
    simp only [xsum_zero]
    exact (xsum_false k).symm
  | succ a ih =>
    rw [xsum_succ]
    have h1 : xsum k (fun j => xsum (a + 1) (fun i => g i j)) =
        (xsum k (fun j => g 0 j) ^^ xsum k (fun j => xsum a (fun i => g i.succ j))) := by
      rw [← xsum_xor]
      exact xsum_congr fun j => xsum_succ _
    rw [h1, ih (fun i => g i.succ)]

/-- a sum with a single possibly nonzero term -/
theorem xsum_single : ∀ (n : Nat) (f : Fin n → Bool) (t : Fin n), (∀ s, s ≠ t → f s = false) → xsum n f = f t
  | 0, _, t, _ => t.elim0
  | n + 1, f, t, h => by
    rw [xsum_succ]
    rcases fin_cases t with rfl | ⟨t', rfl⟩
    · have : xsum n (fun i => f i.succ) = false := by
        rw [← xsum_false n]
        exact xsum_congr fun i => h i.succ (succ_ne_zero' i)
      rw [this]; simp
    · have h0 : f 0 = false := h 0 (fun e => succ_ne_zero' t' e.symm)
      rw [h0, xsum_single n (fun i => f i.succ) t' (fun s hs => h s.succ (fun e => hs (succ_inj' e)))]
      simp

end ThetaLaws.Ternary.F2Sum

