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


/-!
# Law (262): the affine step of Theorem B and Proposition C at every `k`

`inert-262.md`, Theorem B, Step 3 of its proof, Proposition C and the section "Every `k`". A class of the family is
`x : Fin (k + 2) → Bool` (`F₂^{k+2}`): `x 0 = x₁` and `x 1 = x₂` are the class at 2 (`u ∈ {1, 3, 5, 7}`), and
`x (t + 2)` is the sign at `q_{t+1}`, `t : Fin k`. An entry `κ x = M_x(i, j)` satisfies the identity of Step 1 between
any two classes (`Cross`, with the local terms `Φ₂` on pairs `(x₁, x₂)` and `Φ t` at `q_{t+1}`), and the local terms
vanish on equal classes and take the constants `a₂, a t` on `(u, 5u)` and `(e, εe)` (`IsogK`, Step 2); `5u` moves `x₂`
alone. `Inert259B.lean` is the case `k = 2`, see `Inert262Inst259.lean`.

Proved for every `k`, with no enumeration over `k`:
* `affine4B`, Step 3 (a): a function on the four classes with `f(u) + f(5u)` constant is affine.
* `affine`, Step 3 (b): `κ x = A + b₁ x₁ + a₂ x₂ + Σ_t a_t x_{t+2}` with `A = κ (zero (k + 2))`, `b₁ = κ e₁ + κ (zero (k + 2))`.
  `flip_rel₂` and `flip_relq` are its one relation per coordinate, `affine_of_flips` the step from those relations.
* `shift_rel`: the isogeny moves `x` by `(0, 1, 1, …, 1)` and `κ x + κ (x + s) = a₂ + Σ_t a_t`.
* `three_base`, Proposition C and the section "Every `k`": with `a t` given, the classes `0, e₁, e₂` fix all `2^{k+2}`
  values. `three_matrices` states it entry by entry and `three_base_C` takes `a t = [v_t odd] + τ_t`.

The identity of Step 1, the constants of Step 2 and the three base matrices are hypotheses. The `mutant_*` theorems
show that the statements fail without the isogeny constant at 2, with the shift `(1, 1, …, 1)`, and without the
agreement at `e₂` or the constants `a t`.
-/

namespace ThetaLaws.Ternary.Inert262Affine

open ThetaLaws.Ternary.F2Sum

/-! ## Vectors, flips, the form -/

def flipAt {n : Nat} (x : Vec n) (i : Fin n) : Vec n := fun j => if j = i then !x j else x j

def vxor {n : Nat} (x y : Vec n) : Vec n := fun i => x i ^^ y i

/-- the unit vector `e_i` -/
def ev {n : Nat} (i : Fin n) : Vec n := fun j => decide (j = i)

/-- the class at 2 and the sign at `q_{t+1}` -/
def cls2 {k : Nat} (x : Vec (k + 2)) : Bool × Bool := (x 0, x (Fin.succ 0))

def clsq {k : Nat} (x : Vec (k + 2)) (t : Fin k) : Bool := x t.succ.succ

/-- the shift of the isogeny `n ↦ -dn`: `x₁` fixed, `x₂` and every `x_{t+2}` flipped -/
def shiftv (k : Nat) : Vec (k + 2) := fun i => decide (i ≠ 0)

/-- the shift `(1, 1, …, 1)` of a wrong isogeny -/
def ones (n : Nat) : Vec n := fun _ => true

/-- `A + b₁ x₁ + a₂ x₂ + Σ_t a_t x_{t+2}` -/
def aff {k : Nat} (A b₁ a₂ : Bool) (a : Fin k → Bool) (x : Vec (k + 2)) : Bool :=
  (A ^^ (b₁ && x 0) ^^ (a₂ && x (Fin.succ 0)) ^^ xsum k fun t => a t && x t.succ.succ)

/-- Step 1: `κ x + κ y = Φ₂ + Σ_t Φ_{q_t}` on the local classes -/
def Cross {k : Nat} (κ : Vec (k + 2) → Bool) (Φ₂ : Bool × Bool → Bool × Bool → Bool)
    (Φ : Fin k → Bool → Bool → Bool) : Prop :=
  ∀ x y, (κ x ^^ κ y) = (Φ₂ (cls2 x) (cls2 y) ^^ xsum k fun t => Φ t (clsq x t) (clsq y t))

/-- Step 2: the local terms vanish on equal classes and take `a₂, a t` on `(u, 5u)` and `(e, εe)` -/
structure IsogK {k : Nat} (Φ₂ : Bool × Bool → Bool × Bool → Bool) (Φ : Fin k → Bool → Bool → Bool) (a₂ : Bool)
    (a : Fin k → Bool) : Prop where
  same₂ : ∀ u, Φ₂ u u = false
  same : ∀ t e, Φ t e e = false
  isog₂ : ∀ p q, Φ₂ (p, q) (p, !q) = a₂
  isog : ∀ t e, Φ t e (!e) = a t

theorem xr {a b c : Bool} (h : (a ^^ b) = c) : b = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem xcancel {a b c : Bool} (h : (a ^^ b) = (a ^^ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-! ## Step 3 (a): four classes -/

theorem affine4B (f : Bool → Bool → Bool) (a : Bool) (h : ∀ p q, (f p q ^^ f p (!q)) = a) :
    ∀ p q, f p q = (f false false ^^ ((f true false ^^ f false false) && p) ^^ (a && q)) := by
  have h0 := h false false
  have h1 := h false true
  have h2 := h true false
  have h3 := h true true
  simp only [Bool.not_false, Bool.not_true] at h0 h1 h2 h3
  intro p q
  revert h0 h1 h2 h3
  cases p <;> cases q <;> cases f false false <;> cases f false true <;> cases f true false <;> cases f true true <;>
    cases a <;> decide

/-! ## Step 3 (b): the flips of one coordinate -/

theorem flipAt_cons_succ {n : Nat} (b : Bool) (y : Vec n) (i : Fin n) :
    flipAt (cons b y) i.succ = cons b (flipAt y i) := by
  funext j
  rcases fin_cases j with rfl | ⟨j, rfl⟩
  · have : ¬ (0 : Fin (n + 1)) = i.succ := fun h => succ_ne_zero' i h.symm
    simp [flipAt, this]
  · simp only [flipAt, cons_succ]
    by_cases h : j = i
    · simp [h]
    · have : j.succ ≠ i.succ := fun e => h (succ_inj' e)
      simp [h, this]

theorem zero_cons (n : Nat) : zero (n + 1) = cons false (zero n) := by
  funext j
  rcases fin_cases j with rfl | ⟨j, rfl⟩ <;> rfl

theorem ev_zero (n : Nat) : ev (0 : Fin (n + 1)) = cons true (zero n) := by
  funext j
  rcases fin_cases j with rfl | ⟨j, rfl⟩
  · simp [ev]
  · simp [ev, succ_ne_zero', zero]

/-- a function with one relation per coordinate is affine -/
theorem affine_tail : ∀ (n : Nat) (g : Vec n → Bool) (c : Fin n → Bool),
    (∀ y i, g (flipAt y i) = (g y ^^ c i)) → ∀ y, g y = (g (zero n) ^^ xsum n fun i => c i && y i)
  | 0, g, c, _, y => by
    have : y = zero 0 := vec_zero_eq
    rw [this]; simp
  | n + 1, g, c, h, y => by
    have step : ∀ z : Vec n, ∀ b : Bool, g (cons b z) = (g (cons false z) ^^ (c 0 && b)) := by
      intro z b
      cases b
      · simp
      · have := h (cons true z) 0
        have e : flipAt (cons true z) 0 = cons false z := by
          funext j
          rcases fin_cases j with rfl | ⟨j, rfl⟩ <;> simp [flipAt, succ_ne_zero']
        rw [e] at this
        rw [this]
        cases g (cons true z) <;> cases c 0 <;> rfl
    have ih := affine_tail n (fun z => g (cons false z)) (fun i => c i.succ)
      (fun z i => by
        show g (cons false (flipAt z i)) = (g (cons false z) ^^ c i.succ)
        rw [← flipAt_cons_succ]; exact h _ _) (tail y)
    have e1 : g y = g (cons (y 0) (tail y)) := by rw [cons_eta]
    rw [e1, step, xsum_succ, zero_cons]
    simp only [tail] at ih ⊢
    rw [ih]
    cases y 0 <;> cases c 0 <;> cases g (cons false (zero n)) <;> cases xsum n fun i => c i.succ && y i.succ <;> rfl

theorem tail_flip {k : Nat} (p : Bool) (y : Vec (k + 1)) (i : Fin (k + 1)) :
    flipAt (cons p y) i.succ = cons p (flipAt y i) := flipAt_cons_succ p y i

/-- if the flips of coordinates `1, …, k + 1` add `c i`, the form is affine in `x₂, …`, whatever `x₁` -/
theorem affine_of_flips {k : Nat} (κ : Vec (k + 2) → Bool) (c : Fin (k + 1) → Bool)
    (h : ∀ x i, κ (flipAt x i.succ) = (κ x ^^ c i)) :
    ∀ x, κ x = (κ (zero (k + 2)) ^^ ((κ (ev 0) ^^ κ (zero (k + 2))) && x 0) ^^ xsum (k + 1) fun i => c i && x i.succ) := by
  intro x
  have hx := affine_tail (k + 1) (fun y => κ (cons (x 0) y)) c
    (fun y i => by
      show κ (cons (x 0) (flipAt y i)) = (κ (cons (x 0) y) ^^ c i)
      rw [← tail_flip]; exact h _ _) (tail x)
  have e0 : κ (cons (x 0) (zero (k + 1))) = (κ (zero (k + 2)) ^^ ((κ (ev 0) ^^ κ (zero (k + 2))) && x 0)) := by
    cases hb : x 0
    · rw [← zero_cons]
      cases κ (zero (k + 2)) <;> simp
    · rw [← ev_zero]
      cases κ (ev 0) <;> cases κ (zero (k + 2)) <;> rfl
  have hx' := hx
  simp only [cons_eta] at hx'
  rw [e0, Bool.xor_assoc] at hx'
  rw [Bool.xor_assoc]
  exact hx'

/-! ## Step 3 from Steps 1 and 2 -/

theorem sum_equal_zero {k : Nat} {Φ : Fin k → Bool → Bool → Bool} (h : ∀ t e, Φ t e e = false) (x : Vec (k + 2)) :
    xsum k (fun t => Φ t (clsq x t) (clsq x t)) = false := by
  rw [← xsum_false k]
  exact xsum_congr fun t => h t _

/-- the relation at `x₂`: `κ (x + e₂) = κ x + a₂` -/
theorem flip_rel₂ {k : Nat} {κ : Vec (k + 2) → Bool} {Φ₂ : Bool × Bool → Bool × Bool → Bool}
    {Φ : Fin k → Bool → Bool → Bool} {a₂ : Bool} {a : Fin k → Bool} (hκ : Cross κ Φ₂ Φ) (hI : IsogK Φ₂ Φ a₂ a)
    (x : Vec (k + 2)) : κ (flipAt x (Fin.succ 0)) = (κ x ^^ a₂) := by
  have h := hκ x (flipAt x (Fin.succ 0))
  have e : Φ₂ (cls2 x) (cls2 (flipAt x (Fin.succ 0))) = a₂ := by
    have := hI.isog₂ (x 0) (x (Fin.succ 0))
    simp only [cls2, flipAt]
    simpa [(succ_ne_zero' (0 : Fin (k + 1))).symm] using this
  have e2 : xsum k (fun t => Φ t (clsq x t) (clsq (flipAt x (Fin.succ 0)) t)) = false := by
    rw [← xsum_false k]
    refine xsum_congr fun t => ?_
    have : t.succ.succ ≠ Fin.succ 0 := fun hh => by
      have := succ_inj' hh
      exact succ_ne_zero' t this
    simp only [clsq, flipAt, this, ite_false]
    exact hI.same t _
  rw [e, e2] at h
  simpa using xr h

/-- the relation at `x_{t+2}`: `κ (x + e_{t+2}) = κ x + a t` -/
theorem flip_relq {k : Nat} {κ : Vec (k + 2) → Bool} {Φ₂ : Bool × Bool → Bool × Bool → Bool}
    {Φ : Fin k → Bool → Bool → Bool} {a₂ : Bool} {a : Fin k → Bool} (hκ : Cross κ Φ₂ Φ) (hI : IsogK Φ₂ Φ a₂ a)
    (x : Vec (k + 2)) (t : Fin k) : κ (flipAt x t.succ.succ) = (κ x ^^ a t) := by
  have h := hκ x (flipAt x t.succ.succ)
  have e : Φ₂ (cls2 x) (cls2 (flipAt x t.succ.succ)) = false := by
    have n1 : (0 : Fin (k + 2)) ≠ t.succ.succ := fun hh => succ_ne_zero' _ hh.symm
    have n2 : Fin.succ (0 : Fin (k + 1)) ≠ t.succ.succ := fun hh => by
      have := succ_inj' hh
      exact succ_ne_zero' t this.symm
    simp only [cls2, flipAt, n1, n2, ite_false]
    exact hI.same₂ _
  have e2 : xsum k (fun s => Φ s (clsq x s) (clsq (flipAt x t.succ.succ) s)) = a t := by
    rw [xsum_single k _ t]
    · simp only [clsq, flipAt, ite_true]
      exact hI.isog t _
    · intro s hs
      have : s.succ.succ ≠ t.succ.succ := fun hh => hs (succ_inj' (succ_inj' hh))
      simp only [clsq, flipAt, this, ite_false]
      exact hI.same s _
  rw [e, e2] at h
  simpa using xr h

/-- Theorem B, Step 3: `κ x = A + b₁ x₁ + a₂ x₂ + Σ_t a_t x_{t+2}` for every `k` -/
theorem affine {k : Nat} {κ : Vec (k + 2) → Bool} {Φ₂ : Bool × Bool → Bool × Bool → Bool}
    {Φ : Fin k → Bool → Bool → Bool} {a₂ : Bool} {a : Fin k → Bool} (hκ : Cross κ Φ₂ Φ) (hI : IsogK Φ₂ Φ a₂ a) :
    ∀ x, κ x = aff (κ (zero (k + 2))) (κ (ev 0) ^^ κ (zero (k + 2))) a₂ a x := by
  intro x
  have h := affine_of_flips κ (cons a₂ a) (by
    intro y i
    rcases fin_cases i with rfl | ⟨t, rfl⟩
    · exact flip_rel₂ hκ hI y
    · simpa using flip_relq hκ hI y t) x
  rw [h, xsum_succ]
  simp only [aff, cons_zero, cons_succ, Bool.xor_assoc]

/-- the isogeny `x ↦ x + (0, 1, …, 1)`: `κ x + κ (x + s) = a₂ + Σ_t a_t` -/
theorem shift_rel {k : Nat} {κ : Vec (k + 2) → Bool} {Φ₂ : Bool × Bool → Bool × Bool → Bool}
    {Φ : Fin k → Bool → Bool → Bool} {a₂ : Bool} {a : Fin k → Bool} (hκ : Cross κ Φ₂ Φ) (hI : IsogK Φ₂ Φ a₂ a)
    (x : Vec (k + 2)) : (κ x ^^ κ (vxor x (shiftv k))) = (a₂ ^^ xsum k a) := by
  have h := hκ x (vxor x (shiftv k))
  have e : Φ₂ (cls2 x) (cls2 (vxor x (shiftv k))) = a₂ := by
    have := hI.isog₂ (x 0) (x (Fin.succ 0))
    simp only [cls2, vxor, shiftv]
    have n : Fin.succ (0 : Fin (k + 1)) ≠ 0 := succ_ne_zero' _
    simpa [n] using this
  have e2 : xsum k (fun t => Φ t (clsq x t) (clsq (vxor x (shiftv k)) t)) = xsum k a := by
    refine xsum_congr fun t => ?_
    simp only [clsq, vxor, shiftv]
    have n : t.succ.succ ≠ 0 := succ_ne_zero' _
    simpa [n] using hI.isog t (x t.succ.succ)
  rw [e, e2] at h
  exact h

/-! ## Step 3 (c): three base classes -/

/-- the classes `0, e₁, e₂` fix all `2^{k+2}` values once the `a t` are given -/
theorem three_base {k : Nat} {κ κ' : Vec (k + 2) → Bool} {Φ₂ Φ₂' : Bool × Bool → Bool × Bool → Bool}
    {Φ Φ' : Fin k → Bool → Bool → Bool} {a₂ a₂' : Bool} {a : Fin k → Bool}
    (hκ : Cross κ Φ₂ Φ) (hI : IsogK Φ₂ Φ a₂ a) (hκ' : Cross κ' Φ₂' Φ') (hI' : IsogK Φ₂' Φ' a₂' a)
    (h0 : κ (zero (k + 2)) = κ' (zero (k + 2))) (h1 : κ (ev 0) = κ' (ev 0)) (h2 : κ (ev (Fin.succ 0)) = κ' (ev (Fin.succ 0))) :
    ∀ x, κ x = κ' x := by
  have f := flip_rel₂ hκ hI (zero (k + 2))
  have f' := flip_rel₂ hκ' hI' (zero (k + 2))
  have e : flipAt (zero (k + 2)) (Fin.succ 0) = ev (Fin.succ 0) := by
    funext j
    by_cases h : j = Fin.succ 0
    · subst h; simp [flipAt, ev, zero]
    · simp only [flipAt, ev, zero, h, ↓reduceIte, decide_false]
  rw [e] at f f'
  rw [h0, h2] at f
  have ha : a₂ = a₂' := xcancel (f.symm.trans f')
  subst ha
  intro x
  rw [affine hκ hI x, affine hκ' hI' x, h0, h1]

/-- the sixteen matrices of `Inert259B`, now `2^{k+2}`, entry by entry: `M x e` is the entry `e` of `M_x` -/
theorem three_matrices {k : Nat} {E : Type} {M M' : Vec (k + 2) → E → Bool} {Φ₂ Φ₂' : E → Bool × Bool → Bool × Bool → Bool}
    {Φ Φ' : E → Fin k → Bool → Bool → Bool} {a₂ a₂' : E → Bool} {a : E → Fin k → Bool}
    (hκ : ∀ e, Cross (fun x => M x e) (Φ₂ e) (Φ e)) (hI : ∀ e, IsogK (Φ₂ e) (Φ e) (a₂ e) (a e))
    (hκ' : ∀ e, Cross (fun x => M' x e) (Φ₂' e) (Φ' e)) (hI' : ∀ e, IsogK (Φ₂' e) (Φ' e) (a₂' e) (a e))
    (h0 : ∀ e, M (zero (k + 2)) e = M' (zero (k + 2)) e) (h1 : ∀ e, M (ev 0) e = M' (ev 0) e)
    (h2 : ∀ e, M (ev (Fin.succ 0)) e = M' (ev (Fin.succ 0)) e) : ∀ x e, M x e = M' x e :=
  fun x e => three_base (hκ e) (hI e) (hκ' e) (hI' e) (h0 e) (h1 e) (h2 e) x

/-- Proposition C as the data of the constants: `a_{q_t} = [v_𝔔(α) odd] + τ`, `τ = 1` exactly where neither class is
zero at `q_t` and `F_ξ` is inert at the prime of degree 1 -/
def aq (v τ : Nat) : Bool := (v + τ) % 2 == 1

theorem three_base_C {k : Nat} {κ κ' : Vec (k + 2) → Bool} {Φ₂ Φ₂' : Bool × Bool → Bool × Bool → Bool}
    {Φ Φ' : Fin k → Bool → Bool → Bool} {a₂ a₂' : Bool} {v τ : Fin k → Nat}
    (hκ : Cross κ Φ₂ Φ) (hI : IsogK Φ₂ Φ a₂ fun t => aq (v t) (τ t))
    (hκ' : Cross κ' Φ₂' Φ') (hI' : IsogK Φ₂' Φ' a₂' fun t => aq (v t) (τ t))
    (h0 : κ (zero (k + 2)) = κ' (zero (k + 2))) (h1 : κ (ev 0) = κ' (ev 0)) (h2 : κ (ev (Fin.succ 0)) = κ' (ev (Fin.succ 0))) :
    ∀ x, κ x = κ' x :=
  three_base hκ hI hκ' hI' h0 h1 h2

/-! ## Separable functions, and the mutants -/

/-- `κ x = f (class at 2) + Σ_t g t (sign at q_t)` satisfies the identity of Step 1 with `Φ₂ = f + f`, `Φ t = g t + g t` -/
theorem cross_of_sep {k : Nat} {κ : Vec (k + 2) → Bool} (f : Bool × Bool → Bool) (g : Fin k → Bool → Bool)
    (hκ : ∀ x, κ x = (f (cls2 x) ^^ xsum k fun t => g t (clsq x t))) :
    Cross κ (fun u u' => (f u ^^ f u')) (fun t e e' => (g t e ^^ g t e')) := by
  intro x y
  dsimp only
  rw [xsum_xor k (fun t => g t (clsq x t)) (fun t => g t (clsq y t)), hκ x, hκ y]
  generalize f (cls2 x) = A
  generalize f (cls2 y) = B
  generalize (xsum k fun t => g t (clsq x t)) = C
  generalize (xsum k fun t => g t (clsq y t)) = D
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem isog_of_sep {k : Nat} {f : Bool × Bool → Bool} {g : Fin k → Bool → Bool} {a₂ : Bool} {a : Fin k → Bool}
    (h₂ : ∀ p q, (f (p, q) ^^ f (p, !q)) = a₂) (h : ∀ t e, (g t e ^^ g t (!e)) = a t) :
    IsogK (fun u u' => (f u ^^ f u')) (fun t e e' => (g t e ^^ g t e')) a₂ a :=
  ⟨fun u => by cases f u <;> rfl, fun t e => by cases g t e <;> rfl, h₂, h⟩

/-- mutant: without `Φ₂(u, 5u)` constant, `κ = x₁ x₂` satisfies the rest and is not affine for either `a₂` -/
theorem mutant_no_isog₂ (k : Nat) :
    ∃ (κ : Vec (k + 2) → Bool) (Φ₂ : Bool × Bool → Bool × Bool → Bool) (Φ : Fin k → Bool → Bool → Bool),
      Cross κ Φ₂ Φ ∧ (∀ u, Φ₂ u u = false) ∧ (∀ t e, Φ t e e = false) ∧ (∀ t e, Φ t e (!e) = false) ∧
      ∀ a₂, ¬ ∀ x, κ x = aff (κ (zero (k + 2))) (κ (ev 0) ^^ κ (zero (k + 2))) a₂ (fun _ => false) x := by
  refine ⟨fun x => (x 0 && x (Fin.succ 0)), fun u u' => ((u.1 && u.2) ^^ (u'.1 && u'.2)), fun t e e' => (false ^^ false),
    ?_, fun u => by dsimp only; cases u.1 <;> cases u.2 <;> rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · exact cross_of_sep (fun u => u.1 && u.2) (fun _ _ => false) (fun x => by simp [cls2, xsum_false])
  · intro a₂ h
    have n : Fin.succ (0 : Fin (k + 1)) ≠ 0 := succ_ne_zero' _
    have n' : (0 : Fin (k + 2)) ≠ Fin.succ 0 := fun e => n e.symm
    cases a₂
    · have := h (fun i => decide (i = 0 ∨ i = Fin.succ 0))
      simp [aff, zero, ev, n, n', xsum_false] at this
    · have := h (ev (Fin.succ 0))
      simp [aff, zero, ev, n, n', xsum_false] at this

/-- mutant: the shift `(1, 1, …, 1)` in place of `(0, 1, …, 1)` breaks `shift_rel` already for `κ = x₁` -/
theorem mutant_shift (k : Nat) :
    ∃ (κ : Vec (k + 2) → Bool) (Φ₂ : Bool × Bool → Bool × Bool → Bool) (Φ : Fin k → Bool → Bool → Bool)
      (a₂ : Bool) (a : Fin k → Bool), Cross κ Φ₂ Φ ∧ IsogK Φ₂ Φ a₂ a ∧
      ¬ ∀ x, (κ x ^^ κ (vxor x (ones (k + 2)))) = (a₂ ^^ xsum k a) := by
  refine ⟨fun x => (x 0), fun u u' => (u.1 ^^ u'.1), fun t e e' => (false ^^ false), false, fun _ => false, ?_, ?_, ?_⟩
  · exact cross_of_sep (fun u => u.1) (fun _ _ => false) (fun x => by simp [cls2, xsum_false])
  · exact ⟨fun u => by cases u.1 <;> rfl, fun _ _ => rfl, fun p q => by cases p <;> rfl, fun _ _ => rfl⟩
  · intro h
    have := h (zero (k + 2))
    simp [vxor, ones, zero, xsum_false] at this

/-- mutant: without the agreement at `e₂`, the classes `0, e₁` do not fix the rest (`a₂` differs) -/
theorem mutant_no_e₂ (k : Nat) :
    ∃ (κ κ' : Vec (k + 2) → Bool) (Φ₂ Φ₂' : Bool × Bool → Bool × Bool → Bool) (Φ Φ' : Fin k → Bool → Bool → Bool)
      (a₂ a₂' : Bool), Cross κ Φ₂ Φ ∧ IsogK Φ₂ Φ a₂ (fun _ => false) ∧ Cross κ' Φ₂' Φ' ∧
      IsogK Φ₂' Φ' a₂' (fun _ => false) ∧ κ (zero (k + 2)) = κ' (zero (k + 2)) ∧ κ (ev 0) = κ' (ev 0) ∧
      ¬ ∀ x, κ x = κ' x := by
  have n : Fin.succ (0 : Fin (k + 1)) ≠ 0 := succ_ne_zero' _
  refine ⟨fun _ => false, fun x => x (Fin.succ 0), fun _ _ => false, fun u u' => (u.2 ^^ u'.2), fun t e e' => (false ^^ false),
    fun t e e' => (false ^^ false), false, true, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · exact cross_of_sep (fun _ => false) (fun _ _ => false) (fun x => by simp [cls2, xsum_false])
  · exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact cross_of_sep (fun u => u.2) (fun _ _ => false) (fun x => by simp [cls2, xsum_false])
  · exact ⟨fun u => by cases u.2 <;> rfl, fun _ _ => rfl, fun p q => by cases q <;> rfl, fun _ _ => rfl⟩
  · simp [ev, n]
  · intro h
    have := h (ev (Fin.succ 0))
    simp [ev] at this

/-- mutant: with the constant `a t` of one `q_t` changed, the three classes do not fix the rest -/
theorem mutant_no_a {k : Nat} (t : Fin k) :
    ∃ (κ κ' : Vec (k + 2) → Bool) (Φ₂ Φ₂' : Bool × Bool → Bool × Bool → Bool) (Φ Φ' : Fin k → Bool → Bool → Bool)
      (a a' : Fin k → Bool), Cross κ Φ₂ Φ ∧ IsogK Φ₂ Φ false a ∧ Cross κ' Φ₂' Φ' ∧ IsogK Φ₂' Φ' false a' ∧
      κ (zero (k + 2)) = κ' (zero (k + 2)) ∧ κ (ev 0) = κ' (ev 0) ∧ κ (ev (Fin.succ 0)) = κ' (ev (Fin.succ 0)) ∧
      ¬ ∀ x, κ x = κ' x := by
  have n : Fin.succ (0 : Fin (k + 1)) ≠ 0 := succ_ne_zero' _
  refine ⟨fun _ => false, fun x => x t.succ.succ, fun u u' => (false ^^ false), fun u u' => (false ^^ false),
    fun s e e' => (false ^^ false), fun s e e' => ((if s = t then e else false) ^^ (if s = t then e' else false)),
    fun _ => false, fun s => decide (s = t), ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact cross_of_sep (fun _ => false) (fun _ _ => false) (fun x => by simp [cls2, xsum_false])
  · exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · refine cross_of_sep (fun _ => false) (fun s e => if s = t then e else false) (fun x => ?_)
    rw [xsum_single k _ t]
    · simp [clsq]
    · intro s hs; simp [hs]
  · refine ⟨fun _ => by simp, fun s e => ?_, fun _ _ => by simp, fun s e => ?_⟩
    · by_cases h : s = t <;> simp [h]
    · by_cases h : s = t <;> simp [h]
  · have : t.succ.succ ≠ 0 := succ_ne_zero' _
    simp [ev, this]
  · have : t.succ.succ ≠ Fin.succ 0 := fun h => succ_ne_zero' t (succ_inj' h)
    simp only [ev]
    exact decide_eq_false this
  · intro h
    have := h (ev t.succ.succ)
    simp [ev] at this

end ThetaLaws.Ternary.Inert262Affine

#print axioms ThetaLaws.Ternary.Inert262Affine.affine4B
#print axioms ThetaLaws.Ternary.Inert262Affine.affine
#print axioms ThetaLaws.Ternary.Inert262Affine.shift_rel
#print axioms ThetaLaws.Ternary.Inert262Affine.three_base
#print axioms ThetaLaws.Ternary.Inert262Affine.three_base_C
#print axioms ThetaLaws.Ternary.Inert262Affine.mutant_no_isog₂
#print axioms ThetaLaws.Ternary.Inert262Affine.mutant_shift
#print axioms ThetaLaws.Ternary.Inert262Affine.mutant_no_e₂
#print axioms ThetaLaws.Ternary.Inert262Affine.mutant_no_a

