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


/-!
# Law (261): the bordered matrix at every size

`inert-261.md`, claim 5 of the Statement and the proof of the bordered matrix (Step 7). For every `a, k`, every
`Φ : 𝔽₂^{a×k}` and every `k × k` matrix `C` over `𝔽₂` (alternating or not: the proof uses neither) the matrix
`B = (0 Φ; Φᵀ C)` has `#ker B = #ker Φᵀ · #rad_N(C)` with `N = ker Φ` and
`rad_N(C) = {y ∈ N : y'ᵀ C y = 0 for all y' ∈ N}` (`bordered`). `Inert261B.lean` checks this at `a ≤ 2`, `k ≤ 4` by
enumeration.

Vectors are `Vec n = Fin n → Bool`, a matrix is its rows (`Mat m n`). `B (α, y) = (Φ y, Φᵀ α + C y)` (`Bmul`).
Sizes are counted by `csum`, the sum over all `2ⁿ` vectors by recursion on `n`, and `cnt` is the number of vectors with
a property; `cnt_eq_length` shows that `cnt n p` is the length of the filter of `allVec n`, the list of all `2ⁿ`
vectors, each once (`mem_allVec`, `length_allVec`, `nodup_allVec`).

The proof: `row_space` (the row space of `Φ` is `N^⊥`, by induction on the number of rows) gives that `Φᵀ α + C y = 0`
is solvable in `α` exactly when `C y ⊥ N` (`fiber`); the solutions for one `y` form a coset of `ker Φᵀ`, counted by the
invariance of `csum` under a translation (`csum_shift`); `bordered` sums over `y`. The `mutant_*` theorems show that the
identity fails with the radical on all of `𝔽₂^k` instead of on `N`, and with `ker Φᵀ` dropped.
-/

namespace ThetaLaws.Ternary.Inert261Gen

open ThetaLaws.Ternary.F2Sum

/-! ## Counting -/

/-- the sum of `f x` over all `x : Vec n`, by recursion on `n` -/
def csum : (n : Nat) → (Vec n → Nat) → Nat
  | 0, f => f (zero 0)
  | n + 1, f => csum n (fun v => f (cons false v)) + csum n (fun v => f (cons true v))

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- the number of `x : Vec n` with `p x` -/
def cnt (n : Nat) (p : Vec n → Bool) : Nat := csum n fun x => b2n (p x)

def vadd {n : Nat} (x y : Vec n) : Vec n := fun i => x i ^^ y i

theorem csum_congr : ∀ (n : Nat) {f g : Vec n → Nat}, (∀ x, f x = g x) → csum n f = csum n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
    simp only [csum]
    rw [csum_congr n (fun v => h (cons false v)), csum_congr n (fun v => h (cons true v))]

theorem csum_add : ∀ (n : Nat) (f g : Vec n → Nat), csum n (fun x => f x + g x) = csum n f + csum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [csum]
    rw [csum_add n (fun v => f (cons false v)) (fun v => g (cons false v)),
      csum_add n (fun v => f (cons true v)) (fun v => g (cons true v))]
    omega

theorem csum_mul : ∀ (n : Nat) (c : Nat) (f : Vec n → Nat), csum n (fun x => c * f x) = c * csum n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [csum]
    rw [csum_mul n c (fun v => f (cons false v)), csum_mul n c (fun v => f (cons true v)), Nat.mul_add]

theorem csum_zero (n : Nat) : csum n (fun _ => 0) = 0 := by
  have := csum_mul n 0 (fun _ => 0)
  simpa using this

/-- translating by a fixed vector permutes the vectors -/
theorem csum_shift : ∀ (n : Nat) (c : Vec n) (f : Vec n → Nat), csum n (fun x => f (vadd x c)) = csum n f
  | 0, c, f => by
    simp only [csum]
    exact congrArg f vec_zero_eq
  | n + 1, c, f => by
    simp only [csum]
    have e : ∀ (b : Bool) (v : Vec n), vadd (cons b v) c = cons (b ^^ c 0) (vadd v (tail c)) := by
      intro b v
      funext i
      rcases fin_cases i with rfl | ⟨i, rfl⟩ <;> rfl
    simp only [e]
    rw [csum_shift n (tail c) (fun w => f (cons (false ^^ c 0) w)),
      csum_shift n (tail c) (fun w => f (cons (true ^^ c 0) w))]
    cases c 0
    · rfl
    · exact Nat.add_comm _ _

theorem csum_swap : ∀ (a k : Nat) (g : Vec a → Vec k → Nat),
    csum a (fun α => csum k (g α)) = csum k (fun y => csum a (fun α => g α y))
  | 0, k, g => rfl
  | a + 1, k, g => by
    simp only [csum]
    rw [csum_swap a k (fun α => g (cons false α)), csum_swap a k (fun α => g (cons true α))]
    rw [← csum_add k]

/-! ## Linear algebra over `𝔽₂` -/

abbrev Mat (m n : Nat) := Fin m → Vec n

def vscale {n : Nat} (b : Bool) (x : Vec n) : Vec n := fun i => b && x i

def dot {n : Nat} (x y : Vec n) : Bool := xsum n fun i => x i && y i

/-- `M y` -/
def mulv {m n : Nat} (M : Mat m n) (y : Vec n) : Vec m := fun i => dot (M i) y

/-- `Mᵀ α`: the sum of the rows of `M` chosen by `α` -/
def tmulv {m n : Nat} (M : Mat m n) (α : Vec m) : Vec n := fun j => xsum m fun i => α i && M i j

def unitv {n : Nat} (i : Fin n) : Vec n := fun j => decide (j = i)

/-- `x = 0`, as a `Bool` -/
def isZ : (n : Nat) → Vec n → Bool
  | 0, _ => true
  | n + 1, v => (!v 0 && isZ n (tail v))

theorem isZ_iff : ∀ (n : Nat) (v : Vec n), isZ n v = true ↔ v = zero n
  | 0, v => by
    simp only [isZ]
    exact ⟨fun _ => vec_zero_eq, fun _ => trivial⟩
  | n + 1, v => by
    simp only [isZ, Bool.and_eq_true, Bool.not_eq_true']
    rw [isZ_iff n]
    constructor
    · rintro ⟨h0, h1⟩
      rw [← cons_eta v, h0, h1, zero_cons]
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

/-- the Boolean test that `p` holds at every vector -/
def allV : (n : Nat) → (Vec n → Bool) → Bool
  | 0, p => p (zero 0)
  | n + 1, p => (allV n (fun v => p (cons false v)) && allV n (fun v => p (cons true v)))

theorem allV_iff : ∀ (n : Nat) (p : Vec n → Bool), allV n p = true ↔ ∀ x, p x = true
  | 0, p => by
    simp only [allV]
    exact ⟨fun h x => by rw [vec_zero_eq (x := x) (y := zero 0)]; exact h, fun h => h _⟩
  | n + 1, p => by
    simp only [allV, Bool.and_eq_true]
    rw [allV_iff n, allV_iff n]
    constructor
    · rintro ⟨h0, h1⟩ x
      rw [← cons_eta x]
      cases x 0
      · exact h0 _
      · exact h1 _
    · intro h
      exact ⟨fun v => h _, fun v => h _⟩

theorem vadd_self {n : Nat} (x : Vec n) : vadd x x = zero n := by
  funext i; simp [vadd, zero]

theorem vadd_zero {n : Nat} (x : Vec n) : vadd x (zero n) = x := by
  funext i; simp [vadd, zero]

theorem zero_vadd {n : Nat} (x : Vec n) : vadd (zero n) x = x := by
  funext i; simp [vadd, zero]

theorem vadd_comm {n : Nat} (x y : Vec n) : vadd x y = vadd y x := by
  funext i; simp only [vadd]; exact Bool.xor_comm _ _

theorem vadd_assoc {n : Nat} (x y z : Vec n) : vadd (vadd x y) z = vadd x (vadd y z) := by
  funext i; simp only [vadd]; exact Bool.xor_assoc _ _ _

theorem vadd_cancel_left {n : Nat} (x y : Vec n) : vadd x (vadd x y) = y := by
  rw [← vadd_assoc, vadd_self, zero_vadd]

theorem vscale_zero {n : Nat} (b : Bool) : vscale b (zero n) = zero n := by
  funext i; simp [vscale, zero]

theorem vadd_cancel_right {n : Nat} (x y : Vec n) : vadd x (vadd y x) = y := by
  rw [vadd_comm y x, vadd_cancel_left]

theorem vscale_false {n : Nat} (x : Vec n) : vscale false x = zero n := by
  funext i; simp [vscale, zero]

theorem dot_vadd_left {n : Nat} (x y w : Vec n) : dot (vadd x y) w = (dot x w ^^ dot y w) := by
  unfold dot
  rw [← xsum_xor]
  refine xsum_congr fun i => ?_
  simp only [vadd]
  cases x i <;> cases y i <;> cases w i <;> rfl

theorem dot_comm {n : Nat} (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  exact xsum_congr fun i => Bool.and_comm _ _

theorem dot_vadd_right {n : Nat} (x y w : Vec n) : dot w (vadd x y) = (dot w x ^^ dot w y) := by
  rw [dot_comm, dot_vadd_left, dot_comm x, dot_comm y]

theorem dot_scale_left {n : Nat} (b : Bool) (x y : Vec n) : dot (vscale b x) y = (b && dot x y) := by
  unfold dot
  rw [← xsum_and_left]
  refine xsum_congr fun i => ?_
  simp only [vscale]
  exact Bool.and_assoc _ _ _

theorem dot_scale_right {n : Nat} (b : Bool) (x y : Vec n) : dot x (vscale b y) = (b && dot x y) := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem dot_zero_left {n : Nat} (y : Vec n) : dot (zero n) y = false := by
  unfold dot
  rw [← xsum_false n]
  exact xsum_congr fun i => by simp [zero]

theorem dot_unit {n : Nat} (z : Vec n) (i : Fin n) : dot z (unitv i) = z i := by
  unfold dot
  rw [xsum_single n _ i]
  · simp [unitv]
  · intro j hj; simp [unitv, hj]

theorem mulv_vadd {m n : Nat} (M : Mat m n) (y y' : Vec n) : mulv M (vadd y y') = vadd (mulv M y) (mulv M y') := by
  funext i; exact dot_vadd_right _ _ _

theorem mulv_scale {m n : Nat} (M : Mat m n) (b : Bool) (y : Vec n) : mulv M (vscale b y) = vscale b (mulv M y) := by
  funext i
  exact dot_scale_right _ _ _

theorem tmulv_vadd {m n : Nat} (M : Mat m n) (α β : Vec m) : tmulv M (vadd α β) = vadd (tmulv M α) (tmulv M β) := by
  funext j
  simp only [tmulv, vadd]
  rw [← xsum_xor]
  refine xsum_congr fun i => ?_
  cases α i <;> cases β i <;> cases M i j <;> rfl

theorem adjoint {m n : Nat} (M : Mat m n) (y : Vec n) (α : Vec m) : dot y (tmulv M α) = dot α (mulv M y) := by
  unfold dot tmulv mulv
  simp only [dot]
  have h1 : (xsum n fun j => y j && xsum m fun i => α i && M i j) =
      xsum n fun j => xsum m fun i => y j && (α i && M i j) := by
    refine xsum_congr fun j => ?_
    rw [xsum_and_left]
  have h2 : (xsum m fun i => α i && xsum n fun j => M i j && y j) =
      xsum m fun i => xsum n fun j => α i && (M i j && y j) := by
    refine xsum_congr fun i => ?_
    rw [xsum_and_left]
  rw [h1, h2, xsum_swap n m]
  refine xsum_congr fun i => xsum_congr fun j => ?_
  cases y j <;> cases α i <;> cases M i j <;> rfl

/-! ## The row space of `Φ` is `N^⊥` -/

theorem mulv_zero_succ {a k : Nat} (Φ : Mat (a + 1) k) (y : Vec k) :
    mulv Φ y = zero (a + 1) ↔ dot (Φ 0) y = false ∧ mulv (fun i => Φ i.succ) y = zero a := by
  constructor
  · intro h
    refine ⟨congrFun h 0, ?_⟩
    funext i
    exact congrFun h i.succ
  · rintro ⟨h0, h1⟩
    funext i
    rcases fin_cases i with rfl | ⟨i, rfl⟩
    · exact h0
    · exact congrFun h1 i

theorem tmulv_cons {a k : Nat} (Φ : Mat (a + 1) k) (b : Bool) (α : Vec a) :
    tmulv Φ (cons b α) = vadd (vscale b (Φ 0)) (tmulv (fun i => Φ i.succ) α) := by
  funext j
  simp only [tmulv, vadd, vscale, xsum_succ, cons_zero, cons_succ]

/-- the row space of `Φ` is the orthogonal complement of its kernel -/
theorem row_space : ∀ (a k : Nat) (Φ : Mat a k) (z : Vec k), (∀ y, mulv Φ y = zero a → dot z y = false) →
    ∃ α, tmulv Φ α = z
  | 0, k, Φ, z, h => by
    refine ⟨zero 0, ?_⟩
    funext j
    have := h (unitv j) vec_zero_eq
    rw [dot_unit] at this
    simp only [tmulv, xsum_zero]
    exact this.symm
  | a + 1, k, Φ, z, h => by
    by_cases hr : ∀ y, mulv (fun i => Φ i.succ) y = zero a → dot (Φ 0) y = false
    · obtain ⟨α', hα'⟩ := row_space a k (fun i => Φ i.succ) z
        (fun y hy => h y ((mulv_zero_succ Φ y).mpr ⟨hr y hy, hy⟩))
      refine ⟨cons false α', ?_⟩
      rw [tmulv_cons, vscale_false, zero_vadd, hα']
    · have ex : ∃ y, mulv (fun i => Φ i.succ) y = zero a ∧ dot (Φ 0) y ≠ false :=
        Classical.byContradiction fun hc => hr fun y hy => by
          by_cases hd : dot (Φ 0) y = false
          · exact hd
          · exact absurd ⟨y, hy, hd⟩ hc
      obtain ⟨y₀, hy₀N, hy₀r⟩ := ex
      have hy₀r' : dot (Φ 0) y₀ = true := by
        cases hh : dot (Φ 0) y₀
        · exact absurd hh hy₀r
        · rfl
      let s := dot z y₀
      obtain ⟨α', hα'⟩ := row_space a k (fun i => Φ i.succ) (vadd z (vscale s (Φ 0))) (by
        intro y hy
        have hy' : mulv Φ (vadd y (vscale (dot (Φ 0) y) y₀)) = zero (a + 1) := by
          rw [mulv_zero_succ]
          refine ⟨?_, ?_⟩
          · rw [dot_vadd_right, dot_scale_right, hy₀r']
            cases dot (Φ 0) y <;> rfl
          · show mulv (fun i => Φ i.succ) _ = _
            rw [mulv_vadd, mulv_scale, hy, hy₀N, vscale_zero, vadd_zero]
        have hz := h _ hy'
        rw [dot_vadd_right, dot_scale_right] at hz
        rw [dot_vadd_left, dot_scale_left]
        revert hz
        simp only [s]
        cases dot z y <;> cases dot (Φ 0) y <;> cases dot z y₀ <;> decide)
      refine ⟨cons s α', ?_⟩
      rw [tmulv_cons, hα', vadd_cancel_right]

/-! ## The bordered matrix -/

/-- `B (α, y) = (Φ y, Φᵀ α + C y)` for `B = (0 Φ; Φᵀ C)` -/
def Bmul {a k : Nat} (Φ : Mat a k) (C : Mat k k) (α : Vec a) (y : Vec k) : Vec a × Vec k :=
  (mulv Φ y, vadd (tmulv Φ α) (mulv C y))

/-- `B (α, y) = 0` -/
def inKerB {a k : Nat} (Φ : Mat a k) (C : Mat k k) (α : Vec a) (y : Vec k) : Bool :=
  isZ a (mulv Φ y) && isZ k (vadd (tmulv Φ α) (mulv C y))

/-- `#ker B` -/
def kerB {a k : Nat} (Φ : Mat a k) (C : Mat k k) : Nat :=
  csum a fun α => csum k fun y => b2n (inKerB Φ C α y)

/-- `#ker Φᵀ` -/
def kerT {a k : Nat} (Φ : Mat a k) : Nat := cnt a fun α => isZ k (tmulv Φ α)

/-- `y ∈ rad_N(C)`: `y ∈ N = ker Φ` and `y'ᵀ C y = 0` for all `y' ∈ N` -/
def inRad {a k : Nat} (Φ : Mat a k) (C : Mat k k) (y : Vec k) : Bool :=
  isZ a (mulv Φ y) && allV k fun y' => (!isZ a (mulv Φ y') || !dot y' (mulv C y))

/-- `#rad_N(C)` -/
def radN {a k : Nat} (Φ : Mat a k) (C : Mat k k) : Nat := cnt k (inRad Φ C)

theorem inKerB_iff {a k : Nat} (Φ : Mat a k) (C : Mat k k) (α : Vec a) (y : Vec k) :
    inKerB Φ C α y = true ↔ Bmul Φ C α y = (zero a, zero k) := by
  simp only [inKerB, Bmul, Bool.and_eq_true, isZ_iff, Prod.mk.injEq]

theorem inRad_iff {a k : Nat} (Φ : Mat a k) (C : Mat k k) (y : Vec k) :
    inRad Φ C y = true ↔ mulv Φ y = zero a ∧ ∀ y', mulv Φ y' = zero a → dot y' (mulv C y) = false := by
  simp only [inRad, Bool.and_eq_true, allV_iff, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(isZ_iff _ _).mp h1, fun y' hy' => ?_⟩
    rcases h2 y' with h | h
    · exact absurd ((isZ_iff _ _).mpr hy') (by simp [h])
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨(isZ_iff _ _).mpr h1, fun y' => ?_⟩
    by_cases hz : isZ a (mulv Φ y') = true
    · right; exact h2 y' ((isZ_iff _ _).mp hz)
    · left; simpa using hz

theorem dot_zero_right {n : Nat} (y : Vec n) : dot y (zero n) = false := by
  rw [dot_comm]; exact dot_zero_left y

/-- the solutions `α` of `Φᵀ α = z` form a coset of `ker Φᵀ` when there is one -/
theorem fiber_solvable {a k : Nat} (Φ : Mat a k) (z : Vec k) (α₀ : Vec a) (h : tmulv Φ α₀ = z) :
    csum a (fun α => b2n (isZ k (vadd (tmulv Φ α) z))) = kerT Φ := by
  unfold kerT cnt
  rw [← csum_shift a α₀ (fun α => b2n (isZ k (vadd (tmulv Φ α) z)))]
  refine csum_congr a fun α => ?_
  rw [tmulv_vadd, h, vadd_assoc, vadd_self, vadd_zero]

theorem inner {a k : Nat} (Φ : Mat a k) (C : Mat k k) (y : Vec k) :
    csum a (fun α => b2n (inKerB Φ C α y)) = b2n (inRad Φ C y) * kerT Φ := by
  have e0 : b2n false * kerT Φ = 0 := by simp [b2n]
  have e1 : b2n true * kerT Φ = kerT Φ := by simp [b2n]
  by_cases hN : mulv Φ y = zero a
  · have hz : isZ a (mulv Φ y) = true := (isZ_iff _ _).mpr hN
    have e : ∀ α, inKerB Φ C α y = isZ k (vadd (tmulv Φ α) (mulv C y)) := by
      intro α; simp [inKerB, hz]
    by_cases hr : inRad Φ C y = true
    · have hr' := (inRad_iff Φ C y).mp hr
      obtain ⟨α₀, hα₀⟩ := row_space a k Φ (mulv C y) (fun y' hy' => by
        rw [dot_comm]; exact hr'.2 y' hy')
      rw [hr, e1, ← fiber_solvable Φ _ α₀ hα₀]
      exact csum_congr a fun α => by rw [e]
    · have hr0 : inRad Φ C y = false := by simpa using hr
      have : ¬ ∀ y', mulv Φ y' = zero a → dot y' (mulv C y) = false := fun hh =>
        hr ((inRad_iff Φ C y).mpr ⟨hN, hh⟩)
      obtain ⟨y', hy'N, hy'd⟩ : ∃ y', mulv Φ y' = zero a ∧ dot y' (mulv C y) ≠ false :=
        Classical.byContradiction fun hc => this fun y' hy' => by
          by_cases hd : dot y' (mulv C y) = false
          · exact hd
          · exact absurd ⟨y', hy', hd⟩ hc
      rw [hr0, e0]
      refine (csum_congr a (g := fun _ => 0) fun α => ?_).trans (csum_zero a)
      rw [e]
      have : isZ k (vadd (tmulv Φ α) (mulv C y)) = false := by
        cases hh : isZ k (vadd (tmulv Φ α) (mulv C y))
        · rfl
        · exfalso
          have h0 := (isZ_iff _ _).mp hh
          have h1 : mulv C y = tmulv Φ α := by
            have := congrArg (vadd (tmulv Φ α)) h0
            rw [vadd_cancel_left, vadd_zero] at this
            exact this
          apply hy'd
          rw [h1, adjoint, hy'N, dot_zero_right]
      rw [this]; rfl
  · have hz : isZ a (mulv Φ y) = false := by
      cases hh : isZ a (mulv Φ y)
      · rfl
      · exact absurd ((isZ_iff _ _).mp hh) hN
    have hr0 : inRad Φ C y = false := by simp [inRad, hz]
    rw [hr0, e0]
    refine (csum_congr a (g := fun _ => 0) fun α => ?_).trans (csum_zero a)
    simp [inKerB, hz, b2n]

/-- `#ker B = #ker Φᵀ · #rad_N(C)`, for every `a`, `k`, `Φ` and `C` -/
theorem bordered {a k : Nat} (Φ : Mat a k) (C : Mat k k) : kerB Φ C = kerT Φ * radN Φ C := by
  unfold kerB radN cnt
  rw [csum_swap]
  have : ∀ y, csum a (fun α => b2n (inKerB Φ C α y)) = kerT Φ * b2n (inRad Φ C y) := fun y => by
    rw [inner, Nat.mul_comm]
  rw [csum_congr k this, csum_mul]

/-- the page's case: `C` alternating, that is symmetric with zero diagonal -/
theorem bordered_alternating {a k : Nat} (Φ : Mat a k) (C : Mat k k) (_ : ∀ i, C i i = false)
    (_ : ∀ i j, C i j = C j i) : kerB Φ C = kerT Φ * radN Φ C := bordered Φ C

/-! ## `cnt` is the length of a filter of the list of all vectors -/

/-- all `2ⁿ` vectors -/
def allVec : (n : Nat) → List (Vec n)
  | 0 => [zero 0]
  | n + 1 => (allVec n).map (cons false) ++ (allVec n).map (cons true)

theorem mem_allVec : ∀ (n : Nat) (x : Vec n), x ∈ allVec n
  | 0, x => by simp [allVec, vec_zero_eq (x := x) (y := zero 0)]
  | n + 1, x => by
    rw [allVec, List.mem_append, List.mem_map, List.mem_map]
    rw [← cons_eta x]
    cases x 0
    · exact Or.inl ⟨tail x, mem_allVec n _, rfl⟩
    · exact Or.inr ⟨tail x, mem_allVec n _, rfl⟩

theorem length_allVec : ∀ n : Nat, (allVec n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allVec, List.length_append, List.length_map, length_allVec n, Nat.pow_succ]
    omega

theorem cons_inj {n : Nat} (b : Bool) : Function.Injective (cons (n := n) b) := fun v w h => by
  have := congrArg tail h
  simpa using this

theorem nodup_allVec : ∀ n : Nat, (allVec n).Nodup
  | 0 => by simp [allVec]
  | n + 1 => by
    simp only [allVec]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map (cons false) (fun v w h hh => h (cons_inj false hh)) (nodup_allVec n),
      List.Pairwise.map (cons true) (fun v w h hh => h (cons_inj true hh)) (nodup_allVec n), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    obtain ⟨v, -, rfl⟩ := hx
    obtain ⟨w, -, rfl⟩ := hy
    have := congrFun hxy 0
    simp at this

theorem cnt_eq_length : ∀ (n : Nat) (p : Vec n → Bool), cnt n p = ((allVec n).filter p).length
  | 0, p => by
    simp only [cnt, csum, allVec, b2n]
    cases h : p (zero 0) <;> simp [List.filter, h]
  | n + 1, p => by
    have h0 := cnt_eq_length n (fun v => p (cons false v))
    have h1 := cnt_eq_length n (fun v => p (cons true v))
    simp only [cnt, csum] at h0 h1 ⊢
    rw [h0, h1, allVec, List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map,
      List.length_map]
    rfl

/-! ## Examples and mutants -/

/-- `Φ = (1 0)`, the `1 × 2` row, and `C = (0 1; 1 0)` -/
def ex₁ : Mat 1 2 := fun _ j => decide (j = 0)

def exC : Mat 2 2 := fun i j => decide (i ≠ j)

theorem ex_counts : kerB ex₁ exC = 2 ∧ kerT ex₁ = 1 ∧ radN ex₁ exC = 2 := by decide

/-- the radical on all of `𝔽₂^k` in place of `N` -/
def radAll {k : Nat} (C : Mat k k) : Nat := cnt k fun y => allV k fun y' => !dot y' (mulv C y)

/-- mutant: `rad_N(C)` replaced by the radical of `C` on all of `𝔽₂^k` -/
theorem mutant_rad : kerB ex₁ exC ≠ kerT ex₁ * radAll exC := by decide

/-- mutant: `ker Φᵀ` dropped, at `Φ = 0`, `a = k = 1`, where `ker Φᵀ` has two elements -/
theorem mutant_no_kerT : kerB (fun _ _ => false : Mat 1 1) (fun _ _ => false) ≠
    radN (fun _ _ => false : Mat 1 1) (fun _ _ => false) := by decide

/-- the radical without the condition `y ∈ N`, at `Φ = (1 0)`, `C = 0` -/
def radNoN {a k : Nat} (Φ : Mat a k) (C : Mat k k) : Nat :=
  cnt k fun y => allV k fun y' => (!isZ a (mulv Φ y') || !dot y' (mulv C y))

theorem mutant_no_N : kerB ex₁ (fun _ _ => false : Mat 2 2) ≠ kerT ex₁ * radNoN ex₁ (fun _ _ => false : Mat 2 2) := by
  decide

end ThetaLaws.Ternary.Inert261Gen

#print axioms ThetaLaws.Ternary.Inert261Gen.row_space
#print axioms ThetaLaws.Ternary.Inert261Gen.bordered
#print axioms ThetaLaws.Ternary.Inert261Gen.cnt_eq_length
#print axioms ThetaLaws.Ternary.Inert261Gen.nodup_allVec
#print axioms ThetaLaws.Ternary.Inert261Gen.ex_counts
#print axioms ThetaLaws.Ternary.Inert261Gen.mutant_rad
#print axioms ThetaLaws.Ternary.Inert261Gen.mutant_no_kerT
#print axioms ThetaLaws.Ternary.Inert261Gen.mutant_no_N




