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
# Law (262): Lemma 2 for every `k`

`inert-262.md`, Lemma 2, part 2, in its general form. A vector of `𝔽₂^{m+1}` is `Vec (m + 1)`, `φ ≠ 0` has weight
`w = wt φ` and `Y = φ^⊥ = {y : φ · y = 0}`, a hyperplane of dimension `m`. `Family φ y` says that `y : Fin m → Vec (m + 1)`
is a family of `m` nonzero vectors of `Y` whose supports are pairwise disjoint. `lemma2_general` proves that such a
family exists exactly when `w ≤ 2`. At `k = m + 1 = 3` this is part 2 of Lemma 2 (`Inert262Lemma2.lean`). The proof of
`⇒` counts: with `S i` the weight of `y i`, the coordinates not covered by any `y i`, and `φ · y i = 0`, it shows
`w ≤ 1 + (Σ S i - m) ≤ 2`. The proof of `⇐` is by induction on `m`, with an explicit family when `φ` begins with 1.

Not formalized: that a family of `m` nonzero vectors with disjoint supports is independent and that `Y` has dimension
`m`, so that the family is a basis of `Y`; this is standard. `Inert262Lemma2.lean` proves it at `k = 3` with the
basis property stated. The `mutant_*` theorems show the statement fails with the bound `w ≤ 1`, with `w ≤ 3`, and
with disjointness dropped.
-/

namespace ThetaLaws.Ternary.Inert262Lemma2Gen

open ThetaLaws.Ternary.F2Sum

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- the sum of `f i` over `i : Fin n`, in `Nat` -/
def nsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + nsum n fun i => f i.succ

theorem nsum_congr : ∀ (n : Nat) {f g : Fin n → Nat}, (∀ i, f i = g i) → nsum n f = nsum n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [nsum]
    rw [h 0, nsum_congr n fun i => h i.succ]

theorem nsum_le : ∀ (n : Nat) {f g : Fin n → Nat}, (∀ i, f i ≤ g i) → nsum n f ≤ nsum n g
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, _, _, h => by
    simp only [nsum]
    have := nsum_le n fun i => h i.succ
    have := h 0
    omega

theorem nsum_add : ∀ (n : Nat) (f g : Fin n → Nat), nsum n (fun i => f i + g i) = nsum n f + nsum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [nsum]
    rw [nsum_add n (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem nsum_mul : ∀ (n c : Nat) (f : Fin n → Nat), nsum n (fun i => c * f i) = c * nsum n f
  | 0, _, _ => by simp [nsum]
  | n + 1, c, f => by
    simp only [nsum]
    rw [nsum_mul n c (fun i => f i.succ), Nat.mul_add]

theorem nsum_const (n c : Nat) : nsum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => simp only [nsum]; rw [ih, Nat.succ_mul]; omega

theorem nsum_swap : ∀ (a k : Nat) (g : Fin a → Fin k → Nat),
    nsum a (fun i => nsum k (g i)) = nsum k (fun j => nsum a (fun i => g i j))
  | 0, k, g => by
    simp only [nsum]
    exact ((nsum_const k 0).trans (Nat.mul_zero k)).symm
  | a + 1, k, g => by
    simp only [nsum]
    rw [nsum_swap a k (fun i => g i.succ), ← nsum_add k]

theorem nsum_single_le : ∀ (n : Nat) (f : Fin n → Nat) (t : Fin n), f t ≤ nsum n f
  | 0, _, t => t.elim0
  | n + 1, f, t => by
    simp only [nsum]
    rcases fin_cases t with rfl | ⟨t, rfl⟩
    · omega
    · have := nsum_single_le n (fun i => f i.succ) t
      omega

theorem nsum_two_le : ∀ (n : Nat) (f : Fin n → Nat) (c c' : Fin n), c ≠ c' → f c + f c' ≤ nsum n f
  | 0, _, c, _, _ => c.elim0
  | n + 1, f, c, c', h => by
    simp only [nsum]
    rcases fin_cases c with rfl | ⟨c, rfl⟩ <;> rcases fin_cases c' with rfl | ⟨c', rfl⟩
    · exact absurd rfl h
    · have := nsum_single_le n (fun i => f i.succ) c'
      omega
    · have := nsum_single_le n (fun i => f i.succ) c
      omega
    · have := nsum_two_le n (fun i => f i.succ) c c' (fun e => h (by rw [e]))
      omega

theorem nsum_pos : ∀ (n : Nat) (f : Fin n → Nat), 0 < nsum n f → ∃ i, 0 < f i
  | 0, _, h => by simp [nsum] at h
  | n + 1, f, h => by
    simp only [nsum] at h
    by_cases h0 : 0 < f 0
    · exact ⟨0, h0⟩
    · obtain ⟨i, hi⟩ := nsum_pos n (fun i => f i.succ) (by omega)
      exact ⟨i.succ, hi⟩

/-- a family of bits, at most one of which is set, has sum at most 1 -/
theorem nsum_at_most_one : ∀ (m : Nat) (f : Fin m → Bool), (∀ i j, i ≠ j → ¬ (f i = true ∧ f j = true)) →
    nsum m (fun i => b2n (f i)) ≤ 1
  | 0, _, _ => by simp [nsum]
  | m + 1, f, h => by
    simp only [nsum]
    by_cases h0 : f 0 = true
    · have : ∀ i : Fin m, f i.succ = false := fun i => by
        cases hh : f i.succ
        · rfl
        · exact absurd ⟨h0, hh⟩ (h 0 i.succ (fun e => succ_ne_zero' i e.symm))
      have h1 : nsum m (fun i => b2n (f i.succ)) = 0 := by
        rw [← Nat.mul_zero m, ← nsum_const m 0]
        exact nsum_congr m fun i => by simp [this i, b2n]
      rw [h1]; simp [b2n, h0]
    · have := nsum_at_most_one m (fun i => f i.succ) (fun i j hij => h i.succ j.succ (fun e => hij (succ_inj' e)))
      have e : b2n (f 0) = 0 := by simp [b2n, h0]
      omega

/-! ## Vectors -/

def dot {n : Nat} (x y : Vec n) : Bool := xsum n fun i => x i && y i

def unitv {n : Nat} (i : Fin n) : Vec n := fun j => decide (j = i)

def wt {n : Nat} (φ : Vec n) : Nat := nsum n fun c => b2n (φ c)

theorem dot_unit {n : Nat} (z : Vec n) (i : Fin n) : dot z (unitv i) = z i := by
  unfold dot
  rw [xsum_single n _ i]
  · simp [unitv]
  · intro j hj; simp [unitv, hj]

/-- `y` is a family of `m` nonzero vectors of `Y = φ^⊥` with pairwise disjoint supports -/
def Family {m : Nat} (φ : Vec (m + 1)) (y : Fin m → Vec (m + 1)) : Prop :=
  (∀ i, dot φ (y i) = false ∧ y i ≠ zero (m + 1)) ∧
    ∀ i j, i ≠ j → ∀ c, ¬ (y i c = true ∧ y j c = true)

/-! ## `⇒`: a family forces `w ≤ 2` -/

theorem exists_true_of_ne_zero {n : Nat} {x : Vec n} (h : x ≠ zero n) : ∃ c, x c = true := by
  refine Classical.byContradiction fun hc => h ?_
  funext c
  cases hh : x c
  · rfl
  · exact absurd ⟨c, hh⟩ hc

theorem two_of_even {n : Nat} {φ y : Vec n} (h : dot φ y = false) {c : Fin n} (hc : φ c = true) (hy : y c = true) :
    ∃ c', c' ≠ c ∧ φ c' = true ∧ y c' = true := by
  refine Classical.byContradiction fun hne => ?_
  have : xsum n (fun i => φ i && y i) = (φ c && y c) := by
    apply xsum_single
    intro s hs
    cases h1 : φ s <;> cases h2 : y s
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨s, hs, h1, h2⟩ hne
  have h' : dot φ y = true := by
    unfold dot; rw [this, hc, hy]; rfl
  rw [h] at h'
  exact absurd h' (by decide)

theorem wt_le_two {m : Nat} {φ : Vec (m + 1)} {y : Fin m → Vec (m + 1)} (hF : Family φ y) : wt φ ≤ 2 := by
  obtain ⟨hy, hd⟩ := hF
  have hcov : ∀ c, nsum m (fun i => b2n (y i c)) ≤ 1 := fun c =>
    nsum_at_most_one m (fun i => y i c) (fun i j hij => hd i j hij c)
  -- weights
  have F1 : nsum m (fun i => nsum (m + 1) fun c => b2n (y i c)) = nsum (m + 1) fun c => nsum m fun i => b2n (y i c) :=
    nsum_swap m (m + 1) (fun i c => b2n (y i c))
  have F2 : (nsum (m + 1) fun c => nsum m fun i => b2n (y i c)) ≤ m + 1 := by
    have := nsum_le (m + 1) (f := fun c => nsum m fun i => b2n (y i c)) (g := fun _ => 1) hcov
    rw [nsum_const] at this
    omega
  have F3 : ∀ i, 1 ≤ nsum (m + 1) fun c => b2n (y i c) := fun i => by
    obtain ⟨c, hc⟩ := exists_true_of_ne_zero (hy i).2
    have := nsum_single_le (m + 1) (fun c => b2n (y i c)) c
    have e : b2n (y i c) = 1 := by simp [b2n, hc]
    rw [e] at this
    exact this
  have F4 : ∀ i, (nsum (m + 1) fun c => b2n (φ c && y i c)) + 2 ≤ 2 * nsum (m + 1) fun c => b2n (y i c) := by
    intro i
    have hPS : (nsum (m + 1) fun c => b2n (φ c && y i c)) ≤ nsum (m + 1) fun c => b2n (y i c) :=
      nsum_le (m + 1) fun c => by cases φ c <;> cases y i c <;> simp [b2n]
    have h3 := F3 i
    by_cases hP : (nsum (m + 1) fun c => b2n (φ c && y i c)) = 0
    · omega
    · obtain ⟨c, hc⟩ := nsum_pos (m + 1) _ (Nat.pos_of_ne_zero hP)
      have hφ : φ c = true ∧ y i c = true := by
        revert hc
        cases φ c <;> cases y i c <;> simp [b2n]
      obtain ⟨c', hne, h1, h2⟩ := two_of_even (hy i).1 hφ.1 hφ.2
      have := nsum_two_le (m + 1) (fun c => b2n (y i c)) c c' (Ne.symm hne)
      have e1 : b2n (y i c) = 1 := by simp [b2n, hφ.2]
      have e2 : b2n (y i c') = 1 := by simp [b2n, h2]
      rw [e1, e2] at this
      omega
  have F5 : ∀ c, b2n (φ c) ≤ (1 - nsum m fun i => b2n (y i c)) + nsum m fun i => b2n (φ c && y i c) := by
    intro c
    have := hcov c
    cases hφc : φ c
    · simp [b2n]
    · have e : (nsum m fun i => b2n (true && y i c)) = nsum m fun i => b2n (y i c) :=
        nsum_congr m fun i => by simp
      rw [e]
      simp [b2n]
      omega
  have F6 : (nsum (m + 1) fun c => nsum m fun i => b2n (φ c && y i c)) =
      nsum m fun i => nsum (m + 1) fun c => b2n (φ c && y i c) :=
    (nsum_swap m (m + 1) (fun i c => b2n (φ c && y i c))).symm
  have F7 : (nsum (m + 1) fun c => 1 - nsum m fun i => b2n (y i c)) +
      (nsum (m + 1) fun c => nsum m fun i => b2n (y i c)) = m + 1 := by
    have := nsum_congr (m + 1) (f := fun c => (1 - nsum m fun i => b2n (y i c)) + nsum m fun i => b2n (y i c))
      (g := fun _ => 1) fun c => by have := hcov c; omega
    rw [nsum_add, nsum_const] at this
    omega
  have F8 : m ≤ nsum m fun i => nsum (m + 1) fun c => b2n (y i c) := by
    have := nsum_le m (f := fun _ => 1) (g := fun i => nsum (m + 1) fun c => b2n (y i c)) F3
    rw [nsum_const] at this
    omega
  have F9 : (nsum m fun i => nsum (m + 1) fun c => b2n (φ c && y i c)) + 2 * m ≤
      2 * nsum m fun i => nsum (m + 1) fun c => b2n (y i c) := by
    have := nsum_le m (f := fun i => (nsum (m + 1) fun c => b2n (φ c && y i c)) + 2)
      (g := fun i => 2 * nsum (m + 1) fun c => b2n (y i c)) F4
    rw [nsum_add, nsum_const, nsum_mul] at this
    omega
  have F10 : wt φ ≤ (nsum (m + 1) fun c => 1 - nsum m fun i => b2n (y i c)) +
      nsum (m + 1) fun c => nsum m fun i => b2n (φ c && y i c) := by
    rw [← nsum_add]
    exact nsum_le (m + 1) F5
  omega

/-! ## `⇐`: the family -/

theorem unit_ne_zero {n : Nat} (c : Fin n) : unitv c ≠ zero n := by
  intro h
  have := congrFun h c
  simp [unitv, zero] at this

theorem fam_of_wt : ∀ (m : Nat) (φ : Vec (m + 1)), φ ≠ zero (m + 1) → wt φ ≤ 2 → ∃ y, Family φ y
  | 0, φ, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, φ, hφ, hw => by
    have hwt : wt φ = b2n (φ 0) + wt (tail φ) := rfl
    by_cases h0 : φ 0 = true
    · have hv : wt (tail φ) ≤ 1 := by simp [b2n, h0] at hwt; omega
      have hone : ∀ c c' : Fin (m + 1), φ c.succ = true → φ c'.succ = true → c = c' := by
        intro c c' hc hc'
        by_cases hne : c = c'
        · exact hne
        · have := nsum_two_le (m + 1) (fun c => b2n (tail φ c)) c c' hne
          have e1 : b2n (tail φ c) = 1 := by simp [b2n, tail, hc]
          have e2 : b2n (tail φ c') = 1 := by simp [b2n, tail, hc']
          rw [e1, e2] at this
          have : 2 ≤ wt (tail φ) := this
          omega
      have yt : ∀ c : Fin (m + 1), φ c.succ = true → (if φ c.succ = true then φ else unitv c.succ) = φ :=
        fun c h => by simp [h]
      have yf : ∀ c : Fin (m + 1), ¬ φ c.succ = true → (if φ c.succ = true then φ else unitv c.succ) = unitv c.succ :=
        fun c h => by simp [h]
      refine ⟨fun c => if φ c.succ = true then φ else unitv c.succ, ?_, ?_⟩
      · intro c
        dsimp only
        by_cases hc : φ c.succ = true
        · rw [yt c hc]
          refine ⟨?_, hφ⟩
          unfold dot
          rw [xsum_succ]
          have : xsum (m + 1) (fun i => φ i.succ && φ i.succ) = true := by
            rw [xsum_single (m + 1) _ c]
            · simp [hc]
            · intro s hs
              cases hs' : φ s.succ
              · rfl
              · exact absurd (hone s c hs' hc) hs
          rw [this, h0]; rfl
        · rw [yf c hc]
          refine ⟨?_, unit_ne_zero _⟩
          rw [dot_unit]
          simpa using hc
      · intro i j hij c ⟨h1, h2⟩
        dsimp only at h1 h2
        by_cases hi : φ i.succ = true <;> by_cases hj : φ j.succ = true
        · exact hij (hone i j hi hj)
        · rw [yt i hi] at h1
          rw [yf j hj] at h2
          have : c = j.succ := by simpa [unitv] using h2
          subst this
          exact hj h1
        · rw [yf i hi] at h1
          rw [yt j hj] at h2
          have : c = i.succ := by simpa [unitv] using h1
          subst this
          exact hi h2
        · rw [yf i hi] at h1
          rw [yf j hj] at h2
          have e1 : c = i.succ := by simpa [unitv] using h1
          have e2 : c = j.succ := by simpa [unitv] using h2
          exact hij (succ_inj' (e1.symm.trans e2))
    · have h0' : φ 0 = false := by simpa using h0
      have hv : tail φ ≠ zero (m + 1) := by
        intro h
        apply hφ
        rw [← cons_eta φ, h0', h]
        exact (zero_cons (m + 1)).symm
      have hw' : wt (tail φ) ≤ 2 := by simp [b2n, h0'] at hwt; omega
      obtain ⟨y', hy1, hy2⟩ := fam_of_wt m (tail φ) hv hw'
      let y : Fin (m + 1) → Vec (m + 2) := fun i =>
        match i with
        | ⟨0, _⟩ => unitv 0
        | ⟨j + 1, h⟩ => cons false (y' ⟨j, Nat.lt_of_succ_lt_succ h⟩)
      have y0 : y 0 = unitv 0 := rfl
      have ys : ∀ i : Fin m, y i.succ = cons false (y' i) := fun i => rfl
      refine ⟨y, ?_, ?_⟩
      · intro i
        rcases fin_cases i with rfl | ⟨i, rfl⟩
        · rw [y0, dot_unit]
          exact ⟨h0', unit_ne_zero _⟩
        · rw [ys]
          refine ⟨?_, ?_⟩
          · unfold dot
            rw [xsum_succ]
            simp only [cons_zero, cons_succ, Bool.and_false, Bool.false_xor]
            exact (hy1 i).1
          · intro h
            apply (hy1 i).2
            have := congrArg tail h
            simpa [zero_cons] using this
      · intro i j hij c ⟨h1, h2⟩
        rcases fin_cases i with rfl | ⟨i, rfl⟩ <;> rcases fin_cases j with rfl | ⟨j, rfl⟩
        · exact hij rfl
        · rw [y0] at h1
          rw [ys] at h2
          have : c = 0 := by simpa [unitv] using h1
          subst this
          simp at h2
        · rw [ys] at h1
          rw [y0] at h2
          have : c = 0 := by simpa [unitv] using h2
          subst this
          simp at h1
        · rw [ys] at h1 h2
          rcases fin_cases c with rfl | ⟨c, rfl⟩
          · simp at h1
          · simp only [cons_succ] at h1 h2
            exact hy2 i j (fun e => hij (by rw [e])) c ⟨h1, h2⟩

/-- Lemma 2, part 2, for every `k = m + 1`: a family of `m` nonzero vectors of `φ^⊥` with disjoint supports exists
exactly when `w ≤ 2` -/
theorem lemma2_general (m : Nat) (φ : Vec (m + 1)) (h : φ ≠ zero (m + 1)) :
    (∃ y, Family φ y) ↔ wt φ ≤ 2 :=
  ⟨fun ⟨_, hy⟩ => wt_le_two hy, fam_of_wt m φ h⟩

/-! ## Mutants, at `m = 2` -/

/-- `φ = 110` -/
def φ110 : Vec 3 := fun c => decide (c.val ≠ 2)

/-- `φ = 111` -/
def φ111 : Vec 3 := fun _ => true

theorem φ110_ne : φ110 ≠ zero 3 := fun h => by
  have := congrFun h 0
  simp [φ110, zero] at this

theorem φ111_ne : φ111 ≠ zero 3 := fun h => by
  have := congrFun h 0
  simp [φ111, zero] at this

/-- mutant: the bound `w ≤ 1` fails, `w = 2` has a family -/
theorem mutant_bound_1 : ∃ φ : Vec 3, φ ≠ zero 3 ∧ (∃ y, Family φ y) ∧ ¬ wt φ ≤ 1 :=
  ⟨φ110, φ110_ne, fam_of_wt 2 φ110 φ110_ne (by decide), by decide⟩

/-- mutant: the bound `w ≤ 3` fails, `w = 3` has no family -/
theorem mutant_bound_3 : ∃ φ : Vec 3, φ ≠ zero 3 ∧ wt φ ≤ 3 ∧ ¬ ∃ y, Family φ y :=
  ⟨φ111, φ111_ne, by decide, fun ⟨_, hy⟩ => by have := wt_le_two hy; revert this; decide⟩

/-- mutant: without disjointness, `φ = 111` has two distinct nonzero vectors in `Y`, `011` and `101` -/
theorem mutant_no_disjoint : ∃ y : Fin 2 → Vec 3, (∀ i, dot φ111 (y i) = false ∧ y i ≠ zero 3) ∧ ¬ ∀ c, ¬ (y 0 c = true ∧ y 1 c = true) := by
  refine ⟨fun i c => decide (c.val ≠ i.val), ?_, ?_⟩
  · intro i
    rcases fin_cases i with rfl | ⟨j, rfl⟩
    · exact ⟨by decide, fun h => by have := congrFun h 1; revert this; decide⟩
    · rcases fin_cases j with rfl | ⟨j', _⟩
      · exact ⟨by decide, fun h => by have := congrFun h 0; revert this; decide⟩
      · exact j'.elim0
  · intro h
    exact h 2 (by decide)

end ThetaLaws.Ternary.Inert262Lemma2Gen

#print axioms ThetaLaws.Ternary.Inert262Lemma2Gen.lemma2_general
#print axioms ThetaLaws.Ternary.Inert262Lemma2Gen.mutant_bound_1
#print axioms ThetaLaws.Ternary.Inert262Lemma2Gen.mutant_bound_3
#print axioms ThetaLaws.Ternary.Inert262Lemma2Gen.mutant_no_disjoint

