/-!
# Finite fields of characteristic 2, sums, and kernel counts

The reductions of Lemmas 11 and 12 run over `𝔽₂` and `𝔽₄`. This module sets up what both need, once, for any finite
field `K` of characteristic 2 (`Fld2`): finite sums `sumN`, coefficient vectors as lists read with `getK` (0 past the
end), the list `allVecs n` of all of `Kⁿ`, and two ways to compare counts over it: a bijection (`countP_bij`), and
splitting off one coordinate (`countP_insert`). `Bool` is `𝔽₂` and `F4` is `𝔽₄ = 𝔽₂[w]/(w² + w + 1)`, with the
codes 0, 1, 2 = w, 3 = w² of `heegner26.py`.
-/

namespace ThetaLaws.TwoAdic

/-- a finite field of characteristic 2, its elements listed once each, with the Frobenius `x ↦ x²` -/
class Fld2 (K : Type) [DecidableEq K] extends Add K, Mul K, Zero K, One K where
  inv : K → K
  frob : K → K
  elems : List K
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_self : ∀ a : K, a + a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  zero_mul : ∀ a : K, 0 * a = 0
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c
  inv_mul : ∀ a : K, a ≠ 0 → inv a * a = 1
  count_elems : ∀ a : K, elems.count a = 1
  frob_add : ∀ a b : K, frob (a + b) = frob a + frob b
  frob_mul : ∀ a b : K, frob (a * b) = frob a * frob b
  frob_frob : ∀ a : K, frob (frob a) = a
  frob_zero : frob 0 = 0

section
variable {K : Type} [DecidableEq K] [Fld2 K]

instance : Std.Associative (α := K) (· + ·) := ⟨Fld2.add_assoc⟩
instance : Std.Commutative (α := K) (· + ·) := ⟨Fld2.add_comm⟩
instance : Std.Associative (α := K) (· * ·) := ⟨Fld2.mul_assoc⟩
instance : Std.Commutative (α := K) (· * ·) := ⟨Fld2.mul_comm⟩

theorem add_zero' (a : K) : a + 0 = a := by rw [Fld2.add_comm, Fld2.zero_add]
theorem mul_zero' (a : K) : a * 0 = 0 := by rw [Fld2.mul_comm, Fld2.zero_mul]
theorem mul_one' (a : K) : a * 1 = a := by rw [Fld2.mul_comm, Fld2.one_mul]
theorem add_mul' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [Fld2.mul_comm, Fld2.mul_add, Fld2.mul_comm c, Fld2.mul_comm c]

/-- `a + b = 0` exactly where `a = b` -/
theorem add_eq_zero_iff (a b : K) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have : a + b + b = 0 + b := by rw [h]
    rwa [Fld2.add_assoc, Fld2.add_self, add_zero', Fld2.zero_add] at this
  · intro h; rw [h, Fld2.add_self]

theorem add_add_cancel (a b : K) : a + b + b = a := by rw [Fld2.add_assoc, Fld2.add_self, add_zero']

theorem add_cancel_left (a b : K) : a + (a + b) = b := by rw [← Fld2.add_assoc, Fld2.add_self, Fld2.zero_add]

theorem eq_zero_of_mul {a b : K} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  have : Fld2.inv a * (a * b) = 0 := by rw [h, mul_zero']
  rwa [← Fld2.mul_assoc, Fld2.inv_mul a ha, Fld2.one_mul] at this

/-! ## Sums -/

/-- `f 0 + ⋯ + f (n − 1)` -/
def sumN : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem sumN_zero (n : Nat) {f : Nat → K} (h : ∀ i, i < n → f i = 0) : sumN n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih fun i hi => h i (by omega), h n (by omega), add_zero']

theorem sumN_add (n : Nat) (f g : Nat → K) : sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp [sumN, add_zero']
  | succ n ih => simp only [sumN]; rw [ih]; ac_rfl

theorem mul_sumN (n : Nat) (c : K) (f : Nat → K) : c * sumN n f = sumN n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumN, mul_zero']
  | succ n ih => simp only [sumN]; rw [Fld2.mul_add, ih]

theorem sumN_mul (n : Nat) (c : K) (f : Nat → K) : sumN n f * c = sumN n (fun i => f i * c) := by
  rw [Fld2.mul_comm, mul_sumN]; exact sumN_congr fun i _ => Fld2.mul_comm _ _

theorem sumN_comm (n m : Nat) (f : Nat → Nat → K) :
    sumN n (fun i => sumN m (fun j => f i j)) = sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumN]; exact (sumN_zero m fun _ _ => rfl).symm
  | succ n ih => simp only [sumN]; rw [ih, ← sumN_add]

/-- a sum with one nonzero term -/
theorem sumN_single {n c : Nat} (hc : c < n) (f : Nat → K) (h : ∀ i, i < n → i ≠ c → f i = 0) : sumN n f = f c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumN]
    by_cases e : c = n
    · subst e; rw [sumN_zero c fun i hi => h i (by omega) (by omega), Fld2.zero_add]
    · rw [ih (by omega) fun i hi hne => h i (by omega) hne, h n (by omega) (Ne.symm e), add_zero']

theorem sumN_ite {n c : Nat} (hc : c < n) (f : Nat → K) : sumN n (fun i => if i = c then f i else 0) = f c := by
  rw [sumN_single hc]
  · simp
  · intro i _ hne; simp [hne]

/-- index `i` of the list with entry `c` removed -/
def skip (c i : Nat) : Nat := if i < c then i else i + 1

/-- a sum over `n + 1` indices, term `c` split off -/
theorem sumN_skip {n c : Nat} (hc : c ≤ n) (f : Nat → K) : sumN (n + 1) f = f c + sumN n (fun i => f (skip c i)) := by
  induction n with
  | zero =>
    have : c = 0 := by omega
    subst this; simp [sumN, Fld2.zero_add, add_zero']
  | succ n ih =>
    by_cases e : c = n + 1
    · subst e
      have : sumN (n + 1) (fun i => f (skip (n + 1) i)) = sumN (n + 1) f :=
        sumN_congr fun i hi => by simp [skip, hi]
      rw [this]; simp only [sumN]; ac_rfl
    · have h1 := ih (by omega)
      simp only [sumN] at h1 ⊢
      rw [h1, show skip c n = n + 1 by simp [skip]; omega]
      ac_rfl

theorem skip_lt {c i n : Nat} (hi : i < n) : skip c i < n + 1 := by simp [skip]; split <;> omega

theorem skip_ne (c i : Nat) : skip c i ≠ c := by simp [skip]; split <;> omega

/-- every index other than `c` is `skip c i` for one `i` -/
theorem forall_skip {n c : Nat} (hc : c ≤ n) (P : Nat → Prop) :
    (∀ i, i < n + 1 → P i) ↔ P c ∧ ∀ i, i < n → P (skip c i) := by
  constructor
  · intro h; exact ⟨h c (by omega), fun i hi => h _ (skip_lt hi)⟩
  · intro ⟨h0, h1⟩ i hi
    by_cases e : i = c
    · subst e; exact h0
    · by_cases l : i < c
      · have := h1 i (by omega); simpa [skip, l] using this
      · have := h1 (i - 1) (by omega)
        have hs : skip c (i - 1) = i := by simp only [skip]; split <;> omega
        rwa [hs] at this

/-! ## Vectors -/

/-- entry `i` of a vector, 0 past its end -/
def getK (v : List K) (i : Nat) : K := v.getD i 0

/-- entry `(r, c)` of a matrix -/
def getM (M : List (List K)) (r c : Nat) : K := getK (M.getD r []) c

/-- the list `f 0, …, f (n − 1)` -/
def tab {α : Type} (n : Nat) (f : Nat → α) : List α := (List.range n).map f

theorem length_tab {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]

theorem getD_tab {α : Type} {n i : Nat} (f : Nat → α) (d : α) : (tab n f).getD i d = if i < n then f i else d := by
  simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · rw [List.getElem?_range (by assumption)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem getK_tab {n i : Nat} (f : Nat → K) : getK (tab n f) i = if i < n then f i else 0 := getD_tab f 0

theorem getK_nil (i : Nat) : getK ([] : List K) i = 0 := by simp [getK]

theorem getK_cons_zero (a : K) (v : List K) : getK (a :: v) 0 = a := rfl
theorem getK_cons_succ (a : K) (v : List K) (i : Nat) : getK (a :: v) (i + 1) = getK v i := rfl

theorem getK_of_ge {v : List K} {i : Nat} (h : v.length ≤ i) : getK v i = 0 := by
  simp only [getK, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_none h]; rfl

/-- `v + w`, the shorter padded with zeros -/
def addV : List K → List K → List K
  | [], w => w
  | v, [] => v
  | a :: v, b :: w => (a + b) :: addV v w

theorem getK_addV (v w : List K) (i : Nat) : getK (addV v w) i = getK v i + getK w i := by
  induction v generalizing w i with
  | nil => simp [addV, getK_nil, Fld2.zero_add]
  | cons a v ih =>
    cases w with
    | nil => simp [addV, getK_nil, add_zero']
    | cons b w => cases i <;> simp [addV, getK_cons_zero, getK_cons_succ, ih]

/-- `c v` -/
def smulV (c : K) (v : List K) : List K := v.map (c * ·)

theorem getK_smulV (c : K) (v : List K) (i : Nat) : getK (smulV c v) i = c * getK v i := by
  induction v generalizing i with
  | nil => simp only [smulV, List.map_nil, getK_nil, mul_zero']
  | cons a v ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- `f 0 + ⋯ + f (n − 1)` for vectors -/
def sumV : Nat → (Nat → List K) → List K
  | 0, _ => []
  | n + 1, f => addV (sumV n f) (f n)

theorem getK_sumV (n : Nat) (f : Nat → List K) (i : Nat) : getK (sumV n f) i = sumN n (fun r => getK (f r) i) := by
  induction n with
  | zero => simp [sumV, sumN, getK_nil]
  | succ n ih => simp only [sumV, sumN, getK_addV, ih]

/-- `Σ coᵣ Lᵣ` over the vectors of `L` -/
def combo (co : List K) (L : List (List K)) : List K := sumV L.length fun r => smulV (getK co r) (L.getD r [])

theorem getK_combo (co : List K) (L : List (List K)) (i : Nat) :
    getK (combo co L) i = sumN L.length (fun r => getK co r * getK (L.getD r []) i) := by
  simp only [combo, getK_sumV, getK_smulV]

/-- `Σ uⱼ vⱼ` over `j < d` -/
def dotK (d : Nat) (u v : List K) : K := sumN d fun j => getK u j * getK v j

/-- `v` is 0 at its first `d` entries -/
def isZeroV (d : Nat) (v : List K) : Bool := (List.range d).all fun j => getK v j == 0

theorem isZeroV_spec {d : Nat} {v : List K} (h : isZeroV d v = true) : ∀ j, j < d → getK v j = 0 := by
  intro j hj
  simp only [isZeroV, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h j hj

/-! ## Counting over `Kⁿ` -/

/-- all vectors of `Kⁿ` -/
def allVecs : Nat → List (List K)
  | 0 => [[]]
  | n + 1 => (allVecs n).flatMap fun v => (Fld2.elems : List K).map (· :: v)

/-- `Σ f` over a list, in `Nat` -/
def sumL {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum

theorem sumL_cons {α : Type} (a : α) (l : List α) (f : α → Nat) : sumL (a :: l) f = f a + sumL l f := rfl

theorem sumL_add {α : Type} (l : List α) (f g : α → Nat) : sumL l (fun a => f a + g a) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumL_cons, ih]; omega

theorem sumL_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumL l1 (fun a => sumL l2 (f a)) = sumL l2 (fun b => sumL l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    simp only [sumL, List.map_nil, List.sum_nil]
    induction l2 with
    | nil => rfl
    | cons b l2 ih => simp only [List.map_cons, List.sum_cons, ← ih]; rfl
  | cons a l ih => simp only [sumL_cons, ih]; rw [← sumL_add]

theorem sumL_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumL_cons, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sumL_const {α : Type} (l : List α) (c : Nat) : sumL l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumL]
  | cons a l ih => simp only [sumL_cons, ih, List.length_cons, Nat.succ_mul]; omega

omit [Fld2 K] in
theorem sumL_eq_count (l : List K) (b : K) : sumL l (fun a => if a = b then 1 else 0) = l.count b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumL_cons, ih, List.count_cons]
    by_cases h : a = b <;> simp [h] <;> omega

/-- `Σ_a [a = b]` over the field -/
theorem sumL_elems_eq (b : K) : sumL (Fld2.elems : List K) (fun a => if a = b then 1 else 0) = 1 := by
  rw [sumL_eq_count, Fld2.count_elems]

theorem countP_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- the count over `Kⁿ⁺¹`, by the first coordinate -/
theorem countP_allVecs_succ (n : Nat) (P : List K → Bool) :
    (allVecs (n + 1)).countP P = sumL (Fld2.elems : List K) (fun a => (allVecs n).countP fun v => P (a :: v)) := by
  simp only [allVecs, List.countP_flatMap]
  have h0 : ∀ (v : List K) (l : List K), List.countP (fun a => P (a :: v)) l =
      sumL l (fun a => if P (a :: v) then 1 else 0) := by
    intro v l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.countP_cons, ih, sumL_cons]; omega
  have : ∀ v : List K, List.countP P ((Fld2.elems : List K).map (· :: v)) =
      sumL (Fld2.elems : List K) (fun a => if P (a :: v) then 1 else 0) := by
    intro v
    rw [List.countP_map, ← h0]
    rfl
  have e2 : ∀ a : K, (allVecs (K := K) n).countP (fun v => P (a :: v)) =
      sumL (allVecs (K := K) n) (fun v => if P (a :: v) then 1 else 0) := by
    intro a
    generalize allVecs (K := K) n = l
    induction l with
    | nil => rfl
    | cons v l ih => simp only [List.countP_cons, ih, sumL_cons]; omega
  simp only [Function.comp_def, this, e2]
  exact sumL_comm _ _ _

/-- `v` with `a` inserted at index `c` -/
def insertAt : Nat → K → List K → List K
  | 0, a, v => a :: v
  | _ + 1, a, [] => [a]
  | c + 1, a, b :: w => b :: insertAt c a w

omit [DecidableEq K] [Fld2 K] in
theorem insertAt_zero (a : K) (v : List K) : insertAt 0 a v = a :: v := rfl

omit [DecidableEq K] [Fld2 K] in
theorem insertAt_succ (c : Nat) (a b : K) (w : List K) : insertAt (c + 1) a (b :: w) = b :: insertAt c a w := rfl

omit [DecidableEq K] [Fld2 K] in
theorem length_insertAt {c : Nat} (a : K) {v : List K} (h : c ≤ v.length) : (insertAt c a v).length = v.length + 1 := by
  induction v generalizing c with
  | nil => have : c = 0 := by simp at h; omega
           subst this; simp [insertAt_zero]
  | cons b w ih =>
    cases c with
    | zero => simp [insertAt_zero]
    | succ c => rw [insertAt_succ]; simp [ih (by simp at h; omega)]

theorem getK_insertAt_self {c : Nat} (a : K) {v : List K} (h : c ≤ v.length) : getK (insertAt c a v) c = a := by
  induction v generalizing c with
  | nil => have : c = 0 := by simp at h; omega
           subst this; simp [insertAt_zero, getK_cons_zero]
  | cons b w ih =>
    cases c with
    | zero => simp [insertAt_zero, getK_cons_zero]
    | succ c => rw [insertAt_succ, getK_cons_succ]; exact ih (by simp at h; omega)

theorem getK_insertAt_skip {c : Nat} (a : K) {v : List K} (h : c ≤ v.length) (i : Nat) :
    getK (insertAt c a v) (skip c i) = getK v i := by
  induction v generalizing c i with
  | nil =>
    have : c = 0 := by simp at h; omega
    subst this; simp [insertAt_zero, skip, getK_cons_succ]
  | cons b w ih =>
    cases c with
    | zero => simp [insertAt_zero, skip, getK_cons_succ]
    | succ c =>
      rw [insertAt_succ]
      cases i with
      | zero => simp [skip, getK_cons_zero]
      | succ i =>
        have : skip (c + 1) (i + 1) = skip c i + 1 := by simp [skip]; split <;> omega
        rw [this, getK_cons_succ, getK_cons_succ]; exact ih (by simp at h; omega) i

/-- **Splitting off coordinate `c`**: the count over `Kⁿ⁺¹` is the sum over `a ∈ K` of the counts over `Kⁿ` with `a`
inserted at `c` -/
theorem countP_insert {n c : Nat} (hc : c ≤ n) (P : List K → Bool) :
    (allVecs (n + 1)).countP P =
      sumL (Fld2.elems : List K) (fun a => (allVecs n).countP fun v => P (insertAt c a v)) := by
  induction n generalizing c P with
  | zero =>
    have : c = 0 := by omega
    subst this; simp only [insertAt_zero]; exact countP_allVecs_succ 0 P
  | succ n ih =>
    cases c with
    | zero => simp only [insertAt_zero]; exact countP_allVecs_succ (n + 1) P
    | succ c =>
      rw [countP_allVecs_succ (n + 1) P]
      simp only [ih (c := c) (by omega) (fun w => P (_ :: w))]
      rw [sumL_comm]
      apply sumL_congr
      intro a _
      rw [countP_allVecs_succ n]
      apply sumL_congr
      intro b _
      simp only [insertAt_succ]

theorem count_allVecs (n : Nat) (v : List K) : (allVecs n).count v = if v.length = n then 1 else 0 := by
  induction n generalizing v with
  | zero => cases v <;> simp [allVecs]
  | succ n ih =>
    rw [List.count, countP_allVecs_succ]
    cases v with
    | nil =>
      simp only [List.length_nil]
      have : ∀ a : K, (allVecs n).countP (fun w => (a :: w) == []) = 0 := by
        intro a; rw [List.countP_eq_zero]; intro w _; simp
      simp only [this, sumL_const]; simp
    | cons b w =>
      have : ∀ a : K, (allVecs n).countP (fun u => (a :: u) == (b :: w)) =
          if a = b then (if w.length = n then 1 else 0) else 0 := by
        intro a
        by_cases h : a = b
        · subst h; simp only [List.cons_beq_cons, beq_self_eq_true, Bool.true_and, ↓reduceIte]
          rw [← ih w, List.count]
        · simp only [h, ↓reduceIte, List.cons_beq_cons]; rw [List.countP_eq_zero]; intro u _; simp [h]
      simp only [this, List.length_cons, Nat.add_right_cancel_iff]
      by_cases hw : w.length = n
      · simp only [hw, ↓reduceIte]; exact sumL_elems_eq b
      · simp only [hw, ↓reduceIte]
        rw [show (fun a : K => if a = b then 0 else 0) = fun _ => 0 by funext a; split <;> rfl, sumL_const,
          Nat.mul_zero]

theorem length_of_mem_allVecs {n : Nat} {v : List K} (h : v ∈ allVecs n) : v.length = n := by
  have := count_allVecs n v
  have hc : 0 < (allVecs n).count v := List.count_pos_iff.mpr h
  split at this <;> omega

theorem countP_eq_sumL {α : Type} (l : List α) (P : α → Bool) :
    l.countP P = sumL l (fun v => if P v then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.countP_cons, ih, sumL_cons]; omega

/-- `Σ_a [a = b] x` over the field -/
theorem sumL_elems_ite (b : K) (x : Nat) : sumL (Fld2.elems : List K) (fun a => if a = b then x else 0) = x := by
  have : ∀ l : List K, sumL l (fun a => if a = b then x else 0) = sumL l (fun a => if a = b then 1 else 0) * x := by
    intro l
    induction l with
    | nil => simp [sumL]
    | cons a l ih => rw [sumL_cons, sumL_cons, ih, Nat.add_mul]; split <;> simp
  rw [this, sumL_elems_eq, Nat.one_mul]

/-- **Counting is invariant under a bijection of `Kⁿ`** -/
theorem countP_bij {n : Nat} (f g : List K → List K) (hf : ∀ v, v.length = n → (f v).length = n)
    (hg : ∀ v, v.length = n → (g v).length = n) (hgf : ∀ v, v.length = n → g (f v) = v)
    (hfg : ∀ v, v.length = n → f (g v) = v) (P : List K → Bool) :
    (allVecs n).countP (fun v => P (f v)) = (allVecs n).countP P := by
  have hp : ((allVecs n).map f).Perm (allVecs n) := by
    rw [List.perm_iff_count]
    intro a
    have h1 : List.count a ((allVecs n).map f) = (allVecs n).countP ((fun x => x == a) ∘ f) := by
      simp only [List.count, List.countP_map]
    rw [h1, count_allVecs]
    by_cases ha : a.length = n
    · simp only [ha, ↓reduceIte]
      have : (allVecs n).countP ((fun x => x == a) ∘ f) = (allVecs n).countP (· == g a) := by
        apply countP_congr
        intro v hv
        have hv := length_of_mem_allVecs hv
        simp only [Function.comp_def]
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        constructor
        · intro e; rw [← e, hgf v hv]
        · intro e; rw [e, hfg a ha]
      rw [this, ← List.count, count_allVecs]
      simp [hg a ha]
    · simp only [ha, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro v hv
      have := hf v (length_of_mem_allVecs hv)
      simp only [Function.comp_def, beq_iff_eq]
      intro e; rw [e] at this; exact ha this
  rw [← hp.countP_eq P, List.countP_map]
  rfl

theorem length_allVecs (n : Nat) : (allVecs n : List (List K)).length = (Fld2.elems : List K).length ^ n := by
  have : ∀ m, (allVecs (K := K) m).length = (allVecs (K := K) m).countP (fun _ => true) := by
    intro m; simp
  rw [this]
  induction n with
  | zero => rfl
  | succ n ih => rw [countP_allVecs_succ, sumL_const, ih, Nat.pow_succ, Nat.mul_comm]

/-- two lists of length `n` with the same entries below `n` are equal -/
theorem eq_of_getK {n : Nat} {v w : List K} (hv : v.length = n) (hw : w.length = n)
    (h : ∀ i, i < n → getK v i = getK w i) : v = w := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have := h i (by omega)
  simp only [getK, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

end

theorem getD_eraseIdx {α : Type} (L : List α) (r i : Nat) (dflt : α) :
    (L.eraseIdx r).getD i dflt = L.getD (skip r i) dflt := by
  induction L generalizing r i with
  | nil => simp
  | cons a l ih =>
    cases r with
    | zero => simp [skip]
    | succ r =>
      cases i with
      | zero => simp [skip]
      | succ i =>
        have : skip (r + 1) (i + 1) = skip r i + 1 := by simp only [skip]; split <;> split <;> omega
        rw [List.eraseIdx_cons_succ, List.getD_cons_succ, ih, this, List.getD_cons_succ]

theorem getD_map' {α β : Type} (L : List α) (f : α → β) (i : Nat) (dflt : α) :
    (L.map f).getD i (f dflt) = f (L.getD i dflt) := by
  induction L generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp

/-! ## `𝔽₂` and `𝔽₄` -/

instance : Fld2 Bool where
  add := xor
  mul := and
  zero := false
  one := true
  inv := id
  frob := id
  elems := [false, true]
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  zero_mul := by decide
  mul_add := by decide
  inv_mul := by decide
  count_elems := by decide
  frob_add := by decide
  frob_mul := by decide
  frob_frob := by decide
  frob_zero := by decide

/-- `𝔽₄`: 0, 1, `w`, `w² = w + 1`, codes 0 to 3 -/
inductive F4 where
  | o | i | w | w2
  deriving DecidableEq, Repr

namespace F4

/-- the code of `heegner26.py`: sum is xor -/
def code : F4 → Nat
  | o => 0 | i => 1 | w => 2 | w2 => 3

def ofCode : Nat → F4
  | 0 => o | 1 => i | 2 => w | _ => w2

def add (a b : F4) : F4 := ofCode (a.code ^^^ b.code)

def mul : F4 → F4 → F4
  | o, _ => o
  | _, o => o
  | i, b => b
  | a, i => a
  | w, w => w2
  | w, w2 => i
  | w2, w => i
  | w2, w2 => w

def inv : F4 → F4
  | o => o | i => i | w => w2 | w2 => w

def frob : F4 → F4
  | o => o | i => i | w => w2 | w2 => w

end F4

instance : Fld2 F4 where
  add := F4.add
  mul := F4.mul
  zero := .o
  one := .i
  inv := F4.inv
  frob := F4.frob
  elems := [.o, .i, .w, .w2]
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_self := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_add := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  inv_mul := by intro a h; cases a <;> first | rfl | exact absurd rfl h
  count_elems := by intro a; cases a <;> rfl
  frob_add := by intro a b; cases a <;> cases b <;> rfl
  frob_mul := by intro a b; cases a <;> cases b <;> rfl
  frob_frob := by intro a; cases a <;> rfl
  frob_zero := rfl

/-- the multiplication table of `heegner26.MUL`, by codes -/
theorem f4_mul_table : (List.range 4).map (fun a => (List.range 4).map fun b =>
    (F4.mul (F4.ofCode a) (F4.ofCode b)).code) = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]] := by decide

end ThetaLaws.TwoAdic
