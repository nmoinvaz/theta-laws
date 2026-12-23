import ThetaLaws.TwoAdic.Lemma9

/-!
# (108) and (109): from `σ` to `L + diag s` and `L`

`proofs/two-adic.md`, Section 5, after Lemma 10, at any number `k` of primes. Lemma 10 gives
`Sel_(1+i)(E_D/K) ≅ ker S_u`, with `S_u = (L + diag s | s)` at `u ≠ 1` and `(L | m)` at `u = 1`, `k₅` odd. `L` is
symmetric with zero row sums and `Σ mᵢ = k₅ ≡ 1 (mod 2)`. Then:

* `(L + diag s) 𝟏 = s`, so `ker S_u = {0, (𝟏, 1)}` exactly where `ker(L + diag s) = 0`, that is
  `det(L + diag s) = 1`;
* every column of `L` lies in `𝟏^⊥` and `m` does not, so `ker (L | m) = {0, (𝟏, 0)}` exactly where
  `ker L = {0, 𝟏}`, that is `rank L = k − 1`.

As `σ = dim ker S_u`, `σ = 1` is the first of each pair, and `law121` turns it into the laws. Vectors are functions
`ℕ → Bool` read at indices below `k`, and `xs` sums over `𝔽₂`. The kernel forms are proved; their readings as
`det = 1` and `rank = k − 1` are proved in `Laws108Det.lean` (`law108_det`, `law109_rank`).
-/

namespace ThetaLaws.TwoAdic.Laws108

/-- `Σ_{a ∈ l} f(a)` over `𝔽₂` -/
def xs {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | a :: t, f => xor (f a) (xs t f)

section xs

variable {α β : Type}

theorem xs_congr {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) : xs l f = xs l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [xs]
    rw [h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem a hb)]

theorem xs_false (l : List α) : xs l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [xs, ih]

theorem xs_xor (l : List α) (f g : α → Bool) : xs l (fun a => xor (f a) (g a)) = xor (xs l f) (xs l g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [xs, ih]
    cases f a <;> cases g a <;> cases xs t f <;> cases xs t g <;> rfl

theorem xs_and_right (l : List α) (f : α → Bool) (c : Bool) : xs l (fun a => f a && c) = (xs l f && c) := by
  induction l with
  | nil => simp [xs]
  | cons a t ih =>
    simp only [xs, ih]
    cases f a <;> cases c <;> cases xs t f <;> rfl

theorem xs_swap (l : List α) (m : List β) (F : α → β → Bool) :
    xs l (fun a => xs m (fun b => F a b)) = xs m (fun b => xs l (fun a => F a b)) := by
  induction l with
  | nil => simp only [xs]; exact (xs_false m).symm
  | cons a t ih =>
    simp only [xs, ih]
    exact (xs_xor m (fun b => F a b) (fun b => xs t fun a => F a b)).symm

theorem xs_append (l m : List α) (f : α → Bool) : xs (l ++ m) f = xor (xs l f) (xs m f) := by
  induction l with
  | nil => simp [xs]
  | cons a t ih =>
    simp only [List.cons_append, xs, ih]
    cases f a <;> cases xs t f <;> cases xs m f <;> rfl

/-- one term: `Σ_{j < k} [i = j] c = c` for `i < k` -/
theorem xs_single (c : Bool) : ∀ (k i : Nat), i < k → xs (List.range k) (fun j => decide (i = j) && c) = c
  | 0, _, h => absurd h (by omega)
  | k + 1, i, h => by
    rw [List.range_succ, xs_append]
    simp only [xs]
    by_cases hi : i = k
    · subst hi
      rw [xs_congr (g := fun _ => false) (fun j hj => by
        have := List.mem_range.mp hj; simp only [decide_eq_false (show i ≠ j by omega), Bool.false_and]),
        xs_false]
      simp
    · rw [xs_single c k i (by omega)]
      simp [hi]

end xs

/-- `(Mx)ᵢ = Σ_{j < k} M_{ij} x_j` -/
def mv (k : Nat) (M : Nat → Nat → Bool) (x : Nat → Bool) (i : Nat) : Bool := xs (List.range k) fun j => M i j && x j

theorem mv_xor (k : Nat) (M : Nat → Nat → Bool) (x y : Nat → Bool) (i : Nat) :
    mv k M (fun j => xor (x j) (y j)) i = xor (mv k M x i) (mv k M y i) := by
  unfold mv
  rw [← xs_xor]
  exact xs_congr fun j _ => by dsimp only; cases M i j <;> cases x j <;> cases y j <;> rfl

theorem xor_eq_false {a b : Bool} : xor a b = false ↔ a = b := by cases a <;> cases b <;> decide

/-- `L + diag s` -/
def addDiag (L : Nat → Nat → Bool) (s : Nat → Bool) : Nat → Nat → Bool := fun i j => xor (L i j) (decide (i = j) && s i)

/-- zero row sums give `(L + diag s) 𝟏 = s` -/
theorem addDiag_one {k : Nat} {L : Nat → Nat → Bool} (s : Nat → Bool)
    (hL : ∀ i < k, xs (List.range k) (L i) = false) : ∀ i < k, mv k (addDiag L s) (fun _ => true) i = s i := by
  intro i hi
  unfold mv addDiag
  simp only [Bool.and_true]
  rw [xs_xor, xs_single _ k i hi, show (xs (List.range k) fun j => L i j) = xs (List.range k) (L i) from rfl, hL i hi]
  simp

/-- **(108), and (109) at `u = i`**: where `A 𝟏 = s`, the kernel of `(A | s)` is `{0, (𝟏, 1)}` exactly where `A`
has kernel 0 -/
theorem ker_As {k : Nat} {A : Nat → Nat → Bool} {s : Nat → Bool} (hA : ∀ i < k, mv k A (fun _ => true) i = s i) :
    (∀ (x : Nat → Bool) (c : Bool), (∀ i < k, xor (mv k A x i) (c && s i) = false) →
        (c = false ∧ ∀ i < k, x i = false) ∨ (c = true ∧ ∀ i < k, x i = true)) ↔
      (∀ y : Nat → Bool, (∀ i < k, mv k A y i = false) → ∀ i < k, y i = false) := by
  constructor
  · intro h y hy
    rcases h y false (fun i hi => by simp [hy i hi]) with ⟨-, h0⟩ | ⟨h1, -⟩
    · exact h0
    · exact absurd h1 (by decide)
  · intro h x c hk
    cases c
    · exact Or.inl ⟨rfl, h x fun i hi => by simpa using hk i hi⟩
    · refine Or.inr ⟨rfl, fun i hi => ?_⟩
      have hy := h (fun j => xor (x j) true) (fun j hj => by
        rw [mv_xor, hA j hj]; simpa using hk j hj) i hi
      cases hx : x i <;> simp_all

/-- **(109) at `u = 1`, `k₅` odd**: with `L` symmetric with zero row sums and `Σ mᵢ = 1`, the kernel of `(L | m)` is
`{0, (𝟏, 0)}` exactly where `L` has kernel `{0, 𝟏}` -/
theorem ker_Lm {k : Nat} {L : Nat → Nat → Bool} {m : Nat → Bool} (hsym : ∀ i < k, ∀ j < k, L i j = L j i)
    (hL : ∀ i < k, xs (List.range k) (L i) = false) (hm : xs (List.range k) m = true) :
    (∀ (x : Nat → Bool) (c : Bool), (∀ i < k, xor (mv k L x i) (c && m i) = false) →
        c = false ∧ ((∀ i < k, x i = false) ∨ (∀ i < k, x i = true))) ↔
      (∀ y : Nat → Bool, (∀ i < k, mv k L y i = false) → (∀ i < k, y i = false) ∨ (∀ i < k, y i = true)) := by
  constructor
  · intro h y hy
    exact (h y false fun i hi => by simp [hy i hi]).2
  · intro h x c hk
    have hc : c = false := by
      cases c
      · rfl
      · exfalso
        have e1 : xs (List.range k) (fun i => mv k L x i) = xs (List.range k) m :=
          xs_congr fun i hi => xor_eq_false.mp (by simpa using hk i (List.mem_range.mp hi))
        rw [hm] at e1
        unfold mv at e1
        rw [xs_swap] at e1
        rw [xs_congr (g := fun _ => false) (fun j hj => by
          have hj' := List.mem_range.mp hj
          rw [xs_and_right (List.range k) (fun i => L i j) (x j),
            xs_congr (g := L j) (fun i hi => hsym i (List.mem_range.mp hi) j hj'), hL j hj']
          rfl), xs_false] at e1
        exact absurd e1 (by decide)
    subst hc
    exact ⟨rfl, h x fun i hi => by simpa using hk i hi⟩

/-! ## The laws -/

/-- **(108)**, `u = 1 ± i`, and **(109)** at `u = i`, `k₅` odd. With Theorem 1 as in `law121` (`v = v₂(V_u)`,
`f = k + f_u`) and Lemma 10 read at `σ = 1`: `V_u ≠ 0` and `v = f` wherever `L + diag s` has kernel 0, and where
`L(φ_u, 1) ≠ 0`, `v = f` exactly there. `L` has zero row sums, by its definition. -/
theorem law108 {x : QiTwist} (h : QiCited x) {f v : Int} (theorem1 : ¬ x.Lzero → 2 * v = 2 * f + x.v2Sha) {k : Nat}
    {L : Nat → Nat → Bool} {s : Nat → Bool} (hL : ∀ i < k, xs (List.range k) (L i) = false)
    (lemma10 : x.sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool),
      (∀ i < k, xor (mv k (addDiag L s) y i) (c && s i) = false) →
        (c = false ∧ ∀ i < k, y i = false) ∨ (c = true ∧ ∀ i < k, y i = true)) :
    let ker0 := ∀ y : Nat → Bool, (∀ i < k, mv k (addDiag L s) y i = false) → ∀ i < k, y i = false
    (ker0 → ¬ x.Lzero ∧ v = f) ∧ (¬ x.Lzero → (v = f ↔ ker0)) := by
  intro ker0
  have hs : x.sigma = 1 ↔ ker0 := lemma10.trans (ker_As (addDiag_one s hL))
  have ⟨_, hnz⟩ := law121 h theorem1
  refine ⟨fun hk => ?_, fun hz => (hnz hz).2.trans hs⟩
  have h1 := hs.mpr hk
  have hz := h.burungaleTian h1
  exact ⟨hz, (hnz hz).2.mpr h1⟩

/-- **(109) at `u = 1`, `k₅` odd**. With Theorem 1 and Lemma 10 read at `σ = 1`: `V_1 ≠ 0` and `v = f` wherever
`ker L = {0, 𝟏}`, that is `rank L = k − 1`, and where `L(φ_1, 1) ≠ 0`, `v = f` exactly there. `L` is symmetric by
quadratic reciprocity in `ℤ[i]` and has zero row sums, and `Σ mᵢ = k₅` is odd. -/
theorem law109 {x : QiTwist} (h : QiCited x) {f v : Int} (theorem1 : ¬ x.Lzero → 2 * v = 2 * f + x.v2Sha) {k : Nat}
    {L : Nat → Nat → Bool} {m : Nat → Bool} (hsym : ∀ i < k, ∀ j < k, L i j = L j i)
    (hL : ∀ i < k, xs (List.range k) (L i) = false) (hm : xs (List.range k) m = true)
    (lemma10 : x.sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool), (∀ i < k, xor (mv k L y i) (c && m i) = false) →
      c = false ∧ ((∀ i < k, y i = false) ∨ (∀ i < k, y i = true))) :
    let ker1 := ∀ y : Nat → Bool, (∀ i < k, mv k L y i = false) → (∀ i < k, y i = false) ∨ (∀ i < k, y i = true)
    (ker1 → ¬ x.Lzero ∧ v = f) ∧ (¬ x.Lzero → (v = f ↔ ker1)) := by
  intro ker1
  have hs : x.sigma = 1 ↔ ker1 := lemma10.trans (ker_Lm hsym hL hm)
  have ⟨_, hnz⟩ := law121 h theorem1
  refine ⟨fun hk => ?_, fun hz => (hnz hz).2.trans hs⟩
  have h1 := hs.mpr hk
  have hz := h.burungaleTian h1
  exact ⟨hz, (hnz hz).2.mpr h1⟩

/-! ## Controls -/

/-- without `A 𝟏 = s` the step fails: `A = (1)`, `s = 0` has kernel 0, but `(A | s)` has kernel `{0, (0, 1)}` -/
theorem ker_As_control :
    (∀ y : Nat → Bool, (∀ i < 1, mv 1 (fun _ _ => true) y i = false) → ∀ i < 1, y i = false) ∧
      (∀ i < 1, xor (mv 1 (fun _ _ => true) (fun _ => false) i) (true && false) = false) := by
  refine ⟨fun y hy i hi => ?_, fun i hi => ?_⟩
  · have := hy 0 (by omega); simp [mv, xs] at this; rw [show i = 0 by omega]; exact this
  · simp [mv, xs]

/-- without symmetry the step fails: `L = ((1, 1), (0, 0))` has zero row sums and kernel `{0, 𝟏}`, and `m = (1, 0)`
has `Σ m = 1`, but `(L | m)` has the kernel element `((1, 0), 1)` -/
theorem ker_Lm_control :
    let L : Nat → Nat → Bool := fun i _ => decide (i = 0)
    (∀ i < 2, xs (List.range 2) (L i) = false) ∧ xs (List.range 2) (fun i => decide (i = 0)) = true ∧
      (∀ i < 2, xor (mv 2 L (fun j => decide (j = 0)) i) (true && decide (i = 0)) = false) := by
  intro L
  refine ⟨fun i hi => ?_, by decide, fun i hi => ?_⟩
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide

/-! ## The hypotheses can hold -/

/-- `k = 1`, `L = 0`: `s = 1` gives `A = (1)` of kernel 0, and `s = 0` gives `A = 0` with `𝟏` in its kernel -/
theorem ker0_one : ∀ y : Nat → Bool, (∀ i < 1, mv 1 (addDiag (fun _ _ => false) (fun _ => true)) y i = false) →
    ∀ i < 1, y i = false := by
  intro y hy i hi
  have := hy 0 (by omega)
  simp [mv, xs, addDiag] at this
  rw [show i = 0 by omega]; exact this

theorem ker0_zero_fails : ¬ ∀ y : Nat → Bool,
    (∀ i < 1, mv 1 (addDiag (fun _ _ => false) (fun _ => false)) y i = false) → ∀ i < 1, y i = false := by
  intro h
  have := h (fun _ => true) (fun i _ => by simp [mv, xs, addDiag]) 0 (by omega)
  exact absurd this (by decide)

/-- **(108)'s hypotheses hold with both answers**: at `σ = 1` with `A = (1)`, and at `σ = 3` with `A = 0` -/
theorem law108_consistent :
    (QiCited (qiModel []) ∧ ((qiModel []).sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool),
      (∀ i < 1, xor (mv 1 (addDiag (fun _ _ => false) (fun _ => true)) y i) (c && true) = false) →
        (c = false ∧ ∀ i < 1, y i = false) ∨ (c = true ∧ ∀ i < 1, y i = true))) ∧
    (QiCited (qiModel [1, 1]) ∧ ((qiModel [1, 1]).sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool),
      (∀ i < 1, xor (mv 1 (addDiag (fun _ _ => false) (fun _ => false)) y i) (c && false) = false) →
        (c = false ∧ ∀ i < 1, y i = false) ∨ (c = true ∧ ∀ i < 1, y i = true))) := by
  have hL : ∀ i < 1, xs (List.range 1) ((fun _ _ => false : Nat → Nat → Bool) i) = false := fun _ _ => rfl
  refine ⟨⟨qiModel_cited (by simp) rfl, ?_⟩, ⟨qiModel_cited (by simp) (by decide), ?_⟩⟩
  · exact ⟨fun _ => (ker_As (addDiag_one (fun _ => true) hL)).mpr ker0_one, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd ((ker_As (addDiag_one (fun _ => false) hL)).mp h)
      ker0_zero_fails⟩

theorem ker1_one : ∀ y : Nat → Bool, (∀ i < 1, mv 1 (fun _ _ => false) y i = false) →
    (∀ i < 1, y i = false) ∨ (∀ i < 1, y i = true) := by
  intro y _
  cases h : y 0
  · exact Or.inl fun i hi => by rw [show i = 0 by omega]; exact h
  · exact Or.inr fun i hi => by rw [show i = 0 by omega]; exact h

theorem ker1_two_fails : ¬ ∀ y : Nat → Bool, (∀ i < 2, mv 2 (fun _ _ => false) y i = false) →
    (∀ i < 2, y i = false) ∨ (∀ i < 2, y i = true) := by
  intro h
  rcases h (fun j => decide (j = 0)) (fun i _ => by simp only [mv, Bool.false_and]; exact xs_false _) with h0 | h1
  · exact absurd (h0 0 (by omega)) (by decide)
  · exact absurd (h1 1 (by omega)) (by decide)

/-- **(109)'s hypotheses at `u = 1` hold with both answers**: at `σ = 1` with `k = 1`, `L = 0`, and at `σ = 3` with
`k = 2`, `L = 0`, `m = (1, 0)` -/
theorem law109_consistent :
    (QiCited (qiModel []) ∧ ((qiModel []).sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool),
      (∀ i < 1, xor (mv 1 (fun _ _ => false) y i) (c && true) = false) →
        c = false ∧ ((∀ i < 1, y i = false) ∨ (∀ i < 1, y i = true)))) ∧
    (QiCited (qiModel [1, 1]) ∧ ((qiModel [1, 1]).sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool),
      (∀ i < 2, xor (mv 2 (fun _ _ => false) y i) (c && decide (i = 0)) = false) →
        c = false ∧ ((∀ i < 2, y i = false) ∨ (∀ i < 2, y i = true)))) := by
  refine ⟨⟨qiModel_cited (by simp) rfl, ?_⟩, ⟨qiModel_cited (by simp) (by decide), ?_⟩⟩
  · exact ⟨fun _ => (ker_Lm (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl).mpr ker1_one, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd
      ((ker_Lm (k := 2) (m := fun i => decide (i = 0)) (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl).mp h)
      ker1_two_fails⟩

end ThetaLaws.TwoAdic.Laws108
