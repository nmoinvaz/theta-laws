import ThetaLaws.TwoAdic.Laws108Det

/-!
# (108) and (109): `detF` is the Laplace determinant at every size

`Laws108Det.lean` defines `detF` by elimination and checks it against the Laplace expansion `lap` along the first row
only up to size 3. This file proves `detF k M = lap k M` at every `k` and every matrix over `𝔽₂`, so that
`ker M = 0 ⟺ lap k M = 1` holds with the usual determinant.

* `sx n f` is the sum of `f j` over `j < n`; `sx_skip` re-indexes a sum that skips one index.
* `lap_succ2`: **the double expansion** `lap (k+2) M = bil (k+2) H (M 0) (M 1)`, with `bil n H u v = Σ_{j ≠ b} u_j v_b H(j, b)`
  and `H(j, b)` the Laplace determinant of the rows `≥ 2` without the columns `j` and `b`, symmetric in `j, b`. The proof
  uses `minor_comm`, the commutation of two column deletions.
* `bil_symm`, `bil_self`, `bil_add`: the form is symmetric, vanishes on `(u, u)` and is linear in `v`. So `lap` is
  unchanged by swapping rows 0 and 1 (`lap_swap01`), vanishes when they are equal (`lap_equal01`) and is unchanged by
  adding row 0 to row 1 (`lap_add01`).
* `lap_swap`: `lap` is unchanged by swapping any two rows, by induction on the size: below row 0 the minors reduce the
  pair `(a, b)` to `(a - 1, b - 1)`, and the pair `(0, b)` is the conjugate of `(0, 1)` by the swap `(1, b)`. `lap_add`:
  unchanged by adding row 0 to row `i`.
* `lap_zero_col`: a matrix with first column zero has `lap = 0`. `lap_pivot`: at a pivot `p` (`M p 0 = 1`),
  `lap (k+1) M = lap k (schur p M)`; the pivot row is swapped to row 0, every other row with a 1 in column 0 gets row 0
  added, and the expansion along row 0 leaves the Schur complement.
* `detF_eq_lap`: **`detF k M = lap k M` at every `k` and `M`**, by induction on `k`. `det_iff_lap`: `ker M = 0 ⟺ lap k M = 1`.

`law108_lap` restates `law108_det` with `lap`. The `mutant_*` theorems show that the step fails with a sum that is not over
`𝔽₂` (an `or`), with the column of the minor not shifted, and with a Schur complement that does not swap the pivot row
to row 0.
-/

namespace ThetaLaws.TwoAdic.Laws108Lap

open ThetaLaws.TwoAdic.Laws108
open ThetaLaws.TwoAdic.Laws108Det

/-! ## Sums -/

/-- `Σ_{j < n} f j` over `𝔽₂` -/
def sx (n : Nat) (f : Nat → Bool) : Bool := xs (List.range n) f

theorem sx_zero (f : Nat → Bool) : sx 0 f = false := rfl

theorem sx_succ (n : Nat) (f : Nat → Bool) : sx (n + 1) f = xor (sx n f) (f n) := by
  unfold sx
  rw [List.range_succ, xs_append]
  simp [xs]

theorem sx_congr {n : Nat} {f g : Nat → Bool} (h : ∀ a, a < n → f a = g a) : sx n f = sx n g :=
  xs_congr fun a ha => h a (List.mem_range.mp ha)

theorem sx_false (n : Nat) : sx n (fun _ => false) = false := xs_false _

theorem sx_xor (n : Nat) (f g : Nat → Bool) : sx n (fun a => xor (f a) (g a)) = xor (sx n f) (sx n g) :=
  xs_xor _ f g

theorem sx_and_left (n : Nat) (f : Nat → Bool) (c : Bool) : sx n (fun a => c && f a) = (c && sx n f) :=
  xs_and_left _ f c

theorem sx_swap (n : Nat) (F : Nat → Nat → Bool) :
    sx n (fun a => sx n (fun b => F a b)) = sx n (fun b => sx n (fun a => F a b)) := xs_swap _ _ F

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

/-- the column `j` removed from `0, 1, 2, …` -/
def skip (j c : Nat) : Nat := if c < j then c else c + 1

theorem minor_eq (j : Nat) (M : Nat → Nat → Bool) (i c : Nat) : minor j M i c = M (i + 1) (skip j c) := rfl

/-- a sum that skips the index `j` -/
theorem sx_skip (φ : Nat → Bool) (j : Nat) : ∀ m, j ≤ m →
    sx m (fun l => φ (skip j l)) = sx (m + 1) (fun b => if b = j then false else φ b) := by
  have top : ∀ m, j = m → sx m (fun l => φ (skip j l)) = sx (m + 1) (fun b => if b = j then false else φ b) := by
    intro m hjm
    subst hjm
    rw [sx_succ]
    have e1 : sx j (fun l => φ (skip j l)) = sx j φ := sx_congr fun a ha => by simp [skip, ha]
    have e2 : sx j (fun b => if b = j then false else φ b) = sx j φ := sx_congr fun a ha => by
      have : a ≠ j := by omega
      simp [this]
    rw [e1, e2]
    simp
  intro m
  induction m with
  | zero => intro hj; exact top 0 (by omega)
  | succ m ih =>
    intro hj
    by_cases hjm : j = m + 1
    · exact top _ hjm
    · have h1 := ih (by omega)
      have h3 : skip j m = m + 1 := by simp [skip]; omega
      have h4 : (m + 1 = j) = False := by simp; omega
      rw [sx_succ m (fun l => φ (skip j l)), sx_succ (m + 1) (fun b => if b = j then false else φ b), h1]
      simp [h3, h4]

/-! ## The double expansion -/

theorem skip_lt {j c : Nat} (h : c < j) : skip j c = c := by unfold skip; rw [ite_pos' h]

theorem skip_ge {j c : Nat} (h : j ≤ c) : skip j c = c + 1 := by unfold skip; rw [ite_neg' (by omega)]

theorem skip_comm (a b c : Nat) (h : a ≤ b) : skip a (skip b c) = skip (b + 1) (skip a c) := by
  unfold skip
  (repeat' split) <;> omega

theorem minor_comm (a b : Nat) (h : a ≤ b) (M : Nat → Nat → Bool) : minor b (minor a M) = minor a (minor (b + 1) M) := by
  funext i c
  simp only [minor_eq]
  rw [skip_comm a b c h]

/-- the rows `≥ 2` -/
def T (M : Nat → Nat → Bool) : Nat → Nat → Bool := fun i c => M (i + 2) c

/-- the Laplace determinant of the rows `≥ 2` without the columns `a < b` -/
def X (k : Nat) (R : Nat → Nat → Bool) (a b : Nat) : Bool := lap k (fun i c => R i (skip a (skip (b - 1) c)))

/-- the same, symmetric in the two columns -/
def Hs (k : Nat) (R : Nat → Nat → Bool) (j b : Nat) : Bool := if j < b then X k R j b else X k R b j

theorem Hs_symm (k : Nat) (R : Nat → Nat → Bool) (j b : Nat) : Hs k R j b = Hs k R b j := by
  unfold Hs
  by_cases h1 : j < b
  · have : ¬ b < j := by omega
    simp [h1, this]
  · by_cases h2 : b < j
    · simp [h1, h2]
    · have : j = b := by omega
      subst this
      rfl

theorem lap_minor2 (k : Nat) (M : Nat → Nat → Bool) (j l : Nat) :
    lap k (minor l (minor j M)) = Hs k (T M) j (skip j l) := by
  by_cases h : l < j
  · rw [skip_lt h]
    unfold Hs
    rw [ite_neg' (by omega)]
    unfold X T
    congr 1
    funext i c
    simp only [minor_eq]
    have := skip_comm l (j - 1) c (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    show M (i + 1 + 1) (skip j (skip l c)) = M (i + 2) (skip l (skip (j - 1) c))
    rw [this]
  · rw [skip_ge (by omega : j ≤ l)]
    unfold Hs
    rw [ite_pos' (by omega)]
    unfold X T
    congr 1

/-- the form `Σ_{j ≠ b} u_j v_b H(j, b)` -/
def bil (n : Nat) (H : Nat → Nat → Bool) (u v : Nat → Bool) : Bool :=
  sx n (fun j => u j && sx n (fun b => if b = j then false else v b && H j b))

theorem lap_succ2 (k : Nat) (M : Nat → Nat → Bool) : lap (k + 2) M = bil (k + 2) (Hs k (T M)) (M 0) (M 1) := by
  show sx (k + 2) (fun j => M 0 j && lap (k + 1) (minor j M)) = _
  unfold bil
  refine sx_congr fun j hj => ?_
  congr 1
  have e := sx_skip (fun b => M 1 b && Hs k (T M) j b) j (k + 1) (by omega)
  show sx (k + 1) (fun l => minor j M 0 l && lap k (minor l (minor j M))) = _
  rw [← e]
  refine sx_congr fun l hl => ?_
  rw [lap_minor2]
  rfl

theorem bil_eq (n : Nat) (H : Nat → Nat → Bool) (u v : Nat → Bool) :
    bil n H u v = sx n (fun j => sx n (fun b => if b = j then false else u j && v b && H j b)) := by
  unfold bil
  refine sx_congr fun j _ => ?_
  rw [← sx_and_left]
  refine sx_congr fun b _ => ?_
  by_cases hb : b = j <;> simp [hb, Bool.and_assoc]

theorem bil_symm {n : Nat} {H : Nat → Nat → Bool} (hH : ∀ a b, H a b = H b a) (u v : Nat → Bool) :
    bil n H u v = bil n H v u := by
  rw [bil_eq, bil_eq, sx_swap]
  refine sx_congr fun b _ => sx_congr fun a _ => ?_
  by_cases h : a = b
  · subst h; simp
  · have h' : ¬ b = a := fun e => h e.symm
    simp only [h, h', ite_false, hH a b]
    cases u a <;> cases v b <;> cases H b a <;> rfl

theorem sx_sym_diag (G : Nat → Nat → Bool) (hs : ∀ a b, G a b = G b a) (hd : ∀ a, G a a = false) :
    ∀ n, sx n (fun j => sx n (fun b => G j b)) = false
  | 0 => rfl
  | n + 1 => by
    have ih := sx_sym_diag G hs hd n
    have h1 : sx (n + 1) (fun j => sx (n + 1) (G j)) = xor (sx n (fun j => sx (n + 1) (G j))) (sx (n + 1) (G n)) :=
      sx_succ _ _
    have h2 : sx n (fun j => sx (n + 1) (G j)) = xor (sx n (fun j => sx n (G j))) (sx n (fun j => G j n)) := by
      rw [← sx_xor]
      exact sx_congr fun j _ => sx_succ _ _
    have h3 : sx (n + 1) (G n) = xor (sx n (G n)) (G n n) := sx_succ _ _
    have h4 : sx n (fun j => G j n) = sx n (G n) := sx_congr fun j _ => hs j n
    rw [h1, h2, h3, ih, h4, hd]
    cases sx n (G n) <;> rfl

theorem bil_self {n : Nat} {H : Nat → Nat → Bool} (hH : ∀ a b, H a b = H b a) (u : Nat → Bool) : bil n H u u = false := by
  rw [bil_eq]
  refine sx_sym_diag (fun j b => if b = j then false else u j && u b && H j b) ?_ ?_ n
  · intro a b
    by_cases h : a = b
    · subst h; rfl
    · have h' : ¬ b = a := fun e => h e.symm
      simp only [h, h', ite_false, hH a b]
      cases u a <;> cases u b <;> cases H b a <;> rfl
  · intro a; simp

theorem bil_add (n : Nat) (H : Nat → Nat → Bool) (u v v' : Nat → Bool) :
    bil n H u (fun b => xor (v b) (v' b)) = xor (bil n H u v) (bil n H u v') := by
  unfold bil
  rw [← sx_xor]
  refine sx_congr fun j _ => ?_
  have e : sx n (fun b => if b = j then false else xor (v b) (v' b) && H j b) =
      xor (sx n (fun b => if b = j then false else v b && H j b)) (sx n (fun b => if b = j then false else v' b && H j b)) := by
    rw [← sx_xor]
    refine sx_congr fun b _ => ?_
    by_cases hb : b = j <;> simp [hb] <;> cases v b <;> cases v' b <;> cases H j b <;> rfl
  rw [e]
  generalize sx n (fun b => if b = j then false else v b && H j b) = s1
  generalize sx n (fun b => if b = j then false else v' b && H j b) = s2
  cases u j <;> cases s1 <;> cases s2 <;> rfl

/-! ## Row operations -/

/-- the swap of `a` and `b` -/
def swp (a b r : Nat) : Nat := if r = a then b else if r = b then a else r

/-- the rows of `M` permuted by `τ` -/
def rows (τ : Nat → Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool := fun r c => M (τ r) c

/-- row `i` plus row 0 -/
def addTo (i : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool := fun r c => if r = i then xor (M i c) (M 0 c) else M r c

theorem lap_swap01 (k : Nat) (M : Nat → Nat → Bool) : lap (k + 2) (rows (swp 0 1) M) = lap (k + 2) M := by
  rw [lap_succ2, lap_succ2]
  have hT : T (rows (swp 0 1) M) = T M := by
    funext i c
    simp only [T, rows, swp]
    rw [ite_neg' (by omega), ite_neg' (by omega)]
  have h0 : rows (swp 0 1) M 0 = M 1 := by funext c; simp [rows, swp]
  have h1 : rows (swp 0 1) M 1 = M 0 := by funext c; simp [rows, swp]
  rw [hT, h0, h1]
  exact bil_symm (Hs_symm k (T M)) _ _

theorem lap_equal01 (k : Nat) (N : Nat → Nat → Bool) (h : N 1 = N 0) : lap (k + 2) N = false := by
  rw [lap_succ2, h]
  exact bil_self (Hs_symm k (T N)) _

theorem lap_add01 (k : Nat) (M : Nat → Nat → Bool) : lap (k + 2) (addTo 1 M) = lap (k + 2) M := by
  rw [lap_succ2, lap_succ2]
  have hT : T (addTo 1 M) = T M := by
    funext i c
    simp only [T, addTo]
    rw [ite_neg' (by omega)]
  have h0 : addTo 1 M 0 = M 0 := by funext c; simp [addTo]
  have h1 : addTo 1 M 1 = fun c => xor (M 1 c) (M 0 c) := by funext c; simp [addTo]
  rw [hT, h0, h1, bil_add, bil_self (Hs_symm k (T M))]
  cases bil (k + 2) (Hs k (T M)) (M 0) (M 1) <;> rfl

/-- the swap of two rows, below the first -/
theorem swp_minor (a b i : Nat) (ha : 1 ≤ a) (hab : a < b) : swp a b (i + 1) = swp (a - 1) (b - 1) i + 1 := by
  unfold swp
  (repeat' split) <;> omega

theorem lap_swap : ∀ (k a b : Nat) (M : Nat → Nat → Bool), a < b → b < k → lap k (rows (swp a b) M) = lap k M
  | 0, a, b, M, _, hb => absurd hb (by omega)
  | k + 1, a, b, M, hab, hb => by
    have hge1 : ∀ (a b : Nat) (M : Nat → Nat → Bool), 1 ≤ a → a < b → b < k + 1 →
        lap (k + 1) (rows (swp a b) M) = lap (k + 1) M := by
      intro a b M ha hab hb
      show sx (k + 1) (fun j => rows (swp a b) M 0 j && lap k (minor j (rows (swp a b) M))) =
        sx (k + 1) (fun j => M 0 j && lap k (minor j M))
      refine sx_congr fun j _ => ?_
      have h0 : rows (swp a b) M 0 j = M 0 j := by
        show M (swp a b 0) j = M 0 j
        unfold swp
        rw [ite_neg' (by omega), ite_neg' (by omega)]
      have hm : minor j (rows (swp a b) M) = rows (swp (a - 1) (b - 1)) (minor j M) := by
        funext i c
        simp only [minor_eq, rows]
        rw [swp_minor a b i ha hab]
      rw [h0, hm, lap_swap k (a - 1) (b - 1) (minor j M) (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      by_cases hb1 : b = 1
      · subst hb1
        exact lap_swap01 k' M
      · have hconj : rows (swp 0 b) M = rows (swp 1 b) (rows (swp 0 1) (rows (swp 1 b) M)) := by
          funext r c
          show M (swp 0 b r) c = M (swp 1 b (swp 0 1 (swp 1 b r))) c
          have : swp 1 b (swp 0 1 (swp 1 b r)) = swp 0 b r := by
            unfold swp
            (repeat' split) <;> omega
          rw [this]
        rw [hconj, hge1 1 b _ (by omega) (by omega) hb, lap_swap01 k', hge1 1 b M (by omega) (by omega) hb]
    · exact hge1 a b M ha hab hb

/-- **`lap` is unchanged by adding row 0 to row `i ≥ 1`** -/
theorem lap_add : ∀ (k i : Nat) (M : Nat → Nat → Bool), 1 ≤ i → i < k → lap k (addTo i M) = lap k M
  | 0, i, M, _, hi => absurd hi (by omega)
  | k + 1, i, M, h1, hi => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hi1 : i = 1
    · subst hi1
      exact lap_add01 k' M
    · have hconj : addTo i M = rows (swp 1 i) (addTo 1 (rows (swp 1 i) M)) := by
        funext r c
        simp only [addTo, rows]
        have e0 : swp 1 i 0 = 0 := by unfold swp; rw [ite_neg' (by omega), ite_neg' (by omega)]
        have e1 : swp 1 i 1 = i := by unfold swp; rw [ite_pos' rfl]
        have e2 : swp 1 i (swp 1 i r) = r := by unfold swp; (repeat' split) <;> omega
        have e3 : (swp 1 i r = 1) = (r = i) := by
          unfold swp
          (repeat' split) <;> simp <;> omega
        rw [e0, e1, e2]
        simp only [e3]
      rw [hconj, lap_swap _ 1 i _ (by omega) hi, lap_add01 k', lap_swap _ 1 i _ (by omega) hi]

/-! ## The elimination step -/

/-- a matrix with first column zero has `lap = 0` -/
theorem lap_zero_col : ∀ (k : Nat) (M : Nat → Nat → Bool), 0 < k → (∀ i, i < k → M i 0 = false) → lap k M = false
  | 0, _, h, _ => absurd h (by omega)
  | k + 1, M, _, hM => by
    show sx (k + 1) (fun j => M 0 j && lap k (minor j M)) = false
    rw [← sx_false (k + 1)]
    refine sx_congr fun j hj => ?_
    by_cases hj0 : j = 0
    · subst hj0
      rw [hM 0 (by omega)]
      rfl
    · have hk : 0 < k := by omega
      have : lap k (minor j M) = false := lap_zero_col k _ hk (fun i hi => by
        rw [minor_eq, skip_lt (by omega : 0 < j)]
        exact hM (i + 1) (by omega))
      rw [this]
      simp

theorem lap_congr : ∀ (k : Nat) (M M' : Nat → Nat → Bool), (∀ i, i < k → ∀ c, c < k → M i c = M' i c) → lap k M = lap k M'
  | 0, _, _, _ => rfl
  | k + 1, M, M', h => by
    show sx (k + 1) (fun j => M 0 j && lap k (minor j M)) = sx (k + 1) (fun j => M' 0 j && lap k (minor j M'))
    refine sx_congr fun j hj => ?_
    rw [h 0 (by omega) j hj, lap_congr k (minor j M) (minor j M') (fun i hi c hc => by
      rw [minor_eq, minor_eq]
      exact h (i + 1) (by omega) (skip j c) (by unfold skip; split <;> omega))]

/-- add row 0 to row `r` where `M r 0 = 1` -/
def stepRow (r : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun r' c => if r' = r then xor (M r c) (M r 0 && M 0 c) else M r' c

theorem lap_stepRow (k r : Nat) (N : Nat → Nat → Bool) (h1 : 1 ≤ r) (hr : r < k) : lap k (stepRow r N) = lap k N := by
  cases hN : N r 0
  · have : stepRow r N = N := by
      funext r' c
      simp only [stepRow, hN]
      by_cases h : r' = r
      · subst h; simp
      · simp [h]
    rw [this]
  · have : stepRow r N = addTo r N := by
      funext r' c
      simp only [stepRow, addTo, hN]
      simp
    rw [this]
    exact lap_add k r N h1 hr

/-- the rows `1 … m` of `M` after `stepRow` -/
def elim (M : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0 => M
  | m + 1 => stepRow (m + 1) (elim M m)

theorem elim_closed (M : Nat → Nat → Bool) : ∀ (m r c : Nat),
    elim M m r c = if 1 ≤ r ∧ r ≤ m then xor (M r c) (M r 0 && M 0 c) else M r c
  | 0, r, c => by
    show M r c = _
    rw [ite_neg' (by omega)]
  | m + 1, r, c => by
    show stepRow (m + 1) (elim M m) r c = _
    unfold stepRow
    have e1 : elim M m (m + 1) c = M (m + 1) c := by rw [elim_closed]; exact ite_neg' (by omega)
    have e2 : elim M m (m + 1) 0 = M (m + 1) 0 := by rw [elim_closed]; exact ite_neg' (by omega)
    have e3 : elim M m 0 c = M 0 c := by rw [elim_closed]; exact ite_neg' (by omega)
    rw [e1, e2, e3]
    by_cases h : r = m + 1
    · subst h
      rw [ite_pos' rfl, ite_pos' (by omega)]
    · rw [ite_neg' h, elim_closed M m r c]
      by_cases h2 : 1 ≤ r ∧ r ≤ m
      · rw [ite_pos' h2, ite_pos' (by omega)]
      · rw [ite_neg' h2, ite_neg' (by omega)]

theorem lap_elim (k : Nat) (M : Nat → Nat → Bool) : ∀ m, m ≤ k → lap (k + 1) (elim M m) = lap (k + 1) M
  | 0, _ => rfl
  | m + 1, hm => by
    show lap (k + 1) (stepRow (m + 1) (elim M m)) = _
    rw [lap_stepRow (k + 1) (m + 1) _ (by omega) (by omega)]
    exact lap_elim k M m (by omega)

/-- **the elimination step at a pivot in row 0**: `lap (k+1) M = lap k (schur 0 M)` -/
theorem lap_pivot0 (k : Nat) (M : Nat → Nat → Bool) (h : M 0 0 = true) : lap (k + 1) M = lap k (schur 0 M) := by
  rw [← lap_elim k M k (Nat.le_refl k)]
  have c00 : elim M k 0 0 = true := by
    rw [elim_closed, ite_neg' (by omega)]
    exact h
  have hcol : ∀ i, i < k → elim M k (i + 1) 0 = false := by
    intro i hi
    rw [elim_closed, ite_pos' ⟨by omega, by omega⟩, h]
    simp
  show xs (List.range (k + 1)) (fun j => elim M k 0 j && lap k (minor j (elim M k))) = _
  rw [xs_range_succ]
  have tail : xs (List.range k) (fun j => elim M k 0 (j + 1) && lap k (minor (j + 1) (elim M k))) = false := by
    rw [← xs_false (List.range k)]
    refine xs_congr fun j hj => ?_
    have hj' := List.mem_range.mp hj
    have : lap k (minor (j + 1) (elim M k)) = false := lap_zero_col k _ (by omega) (fun i hi => by
      rw [minor_eq, skip_lt (by omega : 0 < j + 1)]
      exact hcol i hi)
    rw [this]
    simp
  rw [tail, c00]
  simp only [Bool.true_and, Bool.xor_false]
  refine lap_congr k _ _ fun i hi c hc => ?_
  rw [minor_eq, skip_ge (by omega : 0 ≤ c), elim_closed, ite_pos' ⟨by omega, by omega⟩]
  have hr : rho 0 i = i + 1 := by unfold rho; rw [ite_neg' (by omega)]
  unfold schur
  rw [hr]

/-- **the elimination step**: at a pivot `p`, `lap (k+1) M = lap k (schur p M)` -/
theorem lap_pivot (k p : Nat) (M : Nat → Nat → Bool) (hp : p < k + 1) (h : M p 0 = true) :
    lap (k + 1) M = lap k (schur p M) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact lap_pivot0 k M h
  · have hs : rows (swp 0 p) M 0 0 = true := by
      show M (swp 0 p 0) 0 = true
      unfold swp
      rw [ite_pos' rfl]
      exact h
    have hsch : schur 0 (rows (swp 0 p) M) = schur p M := by
      funext i c
      unfold schur rows
      have e1 : swp 0 p (rho 0 i) = rho p i := by
        unfold rho swp
        (repeat' split) <;> omega
      have e2 : swp 0 p 0 = p := by unfold swp; rw [ite_pos' rfl]
      rw [e1, e2]
    rw [← lap_swap (k + 1) 0 p M (by omega) hp, lap_pivot0 k _ hs, hsch]

/-- **`detF` is the Laplace determinant at every size** -/
theorem detF_eq_lap : ∀ (k : Nat) (M : Nat → Nat → Bool), detF k M = lap k M
  | 0, _ => rfl
  | k + 1, M => by
    rcases hpv : pivot (k + 1) M with _ | p
    · simp only [detF, hpv]
      have h0 := pivot_none hpv
      exact (lap_zero_col (k + 1) M (by omega) h0).symm
    · simp only [detF, hpv]
      obtain ⟨hp, hM⟩ := pivot_some hpv
      rw [detF_eq_lap k, lap_pivot k p M hp hM]

/-- **`ker M = 0 ⟺ lap M = 1`**, with the Laplace expansion along the first row, at every `k` -/
theorem det_iff_lap (k : Nat) (M : Nat → Nat → Bool) : Ker0 k M ↔ lap k M = true := by
  rw [← detF_eq_lap]
  exact det_iff k M

/-- **(108) with the Laplace determinant**: `law108_det` with `lap` in place of `detF` -/
theorem law108_lap {x : QiTwist} (h : QiCited x) {f v : Int} (theorem1 : ¬ x.Lzero → 2 * v = 2 * f + x.v2Sha) {k : Nat}
    {L : Nat → Nat → Bool} {s : Nat → Bool} (hL : ∀ i < k, xs (List.range k) (L i) = false)
    (lemma10 : x.sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool),
      (∀ i < k, xor (mv k (addDiag L s) y i) (c && s i) = false) →
        (c = false ∧ ∀ i < k, y i = false) ∨ (c = true ∧ ∀ i < k, y i = true)) :
    (lap k (addDiag L s) = true → ¬ x.Lzero ∧ v = f) ∧
      (¬ x.Lzero → (v = f ↔ lap k (addDiag L s) = true)) := by
  have := law108_det h theorem1 hL lemma10
  rw [detF_eq_lap] at this
  exact this

/-! ## Mutants -/

/-- the expansion with `or` in place of the sum over `𝔽₂` -/
def lapOr : Nat → (Nat → Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, M => (List.range (k + 1)).any fun j => M 0 j && lapOr k (minor j M)

/-- the minor that always drops column 0 -/
def minorBad (M : Nat → Nat → Bool) : Nat → Nat → Bool := fun i c => M (i + 1) (c + 1)

/-- the expansion with the column of the minor not shifted -/
def lapBad : Nat → (Nat → Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, M => xs (List.range (k + 1)) fun j => M 0 j && lapBad k (minorBad M)

/-- the Schur complement that drops row 0, whatever the pivot row -/
def schurNoSwap (p : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun i j => xor (M (i + 1) (j + 1)) (M (i + 1) 0 && M p (j + 1))

/-- with `or` for the sum, the all-ones matrix has expansion 1 and determinant 0 -/
theorem mutant_or : detF 2 ones2 = false ∧ lapOr 2 ones2 = true := ⟨by decide, by decide⟩

/-- with the column not shifted, `[[0, 1], [1, 0]]` has expansion 0 and determinant 1 -/
theorem mutant_unshifted : detF 2 swap2 = true ∧ lapBad 2 swap2 = false := ⟨by decide, by decide⟩

/-- the step with the pivot in row 1 and the Schur complement that keeps row 0 out of the pivot swap: `lap 2 swap2 = 1`
but the complement has expansion 0 -/
theorem mutant_no_swap : lap 2 swap2 = true ∧ lap 1 (schurNoSwap 1 swap2) = false := ⟨by decide, by decide⟩

end ThetaLaws.TwoAdic.Laws108Lap

#print axioms ThetaLaws.TwoAdic.Laws108Lap.lap_succ2
#print axioms ThetaLaws.TwoAdic.Laws108Lap.lap_swap
#print axioms ThetaLaws.TwoAdic.Laws108Lap.lap_add
#print axioms ThetaLaws.TwoAdic.Laws108Lap.lap_pivot
#print axioms ThetaLaws.TwoAdic.Laws108Lap.detF_eq_lap
#print axioms ThetaLaws.TwoAdic.Laws108Lap.det_iff_lap
#print axioms ThetaLaws.TwoAdic.Laws108Lap.law108_lap
#print axioms ThetaLaws.TwoAdic.Laws108Lap.mutant_or
#print axioms ThetaLaws.TwoAdic.Laws108Lap.mutant_unshifted
#print axioms ThetaLaws.TwoAdic.Laws108Lap.mutant_no_swap
