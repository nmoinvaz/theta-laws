import ThetaLaws.TwoAdic.Laws108

/-!
# (108) and (109): the kernel as `det = 1` and `rank = k − 1`

`proofs/two-adic.md`, Section 5, the linear algebra after Lemma 10. `Laws108.lean` ends at kernel statements:
`ker (L + diag s) = 0` for (108) and `ker L = {0, 𝟏}` for (109). Here the determinant and the rank over `𝔽₂` are
defined by Gaussian elimination, on matrices `Nat → Nat → Bool` read at indices below the size, and the readings are
proved at every `k`.

* `schur p M` is the Schur complement of `M` at the pivot `M p 0 = 1`: the rows other than `p`, the first column
  dropped, `row_i + M i 0 · row_p`. `pivot r M` is the first row `p < r` with `M p 0 = 1`.
* `detF 0 M = 1`; `detF (k+1) M = detF k (schur p M)` when a pivot `p` exists and `0` when column 0 is zero. Over `𝔽₂`
  this is the determinant, the product of the pivots, with no sign.
* `rankR r c M` counts the pivots: `rankR r 0 M = 0`, `rankR r (c+1) M = 1 + rankR (r-1) c (schur p M)` at a pivot and
  `rankR r c (M with column 0 dropped)` without one.
* `ker_schur`: the kernel of `M` is the kernel of `schur p M` with the first coordinate `x₀ = Σ M p (j+1) x_{j+1}`.
* `det_iff`: `ker M = 0 ⟺ detF k M = 1`, at every `k`.
* `count_ker`: the number of `x ∈ 𝔽₂^c` with `Mx = 0` is `2^(c − rankR r c M)`, and `rankR r c M ≤ c`.
* `rank_of_ker`: if `ker L = {0, 𝟏}` then `rankR k k L = k − 1`; `ker_of_rank` is the converse for `L` with zero row
  sums. `law108_det` and `law109_rank` restate `law108` and `law109` with `detF` and `rankR`.

`detF_eq_lap` checks `detF` against the Laplace expansion along the first row at every matrix of size `≤ 3`; that it holds
at every size is proved in `Laws108Lap.lean` (`Laws108Lap.detF_eq_lap`, `Laws108Lap.det_iff_lap`). The `mutant_*` theorems
show that the step fails without the pivot search, without the correction `M i 0 · row_p`, and with the number of nonzero
rows for the rank.
-/

namespace ThetaLaws.TwoAdic.Laws108Det

open ThetaLaws.TwoAdic.Laws108

/-! ## Vectors and sums -/

/-- `b` followed by `y` -/
def cons (b : Bool) (y : Nat → Bool) : Nat → Bool
  | 0 => b
  | j + 1 => y j

theorem xs_map {α β : Type} (l : List α) (g : α → β) (f : β → Bool) : xs (l.map g) f = xs l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, xs, ih]

theorem xs_range_succ (f : Nat → Bool) (c : Nat) :
    xs (List.range (c + 1)) f = xor (f 0) (xs (List.range c) fun j => f (j + 1)) := by
  rw [List.range_succ_eq_map]
  simp only [xs]
  rw [xs_map]

theorem xs_and_left {α : Type} (l : List α) (f : α → Bool) (c : Bool) : xs l (fun a => c && f a) = (c && xs l f) := by
  rw [xs_congr (g := fun a => f a && c) (fun a _ => Bool.and_comm _ _), xs_and_right, Bool.and_comm]

/-- the drop of the first column -/
def tl (M : Nat → Nat → Bool) : Nat → Nat → Bool := fun a b => M a (b + 1)

theorem mv_succ (c : Nat) (M : Nat → Nat → Bool) (x : Nat → Bool) (i : Nat) :
    mv (c + 1) M x i = xor (M i 0 && x 0) (mv c (tl M) (fun j => x (j + 1)) i) := by
  unfold mv
  rw [xs_range_succ]
  rfl

/-! ## Elimination -/

/-- the first row `p < r` with `M p 0 = 1` -/
def pivot (r : Nat) (M : Nat → Nat → Bool) : Option Nat := (List.range r).find? fun i => M i 0

theorem pivot_some {r : Nat} {M : Nat → Nat → Bool} {p : Nat} (h : pivot r M = some p) : p < r ∧ M p 0 = true :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

theorem pivot_none {r : Nat} {M : Nat → Nat → Bool} (h : pivot r M = none) : ∀ i < r, M i 0 = false := by
  intro i hi
  have := List.find?_eq_none.mp h i (List.mem_range.mpr hi)
  simpa using this

/-- the rows other than `p`, in order -/
def rho (p i : Nat) : Nat := if i + 1 = p then 0 else i + 1

/-- the Schur complement at the pivot row `p`: `row_i + M i 0 · row_p`, first column dropped -/
def schur (p : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun i j => xor (M (rho p i) (j + 1)) (M (rho p i) 0 && M p (j + 1))

theorem rho_lt {p r i : Nat} (hp : p < r) (hi : i < r - 1) : rho p i < r ∧ rho p i ≠ p := by
  unfold rho
  split
  · rename_i h; omega
  · rename_i h; omega

theorem rho_onto {p r i' : Nat} (hp : p < r) (hi : i' < r) (hne : i' ≠ p) : ∃ i, i < r - 1 ∧ rho p i = i' := by
  by_cases h0 : i' = 0
  · subst h0
    refine ⟨p - 1, by omega, ?_⟩
    unfold rho
    split <;> omega
  · refine ⟨i' - 1, by omega, ?_⟩
    unfold rho
    split <;> omega

theorem mv_schur (c p : Nat) (M : Nat → Nat → Bool) (y : Nat → Bool) (i : Nat) :
    mv c (schur p M) y i = xor (mv c (tl M) y (rho p i)) (M (rho p i) 0 && mv c (tl M) y p) := by
  unfold mv schur tl
  have : ∀ j, (xor (M (rho p i) (j + 1)) (M (rho p i) 0 && M p (j + 1)) && y j) =
      xor (M (rho p i) (j + 1) && y j) (M (rho p i) 0 && (M p (j + 1) && y j)) := by
    intro j; cases M (rho p i) (j + 1) <;> cases M (rho p i) 0 <;> cases M p (j + 1) <;> cases y j <;> rfl
  rw [xs_congr (fun j _ => this j), xs_xor, xs_and_left]

/-- `Mx = 0` on the first `r` rows -/
def KerAt (r c : Nat) (M : Nat → Nat → Bool) (x : Nat → Bool) : Prop := ∀ i < r, mv c M x i = false

/-- **the kernel of `M` is that of its Schur complement**, with `x₀ = Σ M p (j+1) x_{j+1}` -/
theorem ker_schur {r c p : Nat} {M : Nat → Nat → Bool} (hp : p < r) (hM : M p 0 = true) (x : Nat → Bool) :
    KerAt r (c + 1) M x ↔ x 0 = mv c (tl M) (fun j => x (j + 1)) p ∧ KerAt (r - 1) c (schur p M) (fun j => x (j + 1)) := by
  unfold KerAt
  constructor
  · intro h
    have hr := h p hp
    rw [mv_succ, hM] at hr
    have hx : x 0 = mv c (tl M) (fun j => x (j + 1)) p := by
      cases h1 : x 0 <;> cases h2 : mv c (tl M) (fun j => x (j + 1)) p <;> simp_all
    refine ⟨hx, fun i hi => ?_⟩
    have := h (rho p i) (rho_lt hp hi).1
    rw [mv_succ] at this
    rw [mv_schur, ← hx, Bool.xor_comm]
    exact this
  · rintro ⟨hx, h⟩ i' hi'
    rw [mv_succ]
    by_cases hip : i' = p
    · subst hip
      rw [hM, ← hx]
      cases x 0 <;> rfl
    · obtain ⟨i, hi, hrho⟩ := rho_onto hp hi' hip
      have := h i hi
      rw [mv_schur, hrho, ← hx, Bool.xor_comm] at this
      exact this

/-- column 0 zero: `x₀` is free and the rest is the kernel of `tl M` -/
theorem ker_zero_col {r c : Nat} {M : Nat → Nat → Bool} (h0 : ∀ i < r, M i 0 = false) (x : Nat → Bool) :
    KerAt r (c + 1) M x ↔ KerAt r c (tl M) (fun j => x (j + 1)) := by
  unfold KerAt
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [mv_succ, h0 i hi]
  simp

/-- the determinant over `𝔽₂`, by elimination on a `k × k` matrix -/
def detF : Nat → (Nat → Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, M => match pivot (k + 1) M with
    | some p => detF k (schur p M)
    | none => false

/-- the rank over `𝔽₂`, by elimination on an `r × c` matrix: the number of pivots -/
def rankR : Nat → Nat → (Nat → Nat → Bool) → Nat
  | _, 0, _ => 0
  | r, c + 1, M => match pivot r M with
    | some p => 1 + rankR (r - 1) c (schur p M)
    | none => rankR r c (tl M)

/-- `ker M = 0` on a `k × k` matrix -/
def Ker0 (k : Nat) (M : Nat → Nat → Bool) : Prop := ∀ y : Nat → Bool, KerAt k k M y → ∀ i < k, y i = false

theorem ker0_iff_laws108 {k : Nat} {M : Nat → Nat → Bool} : Ker0 k M ↔
    ∀ y : Nat → Bool, (∀ i < k, mv k M y i = false) → ∀ i < k, y i = false := Iff.rfl

theorem mv_congr {c : Nat} (M : Nat → Nat → Bool) {x x' : Nat → Bool} (h : ∀ j < c, x j = x' j) (i : Nat) :
    mv c M x i = mv c M x' i := by
  unfold mv
  exact xs_congr fun j hj => by rw [h j (List.mem_range.mp hj)]

theorem mv_zero {c : Nat} (M : Nat → Nat → Bool) {y : Nat → Bool} (hy : ∀ j < c, y j = false) (i : Nat) :
    mv c M y i = false := by
  unfold mv
  rw [xs_congr (g := fun _ => false) (fun j hj => by rw [hy j (List.mem_range.mp hj)]; simp)]
  exact xs_false _

/-- **`ker M = 0 ⟺ det M = 1`** over `𝔽₂`, at every `k` -/
theorem det_iff : ∀ (k : Nat) (M : Nat → Nat → Bool), Ker0 k M ↔ detF k M = true
  | 0, M => ⟨fun _ => rfl, fun _ y _ i hi => absurd hi (by omega)⟩
  | k + 1, M => by
    rcases hpv : pivot (k + 1) M with _ | p
    · simp only [detF, hpv]
      have h0 := pivot_none hpv
      simp only [Bool.false_eq_true, iff_false]
      intro h
      have hk : KerAt (k + 1) (k + 1) M (cons true (fun _ => false)) := (ker_zero_col h0 _).mpr (fun i _ =>
        mv_zero _ (fun j _ => rfl) i)
      exact absurd (h _ hk 0 (by omega)) (by decide)
    · simp only [detF, hpv]
      obtain ⟨hp, hM⟩ := pivot_some hpv
      rw [← det_iff k (schur p M)]
      have hr : k + 1 - 1 = k := by omega
      constructor
      · intro h y hy i hi
        have hk := (ker_schur (c := k) hp hM (cons (mv k (tl M) y p) y)).mpr ⟨rfl, by rw [hr]; exact hy⟩
        exact h _ hk (i + 1) (by omega)
      · intro h x hx i hi
        obtain ⟨hx0, hs⟩ := (ker_schur hp hM x).mp hx
        rw [hr] at hs
        have hy := h _ hs
        cases i with
        | zero => rw [hx0]; exact mv_zero _ (fun j hj => hy j hj) p
        | succ i => exact hy i (by omega)

/-! ## Counting the kernel -/

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- the sum of `f x` over the `2^c` vectors `x` that are zero from `c` on -/
def csumN : Nat → ((Nat → Bool) → Nat) → Nat
  | 0, f => f (fun _ => false)
  | c + 1, f => csumN c (fun y => f (cons false y)) + csumN c (fun y => f (cons true y))

theorem csumN_congr : ∀ (c : Nat) {f g : (Nat → Bool) → Nat}, (∀ x, f x = g x) → csumN c f = csumN c g
  | 0, _, _, h => h _
  | c + 1, _, _, h => by
    simp only [csumN]
    rw [csumN_congr c (fun v => h (cons false v)), csumN_congr c (fun v => h (cons true v))]

theorem csumN_add : ∀ (c : Nat) (f g : (Nat → Bool) → Nat), csumN c (fun x => f x + g x) = csumN c f + csumN c g
  | 0, _, _ => rfl
  | c + 1, f, g => by
    simp only [csumN]
    rw [csumN_add c (fun v => f (cons false v)) (fun v => g (cons false v)),
      csumN_add c (fun v => f (cons true v)) (fun v => g (cons true v))]
    omega

theorem csumN_le : ∀ (c : Nat) {f g : (Nat → Bool) → Nat}, (∀ x, f x ≤ g x) → csumN c f ≤ csumN c g
  | 0, _, _, h => h _
  | c + 1, _, _, h => by
    simp only [csumN]
    have := csumN_le c (fun v => h (cons false v))
    have := csumN_le c (fun v => h (cons true v))
    omega

theorem csumN_zero (c : Nat) : csumN c (fun _ => 0) = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [csumN]; rw [ih]

instance (r c : Nat) (M : Nat → Nat → Bool) (x : Nat → Bool) : Decidable (KerAt r c M x) :=
  inferInstanceAs (Decidable (∀ i, i < r → mv c M x i = false))

/-- the number of `x ∈ 𝔽₂^c` with `Mx = 0` on the first `r` rows -/
def kerCnt (r c : Nat) (M : Nat → Nat → Bool) : Nat := csumN c fun x => if KerAt r c M x then 1 else 0

theorem kerCnt_pivot {r c p : Nat} {M : Nat → Nat → Bool} (hp : p < r) (hM : M p 0 = true) :
    kerCnt r (c + 1) M = kerCnt (r - 1) c (schur p M) := by
  unfold kerCnt
  simp only [csumN]
  rw [← csumN_add]
  refine csumN_congr c fun y => ?_
  have h0 := ker_schur (c := c) hp hM (cons false y)
  have h1 := ker_schur (c := c) hp hM (cons true y)
  simp only [cons] at h0 h1
  by_cases hk : KerAt (r - 1) c (schur p M) y
  · cases hm : mv c (tl M) y p
    · have a := h0.mpr ⟨hm.symm, hk⟩
      have b : ¬ KerAt r (c + 1) M (cons true y) := fun h => by simpa [hm] using (h1.mp h).1
      simp [a, b, hk]
    · have a : ¬ KerAt r (c + 1) M (cons false y) := fun h => by simpa [hm] using (h0.mp h).1
      have b := h1.mpr ⟨hm.symm, hk⟩
      simp [a, b, hk]
  · have a : ¬ KerAt r (c + 1) M (cons false y) := fun h => hk (h0.mp h).2
    have b : ¬ KerAt r (c + 1) M (cons true y) := fun h => hk (h1.mp h).2
    simp [a, b, hk]

theorem kerCnt_zero_col {r c : Nat} {M : Nat → Nat → Bool} (h0 : ∀ i < r, M i 0 = false) :
    kerCnt r (c + 1) M = 2 * kerCnt r c (tl M) := by
  unfold kerCnt
  simp only [csumN]
  have e : ∀ b y, (if KerAt r (c + 1) M (cons b y) then 1 else 0) = (if KerAt r c (tl M) y then 1 else 0) := by
    intro b y
    have := ker_zero_col (c := c) h0 (cons b y)
    simp only [cons] at this
    by_cases hk : KerAt r c (tl M) y
    · simp [this.mpr hk, hk]
    · have : ¬ KerAt r (c + 1) M (cons b y) := fun h => hk (this.mp h)
      simp [this, hk]
  rw [csumN_congr c (fun y => e false y), csumN_congr c (fun y => e true y)]
  omega

/-- **the kernel of an `r × c` matrix over `𝔽₂` has `2^(c − rank)` elements**, and `rank ≤ c` -/
theorem count_ker : ∀ (c r : Nat) (M : Nat → Nat → Bool), kerCnt r c M = 2 ^ (c - rankR r c M) ∧ rankR r c M ≤ c
  | 0, r, M => by
    refine ⟨?_, by simp [rankR]⟩
    simp only [rankR, kerCnt, csumN, Nat.sub_zero, Nat.pow_zero]
    have : KerAt r 0 M (fun _ => false) := fun i _ => rfl
    simp [this]
  | c + 1, r, M => by
    rcases hpv : pivot r M with _ | p
    · have h0 := pivot_none hpv
      have ⟨ih1, ih2⟩ := count_ker c r (tl M)
      simp only [rankR, hpv]
      rw [kerCnt_zero_col h0, ih1]
      refine ⟨?_, by omega⟩
      rw [show c + 1 - rankR r c (tl M) = (c - rankR r c (tl M)) + 1 by omega, Nat.pow_succ]
      omega
    · obtain ⟨hp, hM⟩ := pivot_some hpv
      have ⟨ih1, ih2⟩ := count_ker c (r - 1) (schur p M)
      simp only [rankR, hpv]
      rw [kerCnt_pivot hp hM, ih1]
      refine ⟨?_, by omega⟩
      rw [show c + 1 - (1 + rankR (r - 1) c (schur p M)) = c - rankR (r - 1) c (schur p M) by omega]

/-! ## `ker L = {0, 𝟏}` and the rank -/

/-- `p` holds at every index below `c` -/
def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | c + 1, p => p 0 && allB c (fun j => p (j + 1))

theorem allB_iff : ∀ (c : Nat) (p : Nat → Bool), allB c p = true ↔ ∀ j < c, p j = true
  | 0, p => by simp [allB]
  | c + 1, p => by
    simp only [allB, Bool.and_eq_true]
    rw [allB_iff c]
    constructor
    · rintro ⟨h0, h⟩ j hj
      cases j with
      | zero => exact h0
      | succ j => exact h j (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun j hj => h (j + 1) (by omega)⟩

/-- the vectors that agree with `w` below `c` are one among the `2^c` -/
theorem csumN_point : ∀ (c : Nat) (w : Nat → Bool), csumN c (fun x => b2n (allB c fun j => x j == w j)) = 1
  | 0, w => rfl
  | c + 1, w => by
    simp only [csumN]
    have e : ∀ (b : Bool) (y : Nat → Bool),
        allB (c + 1) (fun j => cons b y j == w j) = ((b == w 0) && allB c (fun j => y j == w (j + 1))) :=
      fun b y => rfl
    have hp := csumN_point c (fun j => w (j + 1))
    cases h : w 0
    · have A : csumN c (fun y => b2n (allB (c + 1) fun j => cons false y j == w j)) = 1 :=
        (csumN_congr c fun y => by rw [e, h]; simp).trans hp
      have B : csumN c (fun y => b2n (allB (c + 1) fun j => cons true y j == w j)) = 0 :=
        (csumN_congr c fun y => by rw [e, h]; simp [b2n]).trans (csumN_zero c)
      omega
    · have A : csumN c (fun y => b2n (allB (c + 1) fun j => cons false y j == w j)) = 0 :=
        (csumN_congr c fun y => by rw [e, h]; simp [b2n]).trans (csumN_zero c)
      have B : csumN c (fun y => b2n (allB (c + 1) fun j => cons true y j == w j)) = 1 :=
        (csumN_congr c fun y => by rw [e, h]; simp).trans hp
      omega

theorem ones_ker {k : Nat} {L : Nat → Nat → Bool} (hL : ∀ i < k, xs (List.range k) (L i) = false) :
    KerAt k k L (fun _ => true) := by
  intro i hi
  have := hL i hi
  unfold mv
  simpa using this

theorem zero_ker {k : Nat} (L : Nat → Nat → Bool) : KerAt k k L (fun _ => false) := fun i _ => mv_zero L (fun _ _ => rfl) i

theorem kerCnt_two {k : Nat} (hk : 1 ≤ k) {L : Nat → Nat → Bool} (hL : ∀ i < k, xs (List.range k) (L i) = false)
    (h : ∀ y : Nat → Bool, KerAt k k L y → (∀ i < k, y i = false) ∨ (∀ i < k, y i = true)) : kerCnt k k L = 2 := by
  unfold kerCnt
  have e : ∀ x : Nat → Bool, (if KerAt k k L x then 1 else 0) =
      b2n (allB k fun j => x j == (fun _ => false) j) + b2n (allB k fun j => x j == (fun _ => true) j) := by
    intro x
    have hz : allB k (fun j => x j == (fun _ => false) j) = true ↔ ∀ j < k, x j = false := by
      rw [allB_iff]; simp
    have ho : allB k (fun j => x j == (fun _ => true) j) = true ↔ ∀ j < k, x j = true := by
      rw [allB_iff]; simp
    by_cases hK : KerAt k k L x
    · rcases h x hK with h0 | h1
      · have a : allB k (fun j => x j == (fun _ => false) j) = true := hz.mpr h0
        have b : allB k (fun j => x j == (fun _ => true) j) = false := by
          cases hb : allB k (fun j => x j == (fun _ => true) j)
          · rfl
          · have := (ho.mp hb) 0 (by omega); have := h0 0 (by omega); simp_all
        rw [a, b]; simp [hK, b2n]
      · have a : allB k (fun j => x j == (fun _ => false) j) = false := by
          cases hb : allB k (fun j => x j == (fun _ => false) j)
          · rfl
          · have := (hz.mp hb) 0 (by omega); have := h1 0 (by omega); simp_all
        have b : allB k (fun j => x j == (fun _ => true) j) = true := ho.mpr h1
        rw [a, b]; simp [hK, b2n]
    · have a : allB k (fun j => x j == (fun _ => false) j) = false := by
        cases hb : allB k (fun j => x j == (fun _ => false) j)
        · rfl
        · exact absurd (fun i hi => by
            rw [mv_congr L (x' := fun _ => false) (fun j hj => (hz.mp hb) j hj)]
            exact zero_ker L i hi) hK
      have b : allB k (fun j => x j == (fun _ => true) j) = false := by
        cases hb : allB k (fun j => x j == (fun _ => true) j)
        · rfl
        · exact absurd (fun i hi => by
            rw [mv_congr L (x' := fun _ => true) (fun j hj => (ho.mp hb) j hj)]
            exact ones_ker hL i hi) hK
      rw [a, b]; simp [hK, b2n]
  rw [csumN_congr k e, csumN_add, csumN_point k (fun _ => false), csumN_point k (fun _ => true)]

/-- **(109): `ker L = {0, 𝟏}` gives `rank L = k − 1`**, for `L` with zero row sums -/
theorem rank_of_ker {k : Nat} (hk : 1 ≤ k) {L : Nat → Nat → Bool} (hL : ∀ i < k, xs (List.range k) (L i) = false)
    (h : ∀ y : Nat → Bool, KerAt k k L y → (∀ i < k, y i = false) ∨ (∀ i < k, y i = true)) :
    rankR k k L = k - 1 := by
  have ⟨h1, h2⟩ := count_ker k k L
  rw [kerCnt_two hk hL h] at h1
  have : 2 ^ 1 = 2 ^ (k - rankR k k L) := by rw [← h1]
  have := (Nat.pow_right_inj (by decide : 1 < 2)).mp this
  omega

theorem count_le {z o y : Bool} {K : Prop} [Decidable K] (h1 : z = true → K) (h2 : o = true → K) (h3 : y = true → K)
    (e1 : ¬(z = true ∧ o = true)) (e2 : ¬(z = true ∧ y = true)) (e3 : ¬(o = true ∧ y = true)) :
    b2n z + b2n o + b2n y ≤ (if K then 1 else 0) := by
  cases z <;> cases o <;> cases y <;> by_cases K <;> simp_all [b2n]

/-- **the converse**: `rank L = k − 1` gives `ker L = {0, 𝟏}`, for `L` with zero row sums -/
theorem ker_of_rank {k : Nat} (hk : 1 ≤ k) {L : Nat → Nat → Bool} (hL : ∀ i < k, xs (List.range k) (L i) = false)
    (hr : rankR k k L = k - 1) (y : Nat → Bool) (hy : KerAt k k L y) :
    (∀ i < k, y i = false) ∨ (∀ i < k, y i = true) := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨a, ha, hya⟩ : ∃ a, a < k ∧ y a ≠ false := by
    refine Classical.byContradiction fun h' => hn (Or.inl fun i hi => ?_)
    exact Classical.byContradiction fun hh => h' ⟨i, hi, hh⟩
  obtain ⟨b, hb, hyb⟩ : ∃ b, b < k ∧ y b ≠ true := by
    refine Classical.byContradiction fun h' => hn (Or.inr fun i hi => ?_)
    exact Classical.byContradiction fun hh => h' ⟨i, hi, hh⟩
  have hc := (count_ker k k L).1
  rw [hr, show k - (k - 1) = 1 by omega] at hc
  have hle : csumN k (fun x => b2n (allB k fun j => x j == (fun _ => false) j) +
        b2n (allB k fun j => x j == (fun _ => true) j) + b2n (allB k fun j => x j == y j)) ≤ kerCnt k k L := by
    refine csumN_le k fun x => count_le (K := KerAt k k L x) ?_ ?_ ?_ ?_ ?_ ?_
    · intro hz
      have := (allB_iff _ _).mp hz
      exact fun i hi => by
        rw [mv_congr L (x' := fun _ => false) (fun j hj => by simpa using this j hj)]
        exact zero_ker L i hi
    · intro hz
      have := (allB_iff _ _).mp hz
      exact fun i hi => by
        rw [mv_congr L (x' := fun _ => true) (fun j hj => by simpa using this j hj)]
        exact ones_ker hL i hi
    · intro hz
      have := (allB_iff _ _).mp hz
      exact fun i hi => by
        rw [mv_congr L (x' := y) (fun j hj => by simpa using this j hj)]
        exact hy i hi
    · rintro ⟨hz, ho⟩
      have h1 := (allB_iff _ _).mp hz 0 (by omega)
      have h2 := (allB_iff _ _).mp ho 0 (by omega)
      simp at h1 h2
      rw [h1] at h2
      exact absurd h2 (by decide)
    · rintro ⟨hz, ho⟩
      have := (allB_iff _ _).mp hz a ha
      have h2 := (allB_iff _ _).mp ho a ha
      simp at this h2
      exact hya (h2.symm.trans this)
    · rintro ⟨hz, ho⟩
      have := (allB_iff _ _).mp hz b hb
      have h2 := (allB_iff _ _).mp ho b hb
      simp at this h2
      exact hyb (h2.symm.trans this)
  rw [csumN_add, csumN_add, csumN_point k (fun _ => false), csumN_point k (fun _ => true), csumN_point k y, hc] at hle
  omega

/-! ## The laws -/

/-- **(108), `u = 1 ± i`, and (109) at `u = i`, with `det = 1`**: `law108` with the kernel statement read as the
determinant of `L + diag s` -/
theorem law108_det {x : QiTwist} (h : QiCited x) {f v : Int} (theorem1 : ¬ x.Lzero → 2 * v = 2 * f + x.v2Sha) {k : Nat}
    {L : Nat → Nat → Bool} {s : Nat → Bool} (hL : ∀ i < k, xs (List.range k) (L i) = false)
    (lemma10 : x.sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool),
      (∀ i < k, xor (mv k (addDiag L s) y i) (c && s i) = false) →
        (c = false ∧ ∀ i < k, y i = false) ∨ (c = true ∧ ∀ i < k, y i = true)) :
    (detF k (addDiag L s) = true → ¬ x.Lzero ∧ v = f) ∧
      (¬ x.Lzero → (v = f ↔ detF k (addDiag L s) = true)) := by
  have h108 := law108 h theorem1 hL lemma10
  have hd := det_iff k (addDiag L s)
  exact ⟨fun hdet => h108.1 (hd.mpr hdet), fun hz => (h108.2 hz).trans hd⟩

/-- **(109) at `u = 1`, `k₅` odd, with `rank = k − 1`**: `law109` with the kernel statement read as the rank of `L` -/
theorem law109_rank {x : QiTwist} (h : QiCited x) {f v : Int} (theorem1 : ¬ x.Lzero → 2 * v = 2 * f + x.v2Sha) {k : Nat}
    {L : Nat → Nat → Bool} {m : Nat → Bool} (hsym : ∀ i < k, ∀ j < k, L i j = L j i)
    (hL : ∀ i < k, xs (List.range k) (L i) = false) (hm : xs (List.range k) m = true)
    (lemma10 : x.sigma = 1 ↔ ∀ (y : Nat → Bool) (c : Bool), (∀ i < k, xor (mv k L y i) (c && m i) = false) →
      c = false ∧ ((∀ i < k, y i = false) ∨ (∀ i < k, y i = true))) :
    (rankR k k L = k - 1 → ¬ x.Lzero ∧ v = f) ∧ (¬ x.Lzero → (v = f ↔ rankR k k L = k - 1)) := by
  have hk : 1 ≤ k := by
    cases k with
    | zero => exact absurd hm (by simp [xs])
    | succ k => omega
  have h109 := law109 h theorem1 hsym hL hm lemma10
  have hiff : (∀ y : Nat → Bool, (∀ i < k, mv k L y i = false) → (∀ i < k, y i = false) ∨ (∀ i < k, y i = true)) ↔
      rankR k k L = k - 1 :=
    ⟨rank_of_ker hk hL, fun hr y hy => ker_of_rank hk hL hr y hy⟩
  exact ⟨fun hr => h109.1 (hiff.mpr hr), fun hz => (h109.2 hz).trans hiff⟩

/-! ## The Laplace expansion at small sizes -/

/-- the minor that drops row 0 and column `j` -/
def minor (j : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool := fun i j' => M (i + 1) (if j' < j then j' else j' + 1)

/-- the Laplace expansion along the first row -/
def lap : Nat → (Nat → Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, M => xs (List.range (k + 1)) fun j => M 0 j && lap k (minor j M)

/-- the `k × k` matrix whose entry `(i, j)` is bit `ik + j` of `n` -/
def mat (k n : Nat) : Nat → Nat → Bool := fun i j => n.testBit (i * k + j)

/-- `detF` is the Laplace determinant at every matrix of size 1, 2 and 3 -/
theorem detF_eq_lap : (∀ n < 2, detF 1 (mat 1 n) = lap 1 (mat 1 n)) ∧ (∀ n < 16, detF 2 (mat 2 n) = lap 2 (mat 2 n)) ∧
    (∀ n < 512, detF 3 (mat 3 n) = lap 3 (mat 3 n)) := by
  refine ⟨by decide, by decide, by decide +kernel⟩

/-! ## Mutants -/

/-- the swap: `[[0, 1], [1, 0]]` is invertible, with its pivot in row 1 -/
def swap2 : Nat → Nat → Bool := fun i j => decide (i ≠ j)

/-- all ones: `ker = {0, 𝟏}` -/
def ones2 : Nat → Nat → Bool := fun _ _ => true

/-- elimination that always takes row 0 as the pivot -/
def detNoPivot : Nat → (Nat → Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, M => if M 0 0 then detNoPivot k (schur 0 M) else false

/-- the Schur complement without the correction `M i 0 · row_p` -/
def schurNC (p : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool := fun i j => M (rho p i) (j + 1)

/-- elimination without the correction -/
def detNC : Nat → (Nat → Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, M => match pivot (k + 1) M with
    | some p => detNC k (schurNC p M)
    | none => false

/-- the number of nonzero rows of a `k × k` matrix, in place of the rank -/
def nzRows (k : Nat) (M : Nat → Nat → Bool) : Nat := ((List.range k).filter fun i => (List.range k).any fun j => M i j).length

/-- without the pivot search the determinant of `[[0, 1], [1, 0]]` is 0, though its kernel is 0 -/
theorem mutant_no_pivot : Ker0 2 swap2 ∧ detF 2 swap2 = true ∧ detNoPivot 2 swap2 = false :=
  ⟨(det_iff 2 swap2).mpr (by decide), by decide, by decide⟩

/-- without the correction the determinant of the all-ones matrix is 1, though `𝟏` is in its kernel -/
theorem mutant_no_correction : ¬ Ker0 2 ones2 ∧ detF 2 ones2 = false ∧ detNC 2 ones2 = true :=
  ⟨fun h => absurd ((det_iff 2 ones2).mp h) (by decide), by decide, by decide⟩

/-- the all-ones matrix has `ker = {0, 𝟏}` and rank 1, and its two nonzero rows give `2^(2 - 2) = 1`, not 2 -/
theorem mutant_nonzero_rows : kerCnt 2 2 ones2 = 2 ∧ rankR 2 2 ones2 = 1 ∧ nzRows 2 ones2 = 2 ∧
    kerCnt 2 2 ones2 ≠ 2 ^ (2 - nzRows 2 ones2) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · have := (count_ker 2 2 ones2).1
    rw [show rankR 2 2 ones2 = 1 by decide] at this
    exact this
  · have := (count_ker 2 2 ones2).1
    rw [show rankR 2 2 ones2 = 1 by decide] at this
    rw [this, show nzRows 2 ones2 = 2 by decide]
    decide

/-- the rank is `k − 1` where `ker = {0, 𝟏}` only with zero row sums: `[[1, 0], [0, 0]]` has kernel `{0, e₂}`,
not `{0, 𝟏}`, and rank 1 = `k − 1` -/
theorem mutant_row_sums : rankR 2 2 (fun i j => decide (i = 0 ∧ j = 0)) = 1 ∧
    ¬ ∀ y : Nat → Bool, KerAt 2 2 (fun i j => decide (i = 0 ∧ j = 0)) y → (∀ i < 2, y i = false) ∨ (∀ i < 2, y i = true) := by
  refine ⟨by decide, fun h => ?_⟩
  have := h (fun j => decide (j = 1)) (fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide)
  rcases this with h0 | h1
  · exact absurd (h0 1 (by omega)) (by decide)
  · exact absurd (h1 0 (by omega)) (by decide)

end ThetaLaws.TwoAdic.Laws108Det

#print axioms ThetaLaws.TwoAdic.Laws108Det.det_iff
#print axioms ThetaLaws.TwoAdic.Laws108Det.count_ker
#print axioms ThetaLaws.TwoAdic.Laws108Det.rank_of_ker
#print axioms ThetaLaws.TwoAdic.Laws108Det.ker_of_rank
#print axioms ThetaLaws.TwoAdic.Laws108Det.law108_det
#print axioms ThetaLaws.TwoAdic.Laws108Det.law109_rank
#print axioms ThetaLaws.TwoAdic.Laws108Det.detF_eq_lap
#print axioms ThetaLaws.TwoAdic.Laws108Det.mutant_no_pivot
#print axioms ThetaLaws.TwoAdic.Laws108Det.mutant_no_correction
#print axioms ThetaLaws.TwoAdic.Laws108Det.mutant_nonzero_rows
#print axioms ThetaLaws.TwoAdic.Laws108Det.mutant_row_sums
