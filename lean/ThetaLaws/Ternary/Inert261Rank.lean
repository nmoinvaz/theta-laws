import ThetaLaws.Ternary.Inert261Dim

/-!
# Law (261): rank-nullity and `dim ker B = (a - v) + dim rad_N(C)`

`inert-261.md`, claim 5 of the Statement and the Lean paragraph. For `Φ : 𝔽₂^{a×k}` the row space of `Φ` is
`{Φᵀ α}`, the span of the vectors `φ(a_j)` of the page, and `v = rank Φ` is its dimension: `2^v` is the number of its
elements (`rowSize`, `rank := log₂ rowSize`). `rank_nullity` proves `#ker Φᵀ · #(row space) = 2^a` for every `a, k` and
every `Φ`: the sizes of the fibers of `α ↦ Φᵀ α` sum to `2^a`, a fiber over a point of the image is a translate of
`ker Φᵀ`, and a fiber over any other point is empty. Since `#ker Φᵀ = 2^{e₁}` (`Inert261Dim`), `e₁ = a - v`
(`kerT_eq`), and `dim_ker_B` gives `#ker B = 2^{(a - v) + e₂}` with `#rad_N(C) = 2^{e₂}`, so
`dim ker B = (a - v) + dim rad_N(C)` at every size, for every `C`. `rank_le` is `v ≤ a`.

The `mutant_*` theorems show that the identity fails with `k - v` for `a - v`, with the number of nonzero rows for the
rank, and with `2^a` for the size of the row space, at matrices with a repeated row or one row.
-/

namespace ThetaLaws.Ternary.Inert261Rank

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert261Dim

/-- the Boolean test that `p` holds at some vector -/
def anyV : (n : Nat) → (Vec n → Bool) → Bool
  | 0, p => p (zero 0)
  | n + 1, p => (anyV n (fun v => p (cons false v)) || anyV n (fun v => p (cons true v)))

theorem anyV_iff : ∀ (n : Nat) (p : Vec n → Bool), anyV n p = true ↔ ∃ x, p x = true
  | 0, p => by
    simp only [anyV]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨x, hx⟩ => by rw [vec_zero_eq (x := zero 0) (y := x)]; exact hx⟩
  | n + 1, p => by
    simp only [anyV, Bool.or_eq_true]
    rw [anyV_iff n, anyV_iff n]
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · exact ⟨cons false x, hx⟩
      · exact ⟨cons true x, hx⟩
    · rintro ⟨x, hx⟩
      rw [← cons_eta x] at hx
      cases h : x 0
      · rw [h] at hx; exact Or.inl ⟨_, hx⟩
      · rw [h] at hx; exact Or.inr ⟨_, hx⟩

/-- `z` is in the row space of `Φ`: `z = Φᵀ α` for some `α` -/
def inRow {a k : Nat} (Φ : Mat a k) (z : Vec k) : Bool := anyV a fun α => isZ k (vadd (tmulv Φ α) z)

/-- the number of elements of the row space of `Φ` -/
def rowSize {a k : Nat} (Φ : Mat a k) : Nat := cnt k (inRow Φ)

/-- the rank of `Φ`: the dimension of its row space, `2^rank = rowSize` -/
def rank {a k : Nat} (Φ : Mat a k) : Nat := Nat.log2 (rowSize Φ)

theorem vadd_eq_zero {n : Nat} {u z : Vec n} (h : vadd u z = zero n) : u = z := by
  have : vadd (vadd u z) z = u := by rw [vadd_assoc, vadd_self, vadd_zero]
  rw [← this, h, zero_vadd]

theorem inRow_iff {a k : Nat} (Φ : Mat a k) (z : Vec k) : inRow Φ z = true ↔ ∃ α, tmulv Φ α = z := by
  unfold inRow
  rw [anyV_iff]
  refine exists_congr fun α => ?_
  rw [isZ_iff]
  exact ⟨vadd_eq_zero, fun h => by rw [h]; exact vadd_self z⟩

/-- the sum of the indicator of a point is 1 -/
theorem csum_point : ∀ (n : Nat) (x : Vec n), csum n (fun z => b2n (isZ n (vadd z x))) = 1
  | 0, x => rfl
  | n + 1, x => by
    simp only [csum]
    have e : ∀ (b : Bool) (v : Vec n),
        isZ (n + 1) (vadd (cons b v) x) = (!(b ^^ x 0) && isZ n (vadd v (tail x))) := by
      intro b v
      have : vadd (cons b v) x = cons (b ^^ x 0) (vadd v (tail x)) := by
        funext i
        rcases fin_cases i with rfl | ⟨i, rfl⟩ <;> rfl
      rw [this]
      rfl
    have hp := csum_point n (tail x)
    cases h : x 0
    · have A : csum n (fun v => b2n (isZ (n + 1) (vadd (cons false v) x))) = 1 := by
        exact (csum_congr n fun v => by rw [e, h]; simp).trans hp
      have B : csum n (fun v => b2n (isZ (n + 1) (vadd (cons true v) x))) = 0 := by
        rw [← csum_zero n]
        exact csum_congr n fun v => by rw [e, h]; simp [b2n]
      omega
    · have A : csum n (fun v => b2n (isZ (n + 1) (vadd (cons false v) x))) = 0 := by
        rw [← csum_zero n]
        exact csum_congr n fun v => by rw [e, h]; simp [b2n]
      have B : csum n (fun v => b2n (isZ (n + 1) (vadd (cons true v) x))) = 1 := by
        exact (csum_congr n fun v => by rw [e, h]; simp).trans hp
      omega

theorem csum_one : ∀ n : Nat, csum n (fun _ => 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [csum]
    rw [csum_one n, Nat.pow_succ]
    omega

/-- the number of `α` with `Φᵀ α = z` -/
def fib {a k : Nat} (Φ : Mat a k) (z : Vec k) : Nat := cnt a fun α => isZ k (vadd (tmulv Φ α) z)

/-- a fiber over a point of the image is a translate of `ker Φᵀ` -/
theorem fib_in {a k : Nat} (Φ : Mat a k) (α₀ : Vec a) (z : Vec k) (h : tmulv Φ α₀ = z) : fib Φ z = kerT Φ := by
  unfold fib kerT cnt
  calc csum a (fun α => b2n (isZ k (vadd (tmulv Φ α) z)))
      = csum a (fun x => b2n (isZ k (tmulv Φ (vadd x α₀)))) :=
        csum_congr a fun x => by rw [tmulv_vadd, h]
    _ = csum a (fun α => b2n (isZ k (tmulv Φ α))) := csum_shift a α₀ (fun α => b2n (isZ k (tmulv Φ α)))

/-- a fiber over a point outside the image is empty -/
theorem fib_out {a k : Nat} (Φ : Mat a k) (z : Vec k) (h : inRow Φ z = false) : fib Φ z = 0 := by
  unfold fib cnt
  rw [← csum_zero a]
  refine csum_congr a fun α => ?_
  have : isZ k (vadd (tmulv Φ α) z) = false := by
    cases hz : isZ k (vadd (tmulv Φ α) z)
    · rfl
    · have : inRow Φ z = true := (inRow_iff Φ z).mpr ⟨α, vadd_eq_zero ((isZ_iff _ _).mp hz)⟩
      rw [h] at this
      exact absurd this (by simp)
  simp [this, b2n]

theorem sum_fib {a k : Nat} (Φ : Mat a k) : csum k (fun z => fib Φ z) = 2 ^ a := by
  unfold fib cnt
  rw [← csum_swap a k (fun α z => b2n (isZ k (vadd (tmulv Φ α) z)))]
  rw [← csum_one a]
  refine csum_congr a fun α => ?_
  rw [← csum_point k (tmulv Φ α)]
  exact csum_congr k fun z => by rw [vadd_comm]

/-- **rank-nullity for `Φᵀ`**: `#ker Φᵀ · #(row space) = 2^a` -/
theorem rank_nullity {a k : Nat} (Φ : Mat a k) : kerT Φ * rowSize Φ = 2 ^ a := by
  rw [← sum_fib Φ]
  unfold rowSize cnt
  rw [← csum_mul k (kerT Φ)]
  refine csum_congr k fun z => ?_
  cases h : inRow Φ z
  · rw [fib_out Φ z h]
    simp [b2n]
  · obtain ⟨α, hα⟩ := (inRow_iff Φ z).mp h
    rw [fib_in Φ α z hα]
    simp [b2n]

theorem rowSize_pow2 {a k : Nat} (Φ : Mat a k) : ∃ v, rowSize Φ = 2 ^ v := by
  refine pow2_of_closed k (inRow Φ) ?_ ?_
  · exact (inRow_iff Φ _).mpr ⟨zero a, tmulv_zero Φ⟩
  · intro x y hx hy
    obtain ⟨α, hα⟩ := (inRow_iff Φ x).mp hx
    obtain ⟨β, hβ⟩ := (inRow_iff Φ y).mp hy
    exact (inRow_iff Φ _).mpr ⟨vadd α β, by rw [tmulv_vadd, hα, hβ]⟩

/-- `2^rank` is the number of elements of the row space -/
theorem rowSize_eq {a k : Nat} (Φ : Mat a k) : rowSize Φ = 2 ^ rank Φ := by
  obtain ⟨v, hv⟩ := rowSize_pow2 Φ
  unfold rank
  rw [hv, Nat.log2_two_pow]

/-- `e₁ = a - v`: `#ker Φᵀ = 2^{a - rank Φ}` and `rank Φ ≤ a` -/
theorem kerT_eq {a k : Nat} (Φ : Mat a k) : kerT Φ = 2 ^ (a - rank Φ) ∧ rank Φ ≤ a := by
  obtain ⟨e, he⟩ := kerT_pow2 Φ
  have h := rank_nullity Φ
  rw [he, rowSize_eq, ← Nat.pow_add] at h
  have := (Nat.pow_right_inj (by decide : 1 < 2)).mp h
  refine ⟨?_, by omega⟩
  rw [he]
  congr 1
  omega

theorem rank_le {a k : Nat} (Φ : Mat a k) : rank Φ ≤ a := (kerT_eq Φ).2

/-- **`dim ker B = (a - v) + dim rad_N(C)`** at every size, for every `Φ` and `C` -/
theorem dim_ker_B {a k : Nat} (Φ : Mat a k) (C : Mat k k) :
    rank Φ ≤ a ∧ ∃ e₂, kerT Φ = 2 ^ (a - rank Φ) ∧ radN Φ C = 2 ^ e₂ ∧
      kerB Φ C = 2 ^ ((a - rank Φ) + e₂) := by
  obtain ⟨e₁, e₂, h₁, h₂, h₃⟩ := dimension_form Φ C
  obtain ⟨hk, hr⟩ := kerT_eq Φ
  refine ⟨hr, e₂, hk, h₂, ?_⟩
  rw [bordered, hk, h₂, Nat.pow_add]

/-- the rows of `Φ` are `a` vectors; `#(row space) ≤ 2^a`, with equality exactly where `ker Φᵀ = 0` -/
theorem rowSize_le {a k : Nat} (Φ : Mat a k) : rowSize Φ ≤ 2 ^ a := by
  rw [rowSize_eq]
  exact Nat.pow_le_pow_right (by decide) (rank_le Φ)

/-! ## Mutants -/

/-- two equal rows `(1, 0)`: rank 1, `#ker Φᵀ = 2` -/
def twoRows : Mat 2 2 := fun _ j => decide (j = 0)

/-- one row `(1, 0)` -/
def oneRow : Mat 1 2 := fun _ j => decide (j = 0)

theorem twoRows_counts : kerT twoRows = 2 ∧ rowSize twoRows = 2 ∧ rank twoRows = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold rank
  have : rowSize twoRows = 2 := by decide
  rw [this]
  decide

theorem oneRow_counts : kerT oneRow = 1 ∧ rowSize oneRow = 2 ∧ rank oneRow = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold rank
  have : rowSize oneRow = 2 := by decide
  rw [this]
  decide

/-- `k - v` in place of `a - v` fails: `1 ≠ 2^{2 - 1}` -/
theorem mutant_k_minus_v : kerT oneRow ≠ 2 ^ (2 - rank oneRow) := by
  rw [oneRow_counts.1, oneRow_counts.2.2]
  decide

/-- the number of nonzero rows in place of the rank fails: `2 ≠ 2^{2 - 2}` -/
theorem mutant_nonzero_rows : kerT twoRows ≠ 2 ^ (2 - 2) := by
  rw [twoRows_counts.1]
  decide

/-- the number of rows in place of the size of the row space fails: `2 ≠ 2^2` -/
theorem mutant_rows_not_space : rowSize twoRows ≠ 2 ^ 2 := by
  rw [twoRows_counts.2.1]
  decide

end ThetaLaws.Ternary.Inert261Rank

#print axioms ThetaLaws.Ternary.Inert261Rank.rank_nullity
#print axioms ThetaLaws.Ternary.Inert261Rank.kerT_eq
#print axioms ThetaLaws.Ternary.Inert261Rank.dim_ker_B
#print axioms ThetaLaws.Ternary.Inert261Rank.twoRows_counts
#print axioms ThetaLaws.Ternary.Inert261Rank.mutant_k_minus_v
