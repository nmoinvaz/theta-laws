import ThetaLaws.Ternary.Inert261Rank

/-!
# Law (261): `#W · #W^⊥ = 2^k` and row rank = column rank

`inert-261.md`, the Statement: `Y = φ(A_s)^⊥ ⊂ 𝔽₂^k` with `dim Y = k - v`. `duality` proves, for every `k` and every set
`W ⊆ 𝔽₂^k` that holds 0 and is closed under sums, `#W · #W^⊥ = 2^k`, by counting the pairs `(x, y)` with `x ∈ W` and
`x · y = 0` against those with `x · y = 1` in two ways: over `x` the difference is `2^k` (only `x = 0` is unbalanced),
and over `y` it is `#W` at `y ∈ W^⊥` and 0 elsewhere (a translate by `x₀ ∈ W` with `x₀ · y = 1`).

For `Φ : 𝔽₂^{a×k}` with row space `W = {Φᵀα}` (`2^v` elements, `Inert261Rank`), `Y = W^⊥` is the kernel of
`Φ : 𝔽₂^k → 𝔽₂^a` (`perp_rowSpace`). `dim_Y` gives `#Y = 2^{k - v}` and `v ≤ k`, and
`rank_transpose` gives `rank Φᵀ = rank Φ`, so the column space of `Φ` has `2^v` elements: row rank equals column
rank. `transp` is the transposed matrix.

The `mutant_*` theorems show that `#W · #W^⊥ = 2^k` fails for a set that is not closed under sums and for a set
without 0, and that `#Y = 2^{k - v}` fails with `2^v` or `2^{a - v}` for it, and `#Y` is not the size of the row space,
at the single row `(1, 0, 0)`.
-/

namespace ThetaLaws.Ternary.Inert261Row

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert261Dim
open ThetaLaws.Ternary.Inert261Rank

/-- the orthogonal complement of `W`, as a test on `y` -/
def perp {k : Nat} (W : Vec k → Bool) (y : Vec k) : Bool := allV k fun x => (!W x || !dot x y)

theorem perp_iff {k : Nat} (W : Vec k → Bool) (y : Vec k) :
    perp W y = true ↔ ∀ x, W x = true → dot x y = false := by
  unfold perp
  rw [allV_iff]
  constructor
  · intro h x hx
    have := h x
    rw [hx] at this
    cases hd : dot x y
    · rfl
    · rw [hd] at this; simp at this
  · intro h x
    cases hx : W x
    · rfl
    · simp [h x hx]

/-- a vector with a nonzero coordinate gives a balanced test `x · y` -/
theorem balanced {k : Nat} (x : Vec k) (hx : x ≠ zero k) :
    cnt k (fun y => dot x y) = cnt k (fun y => !dot x y) := by
  have ⟨j, hj⟩ : ∃ j, x j = true := by
    refine Classical.byContradiction fun h => hx ?_
    funext j
    cases hj : x j
    · rfl
    · exact absurd ⟨j, hj⟩ h
  have hc : dot x (unitv j) = true := by rw [dot_unit]; exact hj
  unfold cnt
  calc csum k (fun y => b2n (dot x y))
      = csum k (fun y => b2n (!dot x (vadd y (unitv j)))) :=
        csum_congr k fun y => by rw [dot_vadd_right, hc]; cases dot x y <;> rfl
    _ = csum k (fun y => b2n (!dot x y)) := csum_shift k (unitv j) (fun y => b2n (!dot x y))

section Count

variable {k : Nat} (W : Vec k → Bool) (h0 : W (zero k) = true)
  (hc : ∀ x y, W x = true → W y = true → W (vadd x y) = true)

include h0 in
theorem side_x (x : Vec k) :
    csum k (fun y => b2n (W x && !dot x y)) =
      csum k (fun y => b2n (W x && dot x y)) + 2 ^ k * b2n (isZ k x) := by
  by_cases hz : isZ k x = true
  · have hx : x = zero k := (isZ_iff k x).mp hz
    subst hx
    have e0 : csum k (fun y => b2n (W (zero k) && !dot (zero k) y)) = 2 ^ k := by
      rw [← csum_one k]
      exact csum_congr k fun y => by simp [h0, dot_zero_left, b2n]
    have e1 : csum k (fun y => b2n (W (zero k) && dot (zero k) y)) = 0 := by
      rw [← csum_zero k]
      exact csum_congr k fun y => by simp [h0, dot_zero_left, b2n]
    rw [e0, e1, hz]
    simp [b2n]
  · have hz' : isZ k x = false := by cases h : isZ k x <;> simp_all
    have hx : x ≠ zero k := fun h => by rw [h] at hz'; simp [(isZ_iff k _).mpr rfl] at hz'
    cases hw : W x
    · simp [b2n, hz', csum_zero]
    · have := (balanced x hx).symm
      unfold cnt at this
      simpa [b2n, hz'] using this

include hc in
theorem side_y (y : Vec k) :
    csum k (fun x => b2n (W x && !dot x y)) =
      csum k (fun x => b2n (W x && dot x y)) + cnt k W * b2n (perp W y) := by
  by_cases hp : perp W y = true
  · have h := (perp_iff W y).mp hp
    have e1 : csum k (fun x => b2n (W x && dot x y)) = 0 := by
      rw [← csum_zero k]
      refine csum_congr k fun x => ?_
      cases hx : W x
      · simp [b2n]
      · simp [h x hx, b2n]
    have e0 : csum k (fun x => b2n (W x && !dot x y)) = cnt k W := by
      unfold cnt
      refine csum_congr k fun x => ?_
      cases hx : W x
      · simp [b2n]
      · simp [h x hx, b2n]
    rw [e1, e0, hp]
    simp [b2n]
  · have hp' : perp W y = false := by cases h : perp W y <;> simp_all
    have ⟨x₀, hx₀, hd₀⟩ : ∃ x₀, W x₀ = true ∧ dot x₀ y = true := by
      refine Classical.byContradiction fun h => ?_
      have : perp W y = true := (perp_iff W y).mpr fun x hx => by
        cases hd : dot x y
        · rfl
        · exact absurd ⟨x, hx, hd⟩ h
      rw [hp'] at this; exact absurd this (by simp)
    rw [hp']
    have hW : ∀ x, W (vadd x x₀) = W x := by
      intro x
      cases hx : W x
      · cases h : W (vadd x x₀)
        · rfl
        · have := hc _ _ h hx₀
          rw [vadd_assoc, vadd_self, vadd_zero, hx] at this
          exact absurd this (by decide)
      · exact hc _ _ hx hx₀
    calc csum k (fun x => b2n (W x && !dot x y))
        = csum k (fun x => b2n (W (vadd x x₀) && dot (vadd x x₀) y)) :=
          csum_congr k fun x => by rw [hW, dot_vadd_left, hd₀]; cases dot x y <;> rfl
      _ = csum k (fun x => b2n (W x && dot x y)) :=
          csum_shift k x₀ (fun x => b2n (W x && dot x y))
      _ = _ := by simp [b2n]

include h0 hc in
/-- **`#W · #W^⊥ = 2^k`** for every set that holds 0 and is closed under sums -/
theorem duality : cnt k W * cnt k (perp W) = 2 ^ k := by
  have hx : csum k (fun x => csum k (fun y => b2n (W x && !dot x y))) =
      csum k (fun x => csum k (fun y => b2n (W x && dot x y))) + 2 ^ k := by
    rw [csum_congr k (fun x => side_x W h0 x), csum_add, csum_mul k (2 ^ k) (fun x => b2n (isZ k x))]
    have := csum_point k (zero k)
    simp only [vadd_zero] at this
    rw [this, Nat.mul_one]
  have hy : csum k (fun x => csum k (fun y => b2n (W x && !dot x y))) =
      csum k (fun x => csum k (fun y => b2n (W x && dot x y))) + cnt k W * cnt k (perp W) := by
    rw [csum_swap k k (fun x y => b2n (W x && !dot x y)), csum_swap k k (fun x y => b2n (W x && dot x y)),
      csum_congr k (fun y => side_y W hc y), csum_add, csum_mul k (cnt k W) (fun y => b2n (perp W y))]
    rfl
  omega

end Count

/-! ## The row space and its orthogonal complement -/

/-- `Φᵀ` -/
def transp {a k : Nat} (Φ : Mat a k) : Mat k a := fun j i => Φ i j

theorem tmulv_unit {a k : Nat} (Φ : Mat a k) (i : Fin a) : tmulv Φ (unitv i) = Φ i := by
  funext j
  simp only [tmulv]
  rw [xsum_single a _ i]
  · simp [unitv]
  · intro s hs
    simp [unitv, hs]

theorem tmulv_transp {a k : Nat} (Φ : Mat a k) (α : Vec k) : tmulv (transp Φ) α = mulv Φ α := by
  funext j
  simp only [tmulv, transp, mulv, dot]
  exact xsum_congr fun i => Bool.and_comm _ _

/-- `Y = (row space)^⊥` is the kernel of `Φ : 𝔽₂^k → 𝔽₂^a` -/
theorem perp_rowSpace {a k : Nat} (Φ : Mat a k) (y : Vec k) :
    perp (inRow Φ) y = true ↔ mulv Φ y = zero a := by
  rw [perp_iff]
  constructor
  · intro h
    funext i
    show dot (Φ i) y = false
    exact h (Φ i) ((inRow_iff Φ _).mpr ⟨unitv i, tmulv_unit Φ i⟩)
  · intro h x hx
    obtain ⟨α, rfl⟩ := (inRow_iff Φ x).mp hx
    rw [dot_comm, adjoint, h]
    exact dot_zero_right α

/-- the number of elements of `ker Φ ⊂ 𝔽₂^k` -/
def kerM {a k : Nat} (Φ : Mat a k) : Nat := cnt k fun y => isZ a (mulv Φ y)

theorem perp_eq_kerM {a k : Nat} (Φ : Mat a k) : cnt k (perp (inRow Φ)) = kerM Φ := by
  unfold cnt kerM
  refine csum_congr k fun y => ?_
  have : perp (inRow Φ) y = isZ a (mulv Φ y) := by
    rw [Bool.eq_iff_iff, perp_rowSpace, isZ_iff]
  rw [this]

theorem inRow_zero {a k : Nat} (Φ : Mat a k) : inRow Φ (zero k) = true :=
  (inRow_iff Φ _).mpr ⟨zero a, tmulv_zero Φ⟩

theorem inRow_closed {a k : Nat} (Φ : Mat a k) (x y : Vec k) (hx : inRow Φ x = true)
    (hy : inRow Φ y = true) : inRow Φ (vadd x y) = true := by
  obtain ⟨α, hα⟩ := (inRow_iff Φ x).mp hx
  obtain ⟨β, hβ⟩ := (inRow_iff Φ y).mp hy
  exact (inRow_iff Φ _).mpr ⟨vadd α β, by rw [tmulv_vadd, hα, hβ]⟩

theorem kerM_pow2 {a k : Nat} (Φ : Mat a k) : ∃ e, kerM Φ = 2 ^ e := by
  refine pow2_of_closed k _ ?_ ?_
  · simp [isZ_iff, mulv_zero]
  · intro x y hx hy
    rw [isZ_iff] at hx hy ⊢
    rw [mulv_vadd, hx, hy]
    exact vadd_zero _

/-- **`#Y = 2^{k - v}`** for `Y = (row space of Φ)^⊥`, and `v ≤ k` -/
theorem dim_Y {a k : Nat} (Φ : Mat a k) : kerM Φ = 2 ^ (k - rank Φ) ∧ rank Φ ≤ k := by
  obtain ⟨e, he⟩ := kerM_pow2 Φ
  have h := duality (inRow Φ) (inRow_zero Φ) (inRow_closed Φ)
  rw [perp_eq_kerM, he, show cnt k (inRow Φ) = rowSize Φ from rfl, rowSize_eq, ← Nat.pow_add] at h
  have := (Nat.pow_right_inj (by decide : 1 < 2)).mp h
  refine ⟨?_, by omega⟩
  rw [he]
  congr 1
  omega

theorem rank_le_k {a k : Nat} (Φ : Mat a k) : rank Φ ≤ k := (dim_Y Φ).2

/-- the number of elements of the column space `{Φ y}` -/
def colSize {a k : Nat} (Φ : Mat a k) : Nat :=
  cnt a fun z => anyV k fun y => isZ a (vadd (mulv Φ y) z)

theorem colSize_eq {a k : Nat} (Φ : Mat a k) : colSize Φ = rowSize (transp Φ) := by
  unfold colSize rowSize inRow
  simp only [tmulv_transp]

/-- `kerT Φᵀ` is the kernel of `Φ` -/
theorem kerT_transp {a k : Nat} (Φ : Mat a k) : kerT (transp Φ) = kerM Φ := by
  unfold kerT kerM
  simp only [tmulv_transp]

/-- **row rank = column rank**: the column space of `Φ` has `2^v` elements, `v = rank Φ` -/
theorem col_size {a k : Nat} (Φ : Mat a k) : colSize Φ = 2 ^ rank Φ := by
  have h1 := rank_nullity (transp Φ)
  rw [kerT_transp, (dim_Y Φ).1, ← colSize_eq] at h1
  have h2 : 2 ^ (k - rank Φ) * 2 ^ rank Φ = 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; have := rank_le_k Φ; omega
  have hp : 0 < 2 ^ (k - rank Φ) := Nat.two_pow_pos _
  exact Nat.eq_of_mul_eq_mul_left hp (h1.trans h2.symm)

theorem rank_transpose {a k : Nat} (Φ : Mat a k) : rank (transp Φ) = rank Φ := by
  have h := col_size Φ
  rw [colSize_eq, rowSize_eq] at h
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp h

theorem row_rank_eq_col_rank {a k : Nat} (Φ : Mat a k) : rowSize Φ = colSize Φ := by
  rw [col_size, rowSize_eq]

/-! ## Mutants -/

/-- `{00, 01, 10}`: not closed under sums -/
def notClosed : Vec 2 → Bool := fun x => !(x 0 && x 1)

theorem mutant_not_closed : cnt 2 notClosed * cnt 2 (perp notClosed) ≠ 2 ^ 2 := by decide

/-- `{1}` in `𝔽₂^1`: no 0 -/
def noZero : Vec 1 → Bool := fun x => x 0

theorem mutant_no_zero : cnt 1 noZero * cnt 1 (perp noZero) ≠ 2 ^ 1 := by decide

/-- the single row `(1, 0, 0)` -/
def row3 : Mat 1 3 := fun _ j => decide (j = 0)

theorem row3_counts : kerM row3 = 4 ∧ rowSize row3 = 2 ∧ rank row3 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold rank
  have : rowSize row3 = 2 := by decide
  rw [this]
  decide

/-- `2^v` for `2^{k - v}` fails: `4 ≠ 2` -/
theorem mutant_two_pow_v : kerM row3 ≠ 2 ^ rank row3 := by
  rw [row3_counts.1, row3_counts.2.2]
  decide

/-- `2^{a - v}` for `2^{k - v}` fails: `4 ≠ 1`, the kernel of `Φᵀ` is not `Y` -/
theorem mutant_a_minus_v : kerM row3 ≠ 2 ^ (1 - rank row3) := by
  rw [row3_counts.1, row3_counts.2.2]
  decide

/-- the size of the row space is not the size of `Y` -/
theorem mutant_row_not_Y : rowSize row3 ≠ kerM row3 := by
  rw [row3_counts.1, row3_counts.2.1]
  decide

end ThetaLaws.Ternary.Inert261Row

#print axioms ThetaLaws.Ternary.Inert261Row.duality
#print axioms ThetaLaws.Ternary.Inert261Row.perp_rowSpace
#print axioms ThetaLaws.Ternary.Inert261Row.dim_Y
#print axioms ThetaLaws.Ternary.Inert261Row.col_size
#print axioms ThetaLaws.Ternary.Inert261Row.rank_transpose
#print axioms ThetaLaws.Ternary.Inert261Row.row_rank_eq_col_rank
#print axioms ThetaLaws.Ternary.Inert261Row.mutant_not_closed
#print axioms ThetaLaws.Ternary.Inert261Row.mutant_no_zero
#print axioms ThetaLaws.Ternary.Inert261Row.mutant_two_pow_v
#print axioms ThetaLaws.Ternary.Inert261Row.mutant_a_minus_v
#print axioms ThetaLaws.Ternary.Inert261Row.mutant_row_not_Y
