import ThetaLaws.Ternary.Inert261B
import ThetaLaws.Ternary.Inert261Gen

/-!
# Law (261): the bitmask counts are the counts of the general file

`inert-261.md`, claim 5 of the Statement. `Inert261B.lean` counts `#ker B`, `#ker Φᵀ` and `#rad_N(C)` over `Nat` bitmasks
and checks `#ker B = #ker Φᵀ · #rad_N(C)` by enumeration at `a ≤ 2`, `k ≤ 4`. `Inert261Gen.lean` proves the identity
at every size, with counts over `Vec n = Fin n → Bool`. Here `phiOf a k p` and `cOf k c` are the matrices that the codes
`p` and `c` of `Inert261B` denote, and `join` proves, at every code and every size that `Inert261B` covers, that
`kerB`, `kerT` and `radN` of `Inert261B` equal those of `Inert261Gen`. So `Inert261Gen.bordered` gives
`Inert261B.countOk` at those sizes (`countOk_of_join`), so the enumeration of `Inert261B` and the general theorem count the same objects.

The dimension form is in `Inert261Dim.lean`. The `mutant_*` theorems show that the column-major bit order of `Φ`, a
shift of the index of `C` and a diagonal of `C` that is not zero each break the equality of the counts.
-/

namespace ThetaLaws.Ternary.Inert261Join

open ThetaLaws.Ternary
open ThetaLaws.Ternary.Inert261B (tri)

/-- the matrix `Φ` of the code `p`: row `i` is the bits `k i, …, k i + k - 1` of `p` -/
def phiOf (a k p : Nat) : Inert261Gen.Mat a k := fun i j => (p >>> (k * i.val + j.val)) % 2 == 1

/-- the alternating matrix of the code `c`: entry `(i, j)` is the bit `tri k i j` for `i < j`, symmetric, zero diagonal -/
def cOf (k c : Nat) : Inert261Gen.Mat k k := fun i j =>
  i.val != j.val && (c >>> (if i.val < j.val then tri k i.val j.val else tri k j.val i.val)) % 2 == 1

def joinAt (a k p c : Nat) : Bool :=
  Inert261B.kerB a k p c == Inert261Gen.kerB (phiOf a k p) (cOf k c) &&
  Inert261B.kerT a k p == Inert261Gen.kerT (phiOf a k p) &&
  Inert261B.radN a k p c == Inert261Gen.radN (phiOf a k p) (cOf k c)

/-- `joinAt` at the codes `p` in `[lo, hi)` and every code `c` -/
def joinOk (a k lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun p => (List.range (2 ^ (k * (k - 1) / 2))).all fun c => joinAt a k p c

set_option maxRecDepth 100000

theorem chunk_0_2 : joinOk 0 2 0 1 = true := by decide +kernel
theorem chunk_0_3 : joinOk 0 3 0 1 = true := by decide +kernel
theorem chunk_0_4 : joinOk 0 4 0 1 = true := by decide +kernel
theorem chunk_1_1 : joinOk 1 1 0 2 = true := by decide +kernel
theorem chunk_1_2 : joinOk 1 2 0 4 = true := by decide +kernel
theorem chunk_1_3 : joinOk 1 3 0 8 = true := by decide +kernel
theorem chunk_1_4_0 : joinOk 1 4 0 2 = true := by decide +kernel
theorem chunk_1_4_1 : joinOk 1 4 2 4 = true := by decide +kernel
theorem chunk_1_4_2 : joinOk 1 4 4 6 = true := by decide +kernel
theorem chunk_1_4_3 : joinOk 1 4 6 8 = true := by decide +kernel
theorem chunk_1_4_4 : joinOk 1 4 8 10 = true := by decide +kernel
theorem chunk_1_4_5 : joinOk 1 4 10 12 = true := by decide +kernel
theorem chunk_1_4_6 : joinOk 1 4 12 14 = true := by decide +kernel
theorem chunk_1_4_7 : joinOk 1 4 14 16 = true := by decide +kernel
theorem chunk_2_1 : joinOk 2 1 0 4 = true := by decide +kernel
theorem chunk_2_2 : joinOk 2 2 0 16 = true := by decide +kernel
theorem chunk_2_3 : joinOk 2 3 0 64 = true := by decide +kernel

theorem joinOk_sound {a k lo hi : Nat} (h : joinOk a k lo hi = true) :
    ∀ p, lo ≤ p → p < hi → ∀ c, c < 2 ^ (k * (k - 1) / 2) → joinAt a k p c = true := by
  intro p hlo hhi c hc
  simp only [joinOk, List.all_eq_true, List.mem_range', List.mem_range] at h
  exact h p ⟨p - lo, by omega, by omega⟩ c hc

/-- the sizes of `Inert261B` -/
def Covered (a k : Nat) : Prop :=
  (a = 0 ∧ 2 ≤ k ∧ k ≤ 4) ∨ (a = 1 ∧ 1 ≤ k ∧ k ≤ 4) ∨ (a = 2 ∧ 1 ≤ k ∧ k ≤ 3)

/-- at every size of `Inert261B`, every code `p` of `Φ` and `c` of `C`: the three counts agree -/
theorem join {a k : Nat} (hk : Covered a k) : ∀ p, p < 2 ^ (a * k) → ∀ c, c < 2 ^ (k * (k - 1) / 2) →
    joinAt a k p c = true := by
  intro p hp c hc
  unfold Covered at hk
  rcases hk with ⟨rfl, h2, h4⟩ | ⟨rfl, h1, h4⟩ | ⟨rfl, h1, h3⟩
  · have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact joinOk_sound chunk_0_2 p (by omega) (by simp at hp; omega) c hc
    · exact joinOk_sound chunk_0_3 p (by omega) (by simp at hp; omega) c hc
    · exact joinOk_sound chunk_0_4 p (by omega) (by simp at hp; omega) c hc
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact joinOk_sound chunk_1_1 p (by omega) (by simp at hp; omega) c hc
    · exact joinOk_sound chunk_1_2 p (by omega) (by simp at hp; omega) c hc
    · exact joinOk_sound chunk_1_3 p (by omega) (by simp at hp; omega) c hc
    · have hp' : p < 16 := by simpa using hp
      have : p < 2 ∨ (2 ≤ p ∧ p < 4) ∨ (4 ≤ p ∧ p < 6) ∨ (6 ≤ p ∧ p < 8) ∨ (8 ≤ p ∧ p < 10) ∨
          (10 ≤ p ∧ p < 12) ∨ (12 ≤ p ∧ p < 14) ∨ (14 ≤ p ∧ p < 16) := by omega
      rcases this with h | h | h | h | h | h | h | h
      · exact joinOk_sound chunk_1_4_0 p (by omega) (by omega) c hc
      · exact joinOk_sound chunk_1_4_1 p (by omega) (by omega) c hc
      · exact joinOk_sound chunk_1_4_2 p (by omega) (by omega) c hc
      · exact joinOk_sound chunk_1_4_3 p (by omega) (by omega) c hc
      · exact joinOk_sound chunk_1_4_4 p (by omega) (by omega) c hc
      · exact joinOk_sound chunk_1_4_5 p (by omega) (by omega) c hc
      · exact joinOk_sound chunk_1_4_6 p (by omega) (by omega) c hc
      · exact joinOk_sound chunk_1_4_7 p (by omega) (by omega) c hc
  · have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact joinOk_sound chunk_2_1 p (by omega) (by simp at hp; omega) c hc
    · exact joinOk_sound chunk_2_2 p (by omega) (by simp at hp; omega) c hc
    · exact joinOk_sound chunk_2_3 p (by omega) (by simp at hp; omega) c hc

/-- the identity of `Inert261B.countOk` at its sizes follows from `Inert261Gen.bordered` through the join -/
theorem countOk_of_join {a k : Nat} (hk : Covered a k) : Inert261B.countOk a k = true := by
  unfold Inert261B.countOk
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  intro p hp c hc
  have h := join hk p hp c hc
  simp only [joinAt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h1, h2, h3]
  exact Inert261Gen.bordered _ _

/-! ## Mutants -/

/-- column-major bit order of `Φ` -/
def phiBad (a k p : Nat) : Inert261Gen.Mat a k := fun i j => (p >>> (i.val + a * j.val)) % 2 == 1

/-- the bit index of `C` shifted by one -/
def cShift (k c : Nat) : Inert261Gen.Mat k k := fun i j =>
  i.val != j.val && (c >>> (1 + (if i.val < j.val then tri k i.val j.val else tri k j.val i.val))) % 2 == 1

/-- a diagonal of ones -/
def cDiag (k c : Nat) : Inert261Gen.Mat k k := fun i j => i.val == j.val || cOf k c i j

theorem mutant_phi : ((List.range 64).any fun p => Inert261B.kerT 2 3 p != Inert261Gen.kerT (phiBad 2 3 p)) = true := by
  decide +kernel

theorem mutant_shift :
    ((List.range 8).any fun c => Inert261B.radN 0 3 0 c != Inert261Gen.radN (phiOf 0 3 0) (cShift 3 c)) = true := by
  decide +kernel

theorem mutant_diag :
    ((List.range 8).any fun c => Inert261B.radN 0 3 0 c != Inert261Gen.radN (phiOf 0 3 0) (cDiag 3 c)) = true := by
  decide +kernel

end ThetaLaws.Ternary.Inert261Join

#print axioms ThetaLaws.Ternary.Inert261Join.join
#print axioms ThetaLaws.Ternary.Inert261Join.countOk_of_join
