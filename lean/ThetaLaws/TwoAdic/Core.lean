import ThetaLaws.TwoAdic.Form

/-!
# The core of the Rédei and Selmer matrices

`coreA k off sv` is the `k × k` core with off-diagonal entries `off i j` and diagonal fixed by the row sums `sv`, as in
`twist.redei` and `nullity` of `redei7.py` and `redei3.py`. Its row sums are `sv` (`coreA_rows`), and its column sums
are `sv` plus `Σ_(i ≠ l) (off_il + off_li)` (`coreA_cols`), which reciprocity evaluates in each lemma.
-/

namespace ThetaLaws.TwoAdic

section
variable {K : Type} [DecidableEq K] [Fld2 K]

/-- the core: `off i j` off the diagonal, row sums `sv` -/
def coreA (k : Nat) (off : Nat → Nat → K) (sv : Nat → K) (i j : Nat) : K :=
  (if i = j then 0 else off i j) + (if i = j then sumN k (fun l => if i = l then 0 else off i l) + sv i else 0)

theorem coreA_rows {k i : Nat} (hi : i < k) (off : Nat → Nat → K) (sv : Nat → K) :
    sumN k (coreA k off sv i) = sv i := by
  show sumN k (fun j => coreA k off sv i j) = _
  simp only [coreA]
  rw [sumN_add]
  have : sumN k (fun j => if i = j then sumN k (fun l => if i = l then 0 else off i l) + sv i else 0) =
      sumN k (fun l => if i = l then 0 else off i l) + sv i := by
    rw [sumN_single hi]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
  rw [this, add_cancel_left]

/-- `Σ_(i ≠ l) g i = Σ g + g l` -/
theorem sum_offdiag {k l : Nat} (hl : l < k) (g : Nat → K) :
    sumN k (fun i => if i = l then 0 else g i) = sumN k g + g l := by
  have h := sumN_ite hl g
  have : sumN k g = sumN k (fun i => if i = l then 0 else g i) + sumN k (fun i => if i = l then g i else 0) := by
    rw [← sumN_add]; exact sumN_congr fun i _ => by split <;> simp [Fld2.zero_add, add_zero']
  rw [this, h, add_add_cancel]

theorem coreA_cols {k l : Nat} (hl : l < k) (off : Nat → Nat → K) (sv : Nat → K) :
    sumN k (fun i => coreA k off sv i l) = sumN k (fun i => if i = l then 0 else off i l + off l i) + sv l := by
  simp only [coreA]
  rw [sumN_add]
  have h1 : sumN k (fun i => if i = l then sumN k (fun l' => if i = l' then 0 else off i l') + sv i else 0) =
      sumN k (fun l' => if l = l' then 0 else off l l') + sv l := by
    rw [sumN_single hl]
    · simp
    · intro j _ hne; simp [hne]
  rw [h1, ← Fld2.add_assoc]
  congr 1
  rw [← sumN_add]
  apply sumN_congr
  intro i _
  by_cases h : i = l
  · subst h; simp [Fld2.zero_add]
  · simp [h, Ne.symm h]

/-- **The transposed core**: a core whose off-diagonal entries are `off` transposed and whose row sums are the
column sums of `coreA k off sv` is the transpose of `coreA k off sv` -/
theorem coreA_transpose {k : Nat} (off off' : Nat → Nat → K) (sv sv' : Nat → K)
    (hoff : ∀ i j, i < k → j < k → i ≠ j → off' i j = off j i)
    (hsv : ∀ l, l < k → sv' l = sumN k (fun i => coreA k off sv i l)) {i j : Nat} (hi : i < k) (hj : j < k) :
    coreA k off' sv' i j = coreA k off sv j i := by
  unfold coreA
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Fld2.zero_add]
    rw [hsv i hi, coreA_cols hi, ← Fld2.add_assoc, ← sumN_add]
    congr 1
    apply sumN_congr
    intro l hl
    by_cases hil : i = l
    · subst hil; simp [Fld2.zero_add]
    · simp only [hil, Ne.symm hil, ↓reduceIte]
      rw [hoff i l hi hl hil, add_cancel_left]
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero']
    exact hoff i j hi hj h

end

/-! ## Bits as field elements -/

theorem bool_add (a b : Bool) : a + b = (a ^^ b) := rfl
theorem bool_mul (a b : Bool) : a * b = (a && b) := rfl
theorem bool_zero : (0 : Bool) = false := rfl
theorem bool_one : (1 : Bool) = true := rfl

end ThetaLaws.TwoAdic
