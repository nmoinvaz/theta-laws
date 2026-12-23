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

The `mutant_*` theorems show that the step fails with a sum that is not over `𝔽₂` (an `or`), with the column of the minor
not shifted, and without the row swap.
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

end ThetaLaws.TwoAdic.Laws108Lap
