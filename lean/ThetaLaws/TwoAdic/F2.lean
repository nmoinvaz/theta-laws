/-!
# Linear algebra over `𝔽₂` on bit vectors

A vector of `𝔽₂ⁿ` is a `Nat` below `2ⁿ`, bit `j` its `j`-th coordinate; a functional is the same, acting by the
parity of `f &&& x`. Every function here is structural recursion on lists, and the steps are `Nat` arithmetic with
no branch where the kernel evaluates them often, so `decide` checks each table with the kernel's fast `Nat` operations.

`rank` is Gaussian elimination: rows go into a triangular basis, each vector with its own pivot bit. Lean checks what this
elimination returns; that it computes the dimension is the textbook fact, not proved here.
-/

namespace ThetaLaws.TwoAdic

/-- the parity of the bits of `x`, for `x < 2³²` -/
def par (x : Nat) : Nat :=
  let y := x ^^^ (x >>> 16)
  let y := y ^^^ (y >>> 8)
  let y := y ^^^ (y >>> 4)
  let y := y ^^^ (y >>> 2)
  let y := y ^^^ (y >>> 1)
  y &&& 1

/-- `f(x)` for a functional `f` -/
def dot (f x : Nat) : Nat := par (f &&& x)

/-- the linear map sending basis vector `i` to `imgs[i]`, at `a` -/
def linApply : List Nat → Nat → Nat
  | [], _ => 0
  | m :: ms, a => m * (a &&& 1) ^^^ linApply ms (a >>> 1)

/-- the row of a functional `f` against column vectors `vecs`: bit `j` is `f(vecs[j])` -/
def rowOf (f : Nat) (vecs : List Nat) : Nat :=
  vecs.foldr (fun v acc => (acc <<< 1) ||| dot f v) 0

/-- `bit p` of `r`, for `p` a power of 2: 0 or 1 (0 at `p = 0`) -/
def bitAt (r p : Nat) : Nat := (r &&& p) / p

/-- the lowest set bit of `r` as a power of 2, or 0 at `r = 0` -/
def lowBit (r : Nat) : Nat := r &&& (r ^^^ (r - 1))

/-- A triangular basis, newest first: pairs `(p, b)` with `p` the lowest bit of `b`, each `b` zero at the pivots of
the older vectors. Zero entries `(0, 0)` stand for rows that reduced to 0. The steps are arithmetic, with no branch,
which the kernel evaluates fastest. -/
abbrev Basis := List (Nat × Nat)

/-- reduce `r` by the basis, oldest vector first: each clears its pivot bit, and the newer ones are zero there -/
def reduce : Basis → Nat → Nat
  | [], r => r
  | (p, b) :: bs, r => let r' := reduce bs r; r' ^^^ b * bitAt r' p

/-- add a row to a triangular basis -/
def addRow (B : Basis) (r : Nat) : Basis :=
  let r' := reduce B r
  (lowBit r', r') :: B

/-- add rows to a triangular basis -/
def addRows (B : Basis) (rows : List Nat) : Basis := rows.foldl addRow B

/-- the number of nonzero vectors of a triangular basis: they are independent, as in a nonzero sum the lowest of
their pivots stays set -/
def basisRank (B : Basis) : Nat := B.foldl (fun n e => n + (1 - 1 / (e.1 + 1))) 0

/-- a triangular basis of the span of `rows` -/
def echelon (rows : List Nat) : Basis := addRows [] rows

/-- the rank of a list of rows -/
def rank (rows : List Nat) : Nat := basisRank (echelon rows)

/-- `x` lies in the span of `vs` -/
def inSpan (vs : List Nat) (x : Nat) : Bool := reduce (echelon vs) x == 0

/-- all `2^k` sums of the vectors of `vs` -/
def spanList : List Nat → List Nat
  | [] => [0]
  | v :: vs => let s := spanList vs; s ++ s.map (· ^^^ v)

/-- `ann` checked: it vanishes on `W`, is independent, and has `n - dim W` vectors -/
def isAnn (n : Nat) (W A : List Nat) : Bool :=
  A.all (fun f => W.all (fun w => dot f w == 0)) && rank A == A.length && A.length + rank W == n

theorem par_small : par 0 = 0 ∧ par 1 = 1 ∧ par 3 = 0 ∧ par 7 = 1 ∧ par 255 = 0 ∧ par 1023 = 0 ∧ par 1024 = 1 := by
  decide

theorem rank_small : rank [3, 5, 6] = 2 ∧ rank [1, 2, 4] = 3 ∧ rank [0, 0] = 0 ∧ rank [6, 5, 3, 7] = 3 ∧
    isAnn 3 [3, 5] [7] = true ∧ inSpan [3, 5] 6 = true ∧ inSpan [3, 5] 1 = false := by
  decide

end ThetaLaws.TwoAdic
