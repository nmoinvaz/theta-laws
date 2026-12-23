/-!
# Law (261): the bordered matrix

`inert-261.md`, claim 5 of the Statement and the proof of the bordered matrix. `Φ` is an `a × k` matrix over `𝔽₂`,
`N = ker Φ`, `v = rank Φ`, and `C` a symmetric `k × k` matrix with zero diagonal (an alternating matrix). The bordered
matrix `B = (0 Φ; Φᵀ C)` has kernel `{(α, y) : Φy = 0, Φᵀα + Cy = 0}`. The page shows
`dim ker B = (a - v) + corank(C|_N)`, that is `#ker B = #ker Φᵀ · #rad_N(C)` with
`rad_N(C) = {y ∈ N : y'ᵀ C y = 0 for all y' ∈ N}`. `count_ok` checks this identity for every `Φ` and every alternating `C`
at the sizes `(a, k)` listed in `sizes`, as `Bool` bitmasks and by `decide`. Vectors are `Nat` bitmasks, the rows of `Φ`
and `C` are masks, and `C` is given by the bits of one code, `k(k - 1)/2` of them.
-/

namespace ThetaLaws.Ternary.Inert261B

/-- parity of the bits of `x` below `n` -/
def par (n x : Nat) : Nat := (List.range n).foldl (fun s i => s + (x >>> i) % 2) 0 % 2

/-- the dot product of two vectors of length `n` -/
def dotv (n x y : Nat) : Nat := par n (x &&& y)

/-- the index of the pair `i < j` among the `k(k - 1)/2` bits of an alternating matrix -/
def tri (k i j : Nat) : Nat := i * (2 * k - i - 1) / 2 + (j - i - 1)

/-- row `i` of the alternating matrix of the code `c`: entry `(i, j)` is the bit `tri` of the code, `0` on the diagonal -/
def crow (k c i : Nat) : Nat :=
  (List.range k).foldl (fun r j =>
    r + (if i = j then 0 else (c >>> (if i < j then tri k i j else tri k j i)) % 2) <<< j) 0

/-- row `i` of `Φ` from the code `p`, `k` bits per row -/
def prow (k p i : Nat) : Nat := (p >>> (k * i)) % 2 ^ k

/-- `Cy` -/
def cmul (k c y : Nat) : Nat :=
  (List.range k).foldl (fun r j => r + (dotv k (crow k c j) y) <<< j) 0

/-- `Φy = 0` -/
def inN (a k p y : Nat) : Bool := (List.range a).all fun i => dotv k (prow k p i) y == 0

/-- `Φᵀα`, the sum of the rows of `Φ` chosen by `α` -/
def tmul (a k p α : Nat) : Nat :=
  (List.range a).foldl (fun r i => if (α >>> i) % 2 = 1 then r ^^^ prow k p i else r) 0

def count (n : Nat) (f : Nat → Bool) : Nat := (List.range n).foldl (fun s i => if f i then s + 1 else s) 0

/-- `#ker B` -/
def kerB (a k p c : Nat) : Nat :=
  count (2 ^ a * 2 ^ k) fun i =>
    inN a k p (i % 2 ^ k) && (tmul a k p (i / 2 ^ k) ^^^ cmul k c (i % 2 ^ k)) == 0

/-- `#ker Φᵀ` -/
def kerT (a k p : Nat) : Nat := count (2 ^ a) fun α => tmul a k p α == 0

/-- `#rad_N(C)` -/
def radN (a k p c : Nat) : Nat :=
  count (2 ^ k) fun y => inN a k p y && (List.range (2 ^ k)).all fun y' =>
    !inN a k p y' || dotv k y' (cmul k c y) == 0

/-- `#ker B = #ker Φᵀ · #rad_N(C)` at every `Φ` and every alternating `C` of the size `(a, k)` -/
def countOk (a k : Nat) : Bool :=
  (List.range (2 ^ (a * k))).all fun p => (List.range (2 ^ (k * (k - 1) / 2))).all fun c =>
    kerB a k p c == kerT a k p * radN a k p c


set_option maxRecDepth 100000
theorem c05 : countOk 0 5 = true := by decide +kernel
theorem c15 : countOk 1 5 = true := by decide +kernel
theorem c24 : countOk 2 4 = true := by decide +kernel
end ThetaLaws.Ternary.Inert261B
