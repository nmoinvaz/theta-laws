/-!
# Law (259), Proposition C, case B2: the tame quotient of order 32

`inert-259.md`, Proposition C, case B2. `Γ = ⟨φ, t | t⁴, φ⁸, φtφ⁻¹ = t^q⟩`, a finite quotient of the tame group of
`ℚ_q`, has the element `t^k φ^a` as `8k + a`. `V ⊂ 𝔽₂³` is the sum-zero plane, `φ` swaps the last two coordinates, and the
classes are `ξ(g) = (y₁(g), y₂(g), y₂(φ⁻¹gφ))` on the subgroup `H` of even `φ`-exponent, with `y₁(φ) = u`,
`y₂(t) = t₂`, `y₂(φ²) = ν`. A case is the pair `(ξ, ξ')` of the classes `0` and `λ = (u, u, 1)`: A is `(0, λ)`, B1 is
`(λ, 0)` and B2 is `(λ, λ)`.

`b'_L = b₁ + b₂` solves `db₁ = y₁ ∪ y₁'` on `Γ` and `db₂ = y₂ ∪ y₂'` on `H`; `hom_form` shows that every solution is
a particular one plus a character, so four bits give each. `b = Cor b'_L` satisfies `db = ξ ∪ ξ'` and `M* = ψ ∪ b + c* ∪ ξ'`
with `c* = (1 + ω)ξ` is a 2-cocycle. The invariant `ε` is the central bit of the relation word `φ t φ⁻¹ t^{-q}` in the
extension of `Γ` by `M*`. `tame_all` proves, at `q mod 8 = 1, 3, 5, 7`, for the three cases and `u = 0, 1`, and for every
`b₁, b₂`, that `ε = b₁(t) + τ`, with `τ = 1` exactly in case B2 with `u = 1`.
-/

namespace ThetaLaws.Ternary.Inert259Tame

def idx (k a : Nat) : Nat := 8 * (k % 4) + a % 8
def gk (g : Nat) : Nat := g / 8
def ga (g : Nat) : Nat := g % 8
def pw (q a : Nat) : Nat := q ^ a % 4

/-- the product in `Γ` -/
def mul (q g h : Nat) : Nat := idx (gk g + gk h * pw q (ga g)) (ga g + ga h)

def phi : Nat := 1
def phiInv : Nat := 7
def tt : Nat := 8
def tInv : Nat := 24

abbrev Cls := Nat × Nat × Nat

def y1 (c : Cls) (g : Nat) : Nat := c.1 * (ga g % 2) % 2
def y2 (c : Cls) (g : Nat) : Nat := (c.2.2 * gk g + c.2.1 * (ga g / 2)) % 2

/-- `ξ(g)` as a vector of `𝔽₂³` -/
def xi (q : Nat) (c : Cls) (g : Nat) : Nat × Nat × Nat :=
  if ga g % 2 = 0 then (y1 c g, y2 c g, y2 c (mul q (mul q phiInv g) phi))
  else (y1 c g, y2 c (mul q g phi), y2 c (mul q phiInv g))

def perm (g : Nat) (v : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if ga g % 2 = 0 then v else (v.1, v.2.2, v.2.1)

def rot (v : Nat × Nat × Nat) : Nat × Nat × Nat := (v.2.2, v.1, v.2.1)

def dot (x y : Nat × Nat × Nat) : Nat := (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) % 2

def zero : Cls := (0, 0, 0)
def lam (u : Nat) : Cls := (u, u, 1)

/-- the particular solution of `db = χ ∪ χ'` for the character `a ↦ a mod 2` -/
def binom2 (z : Nat) : Nat := z * (z - 1) / 2 % 2

def zv (c : Cls) (g : Nat) : Nat := (c.2.2 * gk g + c.2.1 * (ga g / 2)) % 4

/-- the cases `0` A, `1` B1, `2` B2: the pair `(ξ, ξ')` at `u` -/
def pair (case u : Nat) : Cls × Cls :=
  if case = 0 then (zero, lam u) else if case = 1 then (lam u, zero) else (lam u, lam u)

def sol1 (case u g : Nat) : Nat :=
  ((pair case u).1.1 * (pair case u).2.1 * binom2 (ga g)) % 2

def sol2 (case u g : Nat) : Nat := if case = 2 then binom2 (zv (lam u) g) else 0

/-- a solution of `db₁ = y₁ ∪ y₁'` is `sol1` plus a character with values `d₁ₜ` at `t`, `d₁φ` at `φ` -/
def b1p (case u d1t d1p g : Nat) : Nat := (sol1 case u g + gk g * d1t + ga g * d1p) % 2

def b2p (case u d2t d2p g : Nat) : Nat :=
  if ga g % 2 = 0 then (sol2 case u g + gk g * d2t + (ga g / 2) * d2p) % 2 else 0

def bfun (q : Nat) (B1 B2 : Nat → Nat) (g : Nat) : Nat :=
  if ga g % 2 = 0 then (B1 g + B2 g + B2 (mul q (mul q phiInv g) phi)) % 2
  else (B1 g + B2 (mul q g phi) + B2 (mul q phiInv g)) % 2

def ffun (q : Nat) (c c' : Cls) (B : Nat → Nat) (g h : Nat) : Nat :=
  ((ga g % 2) * B h + dot (rot (xi q c g)) (perm g (xi q c' h))) % 2

def emul (q : Nat) (f : Nat → Nat → Nat) (x y : Nat × Nat) : Nat × Nat :=
  (mul q x.1 y.1, (x.2 + y.2 + f x.1 y.1) % 2)

def iter (q : Nat) (f : Nat → Nat → Nat) (w : Nat × Nat) : Nat → Nat × Nat
  | 0 => w
  | n + 1 => iter q f (emul q f w (tInv, f tt tInv)) n

/-- the relation word `φ t φ⁻¹ t^{-q}` in the extension defined by `M*` -/
def word (q q8 : Nat) (f : Nat → Nat → Nat) : Nat × Nat :=
  iter q f (emul q f (emul q f (phi, 0) (tt, 0)) (phiInv, f phi phiInv)) q8


/-! ## The finite check at every solution of the form `sol + character` -/

/-- the table of a function on pairs of elements of `Γ` as the bits of one number -/
def tab (F : Nat → Nat → Nat) : Nat :=
  (List.range 1024).foldl (fun acc i => acc + (F (i / 32) (i % 32) % 2) <<< i) 0

def look (T g h : Nat) : Nat := T >>> (32 * g + h) % 2

def tau (case u : Nat) : Nat := if case = 2 ∧ u = 1 then 1 else 0

def allUpTo (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- at the solution `sol + (d₁ₜ, d₁φ, d₂ₜ, d₂φ)` of the case at `q`: `db = ξ ∪ ξ'`, `M*` a cocycle, the relation word
trivial in `Γ`, and its central bit `ε = b₁(t) + τ` -/
def chk (q q8 case u d1t d1p d2t d2p : Nat) : Bool :=
  let ca := (pair case u).1
  let cb := (pair case u).2
  let B1 := b1p case u d1t d1p
  let B2 := b2p case u d2t d2p
  let B := bfun q B1 B2
  let f := ffun q ca cb B
  let T := tab f
  let L := look T
  allUpTo 32 fun g =>
    ((xi q ca g).1 + (xi q ca g).2.1 + (xi q ca g).2.2) % 2 == 0 &&
    ((xi q cb g).1 + (xi q cb g).2.1 + (xi q cb g).2.2) % 2 == 0 &&
    allUpTo 32 fun h =>
      (B1 g + B1 h + B1 (mul q g h)) % 2 == y1 ca g * y1 cb h % 2 &&
      (ga g % 2 != 0 || ga h % 2 != 0 ||
        (B2 g + B2 h + B2 (mul q g h)) % 2 == y2 ca g * y2 cb h % 2) &&
      (B g + B h + B (mul q g h)) % 2 == dot (xi q ca g) (perm g (xi q cb h)) &&
      true
  &&
    (word q q8 f).1 == 0 && (word q q8 f).2 == (d1t + tau case u) % 2

def chkAll : Bool :=
  [1, 3, 5, 7].all fun q => allUpTo 3 fun case => allUpTo 2 fun u => allUpTo 2 fun d1t => allUpTo 2 fun d1p =>
    allUpTo 2 fun d2t => allUpTo 2 fun d2p => chk q q case u d1t d1p d2t d2p


set_option maxRecDepth 100000 in
theorem t1 : chk 3 3 2 1 0 0 0 0 = true := by decide +kernel
end ThetaLaws.Ternary.Inert259Tame
