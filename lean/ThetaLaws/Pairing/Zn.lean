/-!
# `ℤ[√-2]` as integer pairs, and its residues mod powers of `ν`

`a + bν` is the pair `⟨a, b⟩`, with `ν² = -2`. The ideal `ν^k` is `2^⌈k/2⌉ℤ + 2^⌊k/2⌋ℤν`, so `rd k` reduces the
first coordinate mod `2^⌈k/2⌉` and the second mod `2^⌊k/2⌋`. A unit of `𝒪 = ℤ₂[ν]` has odd first coordinate,
and its class mod squares is fixed by its residue mod `ν⁵ = 4ν` (the local square theorem). The residues mod `ν⁵`
are keyed by `4(a mod 8) + (b mod 4) < 32`, and sets of them are 32-bit masks.
-/

namespace ThetaLaws.Pairing

/-- `a + bν` in `ℤ[ν]`, `ν² = -2` -/
structure Zn where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Zn

instance : Add Zn := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Zn := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg Zn := ⟨fun x => ⟨-x.a, -x.b⟩⟩
/-- `(a + bν)(c + dν) = (ac - 2bd) + (ad + bc)ν` -/
instance : Mul Zn := ⟨fun x y => ⟨x.a * y.a - 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩⟩
instance : OfNat Zn n := ⟨⟨n, 0⟩⟩

/-- `ν = √-2` -/
def nu : Zn := ⟨0, 1⟩

/-- an integer as an element -/
def ofInt (n : Int) : Zn := ⟨n, 0⟩

/-- the norm `a² + 2b²` -/
def norm (x : Zn) : Int := x.a * x.a + 2 * (x.b * x.b)

@[simp] theorem add_a (x y : Zn) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Zn) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : Zn) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Zn) : (x - y).b = x.b - y.b := rfl
@[simp] theorem neg_a (x : Zn) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Zn) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : Zn) : (x * y).a = x.a * y.a - 2 * (x.b * y.b) := rfl
@[simp] theorem mul_b (x y : Zn) : (x * y).b = x.a * y.b + x.b * y.a := rfl

theorem ext {x y : Zn} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

/-- the norm is multiplicative -/
theorem norm_mul (x y : Zn) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]; grind

/-- `ν^j` -/
def pw : Nat → Zn
  | 0 => 1
  | n + 1 => pw n * nu

/-- the residue mod `ν^k`: `a mod 2^⌈k/2⌉`, `b mod 2^⌊k/2⌋` -/
def rd (k : Nat) (x : Zn) : Zn := ⟨x.a % 2 ^ ((k + 1) / 2), x.b % 2 ^ (k / 2)⟩

/-- `x/ν = b - (a/2)ν`, exact when `ν ∣ x` -/
def divNu (x : Zn) : Zn := ⟨x.b, -(x.a / 2)⟩

/-- `x/ν^v` -/
def strip : Nat → Zn → Zn
  | 0, x => x
  | v + 1, x => strip v (divNu x)

/-- the valuation of `x` mod `ν^k`, or `k` when `x ≡ 0` -/
def vmod (k : Nat) (x : Zn) : Nat :=
  ((List.range k).find? fun v => rd (v + 1) x != 0).getD k

/-- a unit of `𝒪`: odd first coordinate -/
def isUnit (x : Zn) : Bool := x.a % 2 == 1

/-- the canonical representatives mod `ν^k` -/
def reps (k : Nat) : List Zn :=
  (List.range (2 ^ ((k + 1) / 2))).flatMap fun (a : Nat) =>
    (List.range (2 ^ (k / 2))).map fun (b : Nat) => (⟨(a : Int), (b : Int)⟩ : Zn)

/-- the key `4a + b` of a residue mod `ν⁵`, `a < 8`, `b < 4` -/
def key5 (x : Zn) : Nat := (rd 5 x).a.toNat * 4 + (rd 5 x).b.toNat

/-- the mask of a list of residues mod `ν⁵` -/
def mask5 (xs : List Zn) : Nat := xs.foldl (fun m x => m ||| (1 <<< key5 x)) 0

/-- `x mod ν⁵` lies in the set of the mask -/
def inMask5 (m : Nat) (x : Zn) : Bool := m.testBit (key5 x)

end Zn

open Zn

/-! ## Squares and norms mod `ν⁵` -/

/-- the units mod `ν³` and `ν⁵` -/
def units3 : List Zn := (reps 3).filter isUnit
def units5 : List Zn := (reps 5).filter isUnit

/-- the unit squares: `s² mod ν⁵` depends only on `s mod ν³` -/
def sqList : List Zn := units3.map fun s => s * s

/-- `z² - a y²` over `z mod ν³` and `y mod ν²`, which fix it mod `ν⁵` when `ν ∣ a` -/
def normList (a : Zn) : List Zn :=
  (reps 3).flatMap fun z => (reps 2).map fun y => z * z - a * (y * y)

/-- `u` is a unit square mod `ν⁵` -/
def isSq (u : Zn) : Bool := sqList.any fun s => rd 5 s == rd 5 u

/-- `u ≡ z² - a y² (mod ν⁵)` for some `z, y` -/
def isNormK (a u : Zn) : Bool := (normList a).any fun n => rd 5 n == rd 5 u

/-- the finite Hilbert criterion: `1` if `u` is a norm from `K_ν(√a)` mod `ν⁵`, else `-1` -/
def critK (a u : Zn) : Int := if isNormK a u then 1 else -1

/-- the same sets as masks, entered as literals and checked below -/
def sqMask : Nat := 0x40000010
def nuMask : Nat := 0x702080d0
def mnuMask : Nat := 0xd0802070

/-- the criterion read from a mask -/
def critM (m : Nat) (u : Zn) : Int := if inMask5 m u then 1 else -1

/-- the masks agree with the lists at every unit mod `ν⁵` -/
theorem masks_ok : units5.all (fun u => isSq u == inMask5 sqMask u && critK nu u == critM nuMask u &&
    critK (-nu) u == critM mnuMask u) = true := by decide +kernel

/-- the classes: two unit squares mod `ν⁵`, eight norms from each of `K_ν(√ν)` and `K_ν(√-ν)`, of index 2
in the sixteen units, as local class field theory requires -/
theorem mask_counts : (units5.filter fun u => inMask5 sqMask u).length = 2 ∧
    (units5.filter fun u => inMask5 nuMask u).length = 8 ∧
    (units5.filter fun u => inMask5 mnuMask u).length = 8 ∧ units5.length = 16 := by decide +kernel

end ThetaLaws.Pairing
