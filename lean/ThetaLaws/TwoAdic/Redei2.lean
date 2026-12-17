import ThetaLaws.TwoAdic.F2
import ThetaLaws.TwoAdic.Redei2Data

/-!
# Lemma 13: the facts at `√−2` over `ℚ(√−2)`

`proofs/two-adic.md`, Lemma 13, with part 1 of `proofs/two_adic/redei2.py`. Over `K = ℚ(√−2)` the twist is
`E_D: y² = x(x² + 4Dx + 2D²)`, and its `√−2`-Selmer matrix has one row at `√−2`, `(d, w) = 0`, where the image of
`E_D(K_v)` at `v = (√−2)` is `W(D) = ⟨−1, w⟩`. Lean computes the classes of `K_v*/K_v*²` from residues mod `4√−2` and
the Hilbert symbol from the one over `ℚ₂`, checks both against PARI, checks the points that span each `W(D)`, and
checks the shape of `W(D)` at all 16 classes of `D` and the other facts at 2 that the proof uses.

Elements of `K` are pairs `(a, b)` for `a + b√−2`. Classes are 4-bit coordinates on `−1, √−2, 1 + √−2, 3` (bit 0 for
`−1`); PARI's signature of a class is its vector of symbols against the same four.
-/

namespace ThetaLaws.TwoAdic

namespace Q2

/-- `a + b√−2` times `c + d√−2` -/
def mulK (x y : Int × Int) : Int × Int := (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `√−2^t`, `t ≥ 0` -/
def powS : Nat → Int × Int
  | 0 => (1, 0)
  | t + 1 => mulK (0, 1) (powS t)

/-- `x / √−2`, for `x` divisible by `√−2`: `(a + b√−2)/√−2 = b − (a/2)√−2` -/
def divS (x : Int × Int) : Int × Int := (x.2, -(x.1 / 2))

/-- `a + b√−2` is divisible by `√−2` -/
def divisible (x : Int × Int) : Bool := x.1 % 2 == 0

/-- the valuation at `√−2` and the unit part, with fuel -/
def split : Nat → Int × Int → Nat × (Int × Int)
  | 0, x => (0, x)
  | n + 1, x => if divisible x && x != (0, 0) then let r := split n (divS x); (r.1 + 1, r.2) else (0, x)

/-- the unit cells mod `4√−2`: `a` odd mod 8, `b` mod 4 -/
def cells : List (Int × Int) := [1, 3, 5, 7].flatMap fun a => [0, 1, 2, 3].map fun b => (a, b)

/-- equal mod `4√−2 = (8, 4√−2)` -/
def eqMod (x y : Int × Int) : Bool := (x.1 - y.1) % 8 == 0 && (x.2 - y.2) % 4 == 0

/-- reduced mod `4√−2` -/
def redMod (x : Int × Int) : Int × Int := (x.1 % 8, x.2 % 4)

/-- the squares of units mod `4√−2` -/
def squares : List (Int × Int) := cells.map fun u => redMod (mulK u u)

/-- `(−1)^{e₀}(1 + √−2)^{e₁} 3^{e₂}` -/
def unitGen (e : Nat) : Int × Int :=
  mulK (if e % 2 = 1 then (-1, 0) else (1, 0)) (mulK (if e / 2 % 2 = 1 then (1, 1) else (1, 0))
    (if e / 4 % 2 = 1 then (3, 0) else (1, 0)))

/-- the class of a unit: the `e` with `u ≡ unitGen e` times a square, mod `4√−2` -/
def unitClass (u : Int × Int) : Nat :=
  ((List.range 8).find? fun e => squares.any fun q => eqMod u (mulK (unitGen e) q)).getD 8

/-- the class of `x ≠ 0` in coordinates on `−1, √−2, 1 + √−2, 3` -/
def classOf (x : Int × Int) : Nat :=
  let r := split 64 x
  let e := unitClass r.2
  (e % 2) ||| ((r.1 % 2) <<< 1) ||| ((e / 2 % 2) <<< 2) ||| ((e / 4 % 2) <<< 3)

/-- the class of `(a + b√−2)√−2^t` -/
def classOfT (x : Int × Int) (t : Int) : Nat := classOf x ^^^ ((t % 2).toNat <<< 1)

/-- the 2-adic valuation and odd part of `n > 0` -/
def v2 : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | f + 1, n => if n % 2 == 0 && n != 0 then let r := v2 f (n / 2); (r.1 + 1, r.2) else (0, n)

/-- the Hilbert symbol over `ℚ₂` of positive or negative integers, as 0 or 1: with `a = 2^α u`, `b = 2^β v`,
`ε(u)ε(v) + α ω(v) + β ω(u)` (Serre, *A Course in Arithmetic*, III, Theorem 1) -/
def hilQ2 (a b : Int) : Nat :=
  let ra := v2 64 a.natAbs
  let rb := v2 64 b.natAbs
  let u := (if a < 0 then -1 else 1) * (ra.2 : Int)
  let w := (if b < 0 then -1 else 1) * (rb.2 : Int)
  let eps (x : Int) : Nat := ((x - 1) / 2 % 2).toNat
  let om (x : Int) : Nat := ((x * x - 1) / 8 % 2).toNat
  (eps u * eps w + ra.1 * om w + rb.1 * om u) % 2

/-- the norm to `ℚ` -/
def normK (x : Int × Int) : Int := x.1 * x.1 + 2 * x.2 * x.2

end Q2

open Q2

/-- the basis `−1, √−2, 1 + √−2, 3` -/
def basisK : List (Int × Int) := [(-1, 0), (0, 1), (1, 1), (3, 0)]

/-- **The Hilbert symbol at `√−2` on the basis**, from the one over `ℚ₂`. For `a ∈ ℚ₂`, `(a, x)_v = (a, N x)₂`
(the projection formula), which gives the rows of `−1` and 3 and, by symmetry, their columns. Then
`(x, x) = (x, −1)` gives `(√−2, √−2)` and `(1 + √−2, 1 + √−2)`, and `(−√−2, 1 + √−2) = 1` (Steinberg) gives
`(√−2, 1 + √−2) = (−1, 1 + √−2)`. -/
def gramK : List Nat :=
  let q (a : Int) (j : Nat) := hilQ2 a (normK (basisK.getD j (1, 0)))
  let row (f : Nat → Nat) := f 0 ||| (f 1 <<< 1) ||| (f 2 <<< 2) ||| (f 3 <<< 3)
  let gss := q (-1) 1
  let gmm := q (-1) 2
  let gsm := q (-1) 2
  [row (q (-1)), row fun j => [q (-1) 1, gss, gsm, q 3 1].getD j 0,
   row fun j => [q (-1) 2, gsm, gmm, q 3 2].getD j 0, row (q 3)]

/-- `(x, y)_v = −1` on classes -/
def hilK (x y : Nat) : Nat := dot (linApply gramK x) y

/-- PARI's signature of a class: its symbols against the basis -/
def sigK (x : Nat) : Nat := linApply gramK x

/-- **Lean's symbol and classes against PARI**: the Gram matrix is `nfhilbert`'s on the basis, it is symmetric and
nondegenerate, and the class Lean computes from residues has PARI's signature at all 16 representatives -/
theorem redei2_pari : gramK = redei2BasisSig ∧ (List.range 16).all (fun x => (List.range 16).all fun y =>
      hilK x y == hilK y x) = true ∧ ((List.range 16).filter fun x => sigK x == 0).length = 1 ∧
    redei2Classes.all (fun (y, k, _) => sigK (classOf y) == k) = true ∧
    ((redei2Classes.map fun (y, _, _) => classOf y).eraseDups.length = 16) := by
  decide +kernel

/-- the classes mod `4√−2` are those of `K_v*/K_v*²`: the squares of units are 2 residues, and the 16 unit cells
fall in 8 classes of 2 -/
theorem unit_classes : squares.eraseDups.length = 2 ∧ (cells.map unitClass).eraseDups.length = 8 ∧
    cells.all (fun u => unitClass u < 8) = true := by decide +kernel

/-! ## The images at `√−2` -/

/-- `x(x² + 4Dx + 2D²)` at `x = X√−2^t`, times `√−2^{4m}` with `m = max(0, −t)`, a square: all powers are `≥ 0` -/
def rhsScaled (D X : Int × Int) (t : Int) : Int × Int :=
  let m : Int := if t < 0 then -t else 0
  let p (k : Int) := powS k.toNat
  let X2 := mulK X X
  let t3 := mulK (mulK X2 X) (p (3 * t + 4 * m))
  let t2 := mulK (mulK (4, 0) (mulK D X2)) (p (2 * t + 4 * m))
  let t1 := mulK (mulK (2, 0) (mulK (mulK D D) X)) (p (t + 4 * m))
  (t3.1 + t2.1 + t1.1, t3.2 + t2.2 + t1.2)

/-- the point with `x = X√−2^t` exists over `K_v`: the right side is a nonzero square -/
def pointOK (D X : Int × Int) (t : Int) : Bool :=
  let r := rhsScaled D X t
  r != (0, 0) && classOf r == 0

/-- the span of the classes -/
def spanK (vs : List Nat) : List Nat := vs.foldl (fun W v => W ++ W.map (· ^^^ v)) [0]

/-- the classes `−1`, `√−2`, `1 + √−2`, `η = −3` -/
def negK : Nat := 1
def rtK : Nat := 2
def muK : Nat := 4
def etaK : Nat := 9

/-- the image the proof claims: `⟨−1, √−2 η^{z + c}⟩` at `D ≡ (−1)^z η^c`, `⟨−1, η⟩` at the other 12 classes -/
def wantK (k : Nat) : Nat :=
  if k == 0 || k == negK || k == etaK || k == (negK ^^^ etaK) then
    let z := (k == negK || k == (negK ^^^ etaK)).toNat
    let c := (k == etaK || k == (negK ^^^ etaK)).toNat
    rtK ^^^ ((z + c) % 2) * etaK
  else etaK

/-- **The images at `√−2`** (`redei2.part1`): at every class of `D`, the points exist, their classes span a group
of order 4 that holds `−1`, is isotropic (so `W = W^⊥`, the form being nondegenerate on 16 classes) and equals
`⟨−1, w⟩` with `w` as the proof claims -/
theorem images_sqrt2 : redei2Classes.all (fun (D, _, pts) =>
    let W := spanK (pts.map fun (a, b, t) => classOfT (a, b) t)
    let w := wantK (classOf D)
    pts.all (fun (a, b, t) => pointOK D (a, b) t) && W.eraseDups.length == 4 && W.contains negK &&
      W.all (fun x => W.all fun y => hilK x y == 0) &&
      [0, negK, w, negK ^^^ w].all (W.contains ·)) = true := by
  decide +kernel

/-! ## The other facts at 2 -/

/-- the character mod `4√−2` with value −1 on `1 + √−2`, `1 + 2√−2`, `1 + 3√−2`, as 0 or 1 -/
def epsE (u : Int × Int) : Nat :=
  let gens : List (Int × Int) := [(1, 1), (1, 2), (1, 3)]
  let tri := (List.range 64).map fun e => (e % 4, e / 4 % 4, e / 16)
  let pw (g : Int × Int) : Nat → Int × Int := fun n => (List.range n).foldl (fun acc _ => mulK acc g) (1, 0)
  let prod (e : Nat × Nat × Nat) :=
    mulK (pw (gens.getD 0 (1, 0)) e.1) (mulK (pw (gens.getD 1 (1, 0)) e.2.1) (pw (gens.getD 2 (1, 0)) e.2.2))
  ((tri.find? fun e => eqMod (prod e) u).map fun e => (e.1 + e.2.1 + e.2.2) % 2).getD 2

/-- **The facts at 2** (`redei2.part1`): `η = −3` pairs to 0 with every unit and to 1 with `√−2`; units of norm
`≡ 1 (mod 8)` are `±η^c`, of norm `≡ 3` are `±μη^e` with `e = [χ₋₈(a) χ₋₄(b) = −1]`; `(−1, −1) = (−1, √−2) = 0`; and
Lemma 1's classes: the classes orthogonal to all units are `1, η`, and those whose symbol with each unit is that of
`ε_E` are `y₀, y₀η`, `y₀ = −√−2 μ`. `epsE` is a character (a function on cells). -/
theorem facts_sqrt2 :
    cells.all (fun u => hilK etaK (classOf u) == 0) = true ∧ hilK etaK rtK = 1 ∧
    cells.all (fun (a, b) =>
      let n := (a * a + 2 * b * b) % 8
      let c := classOf (a, b)
      let e := ((a % 8 == 5 || a % 8 == 7) != (b % 4 == 3))
      (n != 1 || [0, negK, etaK, negK ^^^ etaK].contains c) &&
      (n != 3 || [if e then muK ^^^ etaK else muK, if e then negK ^^^ muK ^^^ etaK else negK ^^^ muK].contains c)) = true ∧
    hilK negK negK = 0 ∧ hilK negK rtK = 0 ∧
    (List.range 16).filter (fun k => cells.all fun u => hilK k (classOf u) == 0) = [0, etaK] ∧
    (List.range 16).filter (fun k => cells.all fun u => hilK k (classOf u) == epsE u) =
      [negK ^^^ rtK ^^^ muK, negK ^^^ rtK ^^^ muK ^^^ etaK] ∧
    cells.all (fun u => epsE u < 2) = true := by
  decide +kernel

/-- The rows the proof reads off at `√−2`: at `w = η`, `(−1, w) = (λ, w) = 0` for units and `(√−2, w) = 1`, so the
row is `b = 0`; at `w = √−2 η^{z+c}`, `(−1, w) = 0`, `(√−2, w) = z + c`, and `(λ, w) = (λ, √−2)` for `λ = ±η^α`, which is
`α`. -/
theorem rows_sqrt2 : [0, 1].all (fun zc =>
    let w := rtK ^^^ zc * etaK
    hilK negK w == 0 && hilK rtK w == zc &&
      [0, 1].all fun sg => [0, 1].all fun al => hilK (sg * negK ^^^ al * etaK) w == al) = true ∧
    hilK negK etaK = 0 ∧ hilK rtK etaK = 1 ∧ cells.all (fun u => hilK (classOf u) etaK == 0) = true := by
  decide +kernel

end ThetaLaws.TwoAdic
