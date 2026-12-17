import ThetaLaws.Pairing.Lw

/-!
# The finite check of (82): both identities at every class of `β`

`proofs/two-adic-2.md`, Section 10, with `proofs/two_adic/fisher2.py`. For `β = b₀ + b₁σ` a unit of `𝒪_w` with
`N(β) ≡ 9 (mod 16)`, `λ = N_{L/K}(β) = b₀² - εν b₁²` and `x = ±1` with `xλ` a square at `ν`:

* row (I), `ε = 1`, `ξ = λ`: `(X, -ν)_ν = (σ, β)_w`;
* row (II), `ε = -1`, `ξ = 1`: `(X, ν)_ν = (σ', β')_w`.

`X = L_A L_B(P)` at a point `P = (l, m, s, t)` of `C₂` over `K_ν`. Here `P` has `(l, m, s)` an exact point of the
fixed cone (`W = xs²` in (I), `V = t²` in (II)) and the other coordinate a root of `λV(l, m)` (I) or `DW(l, m)` (II),
which is `ν²` times a unit square. The plane through the cone point that depends on `β` is `ν Y`, with
`Y = c₀l + c₁m - (1 - ν)νt₁` in (I) and `Y = c₀l + c₁m - λ(1 + ν)νs₁` in (II), `t₁, s₁` the unit roots. The check
reduces `b₀, b₁` mod `ν⁸`, which fixes `λ` mod `ν¹⁰`, the root mod `ν⁸` and `Y` mod `ν⁸`. Where `v(Y) ≤ 3`, that
fixes the class of `Y`. The bridge to `K_ν` itself is `Bridge82.lean`.
-/

namespace ThetaLaws.Pairing

open Zn

/-- `W(l, m) = (1 + ν)(l² - m²) - 2lm` -/
def Wq (l m : Zn) : Zn := (1 + nu) * (l * l - m * m) - ofInt 2 * (l * m)

/-- `V(l, m) = (1 - ν)(l² - m²) - 2lm` -/
def Vq (l m : Zn) : Zn := (1 - nu) * (l * l - m * m) - ofInt 2 * (l * m)

/-- `λ = N(β) = b₀² - εν b₁²` -/
def lam (ε : Int) (b0 b1 : Zn) : Zn := b0 * b0 - ofInt ε * (nu * (b1 * b1))

/-- `N(λ) ≡ 9 (mod 16)`, read from `λ mod ν⁵` -/
def classB (l : Zn) : Bool := norm (rd 5 l) % 16 == 9

/-- `x = 1` where `λ` is a square at `ν`, else `-1` -/
def xOf (l : Zn) : Int := if inMask5 sqMask l then 1 else -1

/-- a root mod `ν⁸` of a unit square `u` known mod `ν¹⁰`: a root mod `ν³`, then one digit at a time, as
`(t + ν^(j-2))² ≡ t² - ν^j t (mod ν^(j+1))` -/
def root (u : Zn) : Zn :=
  let t0 := (units3.find? fun t => rd 5 (t * t - u) == 0).getD 1
  rd 8 ([5, 6, 7, 8, 9].foldl (fun t j => if rd (j + 1) (t * t - u) == 0 then t else t + pw (j - 2)) t0)

/-- a point of the fixed cone: `(l, m, s)` with `W = xs²` (I) or `(l, m, t)` with `V = t²` (II); the other form is
`ν^(2j) r` there, and the fixed plane is `ν^e p` -/
structure Cand where
  l : Zn
  m : Zn
  s : Zn
  j : Nat
  r : Zn
  e : Nat
  p : Zn
deriving Repr

/-- the plane at `(1, x, ν)` on `W = xs²`: `((1 + ν) - x, -((1 + ν)x + 1), -xν)` -/
def planeA (x : Int) (c : Cand) : Zn :=
  ((1 + nu) - ofInt x) * c.l - ((1 + nu) * ofInt x + 1) * c.m - ofInt x * nu * c.s

/-- the plane at `(1, 1, ν)` on `V = t²`: `(-ν, ν - 2, -ν)` -/
def planeB (c : Cand) : Zn := -(nu * c.l) + (nu - ofInt 2) * c.m - nu * c.s

/-- the points of row (I), for `x = 1` and `x = -1` -/
def candsI (x : Int) : List Cand :=
  if x = 1 then
    [⟨⟨-3, 3⟩, ⟨5, 9⟩, ⟨22, 1⟩, 1, ⟨-25, 106⟩, 4, ⟨1, -12⟩⟩,
     ⟨⟨7, 4⟩, ⟨7, 4⟩, ⟨8, -7⟩, 1, ⟨17, 56⟩, 4, ⟨-7, -4⟩⟩]
  else
    [⟨⟨-13, -17⟩, ⟨-11, -13⟩, ⟨-22, -17⟩, 1, ⟨-359, 182⟩, 4, ⟨17, -20⟩⟩,
     ⟨⟨-23, -20⟩, ⟨-9, -20⟩, ⟨-8, -17⟩, 1, ⟨-1377, 584⟩, 4, ⟨17, -20⟩⟩]

/-- the points of row (II) -/
def candsII : List Cand :=
  [⟨⟨7, 4⟩, ⟨7, 4⟩, ⟨8, -7⟩, 1, ⟨17, 56⟩, 4, ⟨-7, -4⟩⟩,
   ⟨⟨-3, 5⟩, ⟨5, 7⟩, ⟨10, -7⟩, 1, ⟨-201, 38⟩, 4, ⟨-7, -4⟩⟩]

/-- the data are what they say: on the cone, the other form `ν^(2j) r` with `r` a unit, the plane `ν^e p` with `p`
a unit -/
def candOK (x : Int) (c : Cand) (row1 : Bool) : Bool :=
  if row1 then
    Wq c.l c.m == ofInt x * (c.s * c.s) && Vq c.l c.m == pw (2 * c.j) * c.r && isUnit c.r &&
      planeA x c == pw c.e * c.p && isUnit c.p
  else
    Vq c.l c.m == c.s * c.s && Wq c.l c.m == pw (2 * c.j) * c.r && isUnit c.r && planeB c == pw c.e * c.p &&
      isUnit c.p

theorem cands_ok : (candsI 1).all (candOK 1 · true) = true ∧ (candsI (-1)).all (candOK (-1) · true) = true ∧
    candsII.all (candOK 1 · false) = true := by decide +kernel

/-- row (I) at one candidate: `(X, -ν)_ν` with `(-ν, ·)` read from the mask `mk`, or `none` where the candidate does
not fix it. The conditions are what `Bridge82.lean` uses: a unit root `t` of `u = λr` mod `ν¹⁰`, and
`Y mod ν⁸ = ν^v Y'` with `v ≤ 3` and `Y'` a unit. -/
def symIm (mk : Nat) (b0 b1 : Zn) (c : Cand) : Option Int :=
  let lm := lam 1 b0 b1
  let z0 := b0 - nu * b1
  let z1 := b1 - b0
  let u := lm * c.r
  let t := root u
  let Y := rd 8 (((1 - nu) * z0) * c.l - (z0 + ofInt 2 * z1) * c.m - (1 - nu) * (pw c.j * t))
  let v := vmod 8 Y
  let Y' := strip v Y
  if isUnit t && rd 10 (t * t - u) == 0 && v ≤ 3 && pw v * Y' == Y && isUnit Y' then
    some (critM mk c.p * critM mk Y')
  else none

def symI := symIm mnuMask

/-- `w = β'(1 + σ')`, times `u' = σ'³ + σ'² - 1 = -(1 + ν) - νσ'` where `x = -1` -/
def wOf (x : Int) (b0 b1 : Zn) : Zn × Zn :=
  let w0 := b0 - nu * b1
  let w1 := b0 + b1
  if x = 1 then (w0, w1) else
    let u0 := -(1 + nu)
    let u1 := -nu
    (w0 * u0 - nu * (w1 * u1), w0 * u1 + w1 * u0)

/-- row (II) at one candidate: `(X, ν)_ν`, or `none` -/
def symII (b0 b1 : Zn) (c : Cand) : Option Int :=
  let lm := lam (-1) b0 b1
  let x := xOf lm
  let w := wOf x b0 b1
  let D := ofInt x * lm
  let u := D * c.r
  let t := root u
  let Y := rd 8 ((D * ((1 + nu) * w.1)) * c.l + (D * (ofInt 2 * w.2 - w.1)) * c.m -
    lm * ((1 + nu) * (pw c.j * t)))
  let v := vmod 8 Y
  let Y' := strip v Y
  if isUnit t && rd 10 (t * t - u) == 0 && v ≤ 3 && pw v * Y' == Y && isUnit Y' then
    some (critM nuMask c.p * critM nuMask Y')
  else none

/-- the first candidate that fixes the symbol -/
def firstSome (f : Cand → Option Int) : List Cand → Option Int
  | [] => none
  | c :: cs => match f c with
    | some s => some s
    | none => firstSome f cs

/-- the identity at one class: skipped outside `N(β) ≡ 9 (mod 16)`, else the symbol equals `(σ, β)_w` -/
def okI (b0 b1 : Zn) : Bool :=
  let lm := lam 1 b0 b1
  !classB lm || (isUnit lm && inMask5 sqMask (ofInt (xOf lm) * lm) &&
    firstSome (symI b0 b1) (candsI (xOf lm)) == some (critL 1 b0 b1))

def okII (b0 b1 : Zn) : Bool :=
  let lm := lam (-1) b0 b1
  !classB lm || (isUnit lm && inMask5 sqMask (ofInt (xOf lm) * lm) &&
    firstSome (symII b0 b1) candsII == some (critL (-1) b0 b1))

/-- every class of `(b₀ mod ν⁸, b₁ mod ν⁸)` with `b₀` a unit and `a ≡ b₀.a (mod 16)` fixed -/
def chunk (ok : Zn → Zn → Bool) (a : Nat) : Bool :=
  (List.range 16).all fun b => (reps 8).all fun b1 => ok ⟨a, b⟩ b1

end ThetaLaws.Pairing
