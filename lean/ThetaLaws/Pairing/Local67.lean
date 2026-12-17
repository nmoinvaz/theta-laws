import ThetaLaws.Pairing.Two

/-!
# Law (67): the local identity on residues

`two-adic.md`, Section 8, and `cassels7.py`: at each place `v` of `K` over 2 and each `β ∈ 𝒪_w*` with
`λ = N(β) ≡ 1 (mod 4)`, `A_v = R_v`, where

  `A_v = (L₁L₃(P), λ)_v`, `P ∈ D_Λ(ℚ₂)`, `R_v = (2z, λ)_v (β₀, −sλ)_v (γσ, β)_w`.

`zb = false` is `z₇`, where `z ≡ 38 (mod 64)`, `s ≡ 3 (mod 8)` and `M_w = ℚ₂(σ)` is ramified with `𝒪_w = ℤ₂[σ]`;
`β = b₀ + b₁σ`, `2β₀ = 2b₀`, `2β₁ = 2b₁`. `zb = true` is `z̄₇`, where `z ≡ 27 (mod 64)`, `s ≡ 5 (mod 8)` and `M_w` is
unramified with `𝒪_w = ℤ₂[ω]`, `ω = (1 + σ)/2`; `β = b₀ + b₁ω`, `2β₀ = 2b₀ + b₁`, `2β₁ = b₁`, and `N(ω) = 1/z`.

As `λ ≡ 1 (mod 4)`, `ε(λ) = 0`, so `(x, λ) = (−1)^(v(x) ω(λ))`: `A_v` and `(2z, λ)` need only valuations, and both are
1 where `λ ≡ 1 (mod 8)`. The points are projective, `(z₁ : z₂ : z₃ : t)` with `z₁² − z₂² = e₂t²` and
`λz₂² − z₃² = λst²`, from a short list of `(t, z₂)` per place (`cands`): `z₁` is a root of `z₂² + e₂t²`, fixed with
`L₃` for the whole place, and `z₃` a root of `λ(z₂² − st²)`, which depends on `λ` mod 64. The check runs over the
classes of `(b₀, b₁)` mod 64 and needs one candidate per class whose `v(2L₁)` the class fixes.
-/

namespace ThetaLaws.Pairing.P67

open Z2

/-! ## The two places -/

/-- `z mod 64` -/
def zr : Bool → Int
  | false => 38
  | true => 27

/-- `1/z mod 64` at `z̄₇` -/
def zir : Int := 19

def sR (zb : Bool) : Int := 2 * zr zb - 1

def e2R (zb : Bool) : Int := -10 - zr zb

/-- `N(β)` on coordinates -/
def lamI : Bool → Int → Int → Int
  | false, b0, b1 => b0 * b0 - sR false * b1 * b1
  | true, b0, b1 => b0 * b0 + b0 * b1 + zir * b1 * b1

def lamR (zb : Bool) (b0 b1 : Int) : Int := lamI zb b0 b1 % 64

/-- `2β₀` and `2β₁` -/
def c0R : Bool → Int → Int → Int
  | false, b0, _ => 2 * b0
  | true, b0, b1 => 2 * b0 + b1

def c1R : Bool → Int → Int → Int
  | false, _, b1 => 2 * b1
  | true, _, b1 => b1

theorem zr_root : ∀ zb, (zr zb * zr zb - zr zb + 2) % 64 = 0 := by decide

theorem zir_inv : (zr true * zir) % 64 = 1 := by decide

/-! ## Valuations and square classes -/

/-- `x = 2^a o` with `o` odd, for `x ≢ 0 (mod 2^m)` -/
def split2 : Nat → Int → Nat × Int
  | 0, x => (0, x)
  | m + 1, x => if x % 2 = 0 then ((split2 m (x / 2)).1 + 1, (split2 m (x / 2)).2) else (0, x)

/-- `x ≡ 2^a o (mod 2^m)`, `a < m`, `o` odd -/
def splitOK (m : Nat) (x : Int) (a : Nat) (o : Int) : Bool :=
  decide (a < m) && o % 2 == 1 && x % 2 ^ m == 2 ^ a * o

/-- an odd root of `w` mod `2^m`, digit by digit -/
def hroot (m : Nat) (w : Int) : Int :=
  (List.range (m - 3)).foldl
    (fun t i => if (t * t - w) % 2 ^ (i + 4) == 0 then t else t + 2 ^ (i + 2)) 1

def sqc (m : Nat) (w : Int) : Nat × Int :=
  let d := split2 m (w % 2 ^ m)
  (d.1 / 2, hroot (m - d.1) d.2)

/-- `w ≡ 4^j t² (mod 2^m)`, `t` odd, `2j + 3 ≤ m` -/
def sqOK (m : Nat) (w : Int) (j : Nat) (t : Int) : Bool :=
  decide (2 * j + 3 ≤ m) && t % 2 == 1 && w % 2 ^ m == 4 ^ j * (t * t) % 2 ^ m

/-! ## `(γσ, β)_w` on units -/

/-- multiplication in `𝒪_w / 8`: `σ² = s` at `z₇`, `ω² = ω − 1/z` at `z̄₇` -/
def mulW : Bool → Int × Int → Int × Int → Int × Int
  | false, x, y => ((x.1 * y.1 + sR false * x.2 * y.2) % 8, (x.1 * y.2 + x.2 * y.1) % 8)
  | true, x, y => ((x.1 * y.1 - zir * x.2 * y.2) % 8, (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) % 8)

/-- `γσ / 4` at `z₇`, `γσ` at `z̄₇`, mod 8: `γσ = z⁴s + (4(1 − z) + z³)σ` -/
def gW (zb : Bool) : Int × Int :=
  let z := zr zb
  let c0 := z ^ 4 * sR zb
  let c1 := 4 * (1 - z) + z ^ 3
  if zb then ((c0 - c1) % 8, (2 * c1) % 8) else ((c0 / 4) % 8, (c1 / 4) % 8)

def normW (zb : Bool) (b0 b1 : Int) : Int := lamI zb b0 b1

def unitW (zb : Bool) (b0 b1 : Int) : Bool := normW zb b0 b1 % 2 == 1

def pairs8 : List (Int × Int) := (List.range 64).map fun i => ((i / 8 : Nat), (i % 8 : Nat))

/-- the unit norms `x² − gy²` mod 8 of `M_w(√γσ)`, as a 64-bit mask on `8b₀ + b₁` -/
def normMask (zb : Bool) : Nat :=
  let sqs := pairs8.map fun x => mulW zb x x
  let g := gW zb
  let ns := sqs.flatMap fun x => sqs.map fun y =>
    let gy := mulW zb g y
    ((x.1 - gy.1) % 8, (x.2 - gy.2) % 8)
  pairs8.foldl (fun m p => if unitW zb p.1 p.2 && ns.contains p then m ||| 2 ^ (8 * p.1 + p.2).toNat else m) 0

def wMask : Bool → Nat
  | false => 0x110011aa110011aa
  | true => 0xb4aa0f221e00a588

theorem wMask_ok : ∀ zb, normMask zb = wMask zb := by decide +kernel

def inMask (zb : Bool) (p : Int × Int) : Bool := (wMask zb >>> (8 * p.1 + p.2).toNat) % 2 == 1

/-- the masked classes are units, a subgroup of index 2 of `(𝒪_w/8)*`: 16 of 32 at `z₇`, 24 of 48 at `z̄₇` -/
theorem wMask_group : ∀ zb, (pairs8.filter (inMask zb)).all (fun p => unitW zb p.1 p.2) = true ∧
    (pairs8.filter (inMask zb)).all (fun p => (pairs8.filter (inMask zb)).all fun q => inMask zb (mulW zb p q)) = true ∧
    2 * (pairs8.filter (inMask zb)).length = (pairs8.filter fun p => unitW zb p.1 p.2).length := by
  decide +kernel

/-- the criterion: `1` on the unit norms mod 8, `−1` on the other units -/
def critW (zb : Bool) (b0 b1 : Int) : Int := if (wMask zb >>> (8 * b0 + b1).toNat) % 2 = 1 then 1 else -1

/-! ## The points -/

/-- `(t, z₂)`, `z₁ ≡ 2^j₁ t₁ (mod 2^(5 − j₁))` with `z₁² = z₂² + e₂t²`, and `L₃ ≡ 2^v₃ o₃ (mod 2^(5 − j₁))` -/
structure Cand where
  T : Int
  Z2 : Int
  j1 : Nat
  t1 : Int
  v3 : Nat
  o3 : Int
deriving DecidableEq

def cands : Bool → List Cand
  | false => [⟨4, 1, 0, 1, 2, 1⟩, ⟨4, 3, 0, 29, 2, 1⟩, ⟨2, 1, 0, 1, 2, 1⟩, ⟨2, 3, 0, 29, 2, 1⟩]
  | true => [⟨4, 1, 0, 25, 0, 29⟩, ⟨4, 3, 0, 21, 0, 11⟩, ⟨1, 13, 1, 1, 3, 1⟩, ⟨1, 3, 1, 5, 1, 5⟩]

def XE (zb : Bool) (c : Cand) : Int := c.Z2 * c.Z2 + e2R zb * c.T * c.T

def L3E (zb : Bool) (c : Cand) : Int := 2 * zr zb * (2 ^ c.j1 * c.t1) + zr zb ^ 3 * c.Z2 - e2R zb * c.T

def candOK (zb : Bool) (c : Cand) : Bool :=
  sqOK 6 (XE zb c) c.j1 c.t1 && splitOK (5 - c.j1) (L3E zb c) c.v3 c.o3

theorem cands_ok : ∀ zb, (cands zb).all (candOK zb) = true := by decide

/-! ## The identity at one class -/

/-- `v(2z)` -/
def vz : Bool → Nat
  | false => 2
  | true => 1

theorem vz_ok : ∀ zb, splitOK 6 (2 * zr zb) (vz zb) (if zb then 27 else 3) = true := by decide

/-- `λ(z₂² − st²)`, the square of `z₃` -/
def qE (zb : Bool) (b0 b1 : Int) (c : Cand) : Int := lamR zb b0 b1 * (c.Z2 * c.Z2 - sR zb * c.T * c.T)

/-- `2L₁ = 2β₀z₂ − 2z₃ − s(2β₁)t` at `z₃ ≡ 2^j₃ t₃` -/
def rhoE (zb : Bool) (b0 b1 : Int) (c : Cand) (j3 : Nat) (t3 : Int) : Int :=
  c0R zb b0 b1 * c.Z2 - 2 * (2 ^ j3 * t3) - sR zb * c1R zb b0 b1 * c.T

/-- `−sλ mod 8` -/
def wR (zb : Bool) (b0 b1 : Int) : Int := (-sR zb * lamR zb b0 b1) % 8

/-- `(β₀, −sλ) = (2 · 2β₀, −sλ)`, from `2β₀ = 2^a o` -/
def R2 (zb : Bool) (b0 b1 : Int) : Int :=
  let w := wR zb b0 b1
  let d := split2 6 (c0R zb b0 b1 % 64)
  if w = 1 then 1 else sgn (eps (d.2 % 4) * eps w + ((d.1 + 1 : Nat) : Int) * omg w)

def R2ok (zb : Bool) (b0 b1 : Int) : Bool :=
  let d := split2 6 (c0R zb b0 b1 % 64)
  wR zb b0 b1 == 1 || (splitOK 6 (c0R zb b0 b1) d.1 d.2 && decide (d.1 + 2 ≤ 6))

/-- `R_v` -/
def Rv (zb : Bool) (b0 b1 : Int) : Int :=
  sgn ((vz zb : Int) * omg (lamR zb b0 b1)) * R2 zb b0 b1 * critW zb (b0 % 8) (b1 % 8)

/-- the identity at the point of `c`, with `z₃ ≡ 2^j₃ t₃` and `2L₁ ≡ 2^a₁ o₁`: `A_v = (2 · 2L₁ · L₃, λ)` -/
def okCandW (zb : Bool) (b0 b1 : Int) (c : Cand) (j3 : Nat) (t3 : Int) (a1 : Nat) (o1 : Int) : Bool :=
  sqOK 6 (qE zb b0 b1 c) j3 t3 && splitOK (6 - j3) (rhoE zb b0 b1 c j3 t3) a1 o1 &&
    sgn (((1 + a1 + c.v3 : Nat) : Int) * omg (lamR zb b0 b1)) == Rv zb b0 b1

def okCand (zb : Bool) (b0 b1 : Int) (c : Cand) : Bool :=
  let s3 := sqc 6 (qE zb b0 b1 c)
  let d1 := split2 (6 - s3.1) (rhoE zb b0 b1 c s3.1 s3.2 % 2 ^ (6 - s3.1))
  okCandW zb b0 b1 c s3.1 s3.2 d1.1 d1.2

/-- the class `(b₀, b₁) mod 64`, skipped unless `λ ≡ 1 (mod 4)` -/
def okClass (zb : Bool) (b0 b1 : Int) : Bool :=
  lamR zb b0 b1 % 4 != 1 ||
    (unitW zb (b0 % 8) (b1 % 8) && wR zb b0 b1 % 2 == 1 && R2ok zb b0 b1 && (cands zb).any (okCand zb b0 b1))

/-- every class `(b₀, b₁) mod 64` -/
def allClasses (zb : Bool) : Bool :=
  (List.range 64).all fun (i : Nat) => (List.range 64).all fun (j : Nat) => okClass zb (i : Int) (j : Int)

/-- the classes with `λ ≡ 1 (mod 4)` -/
def nClasses (zb : Bool) : Nat :=
  ((List.range 64).flatMap fun (i : Nat) =>
    (List.range 64).map fun (j : Nat) => lamR zb (i : Int) (j : Int) % 4 == 1).count true

/-! ## A control -/

/-- the identity without `(γσ, β)_w` -/
def okClassCtrl (zb : Bool) (b0 b1 : Int) : Bool :=
  lamR zb b0 b1 % 4 != 1 || (cands zb).any fun c =>
    let s3 := sqc 6 (qE zb b0 b1 c)
    let d1 := split2 (6 - s3.1) (rhoE zb b0 b1 c s3.1 s3.2 % 2 ^ (6 - s3.1))
    sqOK 6 (qE zb b0 b1 c) s3.1 s3.2 && splitOK (6 - s3.1) (rhoE zb b0 b1 c s3.1 s3.2) d1.1 d1.2 &&
      sgn (((1 + d1.1 + c.v3 : Nat) : Int) * omg (lamR zb b0 b1)) ==
        sgn ((vz zb : Int) * omg (lamR zb b0 b1)) * R2 zb b0 b1

end ThetaLaws.Pairing.P67
