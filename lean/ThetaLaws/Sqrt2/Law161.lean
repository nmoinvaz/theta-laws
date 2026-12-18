/-!
# Laws (161) and (162): the roots of unity

`proofs/sqrt-2.md`, "## The roots of unity in laws (161) and (162)". With `M = ℚ(ζ₈)`, `τ : ζ₈ ↦ ζ₈³`,
`ε = 1 + √2`, `γ = 2/ε`, `δ = 8/ε` and `κ = √2 (1 - ζ₈)`, (161) and (162) over (160) are `W = c Ω(n)` and
`W₃ = c₃ Ω₃(n)`. The prime case rests on Artin reciprocity for `M(γ^{1/4})` and `M(δ^{1/8})` over `K = ℚ(√-2)`, and
the composite case on an identity of the eighth roots of unity `c` and `c₃` at the classes of the two factors mod 16.
Core Lean only.

## Formalized

* `gam_tau`, `gam_kummer`: `γ τ(γ) = -4 = (1 + i)⁴`, so `τ(γ)/γ³ = ((1 + i)/γ)⁴` and `M(γ^{1/4})/K` is abelian.
* `del_tau`, `del_kummer`: `δ τ(δ) = -64` and `(1 + ζ₈)⁸ δ⁴ = -2¹⁴`, so `τ(δ)/δ³ = ((1 + ζ₈)/2)⁸` and
  `M(δ^{1/8})/K` is abelian.
* `del_kappa`: `δ = ζ₈ κ³ τ(κ)`, the root in the last case of the composite step for `W₃`.
* `law161_composite`: the composite step's identities for `c` and `c₃` at all 4096 pairs of classes of `λ₁` and `λ'`
  mod 16 up to sign.

## Not formalized

Artin reciprocity and Kummer theory, the formal group at `λ`, the prime case at one prime of each class mod 32,
checked by `proofs/sqrt-2/roots161.py`, and the conductor bound in `ℚ₂(√-2)`.
-/

namespace ThetaLaws.Sqrt2.Roots161

/-- `ℤ[ζ₈]`: `a + b ζ + c ζ² + d ζ³` with `ζ⁴ = -1` -/
structure Z8 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

namespace Z8

instance : Mul Z8 :=
  ⟨fun u v =>
    ⟨u.a * v.a - u.b * v.d - u.c * v.c - u.d * v.b,
     u.a * v.b + u.b * v.a - u.c * v.d - u.d * v.c,
     u.a * v.c + u.b * v.b + u.c * v.a - u.d * v.d,
     u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a⟩⟩

instance : Add Z8 := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩⟩

/-- the rational integer `n` -/
def ofInt (n : Int) : Z8 := ⟨n, 0, 0, 0⟩

/-- `τ : ζ ↦ ζ³`, which fixes `√-2 = ζ + ζ³` -/
def tau (u : Z8) : Z8 := ⟨u.a, u.d, -u.c, u.b⟩

def pow (u : Z8) : Nat → Z8
  | 0 => ofInt 1
  | k + 1 => pow u k * u

end Z8

open Z8

def zeta : Z8 := ⟨0, 1, 0, 0⟩
/-- `i = ζ²` -/
def imag : Z8 := ⟨0, 0, 1, 0⟩
/-- `γ = 2/ε = 2√2 - 2`, `√2 = ζ - ζ³` -/
def gam : Z8 := ⟨-2, 2, 0, -2⟩
/-- `δ = 8/ε = 4γ` -/
def del : Z8 := ⟨-8, 8, 0, -8⟩
/-- `κ = √2 (1 - ζ) = -1 + ζ - ζ² - ζ³` -/
def kap : Z8 := ⟨-1, 1, -1, -1⟩

theorem tau_sqrt_neg_two : tau ⟨0, 1, 0, 1⟩ = ⟨0, 1, 0, 1⟩ := by decide

theorem gam_tau : tau gam * gam = ofInt (-4) := by decide

theorem gam_kummer : pow (ofInt 1 + imag) 4 = ofInt (-4) := by decide

theorem del_tau : tau del * del = ofInt (-64) := by decide

theorem del_kummer : pow (ofInt 1 + zeta) 8 * pow del 4 = ofInt (-16384) := by decide

theorem del_kappa : del = zeta * pow kap 3 * tau kap := by decide

/-! ## The composite step on classes mod 16

`λ = x + y√-2` is taken mod 16 with `x ≡ 1, 3 (mod 8)`, so `x ∈ {1, 3, 9, 11}`; `-λ` is the other sign. Roots of unity
are exponents of `ζ` mod 8, and a sign is `0` or `4`. -/

/-- `n mod 16` -/
def nRes (x y : Nat) : Nat := (x * x + 2 * y * y) % 16

/-- `χ₈(x) = 1` -/
def chi8One (x : Nat) : Bool := x % 8 == 1 || x % 8 == 7

/-- `σ = 1`, with `σ` of (160): `χ₋₄(x) (-1)^{y/2}` at `y` even, `-χ₋₄(y)` at `y` odd -/
def sigOne (x y : Nat) : Bool := if y % 2 == 0 then (x % 4 == 1) == (y % 4 == 0) else y % 4 == 3

/-- `c = χ₈(x) σ ζ^{-xy}` -/
def cExp (x y : Nat) : Nat := (8 - x * y % 8 + if chi8One x == sigOne x y then 0 else 4) % 8

/-- `c₃ = s_n σ ζ^{xy/2}` at `n ≡ 1`, `s_n = (-1)^{(n-1)/8}`, and `σ ζ^{(xy-1)/2}` at `n ≡ 3 (mod 8)` -/
def c3Exp (x y : Nat) : Nat :=
  if nRes x y % 8 == 1 then
    (x * (y / 2) % 8 + if (nRes x y == 1) == sigOne x y then 0 else 4) % 8
  else
    ((x * y % 16 - 1) / 2 + if sigOne x y then 0 else 4) % 8

/-- the generator with `x ≡ 1, 3 (mod 8)` -/
def norm16 (x y : Nat) : Nat × Nat :=
  if x % 8 == 1 || x % 8 == 3 then (x, y) else ((16 - x) % 16, (16 - y) % 16)

/-- The conditions of the composite step at `λ = λ₁λ'`, with `λ₁` prime of norm `p₁`: `c(λ) = c(λ₁)^{n'} c(λ')` at
`p₁ ≡ 1`, `c(λ₁) τc(λ')` at `p₁ ≡ 3` and `n' ≡ 1`, `c(λ₁)⁻¹ τc(λ')` at `p₁ ≡ n' ≡ 3 (mod 8)`; and for `c₃` the same
but `c₃(λ₁)³ τc₃(λ') ζ⁻¹` in the last case. `τ` multiplies the exponent by 3. -/
def pairOk (x1 y1 x2 y2 : Nat) : Bool :=
  let xy := norm16 ((x1 * x2 + 14 * y1 * y2) % 16) ((x1 * y2 + x2 * y1) % 16)
  let n2 := nRes x2 y2
  let c1 := cExp x1 y1
  let c2 := cExp x2 y2
  let d1 := c3Exp x1 y1
  let d2 := c3Exp x2 y2
  let c := cExp xy.1 xy.2
  let d := c3Exp xy.1 xy.2
  if nRes x1 y1 % 8 == 1 then c == (n2 * c1 + c2) % 8 && d == (n2 * d1 + d2) % 8
  else if n2 % 8 == 1 then c == (c1 + 3 * c2) % 8 && d == (d1 + 3 * d2) % 8
  else c == (8 - c1 + 3 * c2) % 8 && d == (3 * d1 + 3 * d2 + 7) % 8

/-- the 64 classes mod 16 up to sign -/
def reps : List (Nat × Nat) := [1, 3, 9, 11].flatMap fun x => (List.range 16).map fun y => (x, y)

theorem law161_composite : reps.all (fun u => reps.all (fun v => pairOk u.1 u.2 v.1 v.2)) = true := by decide

end ThetaLaws.Sqrt2.Roots161
