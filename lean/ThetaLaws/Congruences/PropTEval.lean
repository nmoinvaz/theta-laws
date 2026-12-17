/-!
# The right side of Proposition T, computed at any field of the root-number laws

`proofs/root-numbers.md`, Proposition T:

`W_j (π̄_𝔫/|π_𝔫|)^{2j+1} = i^{2j+1} (-1/𝔫) χ(π_𝔫) Π_{v ∈ S} e_v(Φ_v)/e_v(η_v ω_{1/2})`,

with `e_v(ξ) = ξ^u(c) τ/|τ|`, `c = ϖ_v^{a + n_v}`, `τ = Σ_{y ∈ (𝒪/𝔭^a)^*} ξ^{-1}(y) e^{-2πi Tr(y/c)}` (Tate (3.2.6.1),
(3.2.6.2)), and `Φ^u_v(ϖ_v) = (ϖ_v/|ϖ_v|)^{2j+1} Π_{w ≠ v} χ_w(ϖ_v) Π_{w ∈ S} (ϖ_v, π_𝔫)_w`. This file computes the
right side the way `local.py`'s `root_number` does, from the data of the places in `S`, a symbol `sym` at each
place, and the local components of `χ`. `RootInert.lean` wrote the same right side out by hand at the inert fields;
here it is generic, for `RootSplit.lean` (`d = 7`), `RootRam.lean` (`d = 1, 2`) and `RootEis.lean` (`d = 3`).

A value is `ζ₂₄^k ρ^m`, kept as `(k mod 24, m)`. `ρ = z₇/|z₇|` at `d = 7` is not a root of unity, and `m = 0` at the
other fields. Gauss sums are computed exactly in `ℤ[ζ₂₄]`, or in `ℤ[ζ₇]` at `√-7`, and each must be
`√(N𝔭^a) ζ₂₄^k` times the multiplicity of the representatives, which gives its phase.
-/

namespace ThetaLaws.Congruences.PropTEval

/-- `a + b x` -/
abbrev P := Int × Int

/-- `𝒪 = ℤ[x]` with `x² = t x - n` -/
structure Quad where
  t : Int
  n : Int

namespace Quad

variable (K : Quad)

def mul (y z : P) : P := (y.1 * z.1 - K.n * y.2 * z.2, y.1 * z.2 + y.2 * z.1 + K.t * y.2 * z.2)

def conj (y : P) : P := (y.1 + K.t * y.2, -y.2)

def tr (y : P) : Int := 2 * y.1 + K.t * y.2

def norm (y : P) : Int := y.1 * y.1 + K.t * y.1 * y.2 + K.n * y.2 * y.2

def pow (y : P) : Nat → P
  | 0 => (1, 0)
  | k + 1 => K.mul y (pow y k)

/-- whether `g ∣ z`: `z ḡ ∈ N(g) 𝒪` -/
def divides (z g : P) : Bool :=
  let w := K.mul z (K.conj g)
  let N := K.norm g
  w.1 % N == 0 && w.2 % N == 0

/-- `z/g` where `g ∣ z` -/
def div (z g : P) : P :=
  let w := K.mul z (K.conj g)
  let N := K.norm g
  (w.1 / N, w.2 / N)

/-- `(α, z/g^α)` with `α ≤ fuel` the number of times `g` divides `z` -/
def split (g : P) : Nat → P → Nat × P
  | 0, z => (0, z)
  | f + 1, z => if K.divides z g then (let r := split g f (K.div z g); (r.1 + 1, r.2)) else (0, z)

/-- `z ∈ g^a 𝒪` -/
def inPow (g z : P) (a : Nat) : Bool := (K.split g a z).1 == a

/-- representatives `s + t x`, `s, t < q^{⌈a/e⌉}`, of `(𝒪/𝔭^a)^*` at `𝔭 = (g)` over `q` with ramification `e`; each
class appears `mult` times -/
def reps (g : P) (q e a : Nat) : List P :=
  if a = 0 then [(1, 0)] else
    let m := q ^ ((a + e - 1) / e)
    ((List.range m).flatMap fun (s : Nat) => (List.range m).map fun (t : Nat) => ((s : Int), (t : Int))).filter
      fun y => !(K.divides y g)

end Quad

/-- the multiplicity of each class among `reps`, with `f` the residue degree -/
def mult (q e f a : Nat) : Nat := if a = 0 then 1 else (q ^ ((a + e - 1) / e)) ^ 2 / q ^ (f * a)

/-! ## Values `ζ₂₄^k ρ^m` -/

abbrev V := Nat × Int

def vone : V := (0, 0)
def vmul (x y : V) : V := ((x.1 + y.1) % 24, x.2 + y.2)
def vpow (x : V) (k : Nat) : V := (x.1 * k % 24, x.2 * k)
/-- the inverse, which is also the complex conjugate, as every value has absolute value 1 -/
def vinv (x : V) : V := ((24 - x.1 % 24) % 24, -x.2)
/-- `(-1)^b` -/
def bitV (b : Nat) : V := (12 * (b % 2), 0)
/-- `ζ₂₄^k` -/
def zV (k : Nat) : V := (k % 24, 0)

/-! ## `ℤ[ζ₂₄] = ℤ[x]/(x⁸ - x⁴ + 1)` -/

/-- `Σ cᵢ ζ^i`, `i < 8`, with `ζ⁸ = ζ⁴ - 1` -/
structure Z24 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
deriving DecidableEq, Repr

namespace Z24

def zero : Z24 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def add (x y : Z24) : Z24 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5,
  x.c6 + y.c6, x.c7 + y.c7⟩

def smul (m : Int) (x : Z24) : Z24 := ⟨m * x.c0, m * x.c1, m * x.c2, m * x.c3, m * x.c4, m * x.c5, m * x.c6,
  m * x.c7⟩

/-- times `ζ`, by `ζ⁸ = ζ⁴ - 1` -/
def mulX (x : Z24) : Z24 := ⟨-x.c7, x.c0, x.c1, x.c2, x.c3 + x.c7, x.c4, x.c5, x.c6⟩

/-- times `ζ^k` -/
def rot : Nat → Z24 → Z24
  | 0, x => x
  | k + 1, x => mulX (rot k x)

/-- `ζ^k` -/
def zpow (k : Nat) : Z24 := rot (k % 24) ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

/-- `√2 = ζ³ + ζ²¹` and `√3 = ζ² + ζ²²`, the positive roots at `ζ = e^{2πi/24}` -/
def sqrt2 : Z24 := add (zpow 3) (zpow 21)
def sqrt3 : Z24 := add (zpow 2) (zpow 22)

/-- `√(q^a)` for `q = 2, 3, 4` -/
def sqrtPow (q a : Nat) : Z24 :=
  if q = 4 then smul (2 ^ a) (zpow 0)
  else smul (q ^ (a / 2)) (if a % 2 = 1 then (if q = 2 then sqrt2 else sqrt3) else zpow 0)

end Z24

/-- `ζ₂₄` has order 24, and `sqrt2`, `sqrt3` square to 2 and 3 -/
theorem z24_spec : Z24.zpow 12 = Z24.smul (-1) (Z24.zpow 0) ∧
    Z24.add (Z24.rot 3 Z24.sqrt2) (Z24.rot 21 Z24.sqrt2) = Z24.smul 2 (Z24.zpow 0) ∧
    Z24.add (Z24.rot 2 Z24.sqrt3) (Z24.rot 22 Z24.sqrt3) = Z24.smul 3 (Z24.zpow 0) := by decide

/-! ## Places -/

/-- A place `v ∈ S`: its generator `ϖ_v`, `n_v`, the phase of `ϖ_v`, the largest conductor exponent `kmax`, the class
map to the arguments of its symbol, representatives of `(𝒪/𝔭^a)^*` with their multiplicity, and the phase of a
Gauss sum, as an exponent of `ζ₂₄` (24 if the sum is not of the expected form). -/
structure Place where
  gen : P
  nd : Nat
  ph : V
  kmax : Nat
  cls : P → Nat × Nat
  inPow : P → Nat → Bool
  reps : Nat → List P
  gph : (P → Nat) → Nat → Nat

/-- the exponent of `ζ₂₄` of `e^{-2πi t/N}`, and whether it is one -/
def psiExp (t N : Int) : Bool × Nat := ((24 * t) % N == 0, ((-(24 * t / N)) % 24).toNat)

/-- The phase of `τ = Σ_y ζ^{f(y)} e^{-2πi Tr(y/c)}`, `c = g^{a+nd}`, in `ℤ[ζ₂₄]`: the `k` with
`τ = mult √(N𝔭^a) ζ^k`, from representatives `ys` that meet each class `mult` times. -/
def gaussZ24 (K : Quad) (g : P) (nd : Nat) (ys : List P) (mult : Nat) (sq : Z24) (f : P → Nat) (a : Nat) : Nat :=
  let c := K.pow g (a + nd)
  let cb := K.conj c
  let N := K.norm c
  let terms := ys.map fun y => let e := psiExp (K.tr (K.mul y cb)) N; (e.1, (f y + e.2) % 24)
  if terms.all (·.1) then
    let τ := terms.foldl (fun acc e => Z24.add acc (Z24.zpow e.2)) Z24.zero
    ((List.range 24).find? fun k => τ == Z24.smul mult (Z24.rot k sq)).getD 24
  else 24

namespace Place

variable (v : Place)

/-- the conductor exponent of `f` on units: the least `a` with `f = 0` on `1 + 𝔭^a` -/
def cond (f : P → Nat) : Nat :=
  ((List.range (v.kmax + 1)).find? fun a =>
    (v.reps v.kmax).all fun y => !(v.inPow (y.1 - 1, y.2) a) || f y % 24 == 0).getD (v.kmax + 1)

/-- `(a, k)`: the conductor of `f = ξ^{-1}` on units, and the phase `ζ^k` of its Gauss sum -/
def datum (f : P → Nat) : Nat × Nat :=
  let a := v.cond f
  (a, if a = 0 then 0 else v.gph f a)

def datumOK (d : Nat × Nat) : Bool := d.1 ≤ v.kmax && d.2 < 24

/-- `e_v(ξ) = ξ^u(ϖ)^{a + n_v} τ/|τ|` -/
def eps (d : Nat × Nat) (atGen : V) : V := vmul (vpow atGen (d.1 + v.nd)) (zV d.2)

end Place

/-- The data of Proposition T at one field: the places of `S` as `pl i`, `i < nS`, and the symbol at each,
`sym i z z'` for `(z, z')_{v_i}` as a bit. -/
structure Setup where
  nS : Nat
  pl : Nat → Place
  sym : Nat → P → P → Nat

namespace Setup

variable (T : Setup)

def idx : List Nat := List.range T.nS

/-- the data `(a_v, k_v)` of `χ_v`, for `chiL i` the exponent of `χ_{v_i}` on units, at each place -/
def chiData (chiL : Nat → P → Nat) : List (Nat × Nat) := T.idx.map fun i => (T.pl i).datum (chiL i)

/-- the data of `η_v = (π, ·)_v` at each place -/
def etaData (pi : P) : List (Nat × Nat) := T.idx.map fun i => (T.pl i).datum fun y => 12 * T.sym i pi y

def dataOK (ds : List (Nat × Nat)) : Bool := T.idx.all fun i => (T.pl i).datumOK (ds.getD i (0, 0))

/-- `Φ^u_v(ϖ_v) = (ϖ_v/|ϖ_v|)^n Π_{w ≠ v} χ_w(ϖ_v) Π_{w ∈ S} (ϖ_v, π)_w` -/
def atGen (chiL : Nat → P → Nat) (pi : P) (n i : Nat) : V :=
  let g := (T.pl i).gen
  T.idx.foldl (fun acc w => vmul acc (vmul (if w = i then vone else zV (chiL w g)) (bitV (T.sym w g pi))))
    (vpow (T.pl i).ph n)

/-- The right side of Proposition T: `i^{2j+1} (-1/𝔫) χ(π) Π_v e_v(Φ_v)/e_v(η_v ω_{1/2})`, with `chiPi` the exponent
of `χ(π)`, `m1` the bit of `(-1/𝔫)`, `cd` and `ed` the data of `χ_v` and `η_v`. -/
def rhsT (chiL : Nat → P → Nat) (cd ed : List (Nat × Nat)) (pi : P) (chiPi m1 j : Nat) : V :=
  let n := 2 * j + 1
  T.idx.foldl (fun acc i =>
    let v := T.pl i
    let ephi := v.eps (cd.getD i (0, 0)) (T.atGen chiL pi n i)
    let eeta := v.eps (ed.getD i (0, 0)) (bitV (T.sym i pi v.gen))
    vmul acc (vmul ephi (vinv eeta))) (vmul (zV (6 * n)) (vmul (bitV m1) (zV chiPi)))

end Setup

/-! ## Symbols on classes -/

/-- the Legendre bit of `c` mod an odd prime `q`, by Euler's criterion: 1 where `c` is not a square -/
def legBit (q c : Nat) : Nat := if c ^ ((q - 1) / 2) % q = 1 then 0 else 1

/-- The tame symbol [Neukirch V (3.4)] at an odd place with residue field `𝔽_q`, as a bit, on classes `(α, y)`,
`α` the valuation mod 2 and `y` the residue of the unit part: `(−1)^{αβ(q-1)/2} (ỹ^β z̃^{-α} mod 𝔭 / 𝔭)`. -/
def tameBit (q : Nat) (a b : Nat × Nat) : Nat :=
  (a.1 * b.1 * ((q - 1) / 2) + a.1 * legBit q b.2 + b.1 * legBit q a.2) % 2

/-- Serre's formula for the Hilbert symbol of `ℚ₂` [Serre, *A Course in Arithmetic*, Ch. III, Thm. 1], as a bit, on
classes `(α, u)`, `α` the valuation mod 2 and `u` the unit part mod 8: `ε(u)ε(v) + α ω(v) + β ω(u)`. -/
def serreBit (a b : Nat × Nat) : Nat :=
  let eps := fun u => if u % 4 = 3 then 1 else 0
  let om := fun u => if u % 8 = 3 || u % 8 = 5 then 1 else 0
  (eps a.2 * eps b.2 + a.1 * om b.2 + b.1 * om a.2) % 2

end ThetaLaws.Congruences.PropTEval
