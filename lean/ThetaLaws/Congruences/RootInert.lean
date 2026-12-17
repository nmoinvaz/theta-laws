/-!
# (131) and (136) at the inert fields: the class check

`proofs/root-numbers.md`, section "(131) and (136)", at `d = 11, 19, 43, 67, 163`, where 2 is inert. Proposition T
writes `W_j (π̄_𝔫/|π_𝔫|)^{2j+1}` as `i^{2j+1} (-1/𝔫) χ(π_𝔫)` times the phases of Tate's local constants at the
primes `2` and `s = √-d` of `S`. This file computes that right side exactly, at every class of `π_𝔫` mod 8, and
compares it with the law. It is the computation of `local.py`'s `law131`, done again from the definitions.

Every value is a root of unity of order dividing 8, so it is kept as an exponent `k` of `ζ₈ = e^{2πi/8}`, mod 8.
The Gauss sums at 2 are computed exactly in `ℤ[ζ₈]`, and each is checked to be `2^a ζ₈^k`, which gives its phase.

Elements of `𝒪/8`, `𝒪 = ℤ[x]`, `x = (1 + √-d)/2`, `x² = x - C`, `C = (d+1)/4`, are codes `a + 8b` for `a + b x`. The
only data entered is the Gram matrix of the quadratic Hilbert symbol `(·,·)₂` at 2 on a basis of `K₂^*/K₂^{*2}`.
-/

namespace ThetaLaws.Congruences.RootInert

/-- `Σ cᵢ ζ₈^i` in `ℤ[ζ₈]`, `i < 4`, with `ζ₈⁴ = -1` -/
structure Z8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq, Repr

namespace Z8

def zero : Z8 := ⟨0, 0, 0, 0⟩

def add (x y : Z8) : Z8 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def smul (m : Int) (x : Z8) : Z8 := ⟨m * x.c0, m * x.c1, m * x.c2, m * x.c3⟩

/-- `ζ₈^k` -/
def zeta (k : Nat) : Z8 :=
  match k % 8 with
  | 0 => ⟨1, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨-1, 0, 0, 0⟩ | 5 => ⟨0, -1, 0, 0⟩ | 6 => ⟨0, 0, -1, 0⟩ | _ => ⟨0, 0, 0, -1⟩

end Z8

/-- The data of an inert field: `d`, `C = (d+1)/4`, the codes of units `g₁, g₂, g₃` whose classes with that of 2
span `K₂^*/K₂^{*2}`, and the Gram matrix of `(·,·)₂` on `b₀ = 2, b₁ = g₁, b₂ = g₂, b₃ = g₃`: bit `j` of row `i`
is 1 where `(bᵢ, bⱼ)₂ = -1`. -/
structure Inert where
  d : Nat
  C : Nat
  basis : List Nat
  gram : List Nat

/-- an S-unit `±2^α √-d^β` as `(sign bit, α, β)` -/
abbrev SUnit := Nat × Nat × Nat

/-- the eight units `1, -1, √-d, -√-d, 2, -2, 2√-d, -2√-d` of `heegner23.UNITS` -/
def sunits : List SUnit :=
  [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1), (0, 1, 0), (1, 1, 0), (0, 1, 1), (1, 1, 1)]

/-- the code of `√-d = 2x - 1` mod 8 -/
def sqd : Nat := 7 + 8 * 2

/-- the four bits of `m`, summed -/
def popcount4 (m : Nat) : Nat := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2

namespace Inert

variable (F : Inert)

/-- the product mod 8 of codes, `(a + bx)(e + fx) = ae - Cbf + (af + be + bf) x` -/
def mul (y z : Nat) : Nat :=
  let a := y % 8
  let b := y / 8
  let e := z % 8
  let f := z / 8
  (a * e + (8 - F.C % 8) * b * f) % 8 + 8 * ((a * f + b * e + b * f) % 8)

def norm (y : Nat) : Nat := y % 8 * (y % 8) + y % 8 * (y / 8) + F.C * (y / 8) * (y / 8)

/-- the 48 codes of `(𝒪/8)^*` -/
def units : List Nat := (List.range 64).filter fun y => F.norm y % 2 == 1

def squares : List Nat := F.units.map fun y => F.mul y y

/-- `g₁^{e₀} g₂^{e₁} g₃^{e₂}` for the bits `eᵢ` of `e` -/
def monomial (e : Nat) : Nat :=
  [0, 1, 2].foldl (fun acc i => if e / 2 ^ i % 2 = 1 then F.mul acc (F.basis.getD i 1) else acc) 1

/-- the coordinates in `U/U²` of a unit mod 8, packed in three bits; 8 if there are none -/
def coordU (y : Nat) : Nat :=
  ((List.range 8).find? fun e => F.squares.any fun s => F.mul (F.monomial e) s == y).getD 8

/-- the bit of `(c, c')₂` for packed coordinates on `2, g₁, g₂, g₃`: 1 for `-1` -/
def hil (c c' : Nat) : Nat :=
  ([0, 1, 2, 3].foldl (fun acc i => acc + c / 2 ^ i % 2 * popcount4 (F.gram.getD i 0 &&& c')) 0) % 2

/-- the Legendre bit of `(2/d)`, by Euler's criterion -/
def leg2 : Nat := if 2 ^ ((F.d - 1) / 2) % F.d = 1 then 0 else 1

def sqdPow : Nat → Nat
  | 0 => 1
  | n + 1 => F.mul sqd (sqdPow n)

/-- the unit part `±√-d^β` of an S-unit, mod 8 -/
def unitPart (u : SUnit) : Nat :=
  let y := F.sqdPow u.2.2
  if u.1 = 1 then F.mul 7 y else y

/-- the least `a ≤ 3` with `f` trivial on `1 + 2^a 𝒪`, for `f` on `(𝒪/8)^*` given as bits -/
def conductor (f : Nat → Nat) : Nat :=
  ([0, 1, 2, 3].find? fun a => F.units.all fun y =>
    !(y % 8 % 2 ^ a == 1 % 2 ^ a && y / 8 % 2 ^ a == 0) || f y == 0).getD 4

/-- Tate's `τ = Σ f(y) ψ(y/2^a)` over `(𝒪/2^a)^*`, `ψ(y/2^a) = e^{-2πi Tr(y)/2^a}`, `Tr(a + bx) = 2a + b` -/
def gauss (f : Nat → Nat) (a : Nat) : Z8 :=
  (F.units.filter fun y => y % 8 < 2 ^ a && y / 8 < 2 ^ a).foldl (fun acc y =>
    let t := (2 * (y % 8) + y / 8) * (8 / 2 ^ a)
    Z8.add acc (Z8.zeta (4 * f y + (8 - t % 8)))) Z8.zero

/-- `k` with `τ = 2^a ζ₈^k`, or 8 if there is none -/
def phaseOf (τ : Z8) (a : Nat) : Nat :=
  if a = 0 then 0 else ((List.range 8).find? fun k => τ == Z8.smul (2 ^ a) (Z8.zeta k)).getD 8

/-- `(a, phase of τ)` for `f` -/
def local2 (f : Nat → Nat) : Nat × Nat :=
  let a := F.conductor f
  (a, phaseOf (F.gauss f a) a)

/-- `w = ±1` at even `k₃` and `±√-d` at odd `k₃`, with `w π³ ≡ 1 (mod 4)`, as `(sign bit, β)` -/
def wOf (pi : Nat) (k3 : Bool) : Nat × Nat :=
  let β := if k3 then 1 else 0
  let t := F.mul (F.sqdPow β) (F.mul (F.mul pi pi) pi)
  if t % 8 % 4 == 1 && t / 8 % 4 == 0 then (0, β) else (1, β)

/-- the class `(α, unit part)` of an S-unit -/
def clsU (u : SUnit) : Nat × Nat := (u.2.1, F.unitPart u)

/-- The exponent of the right side of Proposition T times `(ūw̄/|uw|)^{2j+1}`, at the class `pi` of `π_𝔫` mod 8,
for a symbol `sym` at 2 given as a bit on classes `(α, y)`. `eta` and `phi` are the conductor and the phase of
the Gauss sum of `η₂ = (π, ·)₂` and of `ε_u = (u, ·)₂`. -/
def lhsWith (sym : Nat × Nat → Nat × Nat → Nat) (pi : Nat) (eta : Nat × Nat) (u : SUnit) (phi : Nat × Nat)
    (j : Nat) : Nat :=
  let k3 := F.norm pi % 4 == 3
  -- χ = ε_u (·/√-d)^e with χ(-1) = -(-1)^{k₃}
  let eu := sym (F.clsU u) (0, 7)
  let e := if k3 then eu else 1 - eu
  let n := 2 * j + 1
  -- at 2: ξ(2) = χ_s(2) (2, π)₂, as χ_s(2) = (2/d)^e and (2, π)_s = 1; n₂ = 0
  let at2 := 4 * (e * F.leg2 + sym (1, 1) (0, pi))
  -- at s: ξ(√-d) = (√-d/|√-d|)^n ε_u(√-d) (√-d, π)₂, as (√-d, π)_s = (π/√-d)^{-1} = 1;
  -- a = e, n_s = 1, and τ/|τ| = ((2/d) i)^e
  let ats := 2 * n + 4 * (sym (F.clsU u) (0, sqd) + sym (0, sqd) (0, pi))
  -- η at 2, with ξ(2) = (π, 2)₂; at s, η is unramified, with value (π, √-d)_s = (π/√-d) = 1
  let total := 2 * n + 4 * (if k3 then 1 else 0) + 4 * sym (F.clsU u) (0, pi)
    + (at2 * phi.1 + phi.2) + (ats * (e + 1) + e * (2 + 4 * F.leg2))
    + (64 - (4 * sym (0, pi) (1, 1) * eta.1 + eta.2) % 8)
  let w := F.wOf pi k3
  (total + n * (4 * ((u.1 + w.1) % 2) + 6 * (u.2.2 + w.2))) % 8

/-- the exponent of (131) and (136), `(-1)^j (-d/2) (-1)^{[d ∣ N(D)]}` with `(-d/2) = -1` -/
def rhs (pi : Nat) (u : SUnit) (j : Nat) : Nat :=
  let w := F.wOf pi (F.norm pi % 4 == 3)
  (4 * j + 4 + 4 * (if u.2.2 + w.2 ≥ 1 then 1 else 0)) % 8

/-- the cases at `pi` and `u`, with `res` the expected exponent; the Gauss sum of `ε_u` must be `2^a ζ₈^k` -/
def uPart (sym : Nat × Nat → Nat × Nat → Nat) (res : Nat → SUnit → Nat → Nat) (pi : Nat) (eta : Nat × Nat)
    (u : SUnit) (phi : Nat × Nat) : Bool :=
  phi.2 < 8 && [0, 1, 2].all fun j => F.lhsWith sym pi eta u phi j == res pi u j

/-- the cases at `pi`; the Gauss sum of `η₂` must be `2^a ζ₈^k` -/
def piPart (sym : Nat × Nat → Nat × Nat → Nat) (res : Nat → SUnit → Nat → Nat) (pi : Nat) (eta : Nat × Nat) :
    Bool :=
  eta.2 < 8 && sunits.all fun u => F.uPart sym res pi eta u (F.local2 fun y => sym (F.clsU u) (0, y))

def checkPiWith (sym : Nat × Nat → Nat × Nat → Nat) (res : Nat → SUnit → Nat → Nat) (pi : Nat) : Bool :=
  F.piPart sym res pi (F.local2 fun y => sym (0, pi) (0, y))

/-- (131) at `j = 0` and (136) at `j = 1, 2`, at every class of `π_𝔫` mod 8 and every unit -/
def checkWith (sym : Nat × Nat → Nat × Nat → Nat) : Bool := F.units.all (F.checkPiWith sym F.rhs)

/-- the symbol computed from the Gram matrix and the coordinates -/
def symG (a b : Nat × Nat) : Nat := F.hil (a.1 % 2 + 2 * F.coordU a.2) (b.1 % 2 + 2 * F.coordU b.2)

def check : Bool := F.checkWith F.symG

/-- the number of cases, of 1,152, where the exponent is `res` -/
def count (res : Nat → SUnit → Nat → Nat) : Nat :=
  (F.units.flatMap fun pi =>
    let eta := F.local2 fun y => F.symG (0, pi) (0, y)
    sunits.flatMap fun u =>
      let phi := F.local2 fun y => F.symG (F.clsU u) (0, y)
      [0, 1, 2].map fun j => F.lhsWith F.symG pi eta u phi j == res pi u j).countP id

/-- the control without `(-1)^{[d ∣ N(D)]}` -/
def control1 : Nat := F.count fun _ _ j => (4 * j + 4) % 8

/-- the classes the check evaluates the symbol at are units with `α < 2` -/
def domOK : Bool :=
  F.units.contains 1 && F.units.contains 7 && F.units.contains sqd &&
    sunits.all fun u => u.2.1 < 2 && F.units.contains (F.unitPart u)

theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem foldl_congr_mem {α β : Type} {l : List α} {g g' : β → α → β} (h : ∀ x ∈ l, ∀ b, g b x = g' b x)
    (b : β) : l.foldl g b = l.foldl g' b := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem local2_congr {f f' : Nat → Nat} (h : ∀ y ∈ F.units, f y = f' y) : F.local2 f = F.local2 f' := by
  have hc : F.conductor f = F.conductor f' := by
    unfold conductor
    congr 2
    funext a
    exact all_congr_mem fun y hy => by rw [h y hy]
  have hg : ∀ a, F.gauss f a = F.gauss f' a := fun a => by
    unfold gauss
    exact foldl_congr_mem (fun y hy b => by rw [h y (List.mem_filter.1 hy).1]) _
  unfold local2
  simp only [hc, hg]

theorem z2 : (0 : Nat) < 2 := by decide
theorem o2 : (1 : Nat) < 2 := by decide

/-- The check sees the symbol only at classes `(α, y)` with `α < 2` and `y` a unit. -/
theorem checkWith_congr (hd : F.domOK = true) {sym sym' : Nat × Nat → Nat × Nat → Nat}
    (H : ∀ a b : Nat × Nat, a.1 < 2 → b.1 < 2 → a.2 ∈ F.units → b.2 ∈ F.units → sym a b = sym' a b) :
    F.checkWith sym = F.checkWith sym' := by
  unfold domOK at hd
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨h1, h7⟩, hs⟩, hu⟩ := hd
  unfold checkWith
  apply all_congr_mem
  intro pi hpi
  unfold checkPiWith
  rw [F.local2_congr (fun y hy => H (0, pi) (0, y) z2 z2 hpi hy)]
  unfold piPart
  refine congrArg (fun t => _ && t) ?_
  apply all_congr_mem
  intro u hu'
  have hcu1 : (F.clsU u).1 < 2 := (hu u hu').1
  have hcu2 : (F.clsU u).2 ∈ F.units := (hu u hu').2
  rw [F.local2_congr (fun y hy => H (F.clsU u) (0, y) hcu1 z2 hcu2 hy)]
  unfold uPart
  refine congrArg (fun t => _ && t) ?_
  apply all_congr_mem
  intro j _
  have e1 := H (F.clsU u) (0, 7) hcu1 z2 hcu2 h7
  have e2 := H (1, 1) (0, pi) o2 z2 h1 hpi
  have e3 := H (F.clsU u) (0, sqd) hcu1 z2 hcu2 hs
  have e4 := H (0, sqd) (0, pi) z2 z2 hs hpi
  have e5 := H (F.clsU u) (0, pi) hcu1 z2 hcu2 hpi
  have e6 := H (0, pi) (1, 1) z2 o2 hpi h1
  simp only [lhsWith, e1, e2, e3, e4, e5, e6]

/-! ## Lemma C at 2: the symbols are those of the Gram matrix

An element `2^α y` of `K₂^*`, `y` a unit, is kept as `(α, y mod 8)`. By Hensel's lemma `1 + 8𝒪₂` consists of
squares, so the symbol `(·,·)₂` depends only on that class, and `Symbol2` takes it as a function of classes. -/

/-- the class of `bᵢ`: `2`, then `g₁, g₂, g₃` -/
def bcls (i : Nat) : Nat × Nat := if i = 0 then (1, 1) else (0, F.basis.getD (i - 1) 1)

/-- bit `i` of `c` -/
def bit (c i : Nat) : Nat := c / 2 ^ i % 2

/-- the Gram bit of `(bᵢ, bⱼ)₂` -/
def G (i j : Nat) : Nat := F.gram.getD i 0 / 2 ^ j % 2

/-- `Σ_{k,l} c_k c'_l G_{lk}` mod 2, the bilinear form of the Gram matrix -/
def bil (c c' : Nat) : Nat :=
  let row := fun k => bit c' 0 * F.G 0 k + bit c' 1 * F.G 1 k + bit c' 2 * F.G 2 k + bit c' 3 * F.G 3 k
  (bit c 0 * row 0 + bit c 1 * row 1 + bit c 2 * row 2 + bit c 3 * row 3) % 2

/-- `hil` is that bilinear form, at all 256 pairs of coordinates -/
def gramOK : Bool := (List.range 16).all fun c => (List.range 16).all fun c' => F.hil c c' == F.bil c c'

/-- each unit mod 8 is `monomial (coordU y)` times a square -/
def coordOK : Bool :=
  F.units.all fun y => F.coordU y < 8 && F.units.any fun s => F.mul (F.monomial (F.coordU y)) (F.mul s s) == y

/-- The quadratic Hilbert symbol `(·,·)₂` of `K₂`, as a bit, on classes `(α, y mod 8)`.

* `mul_left` and `symm`: [Neukirch, V (3.2)], bimultiplicativity and `(a, b)(b, a) = 1`. On classes, `mul_left`
  also uses [Neukirch, II (5.5)] (Hensel): `1 + 8𝒪₂ ⊂ K₂^{*2}`, so that the class of a product is that of the
  product of classes. This is the step of Lemma C at 2, in `proofs/root-numbers.md`.
  It is stated for units only: on all codes it fails, as the code 0 absorbs every product.
* `pari_nfhilbert`: the symbol on the basis `2, g₁, g₂, g₃` is `F.gram`, as computed by PARI's `nfhilbert`
  (`gram.py`, the symbol of `local.py`).

Neukirch, *Algebraic Number Theory*, Springer 1999. -/
structure Symbol2 where
  hb : Nat × Nat → Nat × Nat → Nat
  bit_lt : ∀ a b, hb a b < 2
  mul_left : ∀ a b c, a.2 ∈ F.units → b.2 ∈ F.units → c.2 ∈ F.units →
    hb (a.1 + b.1, F.mul a.2 b.2) c = (hb a c + hb b c) % 2
  symm : ∀ a b, hb a b = hb b a
  pari_nfhilbert : ∀ i j, i < 4 → j < 4 → hb (F.bcls i) (F.bcls j) = F.G i j

theorem mul_one_left {m : Nat} (hm : m < 64) : F.mul 1 m = m := by
  have h18 : (1 : Nat) / 8 = 0 := rfl
  unfold mul
  dsimp only
  simp only [Nat.one_mod, h18, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.one_mul]
  omega

theorem mul_lt (y z : Nat) : F.mul y z < 64 := by
  unfold mul
  dsimp only
  omega

theorem monomial_lt (e : Nat) : F.monomial e < 64 := by
  unfold monomial
  simp only [List.foldl]
  split <;> (try split) <;> (try split) <;> first | exact F.mul_lt _ _ | omega

/-- the units mod 8 contain 1 and the basis, and are closed under products -/
def unitsOK : Bool :=
  F.units.contains 1 && F.basis.all (F.units.contains ·)
    && F.units.all fun y => F.units.all fun z => F.units.contains (F.mul y z)

theorem one_mem (hu : F.unitsOK = true) : 1 ∈ F.units := by
  unfold unitsOK at hu
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hu
  exact hu.1.1

theorem mul_mem (hu : F.unitsOK = true) {y z : Nat} (hy : y ∈ F.units) (hz : z ∈ F.units) :
    F.mul y z ∈ F.units := by
  unfold unitsOK at hu
  simp only [Bool.and_eq_true] at hu
  have := List.all_eq_true.1 (List.all_eq_true.1 hu.2 y hy) z hz
  simpa only [List.contains_iff_mem] using this

theorem basis_mem (hu : F.unitsOK = true) (i : Nat) : F.basis.getD i 1 ∈ F.units := by
  rw [List.getD_eq_getElem?_getD]
  cases h : F.basis[i]? with
  | none => exact F.one_mem hu
  | some x =>
    unfold unitsOK at hu
    simp only [Bool.and_eq_true] at hu
    have := List.all_eq_true.1 hu.1.2 x (List.mem_of_getElem? h)
    simpa only [Option.getD_some, List.contains_iff_mem] using this

theorem bcls_mem (hu : F.unitsOK = true) (i : Nat) : (F.bcls i).2 ∈ F.units := by
  unfold bcls
  split
  · exact F.one_mem hu
  · exact F.basis_mem hu _

theorem step_mem (hu : F.unitsOK = true) {acc : Nat} (h : acc ∈ F.units) (c : Prop) [Decidable c] (i : Nat) :
    (if c then F.mul acc (F.basis.getD i 1) else acc) ∈ F.units := by
  split
  · exact F.mul_mem hu h (F.basis_mem hu i)
  · exact h

theorem monomial_mem (hu : F.unitsOK = true) (e : Nat) : F.monomial e ∈ F.units := by
  unfold monomial
  simp only [List.foldl]
  exact F.step_mem hu (F.step_mem hu (F.step_mem hu (F.one_mem hu) _ _) _ _) _ _

namespace Symbol2

variable {F} (S : F.Symbol2)

theorem hb_one (hu : F.unitsOK = true) (b : Nat × Nat) (hb : b.2 ∈ F.units) : S.hb (0, 1) b = 0 := by
  have h := S.mul_left (0, 1) (0, 1) b (F.one_mem hu) (F.one_mem hu) hb
  have h1 : F.mul 1 1 = 1 := F.mul_one_left (by omega)
  simp only [Nat.add_zero, h1] at h
  have := S.bit_lt (0, 1) b
  omega

theorem hb_sq (s : Nat) (b : Nat × Nat) (hs : s ∈ F.units) (hb : b.2 ∈ F.units) : S.hb (0, F.mul s s) b = 0 := by
  have h := S.mul_left (0, s) (0, s) b hs hs hb
  simp only [Nat.add_zero] at h
  have := S.bit_lt (0, s) b
  omega

theorem hb_step (hu : F.unitsOK = true) (acc : Nat) (e i : Nat) (b : Nat × Nat) (hacc : acc ∈ F.units)
    (hb : b.2 ∈ F.units) :
    S.hb (0, if e / 2 ^ i % 2 = 1 then F.mul acc (F.basis.getD i 1) else acc) b
      = (S.hb (0, acc) b + bit e i * S.hb (F.bcls (i + 1)) b) % 2 := by
  have hb' := S.bit_lt (0, acc) b
  unfold bit bcls
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  by_cases h : e / 2 ^ i % 2 = 1
  · simp only [h, ↓reduceIte, Nat.one_mul]
    have := S.mul_left (0, acc) (0, F.basis.getD i 1) b hacc (F.basis_mem hu i) hb
    simpa using this
  · simp only [h, ↓reduceIte]
    have : e / 2 ^ i % 2 = 0 := by omega
    rw [this]
    omega

theorem hb_monomial (hu : F.unitsOK = true) (e : Nat) (b : Nat × Nat) (hb : b.2 ∈ F.units) :
    S.hb (0, F.monomial e) b = (bit e 0 * S.hb (F.bcls 1) b + bit e 1 * S.hb (F.bcls 2) b
      + bit e 2 * S.hb (F.bcls 3) b) % 2 := by
  unfold monomial
  simp only [List.foldl]
  have h0 := F.one_mem hu
  have h1 := F.step_mem hu h0 (e / 2 ^ 0 % 2 = 1) 0
  have h2 := F.step_mem hu h1 (e / 2 ^ 1 % 2 = 1) 1
  rw [S.hb_step hu _ _ _ _ h2 hb, S.hb_step hu _ _ _ _ h1 hb, S.hb_step hu _ _ _ _ h0 hb, S.hb_one hu b hb]
  simp only [Nat.zero_add, Nat.reduceAdd]
  omega

/-- the symbol at `(α, y)` is the sum of the symbols of the basis over its coordinates -/
theorem hb_coord (hc : F.coordOK = true) (hu : F.unitsOK = true) {α y : Nat} (hα : α < 2) (hy : y ∈ F.units)
    (b : Nat × Nat) (hb : b.2 ∈ F.units) :
    S.hb (α, y) b = (bit (α + 2 * F.coordU y) 0 * S.hb (F.bcls 0) b + bit (α + 2 * F.coordU y) 1 * S.hb (F.bcls 1) b
      + bit (α + 2 * F.coordU y) 2 * S.hb (F.bcls 2) b + bit (α + 2 * F.coordU y) 3 * S.hb (F.bcls 3) b) % 2 := by
  unfold coordOK at hc
  have hy' := List.all_eq_true.1 hc y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hy'
  obtain ⟨_, s, hsu, hs⟩ := hy'
  have hunit : S.hb (0, y) b = S.hb (0, F.monomial (F.coordU y)) b := by
    have h := S.mul_left (0, F.monomial (F.coordU y)) (0, F.mul s s) b (F.monomial_mem hu _)
      (F.mul_mem hu hsu hsu) hb
    rw [S.hb_sq s b hsu hb] at h
    simp only [Nat.add_zero, hs] at h
    have := S.bit_lt (0, F.monomial (F.coordU y)) b
    omega
  have hy64 : y < 64 := by
    unfold units at hy
    have := (List.mem_filter.1 hy).1
    simpa using this
  have b0 : bit (α + 2 * F.coordU y) 0 = α := by unfold bit; omega
  have b1 : bit (α + 2 * F.coordU y) 1 = bit (F.coordU y) 0 := by unfold bit; omega
  have b2 : bit (α + 2 * F.coordU y) 2 = bit (F.coordU y) 1 := by unfold bit; omega
  have b3 : bit (α + 2 * F.coordU y) 3 = bit (F.coordU y) 2 := by unfold bit; omega
  rw [b0, b1, b2, b3]
  have hm := S.hb_monomial hu (F.coordU y) b hb
  have h0 := S.bit_lt (F.bcls 0) b
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
  · rw [hunit, hm]
    omega
  · have h := S.mul_left (1, 1) (0, y) b (F.one_mem hu) hy hb
    rw [F.mul_one_left hy64] at h
    have e0 : F.bcls 0 = (1, 1) := rfl
    simp only at h
    rw [h, ← e0, hunit, hm]
    omega

/-- **Lemma C at 2.** For units `y, z` and `α, β < 2`, `(2^α y, 2^β z)₂` is the Gram form of their coordinates,
which is what the class check computes. -/
theorem eq_hil (hc : F.coordOK = true) (hg : F.gramOK = true) (hu : F.unitsOK = true) {α β y z : Nat} (hα : α < 2) (hβ : β < 2)
    (hy : y ∈ F.units) (hz : z ∈ F.units) :
    S.hb (α, y) (β, z) = F.hil (α + 2 * F.coordU y) (β + 2 * F.coordU z) := by
  have hrow : ∀ k, k < 4 → S.hb (F.bcls k) (β, z) = (bit (β + 2 * F.coordU z) 0 * F.G 0 k
      + bit (β + 2 * F.coordU z) 1 * F.G 1 k + bit (β + 2 * F.coordU z) 2 * F.G 2 k
      + bit (β + 2 * F.coordU z) 3 * F.G 3 k) % 2 := by
    intro k hk
    rw [S.symm, S.hb_coord hc hu hβ hz _ (F.bcls_mem hu k), S.pari_nfhilbert 0 k (by omega) hk, S.pari_nfhilbert 1 k (by omega) hk,
      S.pari_nfhilbert 2 k (by omega) hk, S.pari_nfhilbert 3 k (by omega) hk]
  rw [S.hb_coord hc hu hα hy (β, z) hz, hrow 0 (by omega), hrow 1 (by omega), hrow 2 (by omega), hrow 3 (by omega)]
  have hcu : F.coordU y < 8 := by
    unfold coordOK at hc
    have := List.all_eq_true.1 hc y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hcz : F.coordU z < 8 := by
    unfold coordOK at hc
    have := List.all_eq_true.1 hc z hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hgr := List.all_eq_true.1 (List.all_eq_true.1 hg (α + 2 * F.coordU y) (List.mem_range.2 (by omega)))
    (β + 2 * F.coordU z) (List.mem_range.2 (by omega))
  rw [beq_iff_eq] at hgr
  rw [hgr]
  unfold bil
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-- The check with the true symbol: if the Gram check passes, it passes for `S`. -/
theorem checkWith_eq (hc : F.coordOK = true) (hg : F.gramOK = true) (hu : F.unitsOK = true) (hd : F.domOK = true) :
    F.checkWith S.hb = F.check := by
  unfold check
  apply F.checkWith_congr hd
  intro a b ha hb hya hyb
  obtain ⟨α, y⟩ := a
  obtain ⟨β, z⟩ := b
  simp only at ha hb hya hyb
  unfold symG
  simp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact S.eq_hil hc hg hu ha hb hya hyb

end Symbol2

/-! ## A model of `Symbol2`

The Gram form of the coordinates, on classes of units, has the properties of `Symbol2`. So its hypotheses are
consistent, and the theorems that assume them are not vacuous. -/

/-- the coordinates of the 64 codes -/
def coordTab : List Nat := (List.range 64).map F.coordU

theorem coordTab_get {x : Nat} (hx : x < 64) : F.coordTab.getD x 8 = F.coordU x := by
  simp [coordTab, List.getD_eq_getElem?_getD, hx]

theorem unit_lt {y : Nat} (hy : y ∈ F.units) : y < 64 := by
  unfold units at hy
  have := (List.mem_filter.1 hy).1
  simpa using this

/-- the finite facts behind `model`: coordinates add under products of units, and `hil` is bilinear, symmetric and
`G` on the basis -/
def modelOK : Bool :=
  (F.units.all fun y => F.units.all fun z =>
    F.coordTab.getD (F.mul y z) 8 == (F.coordTab.getD y 8 ^^^ F.coordTab.getD z 8))
    && ((List.range 16).all fun c => (List.range 16).all fun c' => (List.range 16).all fun d =>
      F.hil (c ^^^ c') d == (F.hil c d + F.hil c' d) % 2)
    && ((List.range 16).all fun c => (List.range 16).all fun d => F.hil c d == F.hil d c)
    && ((List.range 4).all fun i => (List.range 4).all fun j => F.symG (F.bcls i) (F.bcls j) == F.G i j)

/-- the Gram form on classes of units, and 0 elsewhere -/
def modelHb (a b : Nat × Nat) : Nat := if F.units.contains a.2 && F.units.contains b.2 then F.symG a b else 0

theorem hil_lt (c d : Nat) : F.hil c d < 2 := by
  unfold hil
  exact Nat.mod_lt _ (by decide)

theorem bits_xor : ∀ p, p < 2 → ∀ q, q < 2 → ∀ c, c < 8 → ∀ c', c' < 8 →
    (p + q) % 2 + 2 * (c ^^^ c') = (p + 2 * c) ^^^ (q + 2 * c') := by decide

theorem coordU_lt (hc : F.coordOK = true) {y : Nat} (hy : y ∈ F.units) : F.coordU y < 8 := by
  unfold coordOK at hc
  have := List.all_eq_true.1 hc y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem units_contains {y : Nat} (hy : y ∈ F.units) : F.units.contains y = true := by
  simp only [List.contains_iff_mem]
  exact hy

/-- The model: `modelHb` is a `Symbol2`. -/
def model (hc : F.coordOK = true) (hu : F.unitsOK = true) (hm : F.modelOK = true) : F.Symbol2 where
  hb := F.modelHb
  bit_lt a b := by
    unfold modelHb symG
    split
    · exact F.hil_lt _ _
    · decide
  mul_left a b c ha hb hc' := by
    simp only [modelOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at hm
    obtain ⟨⟨⟨hmul, hlin⟩, _⟩, _⟩ := hm
    unfold modelHb
    rw [F.units_contains (F.mul_mem hu ha hb), F.units_contains ha, F.units_contains hb, F.units_contains hc']
    simp only [Bool.and_self, ↓reduceIte]
    unfold symG
    have hm' := hmul a.2 ha b.2 hb
    rw [F.coordTab_get (F.unit_lt (F.mul_mem hu ha hb)), F.coordTab_get (F.unit_lt ha),
      F.coordTab_get (F.unit_lt hb)] at hm'
    rw [hm', show (a.1 + b.1) % 2 = (a.1 % 2 + b.1 % 2) % 2 by omega,
      bits_xor (a.1 % 2) (by omega) (b.1 % 2) (by omega) _ (F.coordU_lt hc ha) _ (F.coordU_lt hc hb)]
    have h1 := F.coordU_lt hc ha
    have h2 := F.coordU_lt hc hb
    have h3 := F.coordU_lt hc hc'
    exact hlin _ (by omega) _ (by omega) _ (by omega)
  symm a b := by
    simp only [modelOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at hm
    obtain ⟨⟨_, hsym⟩, _⟩ := hm
    unfold modelHb
    rw [Bool.and_comm]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      unfold symG
      have h1 := F.coordU_lt hc h.1
      have h2 := F.coordU_lt hc h.2
      exact hsym _ (by omega) _ (by omega)
    · rfl
  pari_nfhilbert i j hi hj := by
    simp only [modelOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at hm
    unfold modelHb
    rw [F.units_contains (F.bcls_mem hu i), F.units_contains (F.bcls_mem hu j)]
    simp only [Bool.and_self, ↓reduceIte]
    exact hm.2 i hi j hj

end Inert

/-! ## The five fields

`basis` is found by `gram.py` in the scratch directory: the first units mod 8, by size, independent mod squares.
`gram` is PARI's `nfhilbert(nf, bᵢ, bⱼ, 𝔭₂)` on `2, g₁, g₂, g₃`, the symbol `local.py` uses. The script also
checked the Gram formula against `nfhilbert` at 300 random pairs per field, with no failure. `pari_nfhilbert` in
`Symbol2` below states that these are the values of the Hilbert symbol. -/

/-- `d = 11`, `g = x, 1 + x, 3x` -/
def F11 : Inert := ⟨11, 3, [8, 9, 24], [14, 3, 1, 9]⟩
/-- `d = 19`, `g = x, 1 + x, 3x` -/
def F19 : Inert := ⟨19, 5, [8, 9, 24], [10, 5, 6, 1]⟩
/-- `d = 43`, `g = x, 1 + x, 3x` -/
def F43 : Inert := ⟨43, 11, [8, 9, 24], [14, 3, 1, 9]⟩
/-- `d = 67`, `g = x, 1 + x, 1 + 2x` -/
def F67 : Inert := ⟨67, 17, [8, 9, 17], [4, 12, 15, 14]⟩
/-- `d = 163`, `g = x, 1 + x, 1 + 2x` -/
def F163 : Inert := ⟨163, 41, [8, 9, 17], [4, 12, 15, 14]⟩

/-- The finite facts behind `Symbol2.checkWith_eq`, at the five fields: the coordinates, the Gram form, and the
classes the check uses. -/
theorem data_inert :
    [F11, F19, F43, F67, F163].all (fun F => F.coordOK && F.gramOK && F.unitsOK && F.domOK) = true := by
  decide +kernel

theorem check_d11 : F11.check = true := by decide +kernel
theorem check_d19 : F19.check = true := by decide +kernel
theorem check_d43 : F43.check = true := by decide +kernel
theorem check_d67 : F67.check = true := by decide +kernel
theorem check_d163 : F163.check = true := by decide +kernel

theorem data_of (F : Inert) (h : F ∈ [F11, F19, F43, F67, F163]) :
    F.coordOK = true ∧ F.gramOK = true ∧ F.unitsOK = true ∧ F.domOK = true := by
  have := List.all_eq_true.1 data_inert F h
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- **(131) and (136) at the inert fields.** Let `S` be the quadratic Hilbert symbol at 2, with the properties of
`Symbol2`. At `d = 11, 19, 43, 67, 163`, at each of the 48 classes of `π_𝔫` mod 8, each of the 8 units `u` and
`j = 0, 1, 2`, the right side of Proposition T times `(ūw̄/|uw|)^{2j+1}`, computed from `S` by Tate's local
constants with exact Gauss sums, is `(-1)^j (-d/2) (-1)^{[d ∣ N(D)]}`. Every Gauss sum at 2 is `2^a ζ₈^k`.

This is the finite step of (131) and (136) in `proofs/root-numbers.md`: the class check of `local.py` and the
reduction of Lemma C at 2 to the class mod 8. Weaker than the page: the statement is the identity of the
exponents of `ζ₈` that the computation encodes. The evaluation of each local phase as `ξ^u(c) τ/|τ|` (Tate
(3.2.6.1), (3.2.6.2)), the phase of `τ = 2^a ζ₈^k` as `ζ₈^k`, the phase `((2/d) i)^e` of the Gauss sum at `√-d`,
which rests on Gauss's sign [IR, Ch. 6 §4], and the tame symbols at `√-d` [Neukirch V (3.4)] are written into
`lhsWith`, not derived from a model of `ℂ`. -/
theorem law131_inert (F : Inert) (hF : F ∈ [F11, F19, F43, F67, F163]) (S : F.Symbol2) :
    F.checkWith S.hb = true := by
  obtain ⟨hc, hg, hu, hd⟩ := data_of F hF
  rw [S.checkWith_eq hc hg hu hd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact check_d11
  · exact check_d19
  · exact check_d43
  · exact check_d67
  · exact check_d163

/-- `Symbol2` has a model at each of the five fields, the Gram form of `Inert.model`, so `law131_inert` is not
vacuous. -/
theorem model_inert : [F11, F19, F43, F67, F163].all Inert.modelOK = true := by decide +kernel

theorem symbol2_nonempty (F : Inert) (hF : F ∈ [F11, F19, F43, F67, F163]) : Nonempty F.Symbol2 := by
  obtain ⟨hc, _, hu, _⟩ := data_of F hF
  exact ⟨F.model hc hu (List.all_eq_true.1 model_inert F hF)⟩

/-- The control: without `(-1)^{[d ∣ N(D)]}` the identity holds at 288 of the 1,152 cases, as in `local.py`. -/
theorem law131_control :
    [F11, F19, F43, F67, F163].map Inert.control1 = [288, 288, 288, 288, 288] := by decide +kernel

end ThetaLaws.Congruences.RootInert
