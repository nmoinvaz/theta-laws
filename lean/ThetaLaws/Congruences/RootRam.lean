import ThetaLaws.Congruences.PropTEval
import ThetaLaws.Congruences.Local2

/-!
# (132) at `d = 2` and (133) over `ℚ(i)`: the class checks

`proofs/root-numbers.md`, sections "(132)" and "(133)". 2 ramifies, and `S` is the one prime `𝔭` over 2:
`(√-2)` with `n_𝔭 = 3`, or `(1 + i)` with `n_𝔭 = 2`. Proposition T's right side is computed by `PropTEval` at every
normalized class of `π_𝔫`, and compared with the law. The symbol at `𝔭` is the Gram form of `Local2`, from PARI's
`nfhilbert` on a basis.

* (132): `χ = ε_u` where `k₃` is odd and `ε_E ε_u` where it is even, with `ε_u = (u, ·)_𝔭`, the character of the
  definition by reciprocity, and `ε_E` the character of `E: y² = x³ + x² - 3x + 1`, given as in `heegner18.py` by
  its values `-1` on `1 + √-2, 1 + 2√-2, 1 + 3√-2`. `λ` is normalized by `ε_E(λ) = 1`, and
  `W (D̄/|D|) = c (√-2/𝔫)`, `c = -(-1)^{[t > 0] v_√-2(D)}`, `D = u √-2^{[k₃ odd]} π_𝔫`, `t` the conductor exponent.
  8 classes mod `4√-2`, 4 units.
* (133) over `ℚ(i)`: `χ = χ₀ ε`, `χ₀(β) = ζ^{-1}` for `β ≡ ζ (mod 2 + 2i)`, `ε(i^k β) = (i/𝔫)^k (u, β)_𝔭` at
  primary `β`. `W (D̄/|D|) = c_u ((1 + i)/𝔫)^{[u = 1]}`, `D = u π_𝔫`, with `c_u` the table of (133). 8 primary
  classes mod 8, 4 units.
-/

namespace ThetaLaws.Congruences.RootRam

open PropTEval Local2

/-- symbols on classes at the one place -/
abbrev HB := Nat × Nat → Nat × Nat → Nat

/-- the class `(α mod 2, y mod 8)` of `ϖ^α y`; `fix` forces a unit code -/
def cls2 (K : Quad) (F : Two) (g : P) (z : P) : Nat × Nat :=
  let s := K.split g 8 z
  let c := (s.2.1 % 8).toNat + 8 * (s.2.2 % 8).toNat
  (s.1 % 2, if F.units.contains c then c else 1)

/-- the symbol `(z, z')_𝔭` from `hb` on classes; `F.symG` stands in only for classes that are not valid -/
def symOf (K : Quad) (F : Two) (g : P) (hb : HB) (z z' : P) : Nat :=
  let c := cls2 K F g z
  let c' := cls2 K F g z'
  if F.valid c && F.valid c' then hb c c' else F.symG c c'

theorem cls2_valid (K : Quad) (F : Two) (g : P) (h1 : F.units.contains 1 = true) (z : P) :
    F.valid (cls2 K F g z) = true := by
  unfold cls2 Two.valid
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  split
  · assumption
  · exact h1

theorem symOf_cls (K : Quad) (F : Two) (g : P) (h1 : F.units.contains 1 = true) (hb : HB) (z z' : P) :
    symOf K F g hb z z' = hb (cls2 K F g z) (cls2 K F g z') := by
  unfold symOf
  simp only [cls2_valid K F g h1, Bool.and_self, ↓reduceIte]

theorem symOf_eq (K : Quad) (F : Two) (g : P) (hd : F.dataOK = true) (S : F.Symbol2) :
    symOf K F g S.hb = symOf K F g F.symG := by
  funext z z'
  unfold symOf
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [S.eq_symG hd h.1 h.2]
  · rfl

/-! ## (132) at `d = 2` -/

def K2 : Quad := ⟨0, 2⟩

/-- `ℚ₂(√-2)`: `g₁, g₂, g₃ = 1 + x, 1 + 2x, 3`, `ϖ = √-2` -/
def F2 : Two := ⟨0, 2, [9, 17, 3], [10, 15, 2, 3]⟩

def place2 : Place :=
  { gen := (0, 1), nd := 3, ph := (6, 0), kmax := 6, cls := cls2 K2 F2 (0, 1),
    inPow := K2.inPow (0, 1), reps := fun a => K2.reps (0, 1) 2 2 a,
    gph := fun f a => gaussZ24 K2 (0, 1) 3 (K2.reps (0, 1) 2 2 a) (mult 2 2 1 a) (Z24.sqrtPow 2 a) f a }

/-- the classes mod `4√-2` are `(a mod 8, b mod 4)` -/
def cell (y : P) : Nat × Nat := ((y.1 % 8).toNat, (y.2 % 4).toNat)

def toP (y : Nat × Nat) : P := ((y.1 : Int), (y.2 : Int))

def cellMul (y z : Nat × Nat) : Nat × Nat := cell (K2.mul (toP y) (toP z))

/-- `b₁^{e₁} b₂^{e₂} b₃^{e₃}` for the basis `1 + √-2, 1 + 2√-2, 1 + 3√-2` of `heegner18.py` -/
def word (e : Nat) : Nat × Nat :=
  [(1, 1), (1, 2), (1, 3)].zipIdx.foldl (fun acc gi =>
    (List.range (e / 4 ^ gi.2 % 4)).foldl (fun a _ => cellMul a gi.1) acc) (1, 0)

/-- `ε_E` as a bit: the parity of `e₁ + e₂ + e₃` for the first word that is the class -/
def epsE (y : P) : Nat :=
  let c := cell y
  match (List.range 64).find? (fun e => word e == c) with
  | some e => (e % 4 + e / 4 % 4 + e / 16 % 4) % 2
  | none => 2

/-- the 16 classes of `(𝒪/4√-2)^*` -/
def cells : List (Nat × Nat) := [1, 3, 5, 7].flatMap fun a => [0, 1, 2, 3].map fun b => (a, b)

/-- `ε_E` is a character of `(𝒪/4√-2)^*`, `-1` on the basis, and odd -/
def epsEOK : Bool :=
  cells.all (fun y => cells.all fun z =>
    epsE (toP (cellMul y z)) == (epsE (toP y) + epsE (toP z)) % 2) &&
  [(1, 1), (1, 2), (1, 3)].all (fun y => epsE y == 1) && epsE (-1, 0) == 1

theorem epsE_spec : epsEOK = true := by decide +kernel

/-- the 4 units `1, -1, √-2, -√-2` with their phases -/
def units2 : List (P × V) := [((1, 0), vone), ((-1, 0), (12, 0)), ((0, 1), (6, 0)), ((0, -1), (18, 0))]

/-- the 8 classes of `(𝒪/4√-2)^*` with `ε_E = 1` -/
def pis2 : List P := (cells.map toP).filter fun y => epsE y == 0

def setup2 (sym : P → P → Nat) : Setup := ⟨1, fun _ => place2, fun _ => sym⟩

/-- the case `(π, u)` of (132); `ctl = 1` drops `(√-2/𝔫)` and `ctl = 2` drops `[t > 0]` -/
def case2 (ctl : Nat) (sym : P → P → Nat) (pi : P) (ed : List (Nat × Nat)) (u : P × V) : Bool :=
  let T := setup2 sym
  let k3 := if K2.norm pi % 8 == 3 then 1 else 0
  let ch : Nat → P → Nat := fun _ y => 12 * (sym u.1 y + (1 - k3) * epsE y)
  let cd := T.chiData ch
  let w : P × V := if k3 = 1 then ((0, 1), (6, 0)) else ((1, 0), vone)
  let lhs := vmul (T.rhsT ch cd ed pi (ch 0 pi) k3 0) (vinv (vmul u.2 w.2))
  let t := (cd.getD 0 (0, 0)).1
  let vD := (if u.1.1 = 0 then 1 else 0) + k3
  let leg := if ctl = 1 then 0 else sym (0, 1) pi
  T.dataOK cd && lhs == bitV (1 + (if t > 0 || ctl = 2 then 1 else 0) * vD + leg)

def check2Sym (sym : P → P → Nat) : Bool :=
  pis2.all fun pi =>
    let ed := (setup2 sym).etaData pi
    (setup2 sym).dataOK ed && units2.all fun u => case2 0 sym pi ed u

def count2 (ctl : Nat) : Nat :=
  (pis2.flatMap fun pi =>
    let ed := (setup2 (symOf K2 F2 (0, 1) F2.symG)).etaData pi
    units2.map fun u => case2 ctl (symOf K2 F2 (0, 1) F2.symG) pi ed u).countP id

theorem data2 : F2.dataOK && F2.units.contains 1 = true := by decide +kernel

theorem check_d2 : check2Sym (symOf K2 F2 (0, 1) F2.symG) = true := by decide +kernel

/-- **(132).** Let `S` be the quadratic Hilbert symbol at `√-2`, with the properties of `Local2.Two.Symbol2`. At each
of the 8 classes of `π_𝔫` mod `4√-2` with `ε_E(π_𝔫) = 1` and each of the 4 units `u`, the right side of
Proposition T times `(ūw̄/|uw|)`, computed from `S` with Tate's local constants and exact Gauss sums in
`ℤ[ζ₂₄]`, is `c (√-2/𝔫)`, `c = -(-1)^{[t > 0] v_√-2(D)}`.

Weaker than the page as `law131_d7` is: an identity of exponents of `ζ₂₄`, with Tate's formula for the phases
written into the computation. -/
theorem law132 (S : F2.Symbol2) : check2Sym (symOf K2 F2 (0, 1) S.hb) = true := by
  have hd : F2.dataOK = true := by
    have := data2
    simp only [Bool.and_eq_true] at this
    exact this.1
  rw [symOf_eq K2 F2 (0, 1) hd S]
  exact check_d2

/-- The controls of `local.py`: without `(√-2/𝔫)` the identity holds at 16 of the 32 cases, and without `[t > 0]`
at 28. -/
theorem law132_control : [count2 1, count2 2] = [16, 28] := by decide +kernel

/-! ## (133) over `ℚ(i)` -/

def K1 : Quad := ⟨0, 1⟩

/-- `ℚ₂(i)`: `g₁, g₂, g₃ = i, 3i, 1 + 2i`, `ϖ = 1 + i` -/
def F1 : Two := ⟨0, 1, [8, 24, 17], [12, 8, 9, 7]⟩

def place1 : Place :=
  { gen := (1, 1), nd := 2, ph := (3, 0), kmax := 6, cls := cls2 K1 F1 (1, 1),
    inPow := K1.inPow (1, 1), reps := fun a => K1.reps (1, 1) 2 2 a,
    gph := fun f a => gaussZ24 K1 (1, 1) 2 (K1.reps (1, 1) 2 2 a) (mult 2 2 1 a) (Z24.sqrtPow 2 a) f a }

/-- the `k` with `β ≡ i^k (mod 2 + 2i)`, for `β` odd -/
def kOf (y : P) : Nat :=
  ((List.range 4).find? fun k =>
    let z := K1.pow (0, 1) k
    (y.1 - z.1 + (y.2 - z.2)) % 4 == 0 && (y.2 - z.2 - (y.1 - z.1)) % 4 == 0).getD 4

/-- the 4 units `1, i, 1 + i, 1 - i` with their phases, and `c_u` at `(i/𝔫) = 1` and `-1` -/
def units1 : List (P × V × Nat × Nat) :=
  [((1, 0), vone, 0, 18), ((0, 1), (6, 0), 18, 6), ((1, 1), (3, 0), 0, 0), ((1, -1), (21, 0), 0, 0)]

/-- the 8 primary classes mod 8 -/
def pis1 : List P :=
  ((List.range 64).map fun c => (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int))).filter fun y =>
    (y.1 + y.2) % 2 == 1 && kOf y == 0

def setup1 (sym : P → P → Nat) : Setup := ⟨1, fun _ => place1, fun _ => sym⟩

/-- the case `(π, u)` of (133) over `ℚ(i)`; `ctl = 1` drops `((1 + i)/𝔫)` -/
def case1 (ctl : Nat) (sym : P → P → Nat) (pi : P) (ed : List (Nat × Nat)) (u : P × V × Nat × Nat) : Bool :=
  let T := setup1 sym
  let sg := ((K1.norm pi - 1) / 4 % 2).toNat
  let ch : Nat → P → Nat := fun _ y =>
    let k := kOf y
    (24 - 6 * k % 24 + 12 * (k * sg + sym u.1 (K1.mul (K1.pow (0, 1) ((4 - k) % 4)) y))) % 24
  let cd := T.chiData ch
  let lhs := vmul (T.rhsT ch cd ed pi (ch 0 pi) 0 0) (vinv u.2.1)
  let cu := if sg = 0 then u.2.2.1 else u.2.2.2
  let s2 := if u.1 = (1, 0) && ctl != 1 then sym (1, 1) pi else 0
  T.dataOK cd && lhs == vmul (zV cu) (bitV s2)

def check1Sym (sym : P → P → Nat) : Bool :=
  pis1.all fun pi =>
    let ed := (setup1 sym).etaData pi
    (setup1 sym).dataOK ed && units1.all fun u => case1 0 sym pi ed u

def count1 (ctl : Nat) : Nat :=
  (pis1.flatMap fun pi =>
    let ed := (setup1 (symOf K1 F1 (1, 1) F1.symG)).etaData pi
    units1.map fun u => case1 ctl (symOf K1 F1 (1, 1) F1.symG) pi ed u).countP id

theorem data1 : F1.dataOK && F1.units.contains 1 = true := by decide +kernel

theorem check_d1 : check1Sym (symOf K1 F1 (1, 1) F1.symG) = true := by decide +kernel

/-- **(133) over `ℚ(i)`.** Let `S` be the quadratic Hilbert symbol at `1 + i`, with the properties of
`Local2.Two.Symbol2`. At each of the 8 primary classes of `π_𝔫` mod 8 and each of the 4 units `u`, the right side
of Proposition T times `ū/|u|`, computed from `S` with Tate's local constants and exact Gauss sums in `ℤ[ζ₂₄]`, is
`c_u ((1 + i)/𝔫)^{[u = 1]}`.

Weaker than the page as `law131_d7` is. -/
theorem law133_i (S : F1.Symbol2) : check1Sym (symOf K1 F1 (1, 1) S.hb) = true := by
  have hd : F1.dataOK = true := by
    have := data1
    simp only [Bool.and_eq_true] at this
    exact this.1
  rw [symOf_eq K1 F1 (1, 1) hd S]
  exact check_d1

/-- The control of `local.py`: without the symbol at `u = 1` the identity holds at 28 of the 32 cases. -/
theorem law133_i_control : count1 1 = 28 := by decide +kernel

/-- `Symbol2` has a model at `d = 1` and `d = 2`, the Gram form of `Two.model`, so `law132` and `law133_i` are not
vacuous. -/
theorem symbol2_nonempty : Nonempty F1.Symbol2 ∧ Nonempty F2.Symbol2 := by
  have h1 : F1.modelOK = true := by decide +kernel
  have h2 : F2.modelOK = true := by decide +kernel
  have d1 := data1
  have d2 := data2
  simp only [Two.dataOK, Bool.and_eq_true] at d1 d2
  exact ⟨⟨F1.model d1.1.1.1 d1.1.2 h1⟩, ⟨F2.model d2.1.1.1 d2.1.2 h2⟩⟩

end ThetaLaws.Congruences.RootRam
