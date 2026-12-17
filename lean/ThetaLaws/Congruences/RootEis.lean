import ThetaLaws.Congruences.RootRam

/-!
# (133) over `ℚ(√-3)`: the class check

`proofs/root-numbers.md`, section "(133)", over `K = ℚ(√-3)`, `𝒪 = ℤ[ω]`, `ω = e^{iπ/3}`, `ω² = ω - 1`. `S` is the
inert prime 2, with `n = 0`, and `𝔰 = (√-3)`, `√-3 = 2ω - 1`, with `n = 1`. `χ = χ₀ ε` mod 24, with `χ₀` the
character `F` of Lemma E, `F(β) = -c̄ ζ^{-1}` for `β = ζπ`, `π ≡ 2 (mod 3)` and `c` the cube root of unity
`≡ π (mod 2)`, and `ε(ω^k β) = (-1/𝔫)^k Π_{v ∈ S} (u, β)_v` at primary `β`, `χ₀(β) = 1`. The local components of
`χ` are its values at the lifts `≡ y` at `v` and `≡ 1` at the other place, by the Chinese remainder theorem mod
`24 = 8 · 3`. Proposition T's right side is computed by `PropTEval` at the 48 primary classes mod 24 and the 8
units, and compared with

`W (D̄/|D|) = c_u (-√-3/𝔫) (2/𝔫)^{[u = 1]}`, `D = u π_𝔫`, with `c_u` the table of (133).

The symbol at 2 is the Gram form of `Local2` (PARI's `nfhilbert` on a basis), and at `𝔰` the tame symbol.
-/

namespace ThetaLaws.Congruences.RootEis

open PropTEval Local2 RootRam

def K3 : Quad := ⟨1, 1⟩

/-- `ℚ₂(√-3)`: `g₁, g₂, g₃ = ω, 1 + ω, 1 + 2ω`, `ϖ = 2` -/
def F3 : Two := ⟨1, 1, [8, 9, 17], [4, 12, 15, 14]⟩

/-- `ω^k` -/
def om (k : Nat) : P := K3.pow (0, 1) (k % 6)

/-- `χ₀ = F` of Lemma E as an exponent of `ζ₂₄`: `k` with `ω^{-k} β ≡ 2 (mod 3)`, `l` with `ω^{2l} ≡ ω^{-k} β
(mod 2)`, and `F(β) = ω^{3 - 2l - k}` (`chi0.py`'s `closed_form`) -/
def chi0 (y : P) : Nat :=
  let k := ((List.range 6).find? fun k => let z := K3.mul (om (6 - k)) y; z.1 % 3 == 2 && z.2 % 3 == 0).getD 6
  let z := K3.mul (om (6 - k)) y
  let l := ((List.range 3).find? fun h => let c := om (2 * h); (c.1 - z.1) % 2 == 0 && (c.2 - z.2) % 2 == 0).getD 3
  4 * ((15 - 2 * l - k) % 6)

/-- the units mod 6 -/
def units6 : List P :=
  ((List.range 36).map fun c => (((c % 6 : Nat) : Int), ((c / 6 : Nat) : Int))).filter fun y =>
    K3.norm y % 2 == 1 && K3.norm y % 3 != 0

/-- `chi0.py`'s checks of `F`: a character of `(𝒪/6)^*` with `F(ω^k) = ω^{-k}`, so that `ψ₀((β)) = F(β) β` is well
defined; nontrivial on `β ≡ 1 (mod 3)` and on `β ≡ 1 (mod 2)`, so ramified at 2 and at `√-3`; and `F(p) = -1` at
rational `p ≡ 2 (mod 3)`, so `ψ₀((p)) = -p`. -/
def chi0OK : Bool :=
  units6.all (fun y => units6.all fun z => chi0 (K3.mul y z) == (chi0 y + chi0 z) % 24) &&
  (List.range 6).all (fun k => (chi0 (om k) + 4 * k) % 24 == 0) &&
  units6.any (fun y => (y.1 - 1) % 3 == 0 && y.2 % 3 == 0 && chi0 y != 0) &&
  units6.any (fun y => (y.1 - 1) % 2 == 0 && y.2 % 2 == 0 && chi0 y != 0) &&
  chi0 (5, 0) == 12 && chi0 (11, 0) == 12

theorem lemmaE_finite : chi0OK = true := by decide +kernel

/-- the residue mod `𝔰` (`ω ≡ 2`), forced nonzero -/
def fix3 (c : Nat) : Nat := if 0 < c ∧ c < 3 then c else 1

def clsS (z : P) : Nat × Nat :=
  let s := K3.split (-1, 2) 8 z
  (s.1 % 2, fix3 ((s.2.1 + 2 * s.2.2) % 3).toNat)

def validS (c : Nat × Nat) : Bool := c.1 < 2 && 0 < c.2 && c.2 < 3

def place2 : Place :=
  { gen := (2, 0), nd := 0, ph := vone, kmax := 3, cls := cls2 K3 F3 (2, 0),
    inPow := K3.inPow (2, 0), reps := fun a => K3.reps (2, 0) 2 1 a,
    gph := fun f a => gaussZ24 K3 (2, 0) 0 (K3.reps (2, 0) 2 1 a) (mult 2 1 2 a) (Z24.sqrtPow 4 a) f a }

def placeS : Place :=
  { gen := (-1, 2), nd := 1, ph := (6, 0), kmax := 2, cls := clsS,
    inPow := K3.inPow (-1, 2), reps := fun a => K3.reps (-1, 2) 3 2 a,
    gph := fun f a => gaussZ24 K3 (-1, 2) 1 (K3.reps (-1, 2) 3 2 a) (mult 3 2 1 a) (Z24.sqrtPow 3 a) f a }

def pl : Nat → Place
  | 0 => place2
  | _ => placeS

/-- the tame symbol at `𝔰` from `hb` on classes; `tameBit 3` stands in only for classes that are not valid -/
def symS (hb : Nat × Nat → Nat × Nat → Nat) (z z' : P) : Nat :=
  let c := clsS z
  let c' := clsS z'
  if validS c && validS c' then hb c c' else tameBit 3 c c'

/-- the symbols at 2 and at `𝔰` -/
def symOf (h2 h3 : Nat × Nat → Nat × Nat → Nat) (i : Nat) : P → P → Nat :=
  if i = 0 then RootRam.symOf K3 F3 (2, 0) h2 else symS h3

abbrev Sym := Nat → P → P → Nat

def setup (sym : Sym) : Setup := ⟨2, pl, sym⟩

/-- `ỹ ≡ y (mod 8)`, `≡ 1 (mod 3)`, and `≡ 1 (mod 8)`, `≡ y (mod 3)` -/
def crt (i : Nat) (y : P) : P :=
  if i = 0 then (9 * (y.1 % 8) + 16, 9 * (y.2 % 8)) else (9 + 16 * (y.1 % 3), 16 * (y.2 % 3))

/-- `χ = χ₀ ε` on units mod 24, as an exponent of `ζ₂₄`, for the unit `u` and the parity `k₃` -/
def chi (sym : Sym) (u : P) (k3 : Nat) (y : P) : Nat :=
  let m := chi0 y / 4
  let k := (6 - m) % 6
  let β := K3.mul (om m) y
  (chi0 y + 12 * (k * k3 + sym 0 u β + sym 1 u β)) % 24

/-- `χ_v(y) = χ(ỹ)` -/
def chiL (sym : Sym) (u : P) (k3 : Nat) (i : Nat) (y : P) : Nat := chi sym u k3 (crt i y)

/-- the 8 units with their phases, and `c_u` at even and at odd `k₃` -/
def units3 : List (P × V × Nat × Nat) :=
  [((1, 0), vone, 0, 6), ((-1, 0), (12, 0), 12, 6), ((-1, 2), (6, 0), 16, 22), ((1, -2), (18, 0), 8, 14),
   ((2, 0), vone, 12, 6), ((-2, 0), (12, 0), 12, 6), ((-2, 4), (6, 0), 0, 6), ((2, -4), (18, 0), 0, 6)]

/-- the 48 primary classes mod 24 -/
def pis3 : List P :=
  ((List.range 576).map fun c => (((c % 24 : Nat) : Int), ((c / 24 : Nat) : Int))).filter fun y =>
    K3.norm y % 2 == 1 && K3.norm y % 3 != 0 && chi0 y == 0

def k3bit (pi : P) : Nat := if K3.norm pi % 4 == 3 then 1 else 0

/-- the data of `χ_v` for each unit and parity, at index `2 iu + k₃` -/
def chiTab (sym : Sym) : List (List (Nat × Nat)) :=
  units3.flatMap fun u => [0, 1].map fun k3 => (setup sym).chiData (chiL sym u.1 k3)

def etaTab (sym : Sym) : List (List (Nat × Nat)) := pis3.map fun pi => (setup sym).etaData pi

/-- the case `(π, u)`; `ctl = 1` drops the symbol at `u = 1` and `ctl = 2` drops `(-√-3/𝔫)` -/
def caseT (ctl : Nat) (sym : Sym) (pi : P) (ed cd : List (Nat × Nat)) (u : P × V × Nat × Nat) : Bool :=
  let T := setup sym
  let k3 := k3bit pi
  let ch := chiL sym u.1 k3
  let lhs := vmul (T.rhsT ch cd ed pi (chi sym u.1 k3 pi) k3 0) (vinv u.2.1)
  let cu := if k3 = 0 then u.2.2.1 else u.2.2.2
  let s2 := if u.1 = (1, 0) && ctl != 1 then sym 0 (2, 0) pi + sym 1 (2, 0) pi else 0
  let s3 := if ctl = 2 then 0 else sym 0 (1, -2) pi + sym 1 (1, -2) pi
  lhs == vmul (zV cu) (bitV (s2 + s3))

def cases (ctl : Nat) (sym : Sym) (ct et : List (List (Nat × Nat))) : List Bool :=
  pis3.zipIdx.flatMap fun pp => units3.zipIdx.map fun uu =>
    caseT ctl sym pp.1 (et.getD pp.2 []) (ct.getD (2 * uu.2 + k3bit pp.1) []) uu.1

def checkT (sym : Sym) (ct et : List (List (Nat × Nat))) : Bool :=
  ct.all (setup sym).dataOK && et.all (setup sym).dataOK && (cases 0 sym ct et).all id

def checkSym (sym : Sym) : Bool := checkT sym (chiTab sym) (etaTab sym)

/-- the tables at the symbols of `F3.symG` and `tameBit 3`, entered from `#eval` and checked below -/
def chiTab3 : List (List (Nat × Nat)) :=
  [[(1, 0), (1, 18)], [(1, 0), (0, 0)], [(2, 12), (1, 18)], [(2, 12), (0, 0)], [(2, 22), (0, 0)],
   [(2, 22), (1, 18)], [(2, 14), (0, 0)], [(2, 14), (1, 18)], [(3, 12), (1, 18)], [(3, 12), (0, 0)],
   [(3, 0), (1, 18)], [(3, 0), (0, 0)], [(3, 18), (0, 0)], [(3, 18), (1, 18)], [(3, 18), (0, 0)],
   [(3, 18), (1, 18)]]

def etaTab3 : List (List (Nat × Nat)) :=
  [[(0, 0), (0, 0)], [(2, 12), (0, 0)], [(0, 0), (0, 0)], [(2, 12), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)],
   [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(0, 0), (0, 0)], [(2, 12), (0, 0)], [(0, 0), (0, 0)], [(2, 12), (0, 0)],
   [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 12), (0, 0)], [(0, 0), (0, 0)],
   [(2, 12), (0, 0)], [(0, 0), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)],
   [(0, 0), (0, 0)], [(2, 12), (0, 0)], [(0, 0), (0, 0)], [(2, 12), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)],
   [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(0, 0), (0, 0)], [(2, 12), (0, 0)], [(0, 0), (0, 0)], [(2, 12), (0, 0)],
   [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 12), (0, 0)], [(0, 0), (0, 0)],
   [(2, 12), (0, 0)], [(0, 0), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)], [(2, 6), (0, 0)]]

/-! ## The symbols and the check -/

/-- The tame formula at `𝔰` [Neukirch, *Algebraic Number Theory*, V (3.4)], on the valuation mod 2 and the residue
of the unit part. -/
def NeukirchTame (h3 : Nat × Nat → Nat × Nat → Nat) : Prop :=
  ∀ a b, validS a = true → validS b = true → h3 a b = tameBit 3 a b

theorem fix3_spec (c : Nat) : 0 < fix3 c ∧ fix3 c < 3 := by
  unfold fix3
  split <;> omega

theorem clsS_valid (z : P) : validS (clsS z) = true := by
  have h := fix3_spec (((K3.split (-1, 2) 8 z).2.1 + 2 * (K3.split (-1, 2) 8 z).2.2) % 3).toNat
  unfold validS clsS
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨Nat.mod_lt _ (by omega), h.1⟩, h.2⟩

/-- `symS h3` is `h3` on the classes -/
theorem symS_cls (h3 : Nat × Nat → Nat × Nat → Nat) (z z' : P) : symS h3 z z' = h3 (clsS z) (clsS z') := by
  unfold symS
  simp only [clsS_valid, Bool.and_self, ↓reduceIte]

theorem symS_eq (h3 : Nat × Nat → Nat × Nat → Nat) (H : NeukirchTame h3) : symS h3 = symS (tameBit 3) := by
  funext z z'
  unfold symS
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [H _ _ h.1 h.2]
  · rfl

theorem data3 : F3.dataOK && F3.units.contains 1 = true := by decide +kernel

theorem chiTab_eq : chiTab (symOf F3.symG (tameBit 3)) = chiTab3 := by decide +kernel

theorem etaTab_eq : etaTab (symOf F3.symG (tameBit 3)) = etaTab3 := by decide +kernel

theorem checkT_d3 : checkT (symOf F3.symG (tameBit 3)) chiTab3 etaTab3 = true := by decide +kernel

/-- **(133) over `ℚ(√-3)`.** Let `S` be the quadratic Hilbert symbol at 2, with the properties of
`Local2.Two.Symbol2`, and `h3` the symbol at `√-3`, given by the tame formula. At each of the 48 primary classes of
`π_𝔫` mod 24 and each of the 8 units `u`, the right side of Proposition T times `ū/|u|`, computed from them with
Tate's local constants and exact Gauss sums in `ℤ[ζ₂₄]`, is `c_u (-√-3/𝔫) (2/𝔫)^{[u = 1]}`.

Weaker than the page as `RootSplit.law131_d7` is. `χ₀` is the closed form `F` of Lemma E, which `chi0.py` shows is
the table of `eisenstein.py`; that it is the character of `y² = x³ + 1` is Lemma E, whose proof by Jacobi sums
and cubic reciprocity is not formalized (`lemmaE_finite` checks its finite claims). -/
theorem law133_sqrt3 (S : F3.Symbol2) (h3 : Nat × Nat → Nat × Nat → Nat) (H : NeukirchTame h3) :
    checkSym (symOf S.hb h3) = true := by
  have hd : F3.dataOK = true := by
    have := data3
    simp only [Bool.and_eq_true] at this
    exact this.1
  have e : symOf S.hb h3 = symOf F3.symG (tameBit 3) := by
    unfold symOf
    rw [RootRam.symOf_eq K3 F3 (2, 0) hd S, symS_eq h3 H]
  rw [e]
  unfold checkSym
  rw [chiTab_eq, etaTab_eq]
  exact checkT_d3

/-- The controls of `local.py`: without the symbol at `u = 1` the identity holds at 360 of the 384 cases, and
without `(-√-3/𝔫)` at 192. -/
theorem law133_sqrt3_control :
    [1, 2].map (fun ctl => (cases ctl (symOf F3.symG (tameBit 3)) chiTab3 etaTab3).countP id) = [360, 192] := by
  decide +kernel

/-- `Symbol2` has a model at `d = 3`, the Gram form of `Two.model`, so `law133_sqrt3` is not vacuous. -/
theorem symbol2_nonempty : Nonempty F3.Symbol2 := by
  have h3 : F3.modelOK = true := by decide +kernel
  have d3 := data3
  simp only [Two.dataOK, Bool.and_eq_true] at d3
  exact ⟨F3.model d3.1.1.1 d3.1.2 h3⟩

end ThetaLaws.Congruences.RootEis
