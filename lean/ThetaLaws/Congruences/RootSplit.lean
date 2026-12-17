import ThetaLaws.Congruences.PropTEval

/-!
# (131) and (136) at `d = 7`: the class check

`proofs/root-numbers.md`, section "(131) and (136)", at `d = 7`. `K = ℚ(√-7)`, `𝒪 = ℤ[x]`, `x = z₇ = (1 + √-7)/2`,
`x² = x - 2`. 2 splits: `S = {𝔭 = (z₇), 𝔭̄ = (z̄₇), 𝔰 = (√-7)}`, with `K_𝔭 = K_𝔭̄ = ℚ₂`. Proposition T's right side
is computed by `PropTEval` at every class of `π_𝔫` mod `8√-7` with `(π_𝔫/√-7) = 1`, every unit `u` of
`⟨-1, z₇, z̄₇, √-7⟩` and `j = 0, 1, 2`, and compared with the law:

`W_j (D̄/|D|)^{2j+1} = (-1)^j (-1)^{[√-7 ∣ D]} (z₇/z̄₇)^{(2j+1)s}`, `s = [ε_u unramified at z̄₇] - [ε_u unramified at z₇]`.

The phase `ρ = z₇/|z₇|` is not a root of unity, as `(z₇/z̄₇)^m = 1` would give `𝔭^m = 𝔭̄^m`. Values are
`ζ₂₄^k ρ^m`, with `z̄₇/|z₇| = ρ^{-1}` and `z₇/z̄₇ = ρ²`.

* At `𝔭` and `𝔭̄` the symbol is that of `ℚ₂`, by Serre's formula, on the class `2^α u` of the image under
  `z₇ ↦ r`, `r ≡ 6 (mod 16)` at `𝔭` and `z₇ ↦ 1 - r ≡ 3 (mod 8)` at `𝔭̄`, the two roots of `X² - X + 2` in `ℤ₂`.
  `z₇` itself maps to `r = 2 · 3` mod 16 at `𝔭`, and `z̄₇` to `r` at `𝔭̄`, so the unit part of `ϖ^α y` is
  `3^α y(r)` mod 8.
* At `𝔰` the symbol is the tame one, on `(α, y mod 𝔰)`, with `z₇ ≡ 4 (mod 𝔰)`.
* The Gauss sums at `𝔭`, `𝔭̄` are exact in `ℤ[ζ₂₄]`. At `𝔰` the sum is exact in `ℤ[ζ₇]` and must be `±7 G₇`,
  `G₇ = Σ_t (t/7) ζ₇^t`; its phase is `±i` by Gauss's sign `G₇ = i√7` [IR, Ch. 6 §4, Thm. 1], which is written into
  `gauss7`.
-/

namespace ThetaLaws.Congruences.RootSplit

open PropTEval

def K7 : Quad := ⟨1, 2⟩

/-- `2^α u` with `u` odd mod 8; `fixQ2` forces an odd residue, so every class is a class of `ℚ₂` -/
def fixQ2 (c : Nat) : Nat := if c % 2 = 1 ∧ c < 8 then c else 1

/-- the residue mod `𝔰`, forced nonzero -/
def fix7 (c : Nat) : Nat := if 0 < c ∧ c < 7 then c else 1

/-- the class at `𝔭` (`i = 0`, `z₇ ↦ r`, `r ≡ 6 (mod 8)`) or at `𝔭̄` (`i = 1`, `z₇ ↦ 3 (mod 8)`) -/
def cls2 (g : P) (r : Int) (z : P) : Nat × Nat :=
  let s := K7.split g 8 z
  (s.1 % 2, fixQ2 ((3 ^ (s.1 % 2) * (s.2.1 + r * s.2.2)) % 8).toNat)

def clsS (z : P) : Nat × Nat :=
  let s := K7.split (-1, 2) 8 z
  (s.1 % 2, fix7 ((s.2.1 + 4 * s.2.2) % 7).toNat)

/-- `ℤ[ζ₇]` as coefficient lists of `ζ₇^0, …, ζ₇^6`; two are equal where their difference is constant -/
def z7add (x : List Int) (k : Nat) (s : Int) : List Int := x.set (k % 7) (x.getD (k % 7) 0 + s)

def z7eq (x y : List Int) : Bool :=
  (List.range 7).all fun k => x.getD k 0 - y.getD k 0 == x.getD 0 0 - y.getD 0 0

/-- `G₇ = Σ_t (t/7) ζ₇^t` -/
def g7 : List Int := (List.range 6).foldl (fun acc t => z7add acc (t + 1) (if legBit 7 (t + 1) = 0 then 1 else -1))
  [0, 0, 0, 0, 0, 0, 0]

/-- The phase of the Gauss sum at `𝔰`, for `f` with values `±1` (exponents 0, 12): the sum over the 42
representatives, each class 7 times, must be `±7 G₇`, and its phase is `±i` by `G₇ = i√7`. -/
def gauss7 (f : P → Nat) (a : Nat) : Nat :=
  let c := K7.pow (-1, 2) (a + 1)
  let cb := K7.conj c
  let N := K7.norm c
  let ys := K7.reps (-1, 2) 7 2 a
  let ok := ys.all fun y => (7 * K7.tr (K7.mul y cb)) % N == 0 && (f y % 24 == 0 || f y % 24 == 12)
  let τ := ys.foldl (fun acc y => z7add acc ((-(7 * K7.tr (K7.mul y cb) / N)) % 7).toNat
    (if f y % 24 = 0 then 1 else -1)) [0, 0, 0, 0, 0, 0, 0]
  if !ok then 24
  else if z7eq τ (g7.map (7 * ·)) then 6
  else if z7eq τ (g7.map (-7 * ·)) then 18
  else 24

def placeP : Place :=
  { gen := (0, 1), nd := 0, ph := (0, 1), kmax := 3, cls := cls2 (0, 1) 6,
    inPow := K7.inPow (0, 1), reps := fun a => K7.reps (0, 1) 2 1 a,
    gph := fun f a => gaussZ24 K7 (0, 1) 0 (K7.reps (0, 1) 2 1 a) (mult 2 1 1 a) (Z24.sqrtPow 2 a) f a }

def placeQ : Place :=
  { gen := (1, -1), nd := 0, ph := (0, -1), kmax := 3, cls := cls2 (1, -1) 3,
    inPow := K7.inPow (1, -1), reps := fun a => K7.reps (1, -1) 2 1 a,
    gph := fun f a => gaussZ24 K7 (1, -1) 0 (K7.reps (1, -1) 2 1 a) (mult 2 1 1 a) (Z24.sqrtPow 2 a) f a }

def placeS : Place :=
  { gen := (-1, 2), nd := 1, ph := (6, 0), kmax := 2, cls := clsS,
    inPow := K7.inPow (-1, 2), reps := fun a => K7.reps (-1, 2) 7 2 a, gph := gauss7 }

def pl : Nat → Place
  | 0 => placeP
  | 1 => placeQ
  | _ => placeS

/-- a class is a class of `ℚ₂` (`i < 2`) or of `𝒪/𝔰` (`i = 2`) -/
def valid (i : Nat) (c : Nat × Nat) : Bool :=
  c.1 < 2 && (if i < 2 then c.2 % 2 == 1 && c.2 < 8 else 0 < c.2 && c.2 < 7)

/-- Serre's formula at `𝔭`, `𝔭̄`, the tame formula at `𝔰` -/
def hbC (i : Nat) (a b : Nat × Nat) : Nat := if i < 2 then serreBit a b else tameBit 7 a b

/-- the symbol `(z, z')_{v_i}` from a symbol `hb i` on classes; `hbC` is used only where `i ≥ 3` or a class is not
valid, which `cls_valid` shows never happens at `i < 3` -/
def symOf (hb : Nat → Nat × Nat → Nat × Nat → Nat) (i : Nat) (z z' : P) : Nat :=
  let c := (pl i).cls z
  let c' := (pl i).cls z'
  if i < 3 && valid i c && valid i c' then hb i c c' else hbC i c c'

/-- `Symbols` for the symbol `sym i z z'` -/
abbrev Sym := Nat → P → P → Nat

def setup (sym : Sym) : Setup := ⟨3, pl, sym⟩

/-- the 16 units `±z₇^a z̄₇^b √-7^c`, with their phases -/
def units : List (P × V) :=
  (List.range 16).map fun m =>
    [((-1, 0), (12, 0)), ((0, 1), (0, 1)), ((1, -1), (0, -1)), ((-1, 2), (6, 0))].zipIdx.foldl
      (fun acc gi => if m / 2 ^ gi.2 % 2 = 1 then (K7.mul acc.1 gi.1.1, vmul acc.2 gi.1.2) else acc)
      ((1, 0), vone)

/-- representatives of the 48 classes mod `8√-7` of units with `(π/√-7) = 1`: each unit class mod 8, and each
square residue `1, 2, 4` mod `𝔰` -/
def pis : List P :=
  ((List.range 64).filter fun c => K7.norm (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int)) % 2 == 1).flatMap
    fun c => ([1, 2, 4] : List Int).map fun r =>
      let s : Int := ((c % 8 : Nat) : Int)
      let t : Int := ((c / 8 : Nat) : Int)
      (s + 8 * ((r - s - 4 * t) % 7), t)

def k3bit (pi : P) : Nat := if K7.norm pi % 4 == 3 then 1 else 0

/-- `w = ±1` at even `k₃` and `±√-7` at odd `k₃`, with `w π ≡ 1 (mod 4)` at `𝔭`, with its phase -/
def wOf (pi : P) : P × V :=
  let w : P × V := if k3bit pi = 1 then ((-1, 2), (6, 0)) else ((1, 0), vone)
  let z := K7.mul w.1 pi
  if (z.1 + 6 * z.2) % 4 == 1 then w else ((-w.1.1, -w.1.2), vmul w.2 (12, 0))

/-- `χ_v` on units: `ε_u = (u, ·)_𝔭 (u, ·)_𝔭̄` at the primes over 2, and `(·/√-7)^e` at `𝔰`, with `e` fixed by
`χ(-1) = -(-1)^{k₃}`, as exponents of `ζ₂₄` -/
def chiL (sym : Sym) (u : P) (k3 : Nat) : Nat → P → Nat :=
  let e := (1 + k3 + sym 0 u (-1, 0) + sym 1 u (-1, 0)) % 2
  fun i y => if i < 2 then 12 * sym i u y else 12 * e * legBit 7 (clsS y).2

/-- The case `(π, u, j)`, with `cd` and `ed` the data of `χ_v` and `η_v`: the left side of the law from
Proposition T, and its right side. `ctl = 1` drops `(-1)^{[√-7 ∣ D]}` and `ctl = 2` drops `(z₇/z̄₇)^{(2j+1)s}`, the
controls of `local.py`. -/
def caseT (ctl : Nat) (sym : Sym) (pi : P) (ed cd : List (Nat × Nat)) (u : P × V) (j : Nat) : Bool :=
  let T := setup sym
  let k3 := k3bit pi
  let ch := chiL sym u.1 k3
  let w := wOf pi
  let n := 2 * j + 1
  let chiPi := ch 0 pi + ch 1 pi + ch 2 pi
  let lhs := vmul (T.rhsT ch cd ed pi chiPi k3 j) (vpow (vinv (vmul u.2 w.2)) n)
  let s : Int := (if (cd.getD 1 (0, 0)).1 = 0 then 1 else 0) - (if (cd.getD 0 (0, 0)).1 = 0 then 1 else 0)
  let d7 := if K7.norm (K7.mul u.1 w.1) % 7 == 0 && ctl != 1 then 1 else 0
  lhs == vmul (bitV (j + d7)) (0, if ctl = 2 then 0 else 2 * n * s)

/-- the data of `χ_v` for each unit and parity `k₃`, at index `2 iu + k₃` -/
def chiTab (sym : Sym) : List (List (Nat × Nat)) :=
  units.flatMap fun u => [0, 1].map fun k3 => (setup sym).chiData (chiL sym u.1 k3)

/-- the data of `η_v` at each class -/
def etaTab (sym : Sym) : List (List (Nat × Nat)) := pis.map fun pi => (setup sym).etaData pi

/-- all cases at `j ∈ js` in the variant `ctl`, from the tables -/
def cases (ctl : Nat) (sym : Sym) (ct et : List (List (Nat × Nat))) (js : List Nat) : List Bool :=
  pis.zipIdx.flatMap fun pp => units.zipIdx.flatMap fun uu => js.map fun j =>
    caseT ctl sym pp.1 (et.getD pp.2 []) (ct.getD (2 * uu.2 + k3bit pp.1) []) uu.1 j

/-- (131) at `j = 0` and (136) at `j = 1, 2`, at all 48 classes and 16 units, with every Gauss sum of the expected
form -/
def checkT (sym : Sym) (ct et : List (List (Nat × Nat))) : Bool :=
  ct.all (setup sym).dataOK && et.all (setup sym).dataOK && (cases 0 sym ct et [0, 1, 2]).all id

def checkSym (sym : Sym) : Bool := checkT sym (chiTab sym) (etaTab sym)

def checkWith (hb : Nat → Nat × Nat → Nat × Nat → Nat) : Bool := checkSym (symOf hb)

/-! ## The symbols -/

/-- The quadratic Hilbert symbols at the places of `S`, as bits on classes.

* `serre_III_1_2`: at `𝔭` and `𝔭̄`, `K_v = ℚ₂`, and the symbol of `2^α u, 2^β u'` is
  `(-1)^{ε(u)ε(u') + αω(u') + βω(u)}` [Serre, *A Course in Arithmetic*, Springer 1973, Ch. III, §1.2, Thm. 1].
  The class of an element is that of its image under `z₇ ↦ r`, the root of `X² - X + 2` in `ℤ₂` with `r ≡ 6`
  (mod 16) at `𝔭` and the other root at `𝔭̄` (Hensel, [Neukirch II (4.6)]).
* `neukirch_tame`: at `𝔰`, the tame formula [Neukirch, *Algebraic Number Theory*, V (3.4)], on the valuation mod 2
  and the residue of the unit part. -/
structure Sym7 (hb : Nat → Nat × Nat → Nat × Nat → Nat) : Prop where
  serre_III_1_2 : ∀ i, i < 2 → ∀ a b, valid i a = true → valid i b = true → hb i a b = serreBit a b
  neukirch_tame : ∀ a b, valid 2 a = true → valid 2 b = true → hb 2 a b = tameBit 7 a b

theorem fixQ2_spec (c : Nat) : fixQ2 c % 2 = 1 ∧ fixQ2 c < 8 := by
  unfold fixQ2
  split <;> omega

theorem fix7_spec (c : Nat) : 0 < fix7 c ∧ fix7 c < 7 := by
  unfold fix7
  split <;> omega

theorem valid_q2 (i : Nat) (hi : i < 2) (α c : Nat) : valid i (α % 2, fixQ2 c) = true := by
  have h := fixQ2_spec c
  have h2 : α % 2 < 2 := Nat.mod_lt _ (by omega)
  unfold valid
  simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨h2, h.1, h.2⟩

theorem valid_s (α c : Nat) : valid 2 (α % 2, fix7 c) = true := by
  have h := fix7_spec c
  have h2 : α % 2 < 2 := Nat.mod_lt _ (by omega)
  unfold valid
  simp only [Nat.lt_irrefl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h2, h.1, h.2⟩

/-- every class the place maps to is valid, so `symOf hb` is `hb` on classes at the three places -/
theorem cls_valid (i : Nat) (hi : i < 3) (z : P) : valid i ((pl i).cls z) = true := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact valid_q2 0 (by omega) _ _
  · exact valid_q2 1 (by omega) _ _
  · exact valid_s _ _

theorem symOf_cls (hb : Nat → Nat × Nat → Nat × Nat → Nat) (i : Nat) (hi : i < 3) (z z' : P) :
    symOf hb i z z' = hb i ((pl i).cls z) ((pl i).cls z') := by
  unfold symOf
  simp only [cls_valid i hi, hi, decide_true, Bool.and_self, ↓reduceIte]

theorem symOf_eq (hb : Nat → Nat × Nat → Nat × Nat → Nat) (H : Sym7 hb) : symOf hb = symOf hbC := by
  funext i z z'
  unfold symOf
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, h1⟩, h2⟩ := h
    by_cases h3 : i < 2
    · rw [H.serre_III_1_2 i h3 _ _ h1 h2]
      simp only [hbC, h3, ↓reduceIte]
    · have : i = 2 := by omega
      subst this
      rw [H.neukirch_tame _ _ h1 h2]
      rfl
  · rfl

/-- the tables at the symbols of `hbC`, entered from `#eval` and checked here -/
def chiTab7 : List (List (Nat × Nat)) :=
  [[(0, 0), (0, 0), (1, 6)], [(0, 0), (0, 0), (0, 0)], [(2, 18), (2, 18), (1, 6)], [(2, 18), (2, 18), (0, 0)],
   [(3, 18), (2, 18), (1, 6)], [(3, 18), (2, 18), (0, 0)], [(3, 12), (0, 0), (1, 6)], [(3, 12), (0, 0), (0, 0)],
   [(2, 18), (3, 18), (1, 6)], [(2, 18), (3, 18), (0, 0)], [(0, 0), (3, 12), (1, 6)], [(0, 0), (3, 12), (0, 0)],
   [(3, 12), (3, 12), (1, 6)], [(3, 12), (3, 12), (0, 0)], [(3, 18), (3, 18), (1, 6)], [(3, 18), (3, 18), (0, 0)],
   [(2, 18), (0, 0), (0, 0)], [(2, 18), (0, 0), (1, 6)], [(0, 0), (2, 18), (0, 0)], [(0, 0), (2, 18), (1, 6)],
   [(3, 12), (2, 18), (0, 0)], [(3, 12), (2, 18), (1, 6)], [(3, 18), (0, 0), (0, 0)], [(3, 18), (0, 0), (1, 6)],
   [(0, 0), (3, 18), (0, 0)], [(0, 0), (3, 18), (1, 6)], [(2, 18), (3, 12), (0, 0)], [(2, 18), (3, 12), (1, 6)],
   [(3, 18), (3, 12), (0, 0)], [(3, 18), (3, 12), (1, 6)], [(3, 12), (3, 18), (0, 0)], [(3, 12), (3, 18), (1, 6)]]

def etaTab7 : List (List (Nat × Nat)) :=
  [[(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(2, 18), (2, 18), (0, 0)],
   [(2, 18), (2, 18), (0, 0)], [(2, 18), (2, 18), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0)], [(2, 18), (2, 18), (0, 0)], [(2, 18), (2, 18), (0, 0)], [(2, 18), (2, 18), (0, 0)],
   [(0, 0), (2, 18), (0, 0)], [(0, 0), (2, 18), (0, 0)], [(0, 0), (2, 18), (0, 0)], [(2, 18), (0, 0), (0, 0)],
   [(2, 18), (0, 0), (0, 0)], [(2, 18), (0, 0), (0, 0)], [(0, 0), (2, 18), (0, 0)], [(0, 0), (2, 18), (0, 0)],
   [(0, 0), (2, 18), (0, 0)], [(2, 18), (0, 0), (0, 0)], [(2, 18), (0, 0), (0, 0)], [(2, 18), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(2, 18), (2, 18), (0, 0)],
   [(2, 18), (2, 18), (0, 0)], [(2, 18), (2, 18), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)],
   [(0, 0), (0, 0), (0, 0)], [(2, 18), (2, 18), (0, 0)], [(2, 18), (2, 18), (0, 0)], [(2, 18), (2, 18), (0, 0)],
   [(0, 0), (2, 18), (0, 0)], [(0, 0), (2, 18), (0, 0)], [(0, 0), (2, 18), (0, 0)], [(2, 18), (0, 0), (0, 0)],
   [(2, 18), (0, 0), (0, 0)], [(2, 18), (0, 0), (0, 0)], [(0, 0), (2, 18), (0, 0)], [(0, 0), (2, 18), (0, 0)],
   [(0, 0), (2, 18), (0, 0)], [(2, 18), (0, 0), (0, 0)], [(2, 18), (0, 0), (0, 0)], [(2, 18), (0, 0), (0, 0)]]

theorem chiTab_eq : chiTab (symOf hbC) = chiTab7 := by decide +kernel

theorem etaTab_eq : etaTab (symOf hbC) = etaTab7 := by decide +kernel

theorem checkT_d7 : checkT (symOf hbC) chiTab7 etaTab7 = true := by decide +kernel

theorem check_d7 : checkSym (symOf hbC) = true := by
  unfold checkSym
  rw [chiTab_eq, etaTab_eq]
  exact checkT_d7

/-- **(131) and (136) at `d = 7`.** Let `hb` be the quadratic Hilbert symbols at `𝔭, 𝔭̄, 𝔰`, given by Serre's and
the tame formula (`Sym7`). At each of the 48 classes of `π_𝔫` mod `8√-7` with `(π_𝔫/√-7) = 1`, each of the 16
units `u` and `j = 0, 1, 2`, the right side of Proposition T times `(ūw̄/|uw|)^{2j+1}`, computed from `hb` with
Tate's local constants and exact Gauss sums, is `(-1)^j (-1)^{[√-7 ∣ D]} (z₇/z̄₇)^{(2j+1)s}`, with `s` from the
conductors of `ε_u` at `𝔭` and `𝔭̄`. Every Gauss sum has the form `√(N𝔭^a) ζ₂₄^k`, or `±7 G₇` at `𝔰`.

Weaker than the page: the statement is the identity of exponents `(k mod 24, m)` of `ζ₂₄^k ρ^m` that the
computation encodes. Tate's evaluation `ξ^u(c) τ/|τ|` of each phase, the phase `ζ^k` of a Gauss sum
`√(N𝔭^a) ζ^k`, and Gauss's sign `G₇ = i√7` are written into `PropTEval` and `gauss7`, not derived from a model
of `ℂ`. The page's 16 classes mod 8 are here 48 classes mod `8√-7`, the three square residues mod `𝔰` of each. -/
theorem law131_d7 (hb : Nat → Nat × Nat → Nat × Nat → Nat) (H : Sym7 hb) : checkWith hb = true := by
  unfold checkWith
  rw [symOf_eq hb H]
  exact check_d7

/-- The controls of `local.py`, three times over for the residues mod `𝔰`: without `(-1)^{[√-7 ∣ D]}` the
identity holds at 192 of the 768 cases at `j = 0` and 384 of 1,536 at `j = 1, 2`; without `(z₇/z̄₇)^s`, at 480
and 960. -/
theorem law131_d7_control :
    [1, 2].flatMap (fun ctl => [[0], [1, 2]].map fun js =>
      (cases ctl (symOf hbC) chiTab7 etaTab7 js).countP id) = [192, 384, 480, 960] := by decide +kernel

end ThetaLaws.Congruences.RootSplit
