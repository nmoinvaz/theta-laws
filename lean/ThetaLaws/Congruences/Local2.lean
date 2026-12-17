/-!
# Lemma C at a dyadic place with one prime over 2

The quadratic Hilbert symbol `(·,·)_𝔭` at the prime `𝔭` over 2 of `K = ℚ(√-d)`, `d = 1, 2, 3` and the inert fields,
on classes `ϖ^α y`, `α < 2`, `y` a unit mod 8. This is `RootInert.Inert`'s Lemma C, for any `𝒪 = ℤ[x]`,
`x² = t x - n`, and any uniformizer `ϖ`. By Hensel's lemma `1 + 8𝒪_𝔭 ⊂ 1 + 4𝔭` consists of squares, so the symbol
depends only on the class. `Symbol2` takes it as bimultiplicative and symmetric, with the values on a basis
`ϖ, g₁, g₂, g₃` of `K_𝔭^*/K_𝔭^{*2}` from PARI's `nfhilbert`, and `Symbol2.eq_hil` shows that it is the Gram form
of the coordinates.
-/

namespace ThetaLaws.Congruences.Local2

/-- `𝒪/8` with `x² = t x - n`, the codes `g₁, g₂, g₃` of units whose classes with that of `ϖ` span `K_𝔭^*/K_𝔭^{*2}`,
and the Gram matrix of `(·,·)_𝔭` on `b₀ = ϖ, b₁ = g₁, b₂ = g₂, b₃ = g₃`: bit `j` of row `i` is 1 where
`(bᵢ, bⱼ)_𝔭 = -1`. -/
structure Two where
  t : Nat
  n : Nat
  basis : List Nat
  gram : List Nat

/-- the four bits of `m`, summed -/
def popcount4 (m : Nat) : Nat := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2

namespace Two

variable (F : Two)

/-- the product mod 8 of codes, `(a + bx)(e + fx) = ae - nbf + (af + be + tbf) x` -/
def mul (y z : Nat) : Nat :=
  let a := y % 8
  let b := y / 8
  let e := z % 8
  let f := z / 8
  (a * e + (8 - F.n % 8) * b * f) % 8 + 8 * ((a * f + b * e + F.t * b * f) % 8)

def norm (y : Nat) : Nat := y % 8 * (y % 8) + F.t * (y % 8) * (y / 8) + F.n * (y / 8) * (y / 8)

/-- the codes of `(𝒪/8)^*`, the classes of odd norm -/
def units : List Nat := (List.range 64).filter fun y => F.norm y % 2 == 1

def squares : List Nat := F.units.map fun y => F.mul y y

/-- `g₁^{e₀} g₂^{e₁} g₃^{e₂}` for the bits `eᵢ` of `e` -/
def monomial (e : Nat) : Nat :=
  [0, 1, 2].foldl (fun acc i => if e / 2 ^ i % 2 = 1 then F.mul acc (F.basis.getD i 1) else acc) 1

/-- the coordinates in `U/U²` of a unit mod 8, packed in three bits; 8 if there are none -/
def coordU (y : Nat) : Nat :=
  ((List.range 8).find? fun e => F.squares.any fun s => F.mul (F.monomial e) s == y).getD 8

/-- the bit of `(c, c')_𝔭` for packed coordinates on `ϖ, g₁, g₂, g₃`: 1 for `-1` -/
def hil (c c' : Nat) : Nat :=
  ([0, 1, 2, 3].foldl (fun acc i => acc + c / 2 ^ i % 2 * popcount4 (F.gram.getD i 0 &&& c')) 0) % 2

/-! ## Lemma C at `𝔭`: the symbols are those of the Gram matrix

An element `ϖ^α y` of `K_𝔭^*`, `y` a unit, is kept as `(α, y mod 8)`. By Hensel's lemma `1 + 8𝒪_𝔭` consists of
squares, so the symbol `(·,·)_𝔭` depends only on that class, and `Symbol2` takes it as a function of classes. -/

/-- the class of `bᵢ`: `ϖ`, then `g₁, g₂, g₃` -/
def bcls (i : Nat) : Nat × Nat := if i = 0 then (1, 1) else (0, F.basis.getD (i - 1) 1)

/-- bit `i` of `c` -/
def bit (c i : Nat) : Nat := c / 2 ^ i % 2

/-- the Gram bit of `(bᵢ, bⱼ)_𝔭` -/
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

/-- The quadratic Hilbert symbol `(·,·)_𝔭` of `K_𝔭`, as a bit, on classes `(α, y mod 8)` of `ϖ^α y`.

* `mul_left` and `symm`: [Neukirch, V (3.2)], bimultiplicativity and `(a, b)(b, a) = 1`. On classes, `mul_left`
  also uses [Neukirch, II (5.5)] (Hensel): `1 + 8𝒪_𝔭 ⊂ 1 + 4𝔭 ⊂ K_𝔭^{*2}`, so that the class of a product is that
  of the product of classes. This is the step of Lemma C at 2, in `proofs/root-numbers.md`.
  It is stated for units only: on all codes it fails, as the code 0 absorbs every product.
* `pari_nfhilbert`: the symbol on the basis `ϖ, g₁, g₂, g₃` is `F.gram`, as computed by PARI's `nfhilbert`
  (`gram.py` and `gram2.py` in the scratch directory, the symbol of `local.py`).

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

/-- **Lemma C at `𝔭`.** For units `y, z` and `α, β < 2`, `(ϖ^α y, ϖ^β z)_𝔭` is the Gram form of their coordinates,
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

end Symbol2


/-- the symbol computed from the Gram matrix and the coordinates -/
def symG (a b : Nat × Nat) : Nat := F.hil (a.1 % 2 + 2 * F.coordU a.2) (b.1 % 2 + 2 * F.coordU b.2)

/-- a class `(α, y)` with `α < 2` and `y` a unit mod 8 -/
def valid (c : Nat × Nat) : Bool := c.1 < 2 && F.units.contains c.2

/-- the finite facts behind `eq_hil` -/
def dataOK : Bool := F.coordOK && F.gramOK && F.unitsOK

theorem Symbol2.eq_symG {F : Two} (S : F.Symbol2) (hd : F.dataOK = true) {a b : Nat × Nat}
    (ha : F.valid a = true) (hb : F.valid b = true) : S.hb a b = F.symG a b := by
  unfold dataOK at hd
  unfold valid at ha hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hd ha hb
  obtain ⟨α, y⟩ := a
  obtain ⟨β, z⟩ := b
  simp only at ha hb
  unfold symG
  simp only
  rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1]
  exact S.eq_hil hd.1.1 hd.1.2 hd.2 ha.1 hb.1 ha.2 hb.2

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

end Two

end ThetaLaws.Congruences.Local2
