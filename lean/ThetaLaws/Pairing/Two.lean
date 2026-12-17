/-!
# `ℤ₂`, given by its residues

`K = ℚ(√−7)` has two places over 2, and both completions are `ℚ₂`. As in `Model.lean`, `ℤ₂` is an abstract
commutative ring (`Z2`), and the facts used about it are the fields of `Z2Place`, each a standard property of `ℤ₂` or
of its Hilbert symbol. `red k` is the residue mod `2^k`. The place is named by the image `z` of `z₇`, a root of
`y² − y + 2`; `hilW` is the Hilbert symbol `(γσ, β)_w` of the place `w` of `M = K(σ)` above it, on the coordinates of
`β`, and `Bridge67.lean` adds its criterion at each place.
-/

namespace ThetaLaws.Pairing

/-- `ℤ₂` -/
structure Z2 where
  O : Type
  [ring : Lean.Grind.CommRing O]

attribute [instance] Z2.ring

instance Z2.instIntCastO (A : Z2) : IntCast A.O := Lean.Grind.Ring.intCast

namespace Z2

/-- `(−1)^e` -/
def sgn (e : Int) : Int := if e % 2 = 0 then 1 else -1

/-- `ε(u) = (u − 1)/2 mod 2`, from `u mod 4` -/
def eps (u : Int) : Int := if u % 4 = 3 then 1 else 0

/-- `ω(u) = (u² − 1)/8 mod 2`, from `u mod 8` -/
def omg (u : Int) : Int := if u % 8 = 3 ∨ u % 8 = 5 then 1 else 0

variable (A : Z2)

/-- `x ≡ y (mod 2^k)` -/
def cong (k : Nat) (x y : A.O) : Prop := ∃ e, x = y + ((2 ^ k : Int) : A.O) * e

variable {A}

open Lean.Grind.Ring in
theorem cast_pow_succ (k : Nat) : ((2 ^ (k + 1) : Int) : A.O) = 2 * ((2 ^ k : Int) : A.O) := by
  rw [Int.pow_succ, intCast_mul]; grind

open Lean.Grind.Ring in
theorem cast_pow_add (k j : Nat) : ((2 ^ (k + j) : Int) : A.O) = ((2 ^ k : Int) : A.O) * ((2 ^ j : Int) : A.O) := by
  rw [Int.pow_add, intCast_mul]

/-- an integer literal in `ℤ₂`, as a simp lemma -/
theorem cast_ofNat (n : Nat) : ((no_index (OfNat.ofNat n : Int)) : A.O) = (OfNat.ofNat n : A.O) :=
  Lean.Grind.Ring.intCast_ofNat n

theorem cong_refl (k : Nat) (x : A.O) : A.cong k x x := ⟨0, by grind⟩

theorem cong_of_eq {k : Nat} {x y : A.O} (h : x = y) : A.cong k x y := ⟨0, by rw [h]; grind⟩

theorem cong_add {k : Nat} {x y x' y' : A.O} (h : A.cong k x x') (h' : A.cong k y y') :
    A.cong k (x + y) (x' + y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨e + f, by grind⟩

theorem cong_sub {k : Nat} {x y x' y' : A.O} (h : A.cong k x x') (h' : A.cong k y y') :
    A.cong k (x - y) (x' - y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨e - f, by grind⟩

theorem cong_neg {k : Nat} {x x' : A.O} (h : A.cong k x x') : A.cong k (-x) (-x') := by
  obtain ⟨e, rfl⟩ := h; exact ⟨-e, by grind⟩

theorem cong_mul {k : Nat} {x y x' y' : A.O} (h : A.cong k x x') (h' : A.cong k y y') :
    A.cong k (x * y) (x' * y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'
  exact ⟨x' * f + e * y' + ((2 ^ k : Int) : A.O) * e * f, by grind⟩

theorem cong_pow {k : Nat} {x x' : A.O} (h : A.cong k x x') (n : Nat) : A.cong k (x ^ n) (x' ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]; grind⟩
  | succ n ih =>
    have e1 : x ^ (n + 1) = x ^ n * x := Lean.Grind.Semiring.pow_succ _ _
    have e2 : x' ^ (n + 1) = x' ^ n * x' := Lean.Grind.Semiring.pow_succ _ _
    rw [e1, e2]; exact cong_mul ih h

theorem cong_trans {k : Nat} {x y z : A.O} (h : A.cong k x y) (h' : A.cong k y z) : A.cong k x z := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨f + e, by grind⟩

theorem cong_symm {k : Nat} {x y : A.O} (h : A.cong k x y) : A.cong k y x := by
  obtain ⟨e, rfl⟩ := h; exact ⟨-e, by grind⟩

theorem cong_mono {k k' : Nat} (hk : k' ≤ k) {x y : A.O} (h : A.cong k x y) : A.cong k' x y := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨((2 ^ (k - k') : Int) : A.O) * e, ?_⟩
  have : ((2 ^ k : Int) : A.O) = ((2 ^ k' : Int) : A.O) * ((2 ^ (k - k') : Int) : A.O) := by
    rw [← cast_pow_add]; congr 2; omega
  rw [this]; grind

/-- doubling gains a digit -/
theorem cong_two {k : Nat} {x y : A.O} (h : A.cong k x y) : A.cong (k + 1) (2 * x) (2 * y) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by rw [cast_pow_succ]; grind⟩

open Lean.Grind.Ring in
/-- integers congruent mod `2^k` -/
theorem cong_int {k : Nat} {a b : Int} (h : a % 2 ^ k = b % 2 ^ k) : A.cong k (a : A.O) (b : A.O) := by
  have h0 : (a - b) % 2 ^ k = 0 := by rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  have e := Int.mul_ediv_add_emod (a - b) (2 ^ k)
  rw [h0, Int.add_zero] at e
  refine ⟨(((a - b) / 2 ^ k : Int) : A.O), ?_⟩
  rw [← intCast_mul, ← intCast_add, e]; congr 1; omega

theorem cong_emod (k : Nat) (a : Int) : A.cong k (a : A.O) ((a % 2 ^ k : Int) : A.O) :=
  cong_int (Int.emod_emod a (2 ^ k)).symm

/-- `x ≡ 2^a o (mod 2^m)`, `a < m`, gives `x = 2^a u` with `u ≡ o (mod 2^(m − a))` -/
theorem split {m a : Nat} {x : A.O} {o : Int} (ha : a < m) (h : A.cong m x ((2 ^ a * o : Int) : A.O)) :
    ∃ u, x = ((2 ^ a : Int) : A.O) * u ∧ A.cong (m - a) u (o : A.O) := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(o : A.O) + ((2 ^ (m - a) : Int) : A.O) * e, ?_, ⟨e, rfl⟩⟩
  have : ((2 ^ m : Int) : A.O) = ((2 ^ a : Int) : A.O) * ((2 ^ (m - a) : Int) : A.O) := by
    rw [← cast_pow_add]; congr 2; omega
  rw [this, Lean.Grind.Ring.intCast_mul]; grind

end Z2

open Z2

/-- the facts used about `ℤ₂`, a root `z` of `y² − y + 2` in it, and the Hilbert symbol `(γσ, ·)_w` above -/
structure Z2Place (A : Z2) where
  /-- the residue mod `2^k` -/
  red : Nat → A.O → Int
  /-- reduction of the image of `ℤ` -/
  red_int : ∀ (k : Nat) (n : Int), red k (n : A.O) = n % 2 ^ k
  /-- reduction kills `2^k ℤ₂` -/
  red_cong : ∀ k x y, A.cong k x y → red k x = red k y
  /-- every element is its residue plus `2^k ℤ₂` -/
  lift : ∀ k x, A.cong k x (red k x : A.O)
  /-- every nonzero element is `2^a` times a unit -/
  val : ∀ x : A.O, x ≠ 0 → ∃ (a : Nat) (u : A.O), red 1 u = 1 ∧ x = ((2 ^ a : Int) : A.O) * u
  /-- **Hensel's lemma for square roots**, from the local square theorem (`1 + 8ℤ₂ ⊂ ℤ₂*²`, Serre, *A Course in
  Arithmetic*, II.3.3, Theorem 4): `u ≡ 4^j t² (mod 2^k)`, `t` odd, `k ≥ 2j + 3`, has a root `≡ 2^j t (mod 2^(k−j−1))` -/
  hensel : ∀ (k j : Nat) (u : A.O) (t : Int), 2 * j + 3 ≤ k → t % 2 = 1 →
    red k u = 4 ^ j * (t * t) % 2 ^ k → ∃ r, r * r = u ∧ A.cong (k - j - 1) r ((2 ^ j * t : Int) : A.O)
  /-- the Hilbert symbol of `ℚ₂` -/
  hil : A.O → A.O → Int
  /-- **its formula** (Serre, III.1.2, Theorem 1): `(2^a u, 2^b w) = (−1)^(ε(u)ε(w) + aω(w) + bω(u))` -/
  hil_val : ∀ (a b : Nat) (u w : A.O), red 1 u = 1 → red 1 w = 1 →
    hil (((2 ^ a : Int) : A.O) * u) (((2 ^ b : Int) : A.O) * w) =
      sgn (eps (red 2 u) * eps (red 2 w) + (a : Int) * omg (red 3 w) + (b : Int) * omg (red 3 u))
  /-- the image of `z₇` -/
  z : A.O
  hz : z * z = z - 2
  /-- `(γσ, β)_w` at `β` with coordinates `b₀, b₁` -/
  hilW : A.O → A.O → Int

namespace Z2Place

variable {A : Z2} (P : Z2Place A)

theorem red_of_cong {k : Nat} {x : A.O} {n : Int} (h : A.cong k x (n : A.O)) : P.red k x = n % 2 ^ k := by
  rw [P.red_cong _ _ _ h, P.red_int]

theorem red_range (k : Nat) (x : A.O) : 0 ≤ P.red k x ∧ P.red k x < 2 ^ k := by
  have e := P.red_of_cong (P.lift k x)
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  rw [e]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩

/-- the residue mod `2^j` from a congruence mod `2^k`, `j ≤ k` -/
theorem red_low {k j : Nat} (hj : j ≤ k) {x : A.O} {n : Int} (h : A.cong k x (n : A.O)) :
    P.red j x = n % 2 ^ j :=
  P.red_of_cong (cong_mono hj h)

/-- `2^a u ≠ 0` for a unit `u` -/
theorem ne_zero {a : Nat} {u : A.O} (hu : P.red 1 u = 1) : ((2 ^ a : Int) : A.O) * u ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ := P.lift 1 u
  rw [hu] at he
  have hc : A.cong (a + 1) (((2 ^ a : Int) : A.O) * u) ((2 ^ a : Int) : A.O) := by
    refine ⟨e, ?_⟩
    rw [he, cast_pow_add]; simp only [Int.pow_one]; grind
  have r1 := P.red_of_cong hc
  rw [h0] at r1
  have r0 : P.red (a + 1) (0 : A.O) = 0 := by
    have := P.red_int (a + 1) 0
    rw [Int.zero_emod, Lean.Grind.Ring.intCast_zero] at this; exact this
  rw [r0, Int.pow_succ] at r1
  have hp : (0 : Int) < 2 ^ a := Int.pow_pos (by decide)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at r1; omega

end Z2Place

end ThetaLaws.Pairing
