import ThetaLaws.Ternary.Descent27Data

/-!
# The first line of (27): `twists-28.md`, Step 5

For a prime `p ≡ 1 (mod 12)`, `M'_p` is odd exactly where `τ = (3/p)₄ = -1`. The proof is a 2-isogeny descent on
`E' = E^(-2p)`: `Y² = X(X² + 6pX + 12p²)`, with `E'': Y² = X(X² − 12pX − 12p²)`. A class `d ∈ ⟨−1, 2, 3, p⟩` lies
in `Sel^φ(E')` when `N² = dM⁴ − 12pM²e² − (12p²/d)e⁴` has a point at 2, 3, `p` and `∞`, and in `Sel^φ̂(E'')` when
`N² = dM⁴ + 6pM²e² + (12p²/d)e⁴` does.

This file proves the images at 2 and 3 for every `p` with `p ≡ 1 (mod 4)` in `ℤ₂` and `p ≡ 1 (mod 3)` in `ℤ₃`:
each point by a certificate and Hensel's lemma, each class without one by a tree of residue classes of `(M, e)` at
which the quartic is not a square mod `q^j`. `ℤ_q` is modeled by `Local`: a ring with residues mod `q^k`, inverses
of elements prime to `q`, and Hensel's lemma for square roots, from Serre. A point is `(M, e, N)` in `ℤ_q` with
`M` or `e` prime to `q`, which a point over `ℚ_q` becomes after scaling.

The images at `p` and `∞` are the Lemma's proof, not formalized here, and enter as `Places`. The exact sequence of
the descent, the theorems of Coates–Wiles, Burungale–Tian and Burungale–Flach, and the link of `M'_p` to
`L(E', 1)` enter as `Bsd27`. From them `law27_first_line` follows.
-/

namespace ThetaLaws.Ternary.Descent27

/-! ## A model of `ℤ_q` -/

/-- a commutative ring, standing for `ℤ_q` -/
structure Base where
  O : Type
  [ring : Lean.Grind.CommRing O]

attribute [instance] Base.ring

instance Base.instIntCastO (A : Base) : IntCast A.O := Lean.Grind.Ring.intCast

instance Base.instNatCastO (A : Base) : NatCast A.O := Lean.Grind.Semiring.natCast

variable {A : Base}

/-- `x ≡ y (mod q^k)` -/
def cong (q k : Nat) (x y : A.O) : Prop := ∃ e, x = y + (((q : Int) ^ k : Int) : A.O) * e

section cong

variable {q : Nat}

theorem cong_refl (k : Nat) (x : A.O) : cong q k x x := ⟨0, by grind⟩

theorem cong_add {k : Nat} {x y x' y' : A.O} (h : cong q k x x') (h' : cong q k y y') :
    cong q k (x + y) (x' + y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨e + f, by grind⟩

theorem cong_mul {k : Nat} {x y x' y' : A.O} (h : cong q k x x') (h' : cong q k y y') :
    cong q k (x * y) (x' * y') := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'
  exact ⟨x' * f + e * y' + (((q : Int) ^ k : Int) : A.O) * e * f, by grind⟩

theorem cong_pow {k : Nat} {x x' : A.O} (h : cong q k x x') (n : Nat) : cong q k (x ^ n) (x' ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]; grind⟩
  | succ n ih =>
    have e1 : x ^ (n + 1) = x ^ n * x := Lean.Grind.Semiring.pow_succ _ _
    have e2 : x' ^ (n + 1) = x' ^ n * x' := Lean.Grind.Semiring.pow_succ _ _
    rw [e1, e2]; exact cong_mul ih h

theorem cong_trans {k : Nat} {x y z : A.O} (h : cong q k x y) (h' : cong q k y z) : cong q k x z := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨f + e, by grind⟩

theorem cong_symm {k : Nat} {x y : A.O} (h : cong q k x y) : cong q k y x := by
  obtain ⟨e, rfl⟩ := h; exact ⟨-e, by grind⟩

open Lean.Grind.Ring in
theorem cong_mono {k k' : Nat} (hk : k' ≤ k) {x y : A.O} (h : cong q k x y) : cong q k' x y := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(((q : Int) ^ (k - k') : Int) : A.O) * e, ?_⟩
  have : (((q : Int) ^ k : Int) : A.O) = (((q : Int) ^ k' : Int) : A.O) * (((q : Int) ^ (k - k') : Int) : A.O) := by
    rw [← intCast_mul, ← Int.pow_add]; congr 2; omega
  rw [this]; grind

end cong

/-- `ℤ_q` for a prime `q`, and the facts about it that the images use. `h` is the precision past `2j` that
Hensel's lemma for square roots needs: 3 at `q = 2`, 1 at odd `q`. -/
structure Local (q h : Nat) (A : Base) where
  /-- the residue mod `q^k`, in `[0, q^k)` -/
  red : Nat → A.O → Int
  /-- reduction of the image of `ℤ` -/
  red_int : ∀ (k : Nat) (n : Int), red k (n : A.O) = n % (q : Int) ^ k
  /-- reduction kills `q^k ℤ_q` -/
  red_cong : ∀ (k : Nat) (x y : A.O), cong q k x y → red k x = red k y
  /-- every element is its residue plus `q^k ℤ_q` -/
  lift : ∀ (k : Nat) (x : A.O), cong q k x (red k x : A.O)
  /-- an element prime to `q` is a unit -/
  inv : ∀ x : A.O, red 1 x ≠ 0 → ∃ y, x * y = 1
  /-- **Hensel's lemma for square roots** (Serre, *A Course in Arithmetic*, II.3.3, Theorems 3 and 4: a unit of
  `ℤ_q` is a square when it is a square mod `q`, or mod 8 at `q = 2`): `u ≡ q^(2j) t² (mod q^k)` with `q ∤ t` and
  `k ≥ 2j + h` is a square -/
  hensel : ∀ (k j : Nat) (u : A.O) (t : Int), 2 * j + h ≤ k → t % q ≠ 0 →
    red k u = (q : Int) ^ (2 * j) * (t * t) % (q : Int) ^ k → ∃ n, n * n = u

namespace Local

variable {q h : Nat} (P : Local q h A)

theorem red_of_cong {k : Nat} {x : A.O} {n : Int} (hc : cong q k x (n : A.O)) :
    P.red k x = n % (q : Int) ^ k := by
  rw [P.red_cong _ _ _ hc, P.red_int]

theorem red_range (hq : 0 < q) (k : Nat) (x : A.O) : 0 ≤ P.red k x ∧ P.red k x < (q : Int) ^ k := by
  have e := P.red_of_cong (P.lift k x)
  have hp : (0 : Int) < (q : Int) ^ k := Int.pow_pos (by omega)
  rw [e]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩

theorem red_low {j k : Nat} (hjk : j ≤ k) (x : A.O) : P.red j x = P.red k x % (q : Int) ^ j :=
  P.red_of_cong (cong_mono hjk (P.lift k x))

theorem red_zero (hq : 0 < q) (x : A.O) : P.red 0 x = 0 := by
  have := P.red_range hq 0 x; rw [Int.pow_zero] at this; omega

theorem red_one (hq : 1 < q) : P.red 1 (1 : A.O) ≠ 0 := by
  have e := P.red_int 1 1
  rw [Lean.Grind.Ring.intCast_one, Int.pow_one, Int.emod_eq_of_lt (by omega) (by omega)] at e
  rw [e]; decide

end Local

/-! ## The quartics -/

/-- `c₄ p^k₄ M⁴ + c₂ p^k₂ M² e² + c₀ p^k₀ e⁴` -/
structure Quart where
  c4 : Int
  k4 : Nat
  c2 : Int
  k2 : Nat
  c0 : Int
  k0 : Nat

namespace Quart

/-- the value at `e = 1` over `ℤ`, with `p ↦ r` -/
def evI (Q : Quart) (r m : Int) : Int := Q.c4 * r ^ Q.k4 * m ^ 4 + Q.c2 * r ^ Q.k2 * m ^ 2 + Q.c0 * r ^ Q.k0

/-- the value at `e = 1` -/
def evO (Q : Quart) (p m : A.O) : A.O :=
  (Q.c4 : A.O) * p ^ Q.k4 * m ^ 4 + (Q.c2 : A.O) * p ^ Q.k2 * m ^ 2 + (Q.c0 : A.O) * p ^ Q.k0

/-- the form at `(M, e)` -/
def hom (Q : Quart) (p M e : A.O) : A.O :=
  (Q.c4 : A.O) * p ^ Q.k4 * M ^ 4 + (Q.c2 : A.O) * p ^ Q.k2 * M ^ 2 * e ^ 2 + (Q.c0 : A.O) * p ^ Q.k0 * e ^ 4

/-- the form at `M = 1, e = qm`, as a quartic in `m` -/
def flip (q : Nat) (Q : Quart) : Quart := ⟨Q.c0 * (q : Int) ^ 4, Q.k0, Q.c2 * (q : Int) ^ 2, Q.k2, Q.c4, Q.k4⟩

open Lean.Grind.Ring in
theorem cast_evI (Q : Quart) (r m : Int) : ((Q.evI r m : Int) : A.O) = Q.evO (r : A.O) (m : A.O) := by
  simp only [evI, evO, intCast_add, intCast_mul, intCast_pow]

theorem cong_evO {q k : Nat} (Q : Quart) {p m p' m' : A.O} (hp : cong q k p p') (hm : cong q k m m') :
    cong q k (Q.evO p m) (Q.evO p' m') := by
  unfold evO
  exact cong_add (cong_add (cong_mul (cong_mul (cong_refl _ _) (cong_pow hp _)) (cong_pow hm _))
    (cong_mul (cong_mul (cong_refl _ _) (cong_pow hp _)) (cong_pow hm _))) (cong_mul (cong_refl _ _) (cong_pow hp _))

/-- `f(m) ≡ f(r, m₀)` when `p ≡ r` and `m ≡ m₀` -/
theorem cong_evI {q k : Nat} (Q : Quart) {p m : A.O} {r m₀ : Int} (hp : cong q k p (r : A.O))
    (hm : cong q k m (m₀ : A.O)) : cong q k (Q.evO p m) ((Q.evI r m₀ : Int) : A.O) := by
  rw [cast_evI]; exact Q.cong_evO hp hm

end Quart

/-- a point over `ℤ_q` with `M` or `e` prime to `q` -/
def Point {q h : Nat} (P : Local q h A) (Q : Quart) (p : A.O) : Prop :=
  ∃ M e N : A.O, (P.red 1 M ≠ 0 ∨ P.red 1 e ≠ 0) ∧ N * N = Q.hom p M e

open Lean.Grind.Ring in
/-- a point has `e` a unit, and then `e = 1`, or `M` a unit and `q ∣ e`, and then `M = 1` -/
theorem point_iff {q h : Nat} (P : Local q h A) (hq : 1 < q) (Q : Quart) (p : A.O) :
    Point P Q p ↔ (∃ m N : A.O, N * N = Q.evO p m) ∨ (∃ m N : A.O, N * N = (Q.flip q).evO p m) := by
  constructor
  · rintro ⟨M, e, N, hu, hN⟩
    unfold Quart.hom at hN
    by_cases he : P.red 1 e = 0
    · obtain ⟨y, hy⟩ := P.inv M (hu.resolve_right (by simp [he]))
      obtain ⟨w, hw⟩ := P.lift 1 e
      rw [he] at hw
      refine Or.inr ⟨w * y, N * y * y, ?_⟩
      simp only [Quart.flip, Quart.evO, intCast_mul, intCast_pow, intCast_zero, Int.pow_one] at hw ⊢
      subst hw
      grind
    · obtain ⟨y, hy⟩ := P.inv e he
      refine Or.inl ⟨M * y, N * y * y, ?_⟩
      unfold Quart.evO
      grind
  · rintro (⟨m, N, hN⟩ | ⟨m, N, hN⟩)
    · exact ⟨m, 1, N, Or.inr (P.red_one hq), by unfold Quart.hom; unfold Quart.evO at hN; grind⟩
    · refine ⟨1, (q : A.O) * m, N, Or.inl (P.red_one hq), ?_⟩
      simp only [Quart.flip, Quart.evO, intCast_mul, intCast_pow] at hN
      unfold Quart.hom
      rw [hN, intCast_natCast]
      grind

/-! ## Certificates -/

/-- bit `x mod q^j` of mask `j`: set when it is a square mod `q^j` -/
def sqBit (mask : List Nat) (q j : Nat) (x : Int) : Bool := (mask.getD j 0).testBit (x % (q : Int) ^ j).toNat

/-- every square mod `q^j`, `j ≤ k`, has its bit set -/
def MaskOK (mask : List Nat) (q k : Nat) : Prop :=
  ∀ j, j < k + 1 → ∀ y : Nat, y < q ^ j → sqBit mask q j ((y : Int) * y) = true

/-- no `m ≡ m₀ (mod q^j)` gives a square: `f(m₀)` is no square mod `q^j`, or with `n` more digits every class
`m₀ + t q^j` gives none -/
def refute (q : Nat) (f : Int → Int) (mask : List Nat) : Nat → Nat → Int → Bool
  | j, 0, m => !sqBit mask q j (f m)
  | j, n + 1, m => !sqBit mask q j (f m) ||
      (List.range q).all fun t => refute q f mask (j + 1) n (m + (t : Int) * (q : Int) ^ j)

section sound

variable {q h : Nat} (P : Local q h A) (hq : 1 < q)
include hq

open Lean.Grind.Ring in
/-- a leaf: `f(m₀)` is no square mod `q^j`, so no `m ≡ m₀` gives a square -/
theorem leaf {mask : List Nat} {k : Nat} (hmask : MaskOK mask q k) (Q : Quart) {p : A.O} {r : Int}
    (hp : cong q k p (r : A.O)) {j : Nat} (hj : j ≤ k) {m₀ : Int} (hs : sqBit mask q j (Q.evI r m₀) = false)
    (m N : A.O) (hm : P.red j m = m₀) : N * N ≠ Q.evO p m := by
  intro hN
  have hy := P.lift j N
  have c1 : cong q j (N * N) (((P.red j N * P.red j N : Int)) : A.O) := by
    rw [intCast_mul]; exact cong_mul hy hy
  have c2 := Q.cong_evI (m := m) (m₀ := m₀) (cong_mono hj hp) (by rw [← hm]; exact P.lift j m)
  rw [← hN] at c2
  have e3 := P.red_of_cong (cong_trans (cong_symm c1) c2)
  rw [P.red_int] at e3
  obtain ⟨y0, y1⟩ := P.red_range (by omega) j N
  have hQ : ((q ^ j : Nat) : Int) = (q : Int) ^ j := Int.natCast_pow q j
  have hb := hmask j (by omega) (P.red j N).toNat (by
    have : ((P.red j N).toNat : Int) < ((q ^ j : Nat) : Int) := by rw [Int.toNat_of_nonneg y0, hQ]; exact y1
    exact Int.ofNat_lt.mp this)
  rw [Int.toNat_of_nonneg y0] at hb
  unfold sqBit at hs hb
  rw [e3] at hb
  rw [hb] at hs
  exact Bool.noConfusion hs

/-- a refutation tree leaves no point in its class -/
theorem refute_sound {mask : List Nat} {k : Nat} (hmask : MaskOK mask q k) (Q : Quart) {p : A.O} {r : Int}
    (hp : cong q k p (r : A.O)) :
    ∀ (n j : Nat) (m₀ : Int), j + n ≤ k → refute q (Q.evI r) mask j n m₀ = true →
      ∀ m N : A.O, P.red j m = m₀ → N * N ≠ Q.evO p m := by
  intro n
  induction n with
  | zero =>
    intro j m₀ hjk hr m N hm
    simp only [refute, Bool.not_eq_true'] at hr
    exact leaf P hq hmask Q hp (by omega) hr m N hm
  | succ n ih =>
    intro j m₀ hjk hr m N hm
    simp only [refute, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hr
    rcases hr with hs | hall
    · exact leaf P hq hmask Q hp (by omega) hs m N hm
    · have hlow := P.red_low (j := j) (k := j + 1) (by omega) m
      obtain ⟨R0, R1⟩ := P.red_range (by omega) (j + 1) m
      have hqj : (0 : Int) < (q : Int) ^ j := Int.pow_pos (by omega)
      have ht0 : 0 ≤ P.red (j + 1) m / (q : Int) ^ j := Int.ediv_nonneg R0 (Int.le_of_lt hqj)
      have ht1 : P.red (j + 1) m / (q : Int) ^ j < q := by
        apply Int.ediv_lt_of_lt_mul hqj
        rw [Int.pow_succ, Int.mul_comm] at R1; exact R1
      have hR : P.red (j + 1) m = m₀ + ((P.red (j + 1) m / (q : Int) ^ j).toNat : Int) * (q : Int) ^ j := by
        rw [Int.toNat_of_nonneg ht0, ← hm, hlow]
        exact (Int.emod_add_ediv_mul _ _).symm
      exact ih (j + 1) _ (by omega) (hall _ (by omega)) m N hR

end sound

/-- a point certificate: the chart, `m`, `j`, `t` -/
def chartQ (q : Nat) (ch : Bool) (Q : Quart) : Quart := if ch then Q.flip q else Q

/-- the quartic at `m` is `≡ q^(2j) t² (mod q^k)`, `q ∤ t`, `k ≥ 2j + h` -/
def certOK (q h k : Nat) (Q : Quart) (r m : Int) (j : Nat) (t : Int) : Bool :=
  decide (2 * j + h ≤ k) && t % (q : Int) != 0 &&
    Q.evI r m % (q : Int) ^ k == (q : Int) ^ (2 * j) * (t * t) % (q : Int) ^ k

theorem cert_sound {q h : Nat} (P : Local q h A) (Q : Quart) {p : A.O} {r : Int} {k : Nat}
    (hp : cong q k p (r : A.O)) {m : Int} {j : Nat} {t : Int} (hc : certOK q h k Q r m j t = true) :
    ∃ N, N * N = Q.evO p (m : A.O) := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  obtain ⟨⟨hj, ht⟩, he⟩ := hc
  refine P.hensel k j _ t hj ht ?_
  rw [P.red_of_cong (Q.cong_evI hp (cong_refl _ _)), he]

/-! ## The classes `d` and the checks -/

/-- `d = (−1)^neg 2^two 3^three p^pp` -/
structure Cls where
  neg : Bool
  two : Bool
  three : Bool
  pp : Bool
deriving DecidableEq

/-- bits 1, 2, 4, 8 for `−1, 2, 3, p` -/
def Cls.code (c : Cls) : Nat :=
  (if c.neg then 1 else 0) + (if c.two then 2 else 0) + (if c.three then 4 else 0) + (if c.pp then 8 else 0)

def Cls.ofCode (n : Nat) : Cls := ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3⟩

theorem Cls.code_lt (c : Cls) : c.code < 16 := by
  obtain ⟨a, b, d, e⟩ := c; cases a <;> cases b <;> cases d <;> cases e <;> decide

theorem Cls.ofCode_code (c : Cls) : Cls.ofCode c.code = c := by
  obtain ⟨a, b, d, e⟩ := c; cases a <;> cases b <;> cases d <;> cases e <;> decide

def sgn (b : Bool) : Int := if b then -1 else 1

/-- the quartic of `d`: `dM⁴ − 12pM²e² − (12p²/d)e⁴` for `φ` (`hat = false`), `dM⁴ + 6pM²e² + (12p²/d)e⁴` for
`φ̂` -/
def quart (hat : Bool) (d : Cls) : Quart where
  c4 := sgn d.neg * (if d.two then 2 else 1) * (if d.three then 3 else 1)
  k4 := if d.pp then 1 else 0
  c2 := if hat then 6 else -12
  k2 := 1
  c0 := (if hat then 1 else -1) * sgn d.neg * (if d.two then 2 else 4) * (if d.three then 1 else 3)
  k0 := if d.pp then 1 else 2

/-- a point certificate `(r, hat, d, chart, m, j, t)` -/
abbrev Cert := Int × Bool × Nat × Bool × Int × Nat × Int

/-- the class `d` of the descent `hat` at `p ≡ r`: a certificate where `img` says it has a point, two refutation
trees where it says not -/
def caseOK (q h k : Nat) (mask : List Nat) (img : Bool → Cls → Bool) (pts : List Cert) (r : Int) (hat : Bool)
    (d : Cls) : Bool :=
  if img hat d then
    pts.any fun (r', hat', c, ch, m, j, t) =>
      r' == r && hat' == hat && c == d.code && certOK q h k (chartQ q ch (quart hat d)) r m j t
  else refute q ((quart hat d).evI r) mask 0 k 0 && refute q (((quart hat d).flip q).evI r) mask 0 k 0

/-- every class `r` of `p` mod `q^k` with `rok r` -/
def check (q h k : Nat) (mask : List Nat) (img : Bool → Cls → Bool) (pts : List Cert) (rok : Int → Bool) : Bool :=
  (List.range (q ^ k)).all fun r => !rok r ||
    [false, true].all fun hat => (List.range 16).all fun c => caseOK q h k mask img pts r hat (Cls.ofCode c)

open Lean.Grind.Ring in
/-- the image is `img` at every `p` whose class passes the check -/
theorem image_of_check {q h : Nat} (P : Local q h A) (hq : 1 < q) {k : Nat} {mask : List Nat}
    {img : Bool → Cls → Bool} {pts : List Cert} {rok : Int → Bool} (hmask : MaskOK mask q k)
    (hck : check q h k mask img pts rok = true) {p : A.O} (hr : rok (P.red k p) = true) (hat : Bool) (d : Cls) :
    Point P (quart hat d) p ↔ img hat d = true := by
  obtain ⟨R0, R1⟩ := P.red_range (by omega) k p
  have hp : cong q k p ((P.red k p : Int) : A.O) := P.lift k p
  have hQ : ((q ^ k : Nat) : Int) = (q : Int) ^ k := Int.natCast_pow q k
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hck
  have hc := hck (P.red k p).toNat (by
    have : ((P.red k p).toNat : Int) < ((q ^ k : Nat) : Int) := by rw [Int.toNat_of_nonneg R0, hQ]; exact R1
    exact Int.ofNat_lt.mp this)
  rw [Int.toNat_of_nonneg R0, hr] at hc
  have hcase := (hc.resolve_left (by decide)) hat (by cases hat <;> simp) d.code d.code_lt
  rw [Cls.ofCode_code] at hcase
  unfold caseOK at hcase
  split at hcase
  · next hi =>
    refine iff_of_true ?_ hi
    obtain ⟨⟨r', hat', c, ch, m, j, t⟩, -, hx⟩ := List.any_eq_true.mp hcase
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨⟨-, -⟩, -⟩, hx⟩ := hx
    obtain ⟨N, hN⟩ := cert_sound P _ hp hx
    rw [point_iff P hq]
    cases ch
    · exact Or.inl ⟨_, N, hN⟩
    · exact Or.inr ⟨_, N, hN⟩
  · next hi =>
    rw [Bool.and_eq_true] at hcase
    refine iff_of_false ?_ hi
    rw [point_iff P hq]
    rintro (⟨m, N, hN⟩ | ⟨m, N, hN⟩)
    · exact refute_sound P hq hmask _ hp k 0 0 (by omega) hcase.1 m N (P.red_zero (by omega) m) hN
    · exact refute_sound P hq hmask _ hp k 0 0 (by omega) hcase.2 m N (P.red_zero (by omega) m) hN

/-! ## The images at 2 and 3 -/

/-- the image at 2: `1, −3, p, −3p` for `φ`; `±1, ±3` and their products with `p` for `φ̂` -/
def img2 (hat : Bool) (d : Cls) : Bool := !d.two && (hat || d.neg == d.three)

/-- the image at 3: `1, −3, −2, 6` for `φ`; `1, 3, −2, −6` for `φ̂`; each with its product with `p` -/
def img3 (hat : Bool) (d : Cls) : Bool := if hat then d.neg == d.two else d.neg == (d.two != d.three)

theorem mask2_ok : MaskOK mask2 2 7 := by unfold MaskOK; decide +kernel

theorem mask3_ok : MaskOK mask3 3 2 := by unfold MaskOK; decide +kernel

/-- the 32 classes of `p ≡ 1 (mod 4)` mod `2^7` -/
theorem check2 : check 2 3 7 mask2 img2 pts2 (fun r => r % 4 == 1) = true := by decide +kernel

/-- the 3 classes of `p ≡ 1 (mod 3)` mod `3^2` -/
theorem check3 : check 3 1 2 mask3 img3 pts3 (fun r => r % 3 == 1) = true := by decide +kernel

/-- **the image at 2**, at every `p ≡ 1 (mod 4)` in `ℤ₂` -/
theorem image_at_two (P : Local 2 3 A) {p : A.O} (hp : P.red 2 p = 1) (hat : Bool) (d : Cls) :
    Point P (quart hat d) p ↔ img2 hat d = true := by
  refine image_of_check P (by decide) mask2_ok check2 ?_ hat d
  have e := P.red_low (j := 2) (k := 7) (by decide) p
  rw [hp] at e
  simp only [beq_iff_eq]
  have : ((2 : Nat) : Int) ^ 2 = 4 := by decide
  rw [this] at e; omega

/-- **the image at 3**, at every `p ≡ 1 (mod 3)` in `ℤ₃` -/
theorem image_at_three (P : Local 3 1 A) {p : A.O} (hp : P.red 1 p = 1) (hat : Bool) (d : Cls) :
    Point P (quart hat d) p ↔ img3 hat d = true := by
  refine image_of_check P (by decide) mask3_ok check3 ?_ hat d
  have e := P.red_low (j := 1) (k := 2) (by decide) p
  rw [hp] at e
  simp only [beq_iff_eq]
  have : ((3 : Nat) : Int) ^ 1 = 3 := by decide
  rw [this] at e; omega

/-- the checker rejects a wrong table: here one that adds 2 to the image at 2, which has no certificate -/
theorem check2_control : check 2 3 7 mask2 (fun hat d => img2 hat d || d.two) pts2 (fun r => r % 4 == 1) = false := by
  decide +kernel

/-- and one that drops `p`, whose classes no tree refutes -/
theorem check2_control_p : check 2 3 7 mask2 (fun hat d => img2 hat d && !d.pp) pts2 (fun r => r % 4 == 1) = false :=
  by decide +kernel

/-! ## The Selmer groups -/

/-- the image at `p`, as the Lemma's proof finds it: a unit `d` where `(d/p) = 1`, and `pd₀` where `(d₀/p) = τ`.
As `(−1/p) = (3/p) = 1`, `(d₀/p)` is `(2/p)` when `2 ∣ d₀` and 1 otherwise. `leg2` is `(2/p) = 1`, `tau` is
`τ = 1`. -/
def imgP (leg2 tau : Bool) (d : Cls) : Bool := if d.pp then (!d.two || leg2) == tau else !d.two || leg2

/-- the image at `∞`: every `d` for `φ`, the quartic being positive at `(0, 1)` or `(1, 0)`; `d > 0` for `φ̂`, the
quartic being definite with the sign of `d` -/
def imgR (hat : Bool) (d : Cls) : Bool := !hat || !d.neg

/-- the images at `p` and `∞`, from the Lemma's proof in `twists-28.md`, Step 5, not formalized here. `atP hat d`
and `atInf hat d` say that the quartic of `d` has a point over `ℚ_p` or `ℝ`. -/
structure Places where
  /-- `(2/p) = 1` -/
  leg2 : Bool
  /-- `τ = (3/p)₄ = 1` -/
  tau : Bool
  atP : Bool → Cls → Prop
  atInf : Bool → Cls → Prop
  atP_iff : ∀ hat d, atP hat d ↔ imgP leg2 tau d = true
  atInf_iff : ∀ hat d, atInf hat d ↔ imgR hat d = true

/-- `d ∈ Sel^φ(E')` (`hat = false`) or `d ∈ Sel^φ̂(E'')` (`hat = true`): a point at 2, 3, `p` and `∞`, as `E'`
and `E''` have bad reduction only at 2, 3 and `p` -/
def Sel {A B : Base} (P2 : Local 2 3 A) (P3 : Local 3 1 B) (p2 : A.O) (p3 : B.O) (H : Places) (hat : Bool)
    (d : Cls) : Prop :=
  Point P2 (quart hat d) p2 ∧ Point P3 (quart hat d) p3 ∧ H.atP hat d ∧ H.atInf hat d

/-- `⟨−3⟩` or `⟨−3, p⟩` for `φ`; `⟨3⟩` or `⟨3, p⟩` for `φ̂` -/
def selClasses (tau hat : Bool) (d : Cls) : Bool :=
  !d.two && (if hat then !d.neg else d.neg == d.three) && (!d.pp || tau)

/-- `dim Sel^φ(E') = dim Sel^φ̂(E'')` -/
def dimSel (tau : Bool) : Nat := if tau then 2 else 1

theorem selClasses_card (tau hat : Bool) :
    ((List.range 16).filter fun c => selClasses tau hat (Cls.ofCode c)).length = 2 ^ dimSel tau := by
  cases tau <;> cases hat <;> decide

/-- **The Lemma** of Step 5: `Sel^φ(E') = ⟨−3⟩` and `Sel^φ̂(E'') = ⟨3⟩` where `τ = −1`; both gain `p` where
`τ = 1`. At 2 and 3 for every `p ≡ 1 (mod 12)`, from `Local`; at `p` and `∞` from `Places`. -/
theorem selmer {A B : Base} (P2 : Local 2 3 A) (P3 : Local 3 1 B) {p2 : A.O} {p3 : B.O} (h2 : P2.red 2 p2 = 1)
    (h3 : P3.red 1 p3 = 1) (H : Places) (hat : Bool) (d : Cls) :
    Sel P2 P3 p2 p3 H hat d ↔ selClasses H.tau hat d = true := by
  unfold Sel
  rw [image_at_two P2 h2, image_at_three P3 h3, H.atP_iff, H.atInf_iff]
  generalize H.leg2 = l
  generalize H.tau = t
  obtain ⟨a, b, c, e⟩ := d
  cases l <;> cases t <;> cases hat <;> cases a <;> cases b <;> cases c <;> cases e <;> decide

/-! ## The first line of (27) -/

/-- the inputs of the Theorem of Step 5 for `E' = E^(-2p)`, at `τ = 1` (`tau = true`) or `−1` -/
structure Bsd27 (tau : Bool) where
  /-- `dim Sel₂(E')` -/
  sel2 : Nat
  /-- the rank of `E'(ℚ)` -/
  rank : Nat
  /-- `dim Ш(E')[2]` -/
  sha2 : Nat
  /-- the dimension of the image of `Sel₂(E')` in `Sel^φ̂(E'')` -/
  img : Nat
  /-- **the exact sequence** `0 → ⟨−3⟩ → Sel^φ(E') → Sel₂(E') → Sel^φ̂(E'')` of the 2-isogeny, whose last map sends
  `T` to `3 ≠ 1` -/
  seq : sel2 = dimSel tau - 1 + img
  img_pos : 1 ≤ img
  img_le : img ≤ dimSel tau
  /-- `0 → E'(ℚ)/2E'(ℚ) → Sel₂(E') → Ш(E')[2] → 0`, with `E'(ℚ)[2] = ⟨T⟩` -/
  desc : sel2 = rank + 1 + sha2
  /-- `L(E', 1) = 0` -/
  L0 : Prop
  /-- `|Ш(E')|` -/
  sha : Nat
  /-- `M'_p` -/
  M : Int
  /-- **Coates–Wiles**: where `L(E', 1) ≠ 0`, `E'(ℚ)` is finite -/
  cw : ¬ L0 → rank = 0
  /-- **Burungale–Tian**, Theorem 1.1, over `ℚ(√−3)`: with `E'(ℚ)` finite and `Ш(E')[2] = 0`, `Sel_{2^∞}(E')` and
  that of the 3-isogenous `E'^(-3)` have corank 0, so `L(E', 1) L(E'^(-3), 1) ≠ 0` -/
  bt : rank = 0 → sha2 = 0 → ¬ L0
  /-- **Burungale–Flach**, Corollary 2: `(M'_p)² = |Ш(E')|` where `L(E', 1) ≠ 0` -/
  bf : ¬ L0 → M * M = sha
  /-- the first line of (10), `L(E', 1) = 4π θ₃² (M'_p)²/(12^{1/4} √p)`: `M'_p = 0` where `L(E', 1) = 0` -/
  m0 : L0 → M = 0
  /-- **Rubin**: `Ш(E')` is finite where `L(E', 1) ≠ 0`; a finite abelian group has even order exactly when it has
  an element of order 2 -/
  sha_even : ¬ L0 → (sha % 2 = 0 ↔ 0 < sha2)

theorem sq_emod_two (M : Int) : M * M % 2 = M % 2 := by
  rcases Int.emod_two_eq M with h | h <;> rw [Int.mul_emod, h] <;> decide

/-- **The Theorem** of Step 5, the first line of (27): `M'_p` is odd exactly where `τ = (3/p)₄ = −1` -/
theorem law27_first_line {tau : Bool} (B : Bsd27 tau) : B.M % 2 = 1 ↔ tau = false := by
  have hs := B.seq; have hi := B.img_pos; have hl := B.img_le; have hd := B.desc
  have hM2 := sq_emod_two B.M
  cases tau
  · simp only [dimSel, Bool.false_eq_true, ↓reduceIte] at hs hl
    have hL := B.bt (by omega) (by omega)
    have ho := B.sha_even hL
    rw [B.bf hL] at hM2
    simp only [iff_true]
    omega
  · simp only [dimSel, ↓reduceIte] at hs hl
    simp only [Bool.true_eq_false, iff_false]
    by_cases hL : B.L0
    · rw [B.m0 hL]; decide
    · have hr := B.cw hL
      have he := (B.sha_even hL).2 (by omega)
      rw [B.bf hL] at hM2
      omega

/-- the Lemma and the Theorem together: the Selmer groups at every `p ≡ 1 (mod 12)`, and the parity of `M'_p` -/
theorem law27 {A B : Base} (P2 : Local 2 3 A) (P3 : Local 3 1 B) {p2 : A.O} {p3 : B.O} (h2 : P2.red 2 p2 = 1)
    (h3 : P3.red 1 p3 = 1) (H : Places) (Bs : Bsd27 H.tau) :
    (∀ hat d, Sel P2 P3 p2 p3 H hat d ↔ selClasses H.tau hat d = true) ∧ (Bs.M % 2 = 1 ↔ H.tau = false) :=
  ⟨selmer P2 P3 h2 h3 H, law27_first_line Bs⟩

end ThetaLaws.Ternary.Descent27
