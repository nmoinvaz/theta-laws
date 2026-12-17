import ThetaLaws.Congruences.Prime

/-!
# Congruences mod `p` between real numbers

The laws compare real numbers that are rational, such as `X_χ(p)` and `√p L(E^{(p*)}, 1)/Ω`, mod a prime `p`.
Here `R` is any field of characteristic 0, standing for `ℝ`, and `x ≡ y (mod p)` means that `x - y = pa/b` with
integers `a, b` and `p ∤ b`. That is the congruence of the laws when both sides are rational. Between integers
it is `p ∣ m - n` (`congP_int`).
-/

namespace ThetaLaws.Congruences

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {R : Type} [Field R] [IsCharP R 0]

/-- `x ≡ y (mod p)`: `(x - y) b = pa` with integers `a, b` and `p ∤ b` -/
def CongP (p : Nat) (x y : R) : Prop :=
  ∃ a b : Int, ¬ (p : Int) ∣ b ∧ (x - y) * (b : R) = (((p : Int) * a : Int) : R)

/-- `x` is `p`-integral: `x b = a` with integers `a, b` and `p ∤ b` -/
def PInt (p : Nat) (x : R) : Prop := ∃ a b : Int, ¬ (p : Int) ∣ b ∧ x * (b : R) = (a : R)

/-- `x` is a `p`-unit: `x b = a` with integers `a, b` and `p ∤ ab` -/
def PUnit (p : Nat) (x : R) : Prop :=
  ∃ a b : Int, ¬ (p : Int) ∣ a ∧ ¬ (p : Int) ∣ b ∧ x * (b : R) = (a : R)

theorem intCast_inj {a b : Int} (h : (a : R) = (b : R)) : a = b := by
  have := (IsCharP.intCast_ext_iff (α := R) 0 (x := a) (y := b)).1 h
  simpa using this

theorem intCast_ne_zero {a : Int} (h : a ≠ 0) : (a : R) ≠ 0 := by
  intro h'
  apply h
  apply intCast_inj (R := R)
  rw [h']
  grind

theorem ne_zero_of_not_dvd {p : Nat} {b : Int} (hb : ¬ (p : Int) ∣ b) : b ≠ 0 := by
  intro h; subst h; exact hb (Int.dvd_zero _)

theorem IsPrime.not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ (p : Int) ∣ 1 := by
  have := hp.two_le
  intro h
  have := Int.le_of_dvd (by decide) h
  omega

section

variable {p : Nat}

theorem CongP.of_eq (hp : IsPrime p) {x y : R} (h : x = y) : CongP p x y :=
  ⟨0, 1, hp.not_dvd_one, by subst h; grind⟩

theorem CongP.refl (hp : IsPrime p) (x : R) : CongP p x x := CongP.of_eq hp rfl

theorem CongP.symm {x y : R} (h : CongP p x y) : CongP p y x := by
  obtain ⟨a, b, hb, e⟩ := h
  exact ⟨-a, b, hb, by grind⟩

theorem CongP.trans (hp : IsPrime p) {x y z : R} (h1 : CongP p x y) (h2 : CongP p y z) : CongP p x z := by
  obtain ⟨a, b, hb, e⟩ := h1
  obtain ⟨c, d, hd, f⟩ := h2
  exact ⟨a * d + c * b, b * d, hp.not_dvd_mul hb hd, by grind⟩

theorem CongP.add (hp : IsPrime p) {x y u v : R} (h1 : CongP p x y) (h2 : CongP p u v) :
    CongP p (x + u) (y + v) := by
  obtain ⟨a, b, hb, e⟩ := h1
  obtain ⟨c, d, hd, f⟩ := h2
  exact ⟨a * d + c * b, b * d, hp.not_dvd_mul hb hd, by grind⟩

theorem CongP.mul_left (hp : IsPrime p) {x y z : R} (hz : PInt p z) (h : CongP p x y) :
    CongP p (z * x) (z * y) := by
  obtain ⟨a, b, hb, e⟩ := h
  obtain ⟨c, d, hd, f⟩ := hz
  exact ⟨a * c, b * d, hp.not_dvd_mul hb hd, by grind⟩

theorem CongP.mul_right (hp : IsPrime p) {x y z : R} (hz : PInt p z) (h : CongP p x y) :
    CongP p (x * z) (y * z) := by
  have := CongP.mul_left hp hz h
  rw [CommSemiring.mul_comm x, CommSemiring.mul_comm y]
  exact this

/-- `xu - yv = x(u - v) + (x - y)v` -/
theorem CongP.mul (hp : IsPrime p) {x y u v : R} (h1 : CongP p x y) (h2 : CongP p u v) (hx : PInt p x)
    (hv : PInt p v) : CongP p (x * u) (y * v) := by
  have := CongP.add hp (CongP.mul_left hp hx h2) (CongP.mul_right hp hv h1)
  have e1 : x * u + x * v = x * v + x * u := by grind
  have e2 : x * v + y * v = x * v + y * v := rfl
  obtain ⟨a, b, hb, e⟩ := this
  exact ⟨a, b, hb, by grind⟩

theorem PInt.int (hp : IsPrime p) (n : Int) : PInt p (n : R) := ⟨n, 1, hp.not_dvd_one, by grind⟩

theorem PInt.mul (hp : IsPrime p) {x y : R} (hx : PInt p x) (hy : PInt p y) : PInt p (x * y) := by
  obtain ⟨a, b, hb, e⟩ := hx
  obtain ⟨c, d, hd, f⟩ := hy
  exact ⟨a * c, b * d, hp.not_dvd_mul hb hd, by grind⟩

theorem PInt.add (hp : IsPrime p) {x y : R} (hx : PInt p x) (hy : PInt p y) : PInt p (x + y) := by
  obtain ⟨a, b, hb, e⟩ := hx
  obtain ⟨c, d, hd, f⟩ := hy
  exact ⟨a * d + c * b, b * d, hp.not_dvd_mul hb hd, by grind⟩

theorem PInt.pow (hp : IsPrime p) {x : R} (hx : PInt p x) : ∀ n : Nat, PInt p (x ^ n)
  | 0 => ⟨1, 1, hp.not_dvd_one, by grind⟩
  | n + 1 => by
    have := PInt.mul hp (PInt.pow hp hx n) hx
    rw [Semiring.pow_succ]
    exact this

theorem PUnit.pint {x : R} (hx : PUnit p x) : PInt p x := by
  obtain ⟨a, b, -, hb, e⟩ := hx
  exact ⟨a, b, hb, e⟩

theorem PUnit.ne_zero {x : R} (hx : PUnit p x) : x ≠ 0 := by
  obtain ⟨a, b, ha, hb, e⟩ := hx
  intro h0
  rw [h0, Semiring.zero_mul] at e
  exact intCast_ne_zero (R := R) (ne_zero_of_not_dvd ha) e.symm

theorem PUnit.int (hp : IsPrime p) {n : Int} (hn : ¬ (p : Int) ∣ n) : PUnit p (n : R) :=
  ⟨n, 1, hn, hp.not_dvd_one, by grind⟩

theorem PUnit.mul (hp : IsPrime p) {x y : R} (hx : PUnit p x) (hy : PUnit p y) : PUnit p (x * y) := by
  obtain ⟨a, b, ha, hb, e⟩ := hx
  obtain ⟨c, d, hc, hd, f⟩ := hy
  exact ⟨a * c, b * d, hp.not_dvd_mul ha hc, hp.not_dvd_mul hb hd, by grind⟩

theorem PUnit.inv {x : R} (hx : PUnit p x) : PUnit p x⁻¹ := by
  have h0 := hx.ne_zero
  obtain ⟨a, b, ha, hb, e⟩ := hx
  have hb0 := intCast_ne_zero (R := R) (ne_zero_of_not_dvd hb)
  have ha0 := intCast_ne_zero (R := R) (ne_zero_of_not_dvd ha)
  refine ⟨b, a, hb, ha, ?_⟩
  rw [← e]
  grind

theorem PUnit.pow (hp : IsPrime p) {x : R} (hx : PUnit p x) : ∀ n : Nat, PUnit p (x ^ n)
  | 0 => ⟨1, 1, hp.not_dvd_one, hp.not_dvd_one, by grind⟩
  | n + 1 => by
    have := PUnit.mul hp (PUnit.pow hp hx n) hx
    rw [Semiring.pow_succ]
    exact this

/-- divide a congruence by a `p`-unit -/
theorem CongP.cancel (hp : IsPrime p) {u x y : R} (hu : PUnit p u) (h : CongP p (u * x) (u * y)) :
    CongP p x y := by
  have h0 := hu.ne_zero
  have := CongP.mul_left hp hu.inv.pint h
  have e1 : u⁻¹ * (u * x) = x := by grind
  have e2 : u⁻¹ * (u * y) = y := by grind
  rw [e1, e2] at this
  exact this

/-- between integers, `≡ (mod p)` is `p ∣ m - n` -/
theorem congP_int (hp : IsPrime p) {m n : Int} : CongP p (m : R) (n : R) ↔ (p : Int) ∣ m - n := by
  constructor
  · rintro ⟨a, b, hb, e⟩
    have e' : (((m - n) * b : Int) : R) = (((p : Int) * a : Int) : R) := by grind
    have e'' := intCast_inj e'
    have : (p : Int) ∣ (m - n) * b := ⟨a, e''⟩
    exact (hp.int_dvd_mul this).resolve_right hb
  · rintro ⟨a, ha⟩
    exact ⟨a, 1, hp.not_dvd_one, by rw [← ha]; grind⟩

theorem mul_pow' (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := CommSemiring.mul_pow a b n

/-- Fermat for a `p`-unit: `c^p ≡ c (mod p)` -/
theorem CongP.fermat (hp : IsPrime p) {c : R} (hc : PUnit p c) : CongP p (c ^ p) c := by
  have hp2 := hp.two_le
  obtain ⟨a, b, ha, hb, e⟩ := hc
  have h1 := fermat_int hp a
  have h2 := fermat_int_unit hp hb
  have h3 : (p : Int) ∣ a ^ p - a * b ^ (p - 1) := by
    have : a ^ p - a * b ^ (p - 1) = (a ^ p - a) - a * (b ^ (p - 1) - 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    rw [this]
    obtain ⟨q, hq⟩ := h2
    exact Int.dvd_sub h1 ⟨a * q, by rw [hq, Int.mul_left_comm]⟩
  obtain ⟨k, hk⟩ := h3
  refine ⟨k, b ^ p, hp.not_dvd_pow hb p, ?_⟩
  have hpp : p = (p - 1) + 1 := by omega
  have ep : (c ^ p) * ((b : R) ^ p) = (a : R) ^ p := by rw [← mul_pow', e]
  have eb : (b : R) ^ p = (b : R) ^ (p - 1) * (b : R) := by
    rw [← Semiring.pow_succ]; congr 1
  have ecast : (((p : Int) * k : Int) : R) = (((a ^ p - a * b ^ (p - 1)) : Int) : R) := by rw [hk]
  have ec : (((a ^ p - a * b ^ (p - 1)) : Int) : R) = (a : R) ^ p - (a : R) * (b : R) ^ (p - 1) := by
    grind
  have epow : ((b ^ p : Int) : R) = (b : R) ^ p := by grind
  rw [ecast, ec, epow]
  have : (c ^ p - c) * (b : R) ^ p = c ^ p * (b : R) ^ p - (c * b) * (b : R) ^ (p - 1) := by
    rw [eb]; grind
  rw [this, ep, e]

/-- `c^(p-1) ≡ 1 (mod p)` for a `p`-unit `c` -/
theorem CongP.fermat_one (hp : IsPrime p) {c : R} (hc : PUnit p c) : CongP p (c ^ (p - 1)) 1 := by
  have hp2 := hp.two_le
  apply CongP.cancel hp hc
  have e : c * c ^ (p - 1) = c ^ p := by
    rw [CommSemiring.mul_comm, ← Semiring.pow_succ]; congr 1; omega
  rw [e, Semiring.mul_one]
  exact CongP.fermat hp hc

end

end ThetaLaws.Congruences
