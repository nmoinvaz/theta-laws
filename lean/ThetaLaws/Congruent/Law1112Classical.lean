import ThetaLaws.Congruent.Law1112
import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Congruences.Wilson

/-!
# Laws (11) and (12): the classical inputs of `Law1112.Base` proved

`Law1112.Base R` assumes in the residue ring `R` at `𝔓` the facts `β² = -1` for `β = ((p-1)/2)!` (Wilson), Fermat's
little theorem for 2, `(3/p) = 1`, `(t/p) = 1`, and Euler's criteria for `(2/𝔓₀)₁₂` and `(2/q)₃` as exponents `j12`
and `e3`. `BaseC R` states the data of `R` and nothing else classical: `R` has no zero divisors and `p = 12 n + 1` is
a prime that is zero in `R`. `BaseC.toBase` builds `Base R` from it:

* `BaseC.fer2`, `BaseC.eu3`, `BaseC.ht6`: `2^{12n} = 1`, `3^{6n} = 1` (`(3/p) = (p/3) = 1` by `leg_recip`) and
  `t^{6n} = 1` (`t_residue` at `Jacobi.model` and Euler's criterion `jac_euler`);
* `BaseC.be_sq`: `β² = -1` for `β = ((p-1)/2)!`, by `wilson_half`;
* `BaseC.exists_e3`, `BaseC.exists_j12`: `2^{4n}` is a power of `ω`, and `2^n` a power of `-β ω²` (a primitive 12th
  root of 1), since `x^{12} = 1` and `R` has no zero divisors. The exponents are the Euler criteria for `(2/q)₃`
  and `(2/𝔓₀)₁₂`;
* `BaseC.iota_cases`: `ι = ±β`.

`law11_classical` and `law12_classical` are `Base.law11_core` and `Base.law12_core` with the symbols `(w/p)`,
`(-√-3/q)₂`, `(-2/p)`, `(2w/p)` and `(2/p)` taken as `jac a p` of `Jacobi.model`, with their Euler congruences proved
and the facts `(w/p) = (-√-3/q)₂`, `((-√-3/q)₂)² = 1` and `2^{6n} = (-1)^n` derived. What is left in them is the chain
congruence, the case `ι = β` or `ι = -β` at `p ≡ 1 (mod 24)`, and the data of `BaseC`.

`modelC13` and `modelC73` build `BaseC` at `p = 13` in `ℤ/13` and at `p = 73` in `ℤ/73` for both `ι = ±β`, so the
facts of `Base` there are theorems; `modelC13_law11`, `modelC13_law12`, `modelC73_law11`, `modelC73neg_law11`,
`modelC73_law12` and `modelC73neg_law12` apply `law11_classical` and `law12_classical` at them. See the section
`Classical inputs` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent.Law1112

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruences.TheoremC

local instance instIntCastRC {R : Type} [CommRing R] : IntCast R := Ring.intCast

local instance instNatCastRC {R : Type} [CommRing R] : NatCast R := Semiring.natCast

theorem isPrime_of_bdd {p : Nat} (h2 : 2 ≤ p) (h : ∀ g, g < p + 1 → g ∣ p → g = 1 ∨ g = p) : IsPrime p :=
  ⟨h2, fun g hg => h g (by have := Nat.le_of_dvd (by omega) hg; omega) hg⟩

/-- the residue ring at `𝔓 ∣ q̄` with only the data of `R`: `p = 12 n + 1` prime and zero in `R`, no zero
divisors, the images of `ι`, `ω`, `√3`, `R⁶`, and the relations among them -/
structure BaseC (R : Type) [CommRing R] where
  n : Nat
  s : Int
  t : Int
  b : Int
  iu : R
  om : R
  sg : R
  Q : R
  s_odd : s % 2 = 1
  t_even : t % 2 = 0
  norm : s * s - s * t + t * t = 12 * (n : Int) + 1
  n_pos : 0 < n
  prime : IsPrime (12 * n + 1)
  char : ((12 * n + 1 : Nat) : R) = 0
  nzd : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0
  om_rel : om * om + om + 1 = 0
  hb : 2 * om + 1 = ((-b : Int) : R)
  hq : (s : R) + (t : R) * (om * om) = 0
  iu_sq : iu * iu = -1
  sg_rel : iu * sg = 2 * om + 1
  hQ : (2 : R) ^ 10 * Q = -27 * iu

variable {R : Type} [CommRing R]

namespace BaseC

variable (B : BaseC R)

/-- `β = ((p-1)/2)!` in `R` -/
def be : R := ((fac (6 * B.n) : Nat) : R)

theorem cast_of_dvd (k : Int) (h : ((12 * B.n + 1 : Nat) : Int) ∣ k) : (k : R) = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [Ring.intCast_mul, Ring.intCast_natCast, B.char]
  grind

theorem prime_odd : (12 * B.n + 1) % 2 = 1 := by omega

theorem pred_eq : 12 * B.n + 1 - 1 = 12 * B.n := by omega

theorem half_eq : (12 * B.n + 1 - 1) / 2 = 6 * B.n := by omega

/-- Fermat's little theorem for 2 -/
theorem fer2 : (2 : R) ^ (12 * B.n) = 1 := by
  have hnd : ¬ ((12 * B.n + 1 : Nat) : Int) ∣ 2 := fun hd => by
    have := Int.le_of_dvd (by omega) hd; have := B.n_pos; omega
  have h := fermat_int_unit B.prime hnd
  rw [B.pred_eq] at h
  have := B.cast_of_dvd _ h
  rw [Ring.intCast_sub, Ring.intCast_pow, Ring.intCast_one] at this
  have e : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
  rw [e] at this
  grind

end BaseC

theorem isPrime_three : IsPrime 3 := isPrime_of_bdd (by decide) (by decide)

/-- `(3/p) = 1` for `p = 12 n + 1`, by reciprocity -/
theorem leg_three (n : Nat) (hp : IsPrime (12 * n + 1)) : leg 3 (12 * n + 1) = 1 := by
  have hr := leg_recip hp isPrime_three (by omega) (by decide) (by omega)
  have e1 : leg ((12 * n + 1 : Nat) : Int) 3 = 1 := by
    have : ((12 * n + 1 : Nat) : Int) = 1 + (4 * n : Int) * (3 : Nat) := by push_cast; omega
    rw [this, leg_period isPrime_three (by decide) 1 (4 * n)]
    exact leg_one isPrime_three (by decide)
  have e2 : ¬ ((12 * n + 1) % 4 = 3) := by omega
  rw [e1] at hr
  simp only [e2, false_and, ↓reduceIte] at hr
  simpa using hr

namespace BaseC

variable (B : BaseC R)

/-- `(3/p) = 1`: `3^{6n} = 1` -/
theorem eu3 : (3 : R) ^ (6 * B.n) = 1 := by
  have h := leg_euler B.prime B.prime_odd 3
  rw [B.half_eq, leg_three B.n B.prime] at h
  have := B.cast_of_dvd _ h
  rw [Ring.intCast_sub, Ring.intCast_pow, Ring.intCast_one] at this
  have e : ((3 : Int) : R) = 3 := Ring.intCast_ofNat 3
  rw [e] at this
  grind

/-- the symbol of `Jacobi.model` at `p` as an Euler congruence in `R` -/
theorem jac_euler_R (a : Int) : ((jac a (12 * B.n + 1) : Int) : R) = (a : R) ^ (6 * B.n) := by
  have h := jac_euler B.prime B.prime_odd a
  rw [B.half_eq] at h
  have := B.cast_of_dvd _ h
  rw [Ring.intCast_sub, Ring.intCast_pow] at this
  grind

theorem hprime : ∀ d : Nat, d ∣ 12 * B.n + 1 → d = 1 ∨ d = 12 * B.n + 1 := B.prime.2

/-- `(t/p) = 1`: `t^{6n} = 1` -/
theorem ht6 : (B.t : R) ^ (6 * B.n) = 1 := by
  have := ht6_of_jacobi (R := R) Jacobi.model B.n B.n_pos B.hprime B.s B.t B.s_odd B.t_even B.norm
    (by rw [Jacobi.model_J]; exact B.jac_euler_R B.t)
  exact this

theorem neg_one_pow_six (k : Nat) : (-1 : Int) ^ (6 * k) = 1 := by
  rw [Int.pow_mul]
  have : (-1 : Int) ^ 6 = 1 := by decide
  rw [this, Int.one_pow]

/-- Wilson: `β² = -1` -/
theorem be_sq : B.be * B.be = -1 := by
  have h := wilson_half B.prime B.prime_odd
  rw [B.half_eq, neg_one_pow_six] at h
  have := B.cast_of_dvd _ h
  rw [Ring.intCast_add, Ring.intCast_natCast, Semiring.natCast_mul, Ring.intCast_one] at this
  unfold be
  grind

end BaseC

namespace BaseC

variable (B : BaseC R)

theorem om_cube : B.om * B.om * B.om = 1 := by have := B.om_rel; grind

/-- a cube root of 1 is `1`, `ω` or `ω²` -/
theorem cube_roots (y : R) (h : y * y * y = 1) : y = 1 ∨ y = B.om ∨ y = B.om * B.om := by
  have hc := B.om_cube
  have hr := B.om_rel
  have h1 : (y - 1) * ((y - B.om) * (y - B.om * B.om)) = 0 := by grind
  rcases B.nzd _ _ h1 with h2 | h2
  · left; grind
  rcases B.nzd _ _ h2 with h3 | h3
  · right; left; grind
  · right; right; grind

theorem pow_cube (y : R) (k : Nat) : (y ^ k) ^ 3 = (y ^ (3 * k)) := by
  rw [← pw]; rw [Nat.mul_comm]

/-- Euler's criterion for `(2/q)₃`: `2^{4n}` is a power of `ω`, as `(2^{4n})³ = 2^{12 n} = 1` -/
theorem exists_e3 : ∃ e : Nat, B.om ^ e = (2 : R) ^ (4 * B.n) := by
  have h : (2 ^ (4 * B.n) : R) * 2 ^ (4 * B.n) * 2 ^ (4 * B.n) = 1 := by
    rw [← Semiring.pow_add, ← Semiring.pow_add, show 4 * B.n + 4 * B.n + 4 * B.n = 12 * B.n by omega]
    exact B.fer2
  rcases B.cube_roots _ h with h | h | h
  · exact ⟨0, by rw [Semiring.pow_zero, h]⟩
  · exact ⟨1, by rw [Semiring.pow_one, h]⟩
  · exact ⟨2, by rw [Semiring.pow_two, h]⟩

/-- `ζ = -β ω²`, a primitive 12th root of 1 -/
def zeta : R := -B.be * (B.om * B.om)

theorem zeta8 : B.zeta ^ 8 = B.om := by
  have h1 := B.be_sq; have h2 := B.om_rel; have h3 := B.om_cube
  unfold zeta
  simp only [Semiring.pow_succ, Semiring.pow_zero]
  grind

theorem zeta9 : B.zeta ^ 9 = -B.be := by
  have h1 := B.be_sq; have h2 := B.om_rel; have h3 := B.om_cube
  unfold zeta
  simp only [Semiring.pow_succ, Semiring.pow_zero]
  grind

theorem fourth_roots (u : R) (h : u * u * (u * u) = 1) : u = 1 ∨ u = -1 ∨ u = B.be ∨ u = -B.be := by
  have h1 : (u - 1) * ((u + 1) * ((u - B.be) * (u + B.be))) = 0 := by have := B.be_sq; grind
  rcases B.nzd _ _ h1 with h2 | h2
  · left; grind
  rcases B.nzd _ _ h2 with h3 | h3
  · right; left; grind
  rcases B.nzd _ _ h3 with h4 | h4
  · right; right; left; grind
  · right; right; right; grind

/-- Euler's criterion for `(2/𝔓₀)₁₂`: `2^n` is a power of `-β ω²`, as `(2^n)^{12} = 1` -/
theorem exists_j12 : ∃ j : Nat, B.zeta ^ j = (2 : R) ^ B.n := by
  have hx : ((2 : R) ^ B.n) ^ 12 = 1 := by rw [← pk]; exact B.fer2
  generalize (2 : R) ^ B.n = x at hx
  have h4 : (x ^ 4) ^ 3 = 1 := by rw [← pw]; exact hx
  have h3 : (x ^ 3) ^ 4 = 1 := by rw [← pw]; exact hx
  have hx13 : x = x ^ 4 * (x ^ 3) ^ 3 := by
    have : x ^ 4 * (x ^ 3) ^ 3 = x ^ 12 * x := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
    rw [this, hx]; grind
  have hz8 := B.zeta8
  have hz9 := B.zeta9
  have hbb := B.be_sq
  have hv : ∃ a : Nat, x ^ 4 = (B.zeta ^ 8) ^ a := by
    have h : x ^ 4 * x ^ 4 * x ^ 4 = 1 := by rw [← h4]; simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
    rcases B.cube_roots _ h with h | h | h
    · exact ⟨0, by rw [Semiring.pow_zero, h]⟩
    · exact ⟨1, by rw [Semiring.pow_one, hz8, h]⟩
    · exact ⟨2, by rw [Semiring.pow_two, hz8, h]⟩
  have hw : ∃ c : Nat, (x ^ 3) ^ 3 = (B.zeta ^ 9) ^ c := by
    have h : x ^ 3 * x ^ 3 * (x ^ 3 * x ^ 3) = 1 := by rw [← h3]; simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
    rcases B.fourth_roots _ h with h | h | h | h
    · exact ⟨0, by rw [Semiring.pow_zero, h]; simp only [Semiring.pow_succ, Semiring.pow_zero]; grind⟩
    · exact ⟨2, by rw [h, hz9]; simp only [Semiring.pow_succ, Semiring.pow_zero]; grind⟩
    · exact ⟨1, by rw [h, hz9]; simp only [Semiring.pow_succ, Semiring.pow_zero]; grind⟩
    · exact ⟨3, by rw [h, hz9]⟩
  obtain ⟨a, ha⟩ := hv
  obtain ⟨c, hc⟩ := hw
  refine ⟨8 * a + 9 * c, ?_⟩
  rw [Semiring.pow_add, pw, pw, ← ha, ← hc, ← hx13]

end BaseC

namespace BaseC

variable (B : BaseC R)

/-- `ι = ±β` -/
theorem iota_cases : B.iu = B.be ∨ B.iu = -B.be := by
  have h1 := B.iu_sq; have h2 := B.be_sq
  have : (B.iu - B.be) * (B.iu + B.be) = 0 := by grind
  rcases B.nzd _ _ this with h | h
  · left; grind
  · right; grind

/-- `Base R` from `BaseC R` and the exponents of the two Euler criteria -/
def toBase (j e : Nat) (hj : B.zeta ^ j = (2 : R) ^ B.n) (he : B.om ^ e = (2 : R) ^ (4 * B.n)) : Base R where
  n := B.n
  s := B.s
  t := B.t
  b := B.b
  iu := B.iu
  be := B.be
  om := B.om
  sg := B.sg
  Q := B.Q
  j12 := j
  e3 := e
  s_odd := B.s_odd
  t_even := B.t_even
  norm := B.norm
  om_rel := B.om_rel
  hb := B.hb
  hq := B.hq
  iu_sq := B.iu_sq
  be_sq := B.be_sq
  sg_rel := B.sg_rel
  hQ := B.hQ
  hE12 := hj
  hE3 := he
  fer2 := B.fer2
  eu3 := B.eu3
  ht6 := B.ht6
  n_pos := B.n_pos

/-- `(2^n)^6 = (-1)^n`: Euler's criterion for 2 and the second supplement -/
theorem two_six : ((2 : R) ^ B.n) ^ 6 = (-1 : R) ^ B.n := by
  refine two_pow_six Jacobi.model B.n (jac 2 (12 * B.n + 1)) rfl ?_
  rw [B.jac_euler_R 2, ← pk]
  have e : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
  rw [e]

theorem two_euler : ((jac 2 (12 * B.n + 1) : Int) : R) = ((2 : R) ^ B.n) ^ 6 := by
  rw [B.jac_euler_R 2, ← pk]
  have e : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
  rw [e]

/-- `(-√-3/q)₂` squares to 1: `(-b)² = -3` in `R` and `3^{6n} = 1` -/
theorem sq_sq : ((jac (-B.b) (12 * B.n + 1) : Int) : R) * ((jac (-B.b) (12 * B.n + 1) : Int) : R) = 1 := by
  rw [B.jac_euler_R, ← mpow]
  have h : ((-B.b : Int) : R) * ((-B.b : Int) : R) = (-1) * 3 := by
    rw [← B.hb]; have := B.om_rel; grind
  rw [h, mpow]
  have h6 := B.eu3
  have h7 : (-1 : R) ^ (6 * B.n) = 1 := by
    rw [neg_one_pow_R]; simp [show 6 * B.n % 2 = 0 by omega]
  rw [h6, h7]; grind

theorem w_eq : (((2 * B.s - B.t : Int)) : R) = (B.t : R) * (((-B.b : Int)) : R) := by
  have h := B.hq
  have hb := B.hb
  have h2 := B.om_rel
  simp only [Ring.intCast_sub, Ring.intCast_mul]
  grind

/-- `(w/p) = (-√-3/q)₂` -/
theorem sign_jac : ((jac (2 * B.s - B.t) (12 * B.n + 1) : Int) : R) = ((jac (-B.b) (12 * B.n + 1) : Int) : R) := by
  rw [B.jac_euler_R, B.jac_euler_R, B.w_eq, mpow, B.ht6]
  grind

end BaseC

namespace BaseC

variable (B : BaseC R)

/-- **(11) from the chain**, with the symbols `(w/p)` and `(-√-3/q)₂` as `jac` and the criteria proved -/
theorem law11_classical (j e : Nat) (hj : B.zeta ^ j = (2 : R) ^ B.n) (he : B.om ^ e = (2 : R) ^ (4 * B.n))
    (M T : R) (hcase : B.iu = B.be ∨ (B.iu = -B.be ∧ B.n % 2 = 0))
    (chain11 : (-B.iu * B.om) ^ j * B.Q ^ B.n * ((jac (-B.b) (12 * B.n + 1) : Int) : R) * (2 * B.sg * M) =
      (2 : R) ^ (3 * B.n) * B.om ^ e * ((jac (2 * B.s - B.t) (12 * B.n + 1) : Int) : R) * T) :
    2 * B.sg * M = ((3 : R) * (-B.iu)) ^ (3 * B.n) * T :=
  (B.toBase j e hj he).law11_core M T _ _ B.sq_sq B.sign_jac B.two_six hcase chain11

/-- **(12) from the chain**, with every symbol as `jac` and the criteria proved -/
theorem law12_classical (j e : Nat) (hj : B.zeta ^ j = (2 : R) ^ B.n) (he : B.om ^ e = (2 : R) ^ (4 * B.n))
    (M' T3 : R)
    (chain12 : B.om ^ (2 * e) * B.Q ^ B.n * ((jac (-B.b) (12 * B.n + 1) : Int) : R) * (2 : R) ^ (3 * B.n) *
        (2 * M') =
      ((jac (-2) (12 * B.n + 1) : Int) : R) * ((jac (2 * (2 * B.s - B.t)) (12 * B.n + 1) : Int) : R) * B.om ^ e * T3) :
    2 * M' = ((jac 2 (12 * B.n + 1) : Int) : R) * ((96 : R) * B.iu) ^ (3 * B.n) * T3 :=
  (B.toBase j e hj he).law12_core M' T3 _ _ _ _ B.sq_sq (B.jac_euler_R _) (B.jac_euler_R _) (B.jac_euler_R _)
    B.two_euler B.two_six chain12

/-- **(11) in the page's form** -/
theorem law11_page_classical (j e : Nat) (hj : B.zeta ^ j = (2 : R) ^ B.n) (he : B.om ^ e = (2 : R) ^ (4 * B.n))
    (M T : R) (hcase : B.iu = B.be ∨ (B.iu = -B.be ∧ B.n % 2 = 0))
    (chain11 : (-B.iu * B.om) ^ j * B.Q ^ B.n * ((jac (-B.b) (12 * B.n + 1) : Int) : R) * (2 * B.sg * M) =
      (2 : R) ^ (3 * B.n) * B.om ^ e * ((jac (2 * B.s - B.t) (12 * B.n + 1) : Int) : R) * T) :
    (B.n % 2 = 0 → 2 * B.sg * M = (-3 : R) ^ (((12 * B.n + 1) - 1) / 8) * ((16 * B.sg) ^ (3 * B.n) * T)) ∧
    (B.n % 2 = 1 → 2 * B.iu * M = (-3 : R) ^ (((12 * B.n + 1) - 5) / 8) * ((16 * B.sg) ^ (3 * B.n) * T)) :=
  (B.toBase j e hj he).law11_page M T (B.law11_classical j e hj he M T hcase chain11)

/-- **(12) in the page's form** -/
theorem law12_page_classical (j e : Nat) (hj : B.zeta ^ j = (2 : R) ^ B.n) (he : B.om ^ e = (2 : R) ^ (4 * B.n))
    (M' T3 : R)
    (chain12 : B.om ^ (2 * e) * B.Q ^ B.n * ((jac (-B.b) (12 * B.n + 1) : Int) : R) * (2 : R) ^ (3 * B.n) *
        (2 * M') =
      ((jac (-2) (12 * B.n + 1) : Int) : R) * ((jac (2 * (2 * B.s - B.t)) (12 * B.n + 1) : Int) : R) * B.om ^ e * T3) :
    2 * M' = ((jac 2 (12 * B.n + 1) : Int) : R) *
      ((2 * B.om + 1) ^ (3 * B.n) * ((32 * B.sg) ^ (3 * B.n) * T3)) :=
  (B.toBase j e hj he).law12_page M' T3 _ (B.law12_classical j e hj he M' T3 chain12)

end BaseC

/-! ## `p = 13` and `p = 73` -/

def modelC13 : BaseC (Fin 13) where
  n := 1
  s := 3
  t := 4
  b := 6
  iu := 5
  om := 3
  sg := 4
  Q := 6
  s_odd := by decide
  t_even := by decide
  norm := by decide
  n_pos := by decide
  prime := isPrime_of_bdd (by decide) (by decide)
  char := by decide
  nzd := by decide
  om_rel := by decide
  hb := by decide
  hq := by decide
  iu_sq := by decide
  sg_rel := by decide
  hQ := by decide

/-- `p = 73`, `ι = β = 27` -/
def modelC73 : BaseC (Fin 73) where
  n := 6
  s := -9
  t := -8
  b := 17
  iu := 27
  om := 64
  sg := 21
  Q := 37
  s_odd := by decide
  t_even := by decide
  norm := by decide
  n_pos := by decide
  prime := isPrime_of_bdd (by decide) (by decide)
  char := by decide
  nzd := by decide
  om_rel := by decide
  hb := by decide
  hq := by decide
  iu_sq := by decide
  sg_rel := by decide
  hQ := by decide

/-- `p = 73`, `ι = -β = 46` -/
def modelC73neg : BaseC (Fin 73) where
  n := 6
  s := -9
  t := -8
  b := 17
  iu := 46
  om := 64
  sg := 52
  Q := 36
  s_odd := by decide
  t_even := by decide
  norm := by decide
  n_pos := by decide
  prime := isPrime_of_bdd (by decide) (by decide)
  char := by decide
  nzd := by decide
  om_rel := by decide
  hb := by decide
  hq := by decide
  iu_sq := by decide
  sg_rel := by decide
  hQ := by decide

theorem modelC13_law11 : 2 * modelC13.sg * (12 : Fin 13) = ((3 : Fin 13) * (-modelC13.iu)) ^ (3 * modelC13.n) * 1 :=
  modelC13.law11_classical 11 1 (by decide) (by decide) 12 1 (Or.inl (by decide)) (by decide)

theorem modelC13_law12 : 2 * (7 : Fin 13) = ((jac 2 13 : Int) : Fin 13) * ((96 : Fin 13) * modelC13.iu) ^ (3 * modelC13.n) * 1 :=
  modelC13.law12_classical 11 1 (by decide) (by decide) 7 1 (by decide)

theorem modelC73_law11 : 2 * modelC73.sg * (40 : Fin 73) = ((3 : Fin 73) * (-modelC73.iu)) ^ (3 * modelC73.n) * 1 :=
  modelC73.law11_classical 8 1 (by decide) (by decide) 40 1 (Or.inl (by decide)) (by decide)

theorem modelC73neg_law11 :
    2 * modelC73neg.sg * (33 : Fin 73) = ((3 : Fin 73) * (-modelC73neg.iu)) ^ (3 * modelC73neg.n) * 1 :=
  modelC73neg.law11_classical 8 1 (by decide) (by decide) 33 1 (Or.inr ⟨by decide, by decide⟩) (by decide)

theorem modelC73_law12 : 2 * (37 : Fin 73) = ((jac 2 73 : Int) : Fin 73) * ((96 : Fin 73) * modelC73.iu) ^ (3 * modelC73.n) * 1 :=
  modelC73.law12_classical 8 1 (by decide) (by decide) 37 1 (by decide)

theorem modelC73neg_law12 :
    2 * (37 : Fin 73) = ((jac 2 73 : Int) : Fin 73) * ((96 : Fin 73) * modelC73neg.iu) ^ (3 * modelC73neg.n) * 1 :=
  modelC73neg.law12_classical 8 1 (by decide) (by decide) 37 1 (by decide)

end ThetaLaws.Congruent.Law1112

#print axioms ThetaLaws.Congruent.Law1112.isPrime_of_bdd
#print axioms ThetaLaws.Congruent.Law1112.BaseC.be
#print axioms ThetaLaws.Congruent.Law1112.BaseC.cast_of_dvd
#print axioms ThetaLaws.Congruent.Law1112.BaseC.prime_odd
#print axioms ThetaLaws.Congruent.Law1112.BaseC.pred_eq
#print axioms ThetaLaws.Congruent.Law1112.BaseC.half_eq
#print axioms ThetaLaws.Congruent.Law1112.BaseC.fer2
#print axioms ThetaLaws.Congruent.Law1112.isPrime_three
#print axioms ThetaLaws.Congruent.Law1112.leg_three
#print axioms ThetaLaws.Congruent.Law1112.BaseC.eu3
#print axioms ThetaLaws.Congruent.Law1112.BaseC.jac_euler_R
#print axioms ThetaLaws.Congruent.Law1112.BaseC.hprime
#print axioms ThetaLaws.Congruent.Law1112.BaseC.ht6
#print axioms ThetaLaws.Congruent.Law1112.BaseC.neg_one_pow_six
#print axioms ThetaLaws.Congruent.Law1112.BaseC.be_sq
#print axioms ThetaLaws.Congruent.Law1112.BaseC.om_cube
#print axioms ThetaLaws.Congruent.Law1112.BaseC.cube_roots
#print axioms ThetaLaws.Congruent.Law1112.BaseC.pow_cube
#print axioms ThetaLaws.Congruent.Law1112.BaseC.exists_e3
#print axioms ThetaLaws.Congruent.Law1112.BaseC.zeta
#print axioms ThetaLaws.Congruent.Law1112.BaseC.zeta8
#print axioms ThetaLaws.Congruent.Law1112.BaseC.zeta9
#print axioms ThetaLaws.Congruent.Law1112.BaseC.fourth_roots
#print axioms ThetaLaws.Congruent.Law1112.BaseC.exists_j12
#print axioms ThetaLaws.Congruent.Law1112.BaseC.iota_cases
#print axioms ThetaLaws.Congruent.Law1112.BaseC.toBase
#print axioms ThetaLaws.Congruent.Law1112.BaseC.two_six
#print axioms ThetaLaws.Congruent.Law1112.BaseC.two_euler
#print axioms ThetaLaws.Congruent.Law1112.BaseC.sq_sq
#print axioms ThetaLaws.Congruent.Law1112.BaseC.w_eq
#print axioms ThetaLaws.Congruent.Law1112.BaseC.sign_jac
#print axioms ThetaLaws.Congruent.Law1112.BaseC.law11_classical
#print axioms ThetaLaws.Congruent.Law1112.BaseC.law12_classical
#print axioms ThetaLaws.Congruent.Law1112.BaseC.law11_page_classical
#print axioms ThetaLaws.Congruent.Law1112.BaseC.law12_page_classical
#print axioms ThetaLaws.Congruent.Law1112.modelC13
#print axioms ThetaLaws.Congruent.Law1112.modelC73
#print axioms ThetaLaws.Congruent.Law1112.modelC73neg
#print axioms ThetaLaws.Congruent.Law1112.modelC13_law11
#print axioms ThetaLaws.Congruent.Law1112.modelC13_law12
#print axioms ThetaLaws.Congruent.Law1112.modelC73_law11
#print axioms ThetaLaws.Congruent.Law1112.modelC73neg_law11
#print axioms ThetaLaws.Congruent.Law1112.modelC73_law12
#print axioms ThetaLaws.Congruent.Law1112.modelC73neg_law12
