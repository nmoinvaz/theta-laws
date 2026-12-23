import ThetaLaws.AtkinLehner

/-!
# The pairing of (233) at `N = p`, and (220)

`proofs/atkin-lehner.md`, "The pairing of (233) and (220)". This file extends `ThetaLaws.AtkinLehner` (`pairing_matrix`,
`pairing_symbol`) with the step at `N = p` that gives (220).

Hypotheses, in the page's words:

* `Jacobi`: the laws of the Jacobi symbol, as in `AtkinLehner.lean`;
* `AL`: Theorem AL and the transformation law of `θ_Q` at `n = dp`, `m = d`, `τ`: `θ_Q(τ) = (d/p)((2pc - b)/dp) χ(Q) θ_{QA}(τ)`,
  with `μ/√m* = √-d/√d* = 1`; classes are any type `C` with `QA = mulA Q`, and values lie in any commutative ring `K`;
* `euler`: Euler's criterion `a^{(p-1)/2} ≡ (a/p) (mod p)`; `hq`, `hq4`: `(-d/p)_4 = q4 = ±1` with `q4 ≡ (-d)^{(p-1)/4}`;
* `piccolo`: `8 ∣ h(-dp)` exactly where `(-d/p)_4 = 1` (Piccolo, §3.3 (3.2), by class field theory);
* `hsplit`: `(-d/p) = 1`, and `b = d b₁`, `4pc = d b₁² + 1` (the point of conductor `dp`).

Proved:

* `sym_d_p`: `(d/p) = 1` at `p ≡ 1 (mod 4)`, from `(-d/p) = 1` and `(-1/p) = 1`.
* `pair_const`: `(d/p)((2pc - b)/dp) = (2/d)(b/p)`, by `pairing_symbol`: the constant `κ (√-d/𝔭)`.
* `quartic_eq`: `(-d/p)_4 = (b/p)` for `b² ≡ -d (mod p)`: `(-d)^{(p-1)/4} ≡ (b²)^{(p-1)/4} = b^{(p-1)/2}`.
* `pair_rel`: `θ_Q = ±θ_{QA}` inverts to `θ_{QA} = ±χ(Q) θ_Q`, as `(±χ)² = 1`.
* `eps_iff`: with Piccolo, `κ (-d/p)_4 = 1` exactly where `8 ∣ h(-dp)` at `d ≡ 7 (mod 8)` and `8 ∤ h(-dp)` at `d ≡ 3 (mod 8)`.
* `law220`: `θ_{QA}(τ) = ε χ(Q) θ_Q(τ)` with `ε = κ (-d/p)_4`, and the criterion on `h(-dp)`.
* `models220`, `class_model`: the numeric hypotheses at `(d, p) = (7, 29)` and `(11, 5)`, and a model of `AL` on `Z/4`.
* `mutant_kappa`, `mutant_chi`, `mutant_quartic`.

Not proved: Theorem AL, the transformation law, Piccolo's criterion, Euler's criterion and the Jacobi laws.
-/

namespace ThetaLaws.AtkinLehner

open ThetaLaws.Congruent Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

theorem dvd_pow_sub {m x y : Int} (h : m ∣ x - y) : ∀ k : Nat, m ∣ x ^ k - y ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := dvd_pow_sub h k
    have e : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + y ^ k * (x - y) := by
      rw [Int.pow_succ, Int.pow_succ]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_trans ih (Int.dvd_mul_left _ _)) (Int.dvd_trans h (Int.dvd_mul_left _ _))

theorem coprime_of_not_dvd {p : Nat} {b : Int} (hpr : ∀ g : Nat, g ∣ p → g = 1 ∨ g = p) (h : ¬ (p : Int) ∣ b) :
    Nat.Coprime b.natAbs p := by
  have h1 : Nat.gcd b.natAbs p ∣ p := Nat.gcd_dvd_right _ _
  rcases hpr _ h1 with e | e
  · exact e
  · exfalso; apply h
    have h2 : p ∣ b.natAbs := by rw [← e]; exact Nat.gcd_dvd_left _ _
    exact Int.ofNat_dvd_left.mpr h2

/-- `(d/p) = 1` where `p` splits in `ℚ(√-d)` and `p ≡ 1 (mod 4)`: `(-d/p) = (-1/p)(d/p)` -/
theorem sym_d_p (S : Jacobi) {d p : Nat} (hp : p % 4 = 1) (hsplit : S.J (-(d : Int)) p = 1) : S.J d p = 1 := by
  have hp2 : p % 2 = 1 := by omega
  have e : -(d : Int) = (-1) * (d : Int) := by omega
  rw [e, S.mul _ _ _ hp2, S.neg_one p hp2] at hsplit
  simpa [hp] using hsplit

/-- **The constant of the pairing at `N = p`.** `(d/p) ((2pc - b)/dp) = (2/d)(b/p) = κ (√-d/𝔭)`, with `(d/p) = 1`
from the splitting of `p`, and `(2pc - b)/(dp)` by `pairing_symbol` -/
theorem pair_const (S : Jacobi) {d p : Nat} {b b₁ c : Int} (hd : d % 8 = 7 ∨ d % 8 = 3) (hp : p % 4 = 1)
    (hb : b = d * b₁) (hK : 4 * (p * c) = d * (b₁ * b₁) + 1) (hsplit : S.J (-(d : Int)) p = 1) :
    S.J d p * S.J (2 * p * c - b) (d * p) = S.J 2 d * S.J b p := by
  rw [sym_d_p S hp hsplit, Int.one_mul]
  exact pairing_symbol S (by omega) hp hb hK

theorem sq_pow (b : Int) : ∀ k : Nat, (b * b) ^ k = b ^ (2 * k)
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, sq_pow b k, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; grind

/-- `(-d/p)_4 = (b/p)` with `b² ≡ -d (mod p)`: the quartic symbol `(-d)^{(p-1)/4} ≡ ±1` and Euler's criterion for `b`
(`(b²)^{(p-1)/4} = b^{(p-1)/2}`) -/
theorem quartic_eq (S : Jacobi) {p d : Nat} {b q4 : Int} (hp4 : p % 4 = 1) (hp1 : 1 < p) (hpr : ∀ g : Nat, g ∣ p → g = 1 ∨ g = p)
    (euler : ∀ a : Int, ¬ (p : Int) ∣ a → (p : Int) ∣ a ^ ((p - 1) / 2) - S.J a p)
    (hq : q4 = 1 ∨ q4 = -1) (hq4 : (p : Int) ∣ (-(d : Int)) ^ ((p - 1) / 4) - q4)
    (hb : (p : Int) ∣ b * b + d) (hpd : ¬ (p : Int) ∣ d) : q4 = S.J b p := by
  have hpb : ¬ (p : Int) ∣ b := by
    intro h
    apply hpd
    have h1 : (p : Int) ∣ b * b := Int.dvd_trans h (Int.dvd_mul_right b b)
    have h2 := Int.dvd_sub hb h1
    have e : b * b + (d : Int) - b * b = d := by omega
    rwa [e] at h2
  have hJ := S.sign b p (by omega) (coprime_of_not_dvd hpr hpb)
  have e1 := euler b hpb
  have e2 : (p : Int) ∣ (b * b) ^ ((p - 1) / 4) - (-(d : Int)) ^ ((p - 1) / 4) :=
    dvd_pow_sub (by have : b * b - -(d : Int) = b * b + d := by omega
                    rw [this]; exact hb) _
  have e3 : (b * b) ^ ((p - 1) / 4) = b ^ ((p - 1) / 2) := by
    rw [sq_pow, show 2 * ((p - 1) / 4) = (p - 1) / 2 by omega]
  rw [e3] at e2
  have e4 : (p : Int) ∣ q4 - S.J b p := by
    have h := Int.dvd_sub (Int.dvd_sub e1 e2) hq4
    have e : (b ^ ((p - 1) / 2) - S.J b p) - (b ^ ((p - 1) / 2) - (-(d : Int)) ^ ((p - 1) / 4)) -
        ((-(d : Int)) ^ ((p - 1) / 4) - q4) = q4 - S.J b p := by grind
    rwa [e] at h
  obtain ⟨t, ht⟩ := e4
  have hp5 : (5 : Int) ≤ p := by omega
  rcases hq with h1 | h1 <;> rcases hJ with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1, h2] at ht
    have : (p : Int) * t = 2 := by omega
    have : t ≠ 0 := by intro h; rw [h] at this; omega
    have : 1 ≤ t := by
      rcases Int.lt_or_gt_of_ne this with h | h
      · have := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (by omega : (0 : Int) ≤ p); omega
      · omega
    have := Int.mul_le_mul_of_nonneg_left this (by omega : (0 : Int) ≤ p); omega
  · exfalso
    rw [h1, h2] at ht
    have : (p : Int) * t = -2 := by omega
    have : t ≠ 0 := by intro h; rw [h] at this; omega
    rcases Int.lt_or_gt_of_ne this with h | h
    · have := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (by omega : (0 : Int) ≤ p); omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (by omega : (0 : Int) ≤ p); omega
  · rw [h1, h2]

/-- `θ_Q = ±θ_{QA}` with `±` and `χ(Q)` both `±1` inverts: `θ_{QA} = ±χ(Q) θ_Q` -/
theorem pair_rel {K : Type} [CommRing K] {s z : Int} (hs : s = 1 ∨ s = -1) (hz : z = 1 ∨ z = -1) {x y : K}
    (h : x = ((s * z : Int) : K) * y) : y = ((s * z : Int) : K) * x := by
  have h1 : (s * z) * (s * z) = 1 := by
    rcases hs with h | h <;> rcases hz with h' | h' <;> rw [h, h'] <;> decide
  have h2 : ((s * z : Int) : K) * ((s * z : Int) : K) = 1 := by
    have := congrArg (Int.cast (R := K)) h1; grind
  grind

/-- Piccolo's criterion turns `ε = κ (-d/p)_4` into (220): `ε = 1` exactly where `8 ∣ h(-dp)` at `d ≡ 7 (mod 8)` and
`8 ∤ h(-dp)` at `d ≡ 3 (mod 8)` -/
theorem eps_iff (S : Jacobi) {d h : Nat} {q4 : Int} (hd : d % 8 = 7 ∨ d % 8 = 3) (hq : q4 = 1 ∨ q4 = -1)
    (piccolo : 8 ∣ h ↔ q4 = 1) : S.J 2 d * q4 = 1 ↔ (d % 8 = 7 ∧ 8 ∣ h) ∨ (d % 8 = 3 ∧ ¬ 8 ∣ h) := by
  have hk7 : d % 8 = 7 → S.J 2 d = 1 := fun h => by rw [S.two d (by omega)]; simp [h]
  have hk3 : d % 8 = 3 → S.J 2 d = -1 := fun h => by rw [S.two d (by omega)]; simp [h]
  rcases hd with h7 | h3
  · rw [hk7 h7]
    constructor
    · intro h; exact Or.inl ⟨h7, piccolo.2 (by omega)⟩
    · rintro (⟨_, h8⟩ | ⟨h, _⟩)
      · have := piccolo.1 h8; omega
      · omega
  · rw [hk3 h3]
    constructor
    · intro h; right; exact ⟨h3, fun h8 => by have := piccolo.1 h8; omega⟩
    · rintro (⟨h, _⟩ | ⟨_, hn⟩)
      · omega
      · have : q4 ≠ 1 := fun h => hn (piccolo.2 h)
        omega

/-- **(220), the step at `N = p`.** At `n = dp`, `m = d`, Theorem AL and the transformation law give
`θ_Q(τ) = (d/p)((2pc - b)/dp) χ(Q) θ_{QA}(τ)` (`AL`, with `μ/√m* = 1` at `μ = √-d`). With `pair_const` the constant is
`κ (b/p)`, `b² ≡ -d (mod p)`; `quartic_eq` makes `(b/p) = (-d/p)_4`; and Piccolo's criterion (`piccolo`,
class field theory, §3.3 of arXiv 2106.04309) gives `ε = κ (-d/p)_4 = 1` exactly where `8 ∣ h(-dp)` at `d = 7` and
`8 ∤ h(-dp)` at `d` with 2 inert. -/
theorem law220 (S : Jacobi) {d p h : Nat} {b b₁ c q4 : Int} {K C : Type} [CommRing K]
    (θ : C → K) (mulA : C → C) (χ : C → Int)
    (hd : d % 8 = 7 ∨ d % 8 = 3) (hp : p % 4 = 1) (hp1 : 1 < p) (hpr : ∀ g : Nat, g ∣ p → g = 1 ∨ g = p)
    (hpd : ¬ (p : Int) ∣ d) (hb : b = d * b₁) (hK : 4 * (p * c) = d * (b₁ * b₁) + 1)
    (hsplit : S.J (-(d : Int)) p = 1) (hχ : ∀ Q, χ Q = 1 ∨ χ Q = -1)
    (AL : ∀ Q, θ Q = ((S.J d p * S.J (2 * p * c - b) (d * p) * χ Q : Int) : K) * θ (mulA Q))
    (euler : ∀ a : Int, ¬ (p : Int) ∣ a → (p : Int) ∣ a ^ ((p - 1) / 2) - S.J a p)
    (hq : q4 = 1 ∨ q4 = -1) (hq4 : (p : Int) ∣ (-(d : Int)) ^ ((p - 1) / 4) - q4)
    (piccolo : 8 ∣ h ↔ q4 = 1) :
    (∀ Q, θ (mulA Q) = ((S.J 2 d * q4 * χ Q : Int) : K) * θ Q) ∧ S.J b p = q4 ∧
      (S.J 2 d * q4 = 1 ↔ (d % 8 = 7 ∧ 8 ∣ h) ∨ (d % 8 = 3 ∧ ¬ 8 ∣ h)) := by
  have hb2 : (p : Int) ∣ b * b + d := ⟨4 * d * c, by subst hb; grind⟩
  have hqb : q4 = S.J b p := quartic_eq S hp hp1 hpr euler hq hq4 hb2 hpd
  have hs : S.J 2 d = 1 ∨ S.J 2 d = -1 := by
    rw [S.two d (by omega)]; split <;> simp
  have hJ : S.J b p = 1 ∨ S.J b p = -1 := by rw [← hqb]; exact hq
  have hs' : S.J 2 d * S.J b p = 1 ∨ S.J 2 d * S.J b p = -1 := by
    rcases hs with h | h <;> rcases hJ with h' | h' <;> rw [h, h'] <;> decide
  refine ⟨fun Q => ?_, hqb.symm, eps_iff S hd hq piccolo⟩
  have hc := pair_const S hd hp hb hK hsplit
  have AL' : ∀ Q, θ Q = ((S.J 2 d * S.J b p * χ Q : Int) : K) * θ (mulA Q) := fun Q => by
    have := AL Q; rwa [hc] at this
  have := pair_rel (K := K) hs' (hχ Q) (AL' Q)
  rw [← hqb] at this
  exact this

/-! ## Models

The hypotheses other than `Jacobi` and Euler's criterion hold together at `d = 7`, `p = 29` (`b = 189`, `b₁ = 27`,
`c = 44`, `h(-203) = 4`, `(-7)^7 ≡ -1`, so `(-7/29)_4 = -1`, `ε = -1`) and at `d = 11`, `p = 5` (`b = 33`, `b₁ = 3`,
`c = 5`, `h(-55) = 4`, `(-11)^1 ≡ -1`, so `ε = +1`), with `q4 = -1` and `8 ∤ h` in both. `class_model` has `AL`: four
classes `Z/4`, `A = 2`, `χ` the parity, and `θ` nonzero, for any constant `s` with `s² = 1`. -/

theorem prime_of_bdd {p : Nat} (h : ∀ g, g < p + 1 → g ∣ p → g = 1 ∨ g = p) (hp : 0 < p) :
    ∀ g : Nat, g ∣ p → g = 1 ∨ g = p := fun g hg => h g (by have := Nat.le_of_dvd hp hg; omega) hg

theorem models220 :
    ((7 : Nat) % 8 = 7 ∧ (29 : Nat) % 4 = 1 ∧ 1 < (29 : Nat) ∧ (∀ g : Nat, g ∣ 29 → g = 1 ∨ g = 29) ∧
      ¬ ((29 : Nat) : Int) ∣ ((7 : Nat) : Int) ∧ (189 : Int) = ((7 : Nat) : Int) * 27 ∧
      4 * (((29 : Nat) : Int) * 44) = ((7 : Nat) : Int) * (27 * 27) + 1 ∧
      ((29 : Nat) : Int) ∣ (-((7 : Nat) : Int)) ^ ((29 - 1) / 4) - (-1) ∧ (8 ∣ 4 ↔ (-1 : Int) = 1)) ∧
    ((11 : Nat) % 8 = 3 ∧ (5 : Nat) % 4 = 1 ∧ 1 < (5 : Nat) ∧ (∀ g : Nat, g ∣ 5 → g = 1 ∨ g = 5) ∧
      ¬ ((5 : Nat) : Int) ∣ ((11 : Nat) : Int) ∧ (33 : Int) = ((11 : Nat) : Int) * 3 ∧
      4 * (((5 : Nat) : Int) * 5) = ((11 : Nat) : Int) * (3 * 3) + 1 ∧
      ((5 : Nat) : Int) ∣ (-((11 : Nat) : Int)) ^ ((5 - 1) / 4) - (-1) ∧ (8 ∣ 4 ↔ (-1 : Int) = 1)) := by
  refine ⟨⟨by decide, by decide, by decide, prime_of_bdd (by decide) (by decide), by decide, by decide, by decide,
    by decide, by decide⟩, ⟨by decide, by decide, by decide, prime_of_bdd (by decide) (by decide), by decide,
    by decide, by decide, by decide, by decide⟩⟩

def clsθ (s : Int) : Fin 4 → Int := fun Q => if Q = 0 then 1 else if Q = 1 then 1 else if Q = 2 then s else -s
def clsA : Fin 4 → Fin 4 := fun Q => Q + 2
def clsχ : Fin 4 → Int := fun Q => if Q.val % 2 = 0 then 1 else -1

/-- a model of `AL`, and of its inversion, on the classes `Z/4` with `A = 2`, with `θ ≠ 0` and any `s = ±1` -/
theorem class_model (s : Int) (hs : s = 1 ∨ s = -1) :
    (∀ Q, clsχ Q = 1 ∨ clsχ Q = -1) ∧ (∀ Q, clsθ s Q = (s * clsχ Q) * clsθ s (clsA Q)) ∧
    (∀ Q, clsθ s (clsA Q) = (s * clsχ Q) * clsθ s Q) ∧ clsθ s 0 ≠ 0 := by
  rcases hs with rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide⟩

/-- without `κ`, the sign `ε = (-d/p)_4` is wrong at inert `d`: at `d = 11`, `p = 5`, `(−11/5)_4 = −1` and `8 ∤ 4`, but
`ε = +1`, as (220) says, only with the factor `κ = -1` -/
theorem mutant_kappa : ¬ ((-1 : Int) = 1 ↔ ((11 : Nat) % 8 = 7 ∧ 8 ∣ 4) ∨ ((11 : Nat) % 8 = 3 ∧ ¬ 8 ∣ 4)) := by decide

/-- without `χ(Q)`, the pairing fails: at `s = 1`, `θ(QA) ≠ s θ(Q)` at `Q = 1` -/
theorem mutant_chi (s : Int) (hs : s = 1 ∨ s = -1) : ∃ Q, clsθ s (clsA Q) ≠ s * clsθ s Q := by
  rcases hs with rfl | rfl <;> exact ⟨1, by decide⟩

/-- reading the quartic symbol at `d` for `-d` changes its sign at `d = 7`, `p = 29`: `7^7 ≡ +1`, not `-1`, mod 29 -/
theorem mutant_quartic : ¬ ((29 : Int) ∣ (7 : Int) ^ 7 - (-1)) := by decide

end ThetaLaws.AtkinLehner

#print axioms ThetaLaws.AtkinLehner.dvd_pow_sub
#print axioms ThetaLaws.AtkinLehner.coprime_of_not_dvd
#print axioms ThetaLaws.AtkinLehner.sym_d_p
#print axioms ThetaLaws.AtkinLehner.pair_const
#print axioms ThetaLaws.AtkinLehner.sq_pow
#print axioms ThetaLaws.AtkinLehner.quartic_eq
#print axioms ThetaLaws.AtkinLehner.pair_rel
#print axioms ThetaLaws.AtkinLehner.eps_iff
#print axioms ThetaLaws.AtkinLehner.law220
#print axioms ThetaLaws.AtkinLehner.prime_of_bdd
#print axioms ThetaLaws.AtkinLehner.models220
#print axioms ThetaLaws.AtkinLehner.class_model
#print axioms ThetaLaws.AtkinLehner.mutant_kappa
#print axioms ThetaLaws.AtkinLehner.mutant_chi
#print axioms ThetaLaws.AtkinLehner.mutant_quartic
