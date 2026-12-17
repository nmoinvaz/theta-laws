import ThetaLaws.Congruences.ModP

/-!
# (39), (40) and (46) at split `p`, from (29), (42) and (48)

`proofs/hexagonal-congruences.md` derives these congruences by exact algebra from three proved laws. This file
formalizes that algebra. The three laws are hypotheses:

* (48), for `E : y² = x³ + 1` and its twists by `-4`, `-8`, `8`, each with its own period
  ([weights-p-adic.md](../../../proofs/weights-p-adic.md), citing Hida–Tilouine and Betina–Hsieh);
* (29), the central values of the quadratic twists (twists-29.md, citing Waldspurger, via Purkait);
* (42), the values `X_χ(k)` as squares of Taylor coefficients (rvz-twists.md, citing Rodriguez Villegas–Zagier).

The real numbers `π`, `Ω`, `θ₄(√-3)`, `√2`, `√3`, `√p` and the `L`-values are elements of a field `R` of
characteristic 0, standing for `ℝ`. `x ≡ y (mod p)` is `CongP` of `ModP.lean`: `x - y` is `p` times a rational
with denominator prime to `p`. The conclusions of (40) and (46) are divisibilities between integers.

The derivation holds at every prime `p ≥ 5` where (48) holds for these curves. The proof page cites (48) at split
`p`, `p ≡ 1 (mod 3)`, so with that citation the theorems below give (39), (40) and (46) at split `p`; at inert `p`
they reduce them to (48) there, as the page says.
-/

namespace ThetaLaws.Congruences.Hexagonal

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {R : Type} [Field R] [IsCharP R 0]

/-! ## Field algebra with symbolic exponents -/

theorem pow_ne_zero' {a : R} (h : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [Semiring.pow_zero]; grind
  | n + 1 => by
    have := pow_ne_zero' h n
    rw [Semiring.pow_succ]; grind

theorem pow_mul_nat (a : R) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul_nat a m n, Semiring.pow_succ]

theorem inv_pow' (a : R) : ∀ n : Nat, a⁻¹ ^ n = (a ^ n)⁻¹
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Field.inv_one]
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, inv_pow' a n, Field.inv_mul]

theorem div_pow' (a b : R) (n : Nat) : (a / b) ^ n = a ^ n / b ^ n := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, CommSemiring.mul_pow, inv_pow']

/-- `r² = c` gives `r^{2t} = c^t` -/
theorem sq_pow {r c : R} (h : r * r = c) (t : Nat) : r ^ (2 * t) = c ^ t := by
  rw [pow_mul_nat, Semiring.pow_two, h]

/-! ## The setting -/

/-- `n!` -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `(n/3)`, the Legendre symbol mod 3 -/
def leg3 (n : Int) : Int := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- `(2p/3) = -(p/3)` -/
theorem leg3_two_mul (n : Int) : leg3 (2 * n) = -leg3 n := by
  unfold leg3
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h
  · have h2 : 2 * n % 3 = 0 := by omega
    simp [h, h2]
  · have h2 : 2 * n % 3 = 2 := by omega
    simp [h, h2]
  · have h2 : 2 * n % 3 = 1 := by omega
    simp [h, h2]

theorem leg3_cases {n : Int} (h : n % 3 ≠ 0) : leg3 n = 1 ∨ leg3 n = -1 := by
  unfold leg3
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h <;> simp [h]

/-- `(2/p)`, as `p mod 8` gives it -/
def leg2 (p : Nat) : Int := if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1

/-- The real numbers of the proof page, as elements of a field `R` of characteristic 0 (think `ℝ`), with the
relations between them that the page uses. -/
structure Reals (R : Type) [Field R] (p : Nat) where
  /-- `π` -/
  pi : R
  /-- `Ω`, the real period of `E : y² = x³ + 1` -/
  om : R
  /-- `θ₄(√-3)` -/
  th : R
  /-- `√(9 + 6√3)` -/
  sq : R
  /-- `√2` -/
  r2 : R
  /-- `√3` -/
  r3 : R
  /-- `√p` -/
  rp : R
  r2_sq : r2 * r2 = 2
  r3_sq : r3 * r3 = 3
  rp_sq : rp * rp = ((p : Int) : R)
  sq_ne : sq ≠ 0
  om_ne : om ≠ 0
  /-- `6πθ₄(√-3)²/√(9 + 6√3)` is the real period `Ω` of `y² = x³ + 1`: the note to (29) on hexagonal.md, and
  the Setting of twists-29.md, by Chowla–Selberg. -/
  om_eq : om * sq = 6 * pi * th * th

variable {p : Nat}

theorem Reals.r2_ne (S : Reals R p) : S.r2 ≠ 0 := by have := S.r2_sq; grind

theorem Reals.r3_ne (S : Reals R p) : S.r3 ≠ 0 := by have := S.r3_sq; grind

theorem Reals.rp_ne (S : Reals R p) (hp : IsPrime p) : S.rp ≠ 0 := by
  have h := S.rp_sq
  have h2 := hp.two_le
  intro h0
  rw [h0, Semiring.zero_mul] at h
  have : (p : Int) = 0 := intCast_inj (R := R) (by rw [← h]; grind)
  omega

/-- `X_χ(k) = (k-1)! (π/√3)^{k-1} s_χ^{2k-1} L(ψ^{2k-1} ⊗ χ, k) / Ω^{2k-1}`, as in (39), with
`s_χ = 1, √3, √2, √6` for `χ = 1, (-4/·), (8/·), (-8/·)` -/
def X (S : Reals R p) (k : Nat) (s L : R) : R :=
  (fact (k - 1) : R) * (S.pi / S.r3) ^ (k - 1) * s ^ (2 * k - 1) * L / S.om ^ (2 * k - 1)

/-- `V_{E', Ω'}(k) = (k-1)! π^{k-1} L(ψ_{E'}^{2k-1}, k) / Ω'^{2k-1}`, the left side of (48) -/
def V (S : Reals R p) (k : Nat) (om' L : R) : R :=
  (fact (k - 1) : R) * S.pi ^ (k - 1) * L / om' ^ (2 * k - 1)

/-! ## Periods -/

/-- (48) does not see a factor `c` prime to `p` in the period: the left side changes by `c^{-p}`, the right side
by `c^{-1}`, and `c^p ≡ c (mod p)`. The section Periods of the proof page. -/
theorem rescale (hp : IsPrime p) (S : Reals R p) {k : Nat} (hk : 2 * k - 1 = p) {c om' L Lt : R}
    (hc : PUnit p c) (hom' : om' ≠ 0) (hR : PInt p (S.rp * Lt / om'))
    (h : CongP p (V S k (c * om') L) (S.rp * Lt / (c * om'))) :
    CongP p (V S k om' L) (S.rp * Lt / om') := by
  have hc0 := hc.ne_zero
  have hcp := pow_ne_zero' hc0 p
  have hom := pow_ne_zero' hom' p
  have e1 : V S k (c * om') L = V S k om' L / c ^ p := by
    unfold V
    rw [hk, CommSemiring.mul_pow]
    grind
  have e2 : S.rp * Lt / (c * om') = (S.rp * Lt / om') / c := by grind
  rw [e1, e2] at h
  have h1 := CongP.mul_left hp (hc.pow hp p).pint h
  have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
  have e3 : c ^ p * (V S k om' L / c ^ p) = V S k om' L := by grind
  have e4 : c ^ p * ((S.rp * Lt / om') / c) = c ^ (p - 1) * (S.rp * Lt / om') := by
    have : c ^ p = c ^ (p - 1) * c := by rw [← Semiring.pow_succ, ← hp1]
    rw [this]; grind
  rw [e3, e4] at h1
  have h2 := CongP.mul_right hp hR (CongP.fermat_one hp hc)
  rw [Semiring.one_mul] at h2
  exact h1.trans hp h2

/-- At `p ≡ 1 (mod 4)`, `k = 2t + 1`: `X_χ(p) = 3^{-t} V_{E', Ω/s_χ}(k)`. With `s_χ = 1, √3, √6` this is the
step `X_1 = 3^{-t} V_{E, Ω}`, `X_{-4} = 3^{-t} V_{E^{(-4)}, Ω/√3}`, `X_{-8} = 3^{-t} V_{E^{(-8)}, Ω/√6}`. -/
theorem X_eq_V (S : Reals R p) (t : Nat) {s : R} (hs : s ≠ 0) (L : R) :
    X S (2 * t + 1) s L = V S (2 * t + 1) (S.om / s) L / 3 ^ t := by
  unfold X V
  have e1 : 2 * t + 1 - 1 = 2 * t := by omega
  have e2 : 2 * (2 * t + 1) - 1 = 4 * t + 1 := by omega
  rw [e1, e2, div_pow', div_pow', sq_pow S.r3_sq]
  have h3 : (3 : R) ^ t ≠ 0 := pow_ne_zero' (by grind) t
  have hom := pow_ne_zero' S.om_ne (4 * t + 1)
  have hs' := pow_ne_zero' hs (4 * t + 1)
  grind

/-- At `p ≡ 3 (mod 4)`, `k = 2m + 2`: `X_8(p) = 3^{-(3p-1)/4} V_{E^{(8)}, Ω/√6}(k)`, with `(3p - 1)/4 = 3m + 2` -/
theorem X8_eq_V (S : Reals R p) (m : Nat) (L : R) :
    X S (2 * m + 2) S.r2 L = V S (2 * m + 2) (S.om / (S.r2 * S.r3)) L / 3 ^ (3 * m + 2) := by
  unfold X V
  have e1 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  have e2 : 2 * (2 * m + 2) - 1 = 4 * m + 3 := by omega
  rw [e1, e2, div_pow', div_pow', CommSemiring.mul_pow]
  -- `√3^{2m+1} √3^{4m+3} = 3^{3m+2}`
  have e3 : S.r3 ^ (2 * m + 1) * S.r3 ^ (4 * m + 3) = 3 ^ (3 * m + 2) := by
    rw [← Semiring.pow_add, show 2 * m + 1 + (4 * m + 3) = 2 * (3 * m + 2) by omega, sq_pow S.r3_sq]
  have h2 := pow_ne_zero' S.r2_ne (4 * m + 3)
  have h3 := pow_ne_zero' S.r3_ne (4 * m + 3)
  have h3' := pow_ne_zero' S.r3_ne (2 * m + 1)
  have hom := pow_ne_zero' S.om_ne (4 * m + 3)
  have h33 : (3 : R) ^ (3 * m + 2) ≠ 0 := pow_ne_zero' (by grind) _
  rw [← e3]
  grind

/-! ## (29) at `d = p`, `-p`, `-2p` -/

theorem div_eq_div_of_mul {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) : a / b = c / d := by
  grind

/-- the first line of (29) at `d = p`, written as `√p L(E^{(p)}, 1)/Ω = c₂ (J - 2K)²/(4(3 - (p/3)))` -/
theorem rhs29_p (hp : IsPrime p) (S : Reals R p) {l c2 J K Lp : R} (hl : 3 - l ≠ 0)
    (h29 : Lp = 3 * S.pi * S.th * S.th / (2 * S.sq) * (c2 * (J - 2 * K) ^ 2) / ((3 - l) * S.rp)) :
    S.rp * Lp / S.om = c2 * (J - 2 * K) ^ 2 / (4 * (3 - l)) := by
  have := S.om_eq; have := S.sq_ne; have := S.om_ne; have := S.rp_ne hp
  subst h29
  grind

/-- the second line of (29) at `d = -p`, as `√p L(E^{(-p)}, 1)/(Ω/√3) = (I - J)²/(4(3 - (p/3)))` -/
theorem rhs29_mp (hp : IsPrime p) (S : Reals R p) {l I J Lmp : R} (hl : 3 - l ≠ 0)
    (h29 : Lmp = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * (I - J) ^ 2 / ((3 - l) * S.rp)) :
    S.rp * Lmp / (S.om / S.r3) = (I - J) ^ 2 / (4 * (3 - l)) := by
  have := S.om_eq; have := S.sq_ne; have := S.om_ne; have := S.rp_ne hp; have := S.r3_ne
  have := S.r3_sq
  have h2s : 2 * S.sq ≠ 0 := by grind
  have hlr : (3 - l) * S.rp ≠ 0 := by grind
  have h : Lmp * (2 * S.sq * ((3 - l) * S.rp)) = S.r3 * S.pi * S.th * S.th * (I - J) ^ 2 := by
    rw [h29]; grind
  rw [Field.div_div_right]
  apply div_eq_div_of_mul S.om_ne (by grind)
  grind

/-- the second line of (29) at `d = -2p`, with `√(2p) = √2 √p`, as
`√p L(E^{(-2p)}, 1)/(Ω/√6) = (I(2p) - J(2p))²/(4(3 - (2p/3)))` -/
theorem rhs29_m2p (hp : IsPrime p) (S : Reals R p) {l I J Lm2p : R} (hl : 3 - l ≠ 0)
    (h29 : Lm2p = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * (I - J) ^ 2 / ((3 - l) * (S.r2 * S.rp))) :
    S.rp * Lm2p / (S.om / (S.r2 * S.r3)) = (I - J) ^ 2 / (4 * (3 - l)) := by
  have := S.om_eq; have := S.sq_ne; have := S.om_ne; have := S.rp_ne hp; have := S.r3_ne
  have := S.r2_ne; have := S.r3_sq
  have h2s : 2 * S.sq ≠ 0 := by grind
  have hrr : S.r2 * S.rp ≠ 0 := by grind
  have hlr : (3 - l) * (S.r2 * S.rp) ≠ 0 := by grind
  have h : Lm2p * (2 * S.sq * ((3 - l) * (S.r2 * S.rp))) = S.r3 * S.pi * S.th * S.th * (I - J) ^ 2 := by
    rw [h29]; grind
  rw [Field.div_div_right]
  apply div_eq_div_of_mul S.om_ne (by grind)
  grind

/-! ## `p`-units -/

theorem punit_small (hp : IsPrime p) (hp5 : 5 ≤ p) {n : Int} (h0 : 0 < n) (h4 : n ≤ 4) : PUnit p (n : R) :=
  PUnit.int hp (not_dvd_small hp5 h0 h4)

theorem punit_three_pow (hp : IsPrime p) (hp5 : 5 ≤ p) (t : Nat) : PUnit p ((3 : R) ^ t) := by
  have := (punit_small (R := R) hp hp5 (n := 3) (by decide) (by decide)).pow hp t
  have e : ((3 : Int) : R) = 3 := by grind
  rwa [e] at this

/-- `3 - (n/3)` is 2 or 4 -/
theorem punit_three_sub (hp : IsPrime p) (hp5 : 5 ≤ p) {n : Int} (hn : n % 3 ≠ 0) :
    PUnit p (3 - (leg3 n : R)) := by
  rcases leg3_cases hn with h | h
  · have := punit_small (R := R) hp hp5 (n := 2) (by decide) (by decide)
    rw [h]; have e : ((2 : Int) : R) = 3 - ((1 : Int) : R) := by grind
    rwa [e] at this
  · have := punit_small (R := R) hp hp5 (n := 4) (by decide) (by decide)
    rw [h]; have e : ((4 : Int) : R) = 3 - ((-1 : Int) : R) := by grind
    rwa [e] at this

theorem punit_four_three_sub (hp : IsPrime p) (hp5 : 5 ≤ p) {n : Int} (hn : n % 3 ≠ 0) :
    PUnit p (4 * (3 - (leg3 n : R))) := by
  have h4 := punit_small (R := R) hp hp5 (n := 4) (by decide) (by decide)
  have e : ((4 : Int) : R) = 4 := by grind
  rw [e] at h4
  exact h4.mul hp (punit_three_sub hp hp5 hn)

theorem pint_div {x u : R} (hp : IsPrime p) (hx : PInt p x) (hu : PUnit p u) : PInt p (x / u) := by
  rw [Field.div_eq_mul_inv]; exact hx.mul hp hu.inv.pint

theorem three_ne_dvd (hp5 : 5 ≤ p) (hp : IsPrime p) : (p : Int) % 3 ≠ 0 := by
  intro h
  have h3 : (3 : Nat) ∣ p := by omega
  rcases hp.2 3 h3 with h | h <;> omega

/-! ## (39) -/

/-- (39), `X_1`: at `p = 4t + 1`, `X_1(p) ≡ 3^{-t} c₂ (J(p) - 2K(p))²/(4(3 - (p/3))) (mod p)`.

Hypotheses: (48) for `E` with `Ω = Ω⁺` ([HT], [BH]), and the first line of (29) at `d = p`. -/
theorem law39_X1 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (t : Nat) (_hpt : p = 4 * t + 1)
    (c2 J K : Int) (Lpsi Lp : R)
    (hidaTilouine_betinaHsieh_48 : CongP p (V S (2 * t + 1) S.om Lpsi) (S.rp * Lp / S.om))
    (waldspurger_purkait_29 : Lp = 3 * S.pi * S.th * S.th / (2 * S.sq) * ((c2 : R) * ((J : R) - 2 * K) ^ 2) /
      ((3 - (leg3 p : R)) * S.rp)) :
    CongP p (X S (2 * t + 1) 1 Lpsi)
      ((c2 : R) * ((J : R) - 2 * K) ^ 2 / (3 ^ t * (4 * (3 - (leg3 p : R))))) := by
  have hl := punit_three_sub (R := R) hp hp5 (three_ne_dvd hp5 hp)
  have hl4 := punit_four_three_sub (R := R) hp hp5 (three_ne_dvd hp5 hp)
  have h3 := punit_three_pow (R := R) hp hp5 t
  have hR := rhs29_p hp S hl.ne_zero waldspurger_purkait_29
  have e : X S (2 * t + 1) 1 Lpsi = V S (2 * t + 1) S.om Lpsi / 3 ^ t := by
    rw [X_eq_V S t (by grind) Lpsi]; congr 2; grind
  rw [e]
  have h := CongP.mul_left hp h3.inv.pint hidaTilouine_betinaHsieh_48
  rw [hR] at h
  have h30 := h3.ne_zero; have h40 := hl4.ne_zero
  have e1 : ((3 : R) ^ t)⁻¹ * V S (2 * t + 1) S.om Lpsi = V S (2 * t + 1) S.om Lpsi / 3 ^ t := by grind
  have e2 : ((3 : R) ^ t)⁻¹ * ((c2 : R) * ((J : R) - 2 * K) ^ 2 / (4 * (3 - (leg3 p : R)))) =
      (c2 : R) * ((J : R) - 2 * K) ^ 2 / (3 ^ t * (4 * (3 - (leg3 p : R)))) := by grind
  rwa [e1, e2] at h

/-- (39), `X_{-4}`: at `p = 4t + 1`, `X_{-4}(p) ≡ 3^{-t} (I(p) - J(p))²/(4(3 - (p/3))) (mod p)`.

Hypotheses: (48) for `E^{(-4)}` with its `Ω⁺ = c Ω/√3`, `c` a `p`-unit (PARI gives `c = 1`), and the second line
of (29) at `d = -p`. `E^{(-4)}` twisted by `p` is `E^{(-4p)} ≅ E^{(-p)}`. -/
theorem law39_Xm4 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (t : Nat) (hpt : p = 4 * t + 1)
    (I J : Int) (Lpsi Lmp c : R) (birch_maninDrinfeld_period : PUnit p c)
    (hidaTilouine_betinaHsieh_48 :
      CongP p (V S (2 * t + 1) (c * (S.om / S.r3)) Lpsi) (S.rp * Lmp / (c * (S.om / S.r3))))
    (waldspurger_purkait_29 : Lmp = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I : R) - J) ^ 2 /
      ((3 - (leg3 p : R)) * S.rp)) :
    CongP p (X S (2 * t + 1) S.r3 Lpsi) (((I : R) - J) ^ 2 / (3 ^ t * (4 * (3 - (leg3 p : R))))) := by
  have hl := punit_three_sub (R := R) hp hp5 (three_ne_dvd hp5 hp)
  have hl4 := punit_four_three_sub (R := R) hp hp5 (three_ne_dvd hp5 hp)
  have h3 := punit_three_pow (R := R) hp hp5 t
  have hR := rhs29_mp hp S hl.ne_zero waldspurger_purkait_29
  have hom' : S.om / S.r3 ≠ 0 := by have := S.om_ne; have := S.r3_ne; grind
  have hRi : PInt p (S.rp * Lmp / (S.om / S.r3)) := by
    rw [hR]
    have : PInt p ((((I - J) ^ 2 : Int)) : R) := PInt.int hp _
    have e : ((((I - J) ^ 2 : Int)) : R) = ((I : R) - J) ^ 2 := by grind
    rw [e] at this
    exact pint_div hp this hl4
  have h48 := rescale hp S (by omega) birch_maninDrinfeld_period hom' hRi hidaTilouine_betinaHsieh_48
  rw [X_eq_V S t S.r3_ne Lpsi]
  have h := CongP.mul_left hp h3.inv.pint h48
  rw [hR] at h
  have h30 := h3.ne_zero; have h40 := hl4.ne_zero
  have e1 : ((3 : R) ^ t)⁻¹ * V S (2 * t + 1) (S.om / S.r3) Lpsi =
      V S (2 * t + 1) (S.om / S.r3) Lpsi / 3 ^ t := by grind
  have e2 : ((3 : R) ^ t)⁻¹ * (((I : R) - J) ^ 2 / (4 * (3 - (leg3 p : R)))) =
      ((I : R) - J) ^ 2 / (3 ^ t * (4 * (3 - (leg3 p : R)))) := by grind
  rwa [e1, e2] at h

/-- (39), `X_{-8}`: at `p = 4t + 1`, `X_{-8}(p) ≡ 3^{-t} (I(2p) - J(2p))²/(4(3 - (2p/3))) (mod p)`.

Hypotheses: (48) for `E^{(-8)}` with its `Ω⁺ = c Ω/√6` (PARI gives `c = 1`), and the second line of (29) at
`d = -2p`. `E^{(-8)}` twisted by `p` is `E^{(-8p)} ≅ E^{(-2p)}`. -/
theorem law39_Xm8 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (t : Nat) (hpt : p = 4 * t + 1)
    (I2 J2 : Int) (Lpsi Lm2p c : R) (birch_maninDrinfeld_period : PUnit p c)
    (hidaTilouine_betinaHsieh_48 : CongP p (V S (2 * t + 1) (c * (S.om / (S.r2 * S.r3))) Lpsi)
      (S.rp * Lm2p / (c * (S.om / (S.r2 * S.r3)))))
    (waldspurger_purkait_29 : Lm2p = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I2 : R) - J2) ^ 2 /
      ((3 - (leg3 (2 * p) : R)) * (S.r2 * S.rp))) :
    CongP p (X S (2 * t + 1) (S.r2 * S.r3) Lpsi)
      (((I2 : R) - J2) ^ 2 / (3 ^ t * (4 * (3 - (leg3 (2 * p) : R))))) := by
  have hn : (2 * (p : Int)) % 3 ≠ 0 := by have := three_ne_dvd hp5 hp; omega
  have hl := punit_three_sub (R := R) hp hp5 hn
  have hl4 := punit_four_three_sub (R := R) hp hp5 hn
  have h3 := punit_three_pow (R := R) hp hp5 t
  have hR := rhs29_m2p hp S hl.ne_zero waldspurger_purkait_29
  have hs : S.r2 * S.r3 ≠ 0 := by have := S.r2_ne; have := S.r3_ne; grind
  have hom' : S.om / (S.r2 * S.r3) ≠ 0 := by have := S.om_ne; grind
  have hRi : PInt p (S.rp * Lm2p / (S.om / (S.r2 * S.r3))) := by
    rw [hR]
    have : PInt p ((((I2 - J2) ^ 2 : Int)) : R) := PInt.int hp _
    have e : ((((I2 - J2) ^ 2 : Int)) : R) = ((I2 : R) - J2) ^ 2 := by grind
    rw [e] at this
    exact pint_div hp this hl4
  have h48 := rescale hp S (by omega) birch_maninDrinfeld_period hom' hRi hidaTilouine_betinaHsieh_48
  rw [X_eq_V S t hs Lpsi]
  have h := CongP.mul_left hp h3.inv.pint h48
  rw [hR] at h
  have h30 := h3.ne_zero; have h40 := hl4.ne_zero
  have e1 : ((3 : R) ^ t)⁻¹ * V S (2 * t + 1) (S.om / (S.r2 * S.r3)) Lpsi =
      V S (2 * t + 1) (S.om / (S.r2 * S.r3)) Lpsi / 3 ^ t := by grind
  have e2 : ((3 : R) ^ t)⁻¹ * (((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))) =
      ((I2 : R) - J2) ^ 2 / (3 ^ t * (4 * (3 - (leg3 (2 * p) : R)))) := by grind
  rwa [e1, e2] at h

/-- (39), `X_8`: at `p = 4m + 3`, `X_8(p) ≡ 3^{(p-3)/4} (I(2p) - J(2p))²/(4(3 - (2p/3))) (mod p)`.

Hypotheses: (48) for `E^{(8)}` with its `Ω⁻ = c Ω/√6` (PARI gives `c = 1` or `1/2`, as `Ω⁻` is taken as `2 Im ω₂`
or `Im ω₂`), and the second line of (29) at `d = -2p`. `E^{(8)}` twisted by `p* = -p` is `E^{(-8p)} ≅ E^{(-2p)}`.
The step `3^{-(3p-1)/4} ≡ 3^{(p-3)/4}` is Fermat's little theorem, proved in `Prime.lean`. -/
theorem law39_X8 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (m : Nat) (hpm : p = 4 * m + 3)
    (I2 J2 : Int) (Lpsi Lm2p c : R) (birch_maninDrinfeld_period : PUnit p c)
    (hidaTilouine_betinaHsieh_48 : CongP p (V S (2 * m + 2) (c * (S.om / (S.r2 * S.r3))) Lpsi)
      (S.rp * Lm2p / (c * (S.om / (S.r2 * S.r3)))))
    (waldspurger_purkait_29 : Lm2p = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I2 : R) - J2) ^ 2 /
      ((3 - (leg3 (2 * p) : R)) * (S.r2 * S.rp))) :
    CongP p (X S (2 * m + 2) S.r2 Lpsi)
      (3 ^ m * ((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))) := by
  have hn : (2 * (p : Int)) % 3 ≠ 0 := by have := three_ne_dvd hp5 hp; omega
  have hl := punit_three_sub (R := R) hp hp5 hn
  have hl4 := punit_four_three_sub (R := R) hp hp5 hn
  have h3 := punit_three_pow (R := R) hp hp5 (3 * m + 2)
  have hR := rhs29_m2p hp S hl.ne_zero waldspurger_purkait_29
  have hs : S.r2 * S.r3 ≠ 0 := by have := S.r2_ne; have := S.r3_ne; grind
  have hom' : S.om / (S.r2 * S.r3) ≠ 0 := by have := S.om_ne; grind
  have hRi : PInt p (S.rp * Lm2p / (S.om / (S.r2 * S.r3))) := by
    rw [hR]
    have : PInt p ((((I2 - J2) ^ 2 : Int)) : R) := PInt.int hp _
    have e : ((((I2 - J2) ^ 2 : Int)) : R) = ((I2 : R) - J2) ^ 2 := by grind
    rw [e] at this
    exact pint_div hp this hl4
  have h48 := rescale hp S (by omega) birch_maninDrinfeld_period hom' hRi hidaTilouine_betinaHsieh_48
  rw [X8_eq_V S m Lpsi]
  have h := CongP.mul_left hp h3.inv.pint h48
  rw [hR] at h
  -- `3^{-(3m+2)} ≡ 3^m`, as `3^{3m+2} 3^m = 3^{p-1} ≡ 1`
  have hf := CongP.fermat_one hp (punit_three_pow (R := R) hp hp5 1)
  rw [Semiring.pow_one] at hf
  have hpm1 : p - 1 = (3 * m + 2) + m := by omega
  rw [hpm1, Semiring.pow_add] at hf
  have hRi' : PInt p (((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))) := by rw [← hR]; exact hRi
  have h' := CongP.mul_right hp hRi' (CongP.mul_left hp h3.inv.pint hf)
  have h30 := h3.ne_zero; have h40 := hl4.ne_zero
  have e1 : ((3 : R) ^ (3 * m + 2))⁻¹ * V S (2 * m + 2) (S.om / (S.r2 * S.r3)) Lpsi =
      V S (2 * m + 2) (S.om / (S.r2 * S.r3)) Lpsi / 3 ^ (3 * m + 2) := by grind
  have e2 : ((3 : R) ^ (3 * m + 2))⁻¹ * (3 ^ (3 * m + 2) * 3 ^ m) *
      (((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))) =
      3 ^ m * ((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R))) := by grind
  have e3 : ((3 : R) ^ (3 * m + 2))⁻¹ * 1 * (((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))) =
      ((3 : R) ^ (3 * m + 2))⁻¹ * (((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))) := by grind
  rw [e2, e3] at h'
  rw [e1] at h
  exact h.trans hp h'.symm

/-! ## (40), first line -/

/-- (40), first line: at `p = 4m + 3`, `(I(2p) - J(2p))² ≡ 6 (3 - (2p/3)) (3/4)^m u(m)² (mod p)`, stated as
`p ∣ 4^m (I(2p) - J(2p))² - 6 (3 - (2p/3)) 3^m u(m)²`.

Hypotheses: (39) for `X_8`, which `law39_X8` derives from (48) and (29), and the line of `X_8` in (42),
`X_8(2m + 2) = u(m)²/(6 · 36^m)` (rvz-twists.md, citing Rodriguez Villegas–Zagier). -/
theorem law40 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (m : Nat) (hpm : p = 4 * m + 3)
    (I2 J2 u : Int) (Lpsi : R)
    (law39 : CongP p (X S (2 * m + 2) S.r2 Lpsi)
      (3 ^ m * ((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))))
    (rodriguezVillegasZagier_42 : X S (2 * m + 2) S.r2 Lpsi = (u : R) ^ 2 / (6 * 36 ^ m)) :
    (p : Int) ∣ 4 ^ m * (I2 - J2) ^ 2 - 6 * (3 - leg3 (2 * p)) * 3 ^ m * u ^ 2 := by
  have hn : (2 * (p : Int)) % 3 ≠ 0 := by have := three_ne_dvd hp5 hp; omega
  have hl4 := punit_four_three_sub (R := R) hp hp5 hn
  rw [rodriguezVillegasZagier_42] at law39
  -- multiply by `4(3 - (2p/3)) · 6 · 36^m · 3^{m+2}` and use `3^{4m+2} ≡ 1`
  have h1 := CongP.mul_left hp (PInt.int (R := R) hp (4 * (3 - leg3 (2 * p)) * 6 * 36 ^ m * 3 ^ (m + 2)))
    law39
  have h40 := hl4.ne_zero
  have h36 : (6 : R) * 36 ^ m ≠ 0 := by have := pow_ne_zero' (show (36 : R) ≠ 0 by grind) m; grind
  have e1 : (((4 * (3 - leg3 (2 * p)) * 6 * 36 ^ m * 3 ^ (m + 2) : Int)) : R) * ((u : R) ^ 2 / (6 * 36 ^ m)) =
      ((4 * (3 - leg3 (2 * p)) * 3 ^ (m + 2) * u ^ 2 : Int) : R) := by grind
  have e36 : (36 : R) ^ m = 4 ^ m * 3 ^ (2 * m) := by
    rw [pow_mul_nat, ← CommSemiring.mul_pow]; congr 1; grind
  have e2 : (((4 * (3 - leg3 (2 * p)) * 6 * 36 ^ m * 3 ^ (m + 2) : Int)) : R) *
      (3 ^ m * ((I2 : R) - J2) ^ 2 / (4 * (3 - (leg3 (2 * p) : R)))) =
      (6 * 4 ^ m * (I2 - J2) ^ 2 : Int) * (3 : R) ^ (4 * m + 2) := by
    have : (3 : R) ^ (4 * m + 2) = 3 ^ (2 * m) * 3 ^ (m + 2) * 3 ^ m := by
      rw [← Semiring.pow_add, ← Semiring.pow_add]; congr 1; omega
    rw [this]
    have c1 : (((4 * (3 - leg3 (2 * p)) * 6 * 36 ^ m * 3 ^ (m + 2) : Int)) : R) =
        4 * (3 - (leg3 (2 * p) : R)) * 6 * 36 ^ m * 3 ^ (m + 2) := by grind
    rw [c1, e36]
    grind
  rw [e1, e2] at h1
  -- `3^{4m+2} = 3^{p-1} ≡ 1`
  have hf := CongP.fermat_one hp (punit_three_pow (R := R) hp hp5 1)
  rw [Semiring.pow_one, show p - 1 = 4 * m + 2 by omega] at hf
  have h2 := CongP.mul_left hp (PInt.int (R := R) hp (6 * 4 ^ m * (I2 - J2) ^ 2)) hf
  rw [Semiring.mul_one] at h2
  have h3 := h1.trans hp h2
  -- divide by 6
  have h6 : PUnit p ((6 : Int) : R) := by
    have a := punit_small (R := R) hp hp5 (n := 2) (by decide) (by decide)
    have b := punit_small (R := R) hp hp5 (n := 3) (by decide) (by decide)
    have := a.mul hp b
    have e : ((2 : Int) : R) * ((3 : Int) : R) = ((6 : Int) : R) := by grind
    rwa [e] at this
  apply (congP_int (R := R) hp).1
  apply CongP.cancel hp h6
  apply CongP.symm
  have e3 : (((4 * (3 - leg3 (2 * p)) * 3 ^ (m + 2) * u ^ 2 : Int)) : R) =
      ((6 : Int) : R) * (((6 * (3 - leg3 (2 * p)) * 3 ^ m * u ^ 2 : Int)) : R) := by
    rw [Semiring.pow_add]; grind
  have e4 : (((6 * 4 ^ m * (I2 - J2) ^ 2 : Int)) : R) = ((6 : Int) : R) * (((4 ^ m * (I2 - J2) ^ 2 : Int)) : R) := by
    grind
  rw [e3, e4] at h3
  exact h3

/-! ## (46), the first two lines squared -/

/-- (46), the first line squared: at `p = 4m + 1`, `(I(p) - J(p))² ≡ 2 (3 - (p/3)) (2/p) 3^m v(m)² (mod p)`.

Hypotheses: (39) for `X_{-4}`, which `law39_Xm4` derives; the line of `X_{-4}` in (42),
`X_{-4}(2m + 1) = v(m)²/(2 · 4^m)` (Rodriguez Villegas–Zagier); and `4^m = 2^{(p-1)/2} ≡ (2/p)`, Euler's
criterion with the supplement for 2 ([IR], Ch. 5, Prop. 5.1.2 and §2 Thm. 1). -/
theorem law46_sq1 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (m : Nat) (_hpm : p = 4 * m + 1)
    (I J v : Int) (Lpsi : R)
    (law39 : CongP p (X S (2 * m + 1) S.r3 Lpsi) (((I : R) - J) ^ 2 / (3 ^ m * (4 * (3 - (leg3 p : R))))))
    (rodriguezVillegasZagier_42 : X S (2 * m + 1) S.r3 Lpsi = (v : R) ^ 2 / (2 * 4 ^ m))
    (irelandRosen_euler2 : (p : Int) ∣ 4 ^ m - leg2 p) :
    (p : Int) ∣ (I - J) ^ 2 - 2 * (3 - leg3 p) * leg2 p * 3 ^ m * v ^ 2 := by
  have hl4 := punit_four_three_sub (R := R) hp hp5 (three_ne_dvd hp5 hp)
  rw [rodriguezVillegasZagier_42] at law39
  have h1 := CongP.mul_left hp (PInt.int (R := R) hp (4 * (3 - leg3 p) * 3 ^ m * 2 * 4 ^ m)) law39
  have h40 := hl4.ne_zero
  have h3 := pow_ne_zero' (show (3 : R) ≠ 0 by grind) m
  have h4 : (2 : R) * 4 ^ m ≠ 0 := by have := pow_ne_zero' (show (4 : R) ≠ 0 by grind) m; grind
  have h34 : (3 : R) ^ m * (4 * (3 - (leg3 p : R))) ≠ 0 := by grind
  have e1 : (((4 * (3 - leg3 p) * 3 ^ m * 2 * 4 ^ m : Int)) : R) * ((v : R) ^ 2 / (2 * 4 ^ m)) =
      ((4 * (3 - leg3 p) * 3 ^ m * v ^ 2 : Int) : R) := by grind
  have e2 : (((4 * (3 - leg3 p) * 3 ^ m * 2 * 4 ^ m : Int)) : R) *
      (((I : R) - J) ^ 2 / (3 ^ m * (4 * (3 - (leg3 p : R))))) = ((2 * 4 ^ m * (I - J) ^ 2 : Int) : R) := by
    grind
  rw [e1, e2, congP_int hp] at h1
  -- `h1 : p ∣ 4(3 - l) 3^m v² - 2 · 4^m (I - J)²`; with `4^m ≡ (2/p)` and `(2/p)² = 1`
  have hsq : leg2 p * leg2 p = 1 := by unfold leg2; split <;> decide
  obtain ⟨a, ha⟩ := irelandRosen_euler2
  obtain ⟨b, hb⟩ := h1
  -- `2 [(I - J)² - 2(3 - l)(2/p) 3^m v²] = (2/p)(-(p b)) + 2 (I - J)² (2/p)(-(p a)) ... `
  have key : 2 * ((I - J) ^ 2 - 2 * (3 - leg3 p) * leg2 p * 3 ^ m * v ^ 2) =
      (p : Int) * (-(leg2 p * b) - 2 * leg2 p * a * (I - J) ^ 2) := by
    have e4 : (4 : Int) ^ m = p * a + leg2 p := by omega
    rw [e4] at hb
    grind
  have h2 : ¬ (p : Int) ∣ 2 := not_dvd_small hp5 (by decide) (by decide)
  exact (hp.int_dvd_mul ⟨_, key⟩).resolve_left h2

/-- (46), the second line squared: at `p = 4m + 1`, `(I(2p) - J(2p))² ≡ 4 (3 + (p/3)) (2/p) 3^m s(m)² (mod p)`,
with `3 - (2p/3) = 3 + (p/3)`.

Hypotheses: (39) for `X_{-8}`, which `law39_Xm8` derives; the line of `X_{-8}` in (42),
`X_{-8}(2m + 1) = s(m)²/4^m` (Rodriguez Villegas–Zagier); and `4^m ≡ (2/p)` ([IR]). -/
theorem law46_sq2 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (m : Nat) (hpm : p = 4 * m + 1)
    (I2 J2 s : Int) (Lpsi : R)
    (law39 : CongP p (X S (2 * m + 1) (S.r2 * S.r3) Lpsi)
      (((I2 : R) - J2) ^ 2 / (3 ^ m * (4 * (3 - (leg3 (2 * p) : R))))))
    (rodriguezVillegasZagier_42 : X S (2 * m + 1) (S.r2 * S.r3) Lpsi = (s : R) ^ 2 / 4 ^ m)
    (irelandRosen_euler2 : (p : Int) ∣ 4 ^ m - leg2 p) :
    (p : Int) ∣ (I2 - J2) ^ 2 - 4 * (3 + leg3 p) * leg2 p * 3 ^ m * s ^ 2 := by
  have hn : (2 * (p : Int)) % 3 ≠ 0 := by have := three_ne_dvd hp5 hp; omega
  have hl4 := punit_four_three_sub (R := R) hp hp5 hn
  rw [rodriguezVillegasZagier_42] at law39
  have h1 := CongP.mul_left hp (PInt.int (R := R) hp (4 * (3 - leg3 (2 * p)) * 3 ^ m * 4 ^ m)) law39
  have h40 := hl4.ne_zero
  have h3 := pow_ne_zero' (show (3 : R) ≠ 0 by grind) m
  have h4 := pow_ne_zero' (show (4 : R) ≠ 0 by grind) m
  have h34 : (3 : R) ^ m * (4 * (3 - (leg3 (2 * p) : R))) ≠ 0 := by grind
  have e1 : (((4 * (3 - leg3 (2 * p)) * 3 ^ m * 4 ^ m : Int)) : R) * ((s : R) ^ 2 / 4 ^ m) =
      ((4 * (3 - leg3 (2 * p)) * 3 ^ m * s ^ 2 : Int) : R) := by grind
  have e2 : (((4 * (3 - leg3 (2 * p)) * 3 ^ m * 4 ^ m : Int)) : R) *
      (((I2 : R) - J2) ^ 2 / (3 ^ m * (4 * (3 - (leg3 (2 * p) : R))))) = ((4 ^ m * (I2 - J2) ^ 2 : Int) : R) := by
    grind
  rw [e1, e2, congP_int hp, leg3_two_mul] at h1
  have hsq : leg2 p * leg2 p = 1 := by unfold leg2; split <;> decide
  obtain ⟨a, ha⟩ := irelandRosen_euler2
  obtain ⟨b, hb⟩ := h1
  have e4 : (4 : Int) ^ m = p * a + leg2 p := by omega
  rw [e4] at hb
  exact ⟨-(leg2 p * a * (I2 - J2) ^ 2) - leg2 p * b, by grind⟩

/-! ## The squares of the lines of (46) -/

/-- `Λ₁(r) = 2, 2r, 2(1 + r), 2(1 - r)` as `x = (2/p) 3^m ≡ 1, -1, r, -r` -/
def lambda1 (r : Int) : Fin 4 → Int
  | 0 => 2
  | 1 => 2 * r
  | 2 => 2 * (1 + r)
  | 3 => 2 * (1 - r)

/-- the value of `(2/p) 3^m` in each case -/
def caseValue (r : Int) : Fin 4 → Int
  | 0 => 1
  | 1 => -1
  | 2 => r
  | 3 => -r

theorem aux0 {p b c : Int} (h : (1 + p * b) ^ 2 = -1 + p * c) : 2 = p * (c - 2 * b - p * b * b) := by grind
theorem aux1 {p b c : Int} (h : (-1 + p * b) ^ 2 = -1 + p * c) : 2 = p * (c + 2 * b - p * b * b) := by grind
theorem aux2 {p a b c r : Int} (ha : r ^ 2 + 1 = p * a) (h : (r + p * b) ^ 2 = 1 + p * c) :
    2 = p * (a - c + 2 * r * b + p * b * b) := by grind
theorem aux3 {p a b c r : Int} (ha : r ^ 2 + 1 = p * a) (h : (-r + p * b) ^ 2 = 1 + p * c) :
    2 = p * (a - c - 2 * r * b + p * b * b) := by grind

/-- The note under (46): `Λ₁² ≡ 2 (3 - (p/3)) (2/p) 3^m (mod p)`, with `r² ≡ -1`.

Hypotheses: `3^{2m} = 3^{(p-1)/2} ≡ (3/p) = (p/3)` at `p ≡ 1 (mod 4)`, Euler's criterion and quadratic
reciprocity ([IR], Ch. 5, Prop. 5.1.2 and §2 Thm. 1); `4^m ≡ (2/p)` ([IR]). The case `i` is fixed by
`(2/p) 3^m ≡ caseValue r i`. -/
theorem lambda1_sq (hp : IsPrime p) (hp5 : 5 ≤ p) (m : Nat) (hpm : p = 4 * m + 1) (r : Int)
    (hr : (p : Int) ∣ r ^ 2 + 1) (i : Fin 4) (hi : (p : Int) ∣ leg2 p * 3 ^ m - caseValue r i)
    (irelandRosen_euler3_reciprocity : (p : Int) ∣ 3 ^ (2 * m) - leg3 p) :
    (p : Int) ∣ lambda1 r i ^ 2 - 2 * (3 - leg3 p) * leg2 p * 3 ^ m := by
  have hsq : leg2 p * leg2 p = 1 := by unfold leg2; split <;> decide
  have hl := leg3_cases (three_ne_dvd hp5 hp)
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := irelandRosen_euler3_reciprocity
  -- `((2/p) 3^m)² = 3^{2m} ≡ (p/3)`
  have e2 : (3 : Int) ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [← Int.pow_add]; congr 1; omega
  have hx : leg2 p * 3 ^ m = caseValue r i + p * b := by omega
  have hsq3 : (caseValue r i + p * b) ^ 2 = leg3 p + p * c := by
    rw [← hx]
    have : (leg2 p * 3 ^ m) ^ 2 = (leg2 p * leg2 p) * (3 ^ m * 3 ^ m) := by grind
    rw [this, hsq, ← e2]; omega
  have hp2 : ¬ (p : Int) ∣ 2 := not_dvd_small hp5 (by decide) (by decide)
  have hp4 : ¬ (p : Int) ∣ 4 := not_dvd_small hp5 (by decide) (by decide)
  have hpp : (5 : Int) ≤ p := by omega
  -- in each case `l` is forced, and `Λ₁² - 4x` or `Λ₁² - 8x` is a multiple of `r² + 1`
  match i with
  | 0 =>
    have hl1 : leg3 p = 1 := by
      rcases hl with h | h
      · exact h
      · exfalso; simp only [caseValue] at hsq3; rw [h] at hsq3
        have : (p : Int) ∣ 2 := ⟨_, aux0 hsq3⟩
        exact hp2 this
    simp only [lambda1, caseValue] at hx ⊢
    rw [hl1]; exact ⟨-4 * b, by grind⟩
  | 1 =>
    have hl1 : leg3 p = 1 := by
      rcases hl with h | h
      · exact h
      · exfalso; simp only [caseValue] at hsq3; rw [h] at hsq3
        have : (p : Int) ∣ 2 := ⟨_, aux1 hsq3⟩
        exact hp2 this
    simp only [lambda1, caseValue] at hx ⊢
    rw [hl1]; exact ⟨4 * a - 4 * b, by grind⟩
  | 2 =>
    have hl1 : leg3 p = -1 := by
      rcases hl with h | h
      · exfalso; simp only [caseValue] at hsq3; rw [h] at hsq3
        have : (p : Int) ∣ 2 := ⟨_, aux2 ha hsq3⟩
        exact hp2 this
      · exact h
    simp only [lambda1, caseValue] at hx ⊢
    rw [hl1]; exact ⟨4 * a - 8 * b, by grind⟩
  | 3 =>
    have hl1 : leg3 p = -1 := by
      rcases hl with h | h
      · exfalso; simp only [caseValue] at hsq3; rw [h] at hsq3
        have : (p : Int) ∣ 2 := ⟨_, aux3 ha hsq3⟩
        exact hp2 this
      · exact h
    simp only [lambda1, caseValue] at hx ⊢
    rw [hl1]; exact ⟨4 * a - 8 * b, by grind⟩

/-- (46), the first two lines squared, as stated: `(I(p) - J(p))² ≡ ((2/p) Δ Λ₁ v(m))²` and
`(I(2p) - J(2p))² ≡ ((p/3) Δ Λ₂ s(m))²` with `Λ₂ = ½(3 + (p/3)) Λ₁`, for either sign `Δ = ±1`. The signs are not
proved; the proof page says no route was found.

Hypotheses: `law46_sq1`, `law46_sq2` and `lambda1_sq`, whose own hypotheses are (48), (29), (42) and [IR]. -/
theorem law46_lines_squared (hp : IsPrime p) (hp5 : 5 ≤ p) (m : Nat)
    (I J I2 J2 v s r Δ : Int) (hΔ : Δ * Δ = 1) (i : Fin 4)
    (sq1 : (p : Int) ∣ (I - J) ^ 2 - 2 * (3 - leg3 p) * leg2 p * 3 ^ m * v ^ 2)
    (sq2 : (p : Int) ∣ (I2 - J2) ^ 2 - 4 * (3 + leg3 p) * leg2 p * 3 ^ m * s ^ 2)
    (lam : (p : Int) ∣ lambda1 r i ^ 2 - 2 * (3 - leg3 p) * leg2 p * 3 ^ m) :
    (p : Int) ∣ (I - J) ^ 2 - (leg2 p * Δ * lambda1 r i * v) ^ 2 ∧
    (p : Int) ∣ (I2 - J2) ^ 2 - (leg3 p * Δ * ((3 + leg3 p) / 2 * lambda1 r i) * s) ^ 2 := by
  have hsq : leg2 p * leg2 p = 1 := by unfold leg2; split <;> decide
  have hl := leg3_cases (three_ne_dvd hp5 hp)
  obtain ⟨a, ha⟩ := sq1
  obtain ⟨b, hb⟩ := sq2
  obtain ⟨c, hc⟩ := lam
  refine ⟨⟨a - c * v ^ 2, by grind⟩, ?_⟩
  rcases hl with h | h
  · have e : (3 + leg3 p) / 2 = 2 := by rw [h]; decide
    rw [e]; rw [h] at hb hc ⊢
    exact ⟨b - 4 * c * s ^ 2, by grind⟩
  · have e : (3 + leg3 p) / 2 = 1 := by rw [h]; decide
    rw [e]; rw [h] at hb hc ⊢
    exact ⟨b - c * s ^ 2, by grind⟩

/-! ## The chains from (48), (29) and (42) -/

/-- (40), first line, from the cited laws alone: (48) for `E^{(8)}`, (29) at `d = -2p` and (42) for `X_8`. -/
theorem law40_of_48_29_42 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (m : Nat) (hpm : p = 4 * m + 3)
    (I2 J2 u : Int) (Lpsi Lm2p c : R) (birch_maninDrinfeld_period : PUnit p c)
    (hidaTilouine_betinaHsieh_48 : CongP p (V S (2 * m + 2) (c * (S.om / (S.r2 * S.r3))) Lpsi)
      (S.rp * Lm2p / (c * (S.om / (S.r2 * S.r3)))))
    (waldspurger_purkait_29 : Lm2p = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I2 : R) - J2) ^ 2 /
      ((3 - (leg3 (2 * p) : R)) * (S.r2 * S.rp)))
    (rodriguezVillegasZagier_42 : X S (2 * m + 2) S.r2 Lpsi = (u : R) ^ 2 / (6 * 36 ^ m)) :
    (p : Int) ∣ 4 ^ m * (I2 - J2) ^ 2 - 6 * (3 - leg3 (2 * p)) * 3 ^ m * u ^ 2 :=
  law40 hp hp5 S m hpm I2 J2 u Lpsi
    (law39_X8 hp hp5 S m hpm I2 J2 Lpsi Lm2p c birch_maninDrinfeld_period hidaTilouine_betinaHsieh_48
      waldspurger_purkait_29)
    rodriguezVillegasZagier_42

/-- (46), the first two lines squared, from the cited laws alone: (48) for `E^{(-4)}` and `E^{(-8)}`, (29) at
`d = -p` and `-2p`, (42) for `X_{-4}` and `X_{-8}`, and [IR] for `4^m ≡ (2/p)` and `3^{2m} ≡ (p/3)`. -/
theorem law46_of_48_29_42 (hp : IsPrime p) (hp5 : 5 ≤ p) (S : Reals R p) (m : Nat) (hpm : p = 4 * m + 1)
    (I J I2 J2 v s r Δ : Int) (hΔ : Δ * Δ = 1) (i : Fin 4)
    (Lpsi4 Lpsi8 Lmp Lm2p c4 c8 : R)
    (birch_maninDrinfeld_period4 : PUnit p c4) (birch_maninDrinfeld_period8 : PUnit p c8)
    (hidaTilouine_betinaHsieh_48_m4 :
      CongP p (V S (2 * m + 1) (c4 * (S.om / S.r3)) Lpsi4) (S.rp * Lmp / (c4 * (S.om / S.r3))))
    (hidaTilouine_betinaHsieh_48_m8 : CongP p (V S (2 * m + 1) (c8 * (S.om / (S.r2 * S.r3))) Lpsi8)
      (S.rp * Lm2p / (c8 * (S.om / (S.r2 * S.r3)))))
    (waldspurger_purkait_29_mp : Lmp = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I : R) - J) ^ 2 /
      ((3 - (leg3 p : R)) * S.rp))
    (waldspurger_purkait_29_m2p : Lm2p = S.r3 * S.pi * S.th * S.th / (2 * S.sq) * ((I2 : R) - J2) ^ 2 /
      ((3 - (leg3 (2 * p) : R)) * (S.r2 * S.rp)))
    (rodriguezVillegasZagier_42_m4 : X S (2 * m + 1) S.r3 Lpsi4 = (v : R) ^ 2 / (2 * 4 ^ m))
    (rodriguezVillegasZagier_42_m8 : X S (2 * m + 1) (S.r2 * S.r3) Lpsi8 = (s : R) ^ 2 / 4 ^ m)
    (irelandRosen_euler2 : (p : Int) ∣ 4 ^ m - leg2 p)
    (irelandRosen_euler3_reciprocity : (p : Int) ∣ 3 ^ (2 * m) - leg3 p)
    (hr : (p : Int) ∣ r ^ 2 + 1) (hi : (p : Int) ∣ leg2 p * 3 ^ m - caseValue r i) :
    (p : Int) ∣ (I - J) ^ 2 - (leg2 p * Δ * lambda1 r i * v) ^ 2 ∧
    (p : Int) ∣ (I2 - J2) ^ 2 - (leg3 p * Δ * ((3 + leg3 p) / 2 * lambda1 r i) * s) ^ 2 :=
  law46_lines_squared hp hp5 m I J I2 J2 v s r Δ hΔ i
    (law46_sq1 hp hp5 S m hpm I J v Lpsi4
      (law39_Xm4 hp hp5 S m hpm I J Lpsi4 Lmp c4 birch_maninDrinfeld_period4 hidaTilouine_betinaHsieh_48_m4
        waldspurger_purkait_29_mp)
      rodriguezVillegasZagier_42_m4 irelandRosen_euler2)
    (law46_sq2 hp hp5 S m hpm I2 J2 s Lpsi8
      (law39_Xm8 hp hp5 S m hpm I2 J2 Lpsi8 Lm2p c8 birch_maninDrinfeld_period8 hidaTilouine_betinaHsieh_48_m8
        waldspurger_purkait_29_m2p)
      rodriguezVillegasZagier_42_m8 irelandRosen_euler2)
    (lambda1_sq hp hp5 m hpm r hr i hi irelandRosen_euler3_reciprocity)

end ThetaLaws.Congruences.Hexagonal
