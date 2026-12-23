import ThetaLaws.Congruences.Prime

/-!
# Theorem C, Proposition P and Corollary Q: the algebra

`proofs/congruences.md`. Theorem C compares (4.13) of Betina–Hsieh at two Hecke characters `λ_A` and `λ_B` whose
avatars agree mod `p`. Its last step collects the factors of both sides and divides by the unit `-Ω_p E_φ`.
Proposition P and Corollary Q multiply or square it and use Wilson's theorem.

* `reflection`: `x! (p-1-x)! ≡ -(-1)^x (mod p)` from Wilson's theorem `(p-1)! ≡ -1`, which the page uses for the
  pairing in Proposition P and for `((p-1)/2)!² ≡ -(-1/p)` in Corollary Q (`half_sq`).
* `orbit_factorials`: the pairing of Proposition P, `Π_e (k_e - 1)! ≡ 1` or `(-1)^{f/2}`.
* `theoremC`: the last step of Theorem C, in a commutative ring `A` standing for `𝔇[1/2, 1/c_E]` with a predicate
  `I` for the ideal `p𝔇`, from (4.13) at `λ_A` and `λ_B` as the hypothesis `betinaHsieh_4_13`.
-/

namespace ThetaLaws.Congruences.TheoremC

open Lean.Grind ThetaLaws.Congruences

/-- `n!` -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem dvd_mul_l {p x : Int} (y : Int) (h : p ∣ x) : p ∣ y * x := Int.dvd_trans h (Int.dvd_mul_left y x)

theorem dvd_mul_r {p x : Int} (y : Int) (h : p ∣ x) : p ∣ x * y := Int.dvd_trans h (Int.dvd_mul_right x y)

/-- **Wilson's pairing.** If `(p-1)! ≡ -1 (mod p)` (`wilson`, Wilson's theorem, which the page uses without a
reference), then `x! (p-1-x)! ≡ -(-1)^x (mod p)` for `x < p`. -/
theorem reflection {p : Nat} (hp : IsPrime p) (wilson : (p : Int) ∣ (fac (p - 1) : Int) + 1) :
    ∀ x, x < p → (p : Int) ∣ (fac x * fac (p - 1 - x) : Nat) + (-1 : Int) ^ x := by
  intro x
  induction x with
  | zero =>
    intro _
    simpa [fac] using wilson
  | succ x ih =>
    intro hx
    have ih := ih (by omega)
    -- (p - 1 - x) A_{x+1} = (x + 1) A_x
    have e : p - 1 - x = (p - 1 - (x + 1)) + 1 := by omega
    have hA : ((fac (x + 1) * fac (p - 1 - (x + 1)) : Nat) : Int) * ((x : Int) + 1)
        = (p : Int) * (fac (x + 1) * fac (p - 1 - (x + 1)) : Nat)
          - ((x : Int) + 1) * (fac x * fac (p - 1 - x) : Nat) := by
      rw [e]
      simp only [fac]
      push_cast
      have hp1 : (p : Int) = ((p - 1 - (x + 1) : Nat) : Int) + x + 2 := by omega
      rw [hp1]
      grind
    have hdiv : (p : Int) ∣ (((fac (x + 1) * fac (p - 1 - (x + 1)) : Nat) : Int) + (-1 : Int) ^ (x + 1))
        * ((x : Int) + 1) := by
      have : (((fac (x + 1) * fac (p - 1 - (x + 1)) : Nat) : Int) + (-1 : Int) ^ (x + 1)) * ((x : Int) + 1)
          = (p : Int) * (fac (x + 1) * fac (p - 1 - (x + 1)) : Nat)
            - ((x : Int) + 1) * (((fac x * fac (p - 1 - x) : Nat) : Int) + (-1 : Int) ^ x) := by
        rw [Int.add_mul, hA, Int.pow_succ]
        grind
      rw [this]
      exact Int.dvd_sub (Int.dvd_mul_right _ _) (dvd_mul_l _ ih)
    rcases hp.int_dvd_mul hdiv with h | h
    · exact h
    · exfalso
      have := Int.le_of_dvd (by omega) h
      omega

/-- `((p-1)/2)!² ≡ -(-1)^{(p-1)/2} (mod p)`, the step `((p-1)/2)!² ≡ -(-1/p)` of Corollary Q, for odd `p` -/
theorem half_sq {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (wilson : (p : Int) ∣ (fac (p - 1) : Int) + 1) :
    (p : Int) ∣ ((fac ((p - 1) / 2) * fac ((p - 1) / 2) : Nat) : Int) + (-1 : Int) ^ ((p - 1) / 2) := by
  have h := reflection hp wilson ((p - 1) / 2) (by have := hp.two_le; omega)
  have e : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by omega
  rwa [e] at h

/-- **Proposition P, the factorials.** Let `n ∣ p - 1` and `k_e - 1 = e(p-1)/n`. Pairing `e` with `n - e`,
`(k_e - 1)! (k_{n-e} - 1)! ≡ -(-1)^{e(p-1)/n}`. Over a list of `f/2` representatives `e` of the pairs, the product
is `Π_e -(-1)^{e(p-1)/n}`: 1 when every `e(p-1)/n` is odd (odd `χ`), `(-1)^{f/2}` when every one is even. -/
theorem orbit_factorials {p n : Nat} (hp : IsPrime p) (wilson : (p : Int) ∣ (fac (p - 1) : Int) + 1)
    (hn : n * ((p - 1) / n) = p - 1) :
    ∀ es : List Nat, (∀ e ∈ es, e < n) →
      (p : Int) ∣ ((es.map fun e => (fac (e * ((p - 1) / n)) * fac ((n - e) * ((p - 1) / n)) : Nat)).foldr
          (· * ·) 1 : Nat) - (es.map fun e => -(-1 : Int) ^ (e * ((p - 1) / n))).foldr (· * ·) 1 := by
  intro es hes
  induction es with
  | nil => simp
  | cons e es ih =>
    have he : e < n := hes e (by simp)
    have ih := ih (fun x hx => hes x (by simp [hx]))
    have hx : e * ((p - 1) / n) < p := by
      have : e * ((p - 1) / n) ≤ n * ((p - 1) / n) := Nat.mul_le_mul_right _ (Nat.le_of_lt he)
      have := hp.two_le
      omega
    have hpair : (n - e) * ((p - 1) / n) = p - 1 - e * ((p - 1) / n) := by
      rw [Nat.sub_mul, hn]
    have hr := reflection hp wilson (e * ((p - 1) / n)) hx
    rw [← hpair] at hr
    simp only [List.map_cons, List.foldr_cons]
    rw [Int.natCast_mul]
    -- a b - c d = a (b - d) + (a + c) d - c d ... with a ≡ -c' and b ≡ d
    generalize ((fac (e * ((p - 1) / n)) * fac ((n - e) * ((p - 1) / n)) : Nat) : Int) = a at hr ⊢
    generalize (((es.map fun e => (fac (e * ((p - 1) / n)) * fac ((n - e) * ((p - 1) / n)) : Nat)).foldr
      (· * ·) 1 : Nat) : Int) = b at ih ⊢
    generalize (es.map fun e => -(-1 : Int) ^ (e * ((p - 1) / n))).foldr (· * ·) 1 = c at ih ⊢
    generalize (-1 : Int) ^ (e * ((p - 1) / n)) = s at hr ⊢
    have : a * b - -s * c = (a + s) * b + -s * (b - c) := by grind
    rw [this]
    exact Int.dvd_add (dvd_mul_r _ hr) (dvd_mul_l _ ih)

/-! ## Theorem C -/

variable {A : Type} [CommRing A]
attribute [local instance] Semiring.natCast

/-- an ideal of `A`, as a predicate -/
structure Ideal (I : A → Prop) : Prop where
  zero : I 0
  add : ∀ x y, I x → I y → I (x + y)
  mul : ∀ a x, I x → I (a * x)

/-- **Theorem C, the last step.** `m = k + 1 ≥ 1`. With `Ωp = Ω_p`, `c = c_E` (`c cinv = 1`), `h2 = 1/2`,
`R = R_m`, `L = L(φ, 1)`, `lam = λ_𝔭(2ϑ)`, `epsInv = ε(0, λ_𝔭)^{-1}`, and `EA`, `EB` the Euler factors of
`λ_A`, `λ_B`, both `≡ E_φ`: if the two sides of (4.13) agree mod `p𝔇` (`betinaHsieh_4_13`), with the factors
of the page's list (period `(Ωp/c)^m` and `Ωp/c`, `Γ`-factors `2(-1)^m (m-1)!` and `-2`, constant `1/2`,
`L_fin(0, λ_A) = c^m R/2`), and `-Ωp E_φ` is a unit, then

`(-1)^{m-1} (m-1)! Ωp^{m-1} R/2 ≡ λ_𝔭(2ϑ) ε(0, λ_𝔭)^{-1} L/c (mod p𝔇)`.

`betinaHsieh_4_13` stands for [BH] (4.13) applied to the `𝔇`-valued measure at `λ_A` and `λ_B`, whose avatars
agree mod `p` (Betina–Hsieh, and Hida–Tilouine for the measure); `euler_A`, `euler_B` are the page's two Euler
factor computations. Weaker than the page: the factors are given, not derived from `λ_A` and `λ_B`. -/
theorem theoremC (I : A → Prop) (hI : Ideal I) (k : Nat) (Ωp c cinv h2 R L lam epsInv EA EB Eφ v : A)
    (hc : c * cinv = 1) (h2_ : 2 * h2 = 1) (unit : (-(Ωp * Eφ)) * v = 1)
    (betinaHsieh_4_13 : I ((Ωp * cinv) ^ (k + 1) * (2 * (-1) ^ (k + 1) * (fac k : A)) * h2 * EA
      * (c ^ (k + 1) * R * h2) - (Ωp * cinv) * (2 * (-1)) * h2 * EB * (lam * epsInv * L)))
    (euler_A : I (EA - Eφ)) (euler_B : I (EB - Eφ)) :
    I ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2 - lam * epsInv * L * cinv) := by
  have hcm : cinv ^ (k + 1) * c ^ (k + 1) = 1 := by
    rw [← CommSemiring.mul_pow, CommSemiring.mul_comm cinv c, hc, Semiring.one_pow]
  -- the two sides, simplified
  have sA : (Ωp * cinv) ^ (k + 1) * (2 * (-1) ^ (k + 1) * (fac k : A)) * h2 * EA * (c ^ (k + 1) * R * h2)
      = (-(Ωp * EA)) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2) := by
    rw [CommSemiring.mul_pow, Semiring.pow_succ, Semiring.pow_succ (-1 : A) k]
    have : (Ωp ^ k * Ωp * cinv ^ (k + 1)) * (2 * ((-1) ^ k * -1) * (fac k : A)) * h2 * EA
        * (c ^ (k + 1) * R * h2) = (cinv ^ (k + 1) * c ^ (k + 1)) * (2 * h2)
          * ((-(Ωp * EA)) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2)) := by grind
    rw [this, hcm, h2_]
    grind
  have sB : (Ωp * cinv) * (2 * (-1)) * h2 * EB * (lam * epsInv * L)
      = (-(Ωp * EB)) * (lam * epsInv * L * cinv) * (2 * h2) := by grind
  rw [sA, sB, h2_] at betinaHsieh_4_13
  -- replace both Euler factors by E_φ
  have e1 := hI.mul (-(Ωp) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2)) _ euler_A
  have e2 := hI.mul (-(Ωp) * (lam * epsInv * L * cinv)) _ euler_B
  have hX : I ((-(Ωp * Eφ)) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2 - lam * epsInv * L * cinv)) := by
    have := hI.add _ _ (hI.add _ _ betinaHsieh_4_13 (hI.mul (-1) _ e1)) e2
    have eq : (-(Ωp * Eφ)) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2 - lam * epsInv * L * cinv)
        = ((-(Ωp * EA)) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2) - (-(Ωp * EB)) * (lam * epsInv * L * cinv) * 1)
          + -1 * (-(Ωp) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2) * (EA - Eφ))
          + -(Ωp) * (lam * epsInv * L * cinv) * (EB - Eφ) := by grind
    rw [eq]
    exact this
  have := hI.mul v _ hX
  rwa [← Semiring.mul_assoc, CommSemiring.mul_comm v, unit, Semiring.one_mul] at this

/-- **Corollary Q, the square.** `χ = (·/𝔭)`, `m = k + 1 = (p+1)/2`, `s = (-1/p) = (-1)^k`. Squaring Theorem C,
with `((p-1)/2)!² ≡ -(-1/p)` (`wilson_half`, from `half_sq`), `Ω_p^{p-1} ≡ a_p(E)^{-1}` (`lemmaH`, Lemma H of
weights-p-adic.md, with `apinv = (χ_E(π) a)^{-1}`), `λ_𝔭(2ϑ)² = 1` and `ε(0, λ_𝔭)² = π̄^{-2} (-1/p) p`
(`tate_gauss_sq`, [Tate (3.2.6.2)] and `g(χ) g(χ̄) = χ(-1) p`, written as `ε^{-2} π = s π̄`), gives the page's

`-(-1/p) R_k²/(4 χ_E(π) a) ≡ (-1/p) (π̄/π) L(φ, 1)²/c_E² (mod p𝔇)`.

Weaker than the page: the values are elements of `A`, and `wilson_half` is taken in `A`; `corollaryQ_sq_proved` of `TheoremCWilson.lean` proves it from `p ∈ I`. -/
theorem corollaryQ_sq (I : A → Prop) (hI : Ideal I) (k : Nat) (Ωp cinv h2 R L lam epsInv apinv pi pibar piinv : A)
    (theoremC : I ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2 - lam * epsInv * L * cinv))
    (wilson_half : I ((fac k : A) * (fac k : A) + (-1) ^ k))
    (lemmaH : I (Ωp ^ (2 * k) - apinv))
    (lam_sq : lam * lam = 1) (tate_gauss_sq : epsInv * epsInv * pi = (-1) ^ k * pibar) (hpi : pi * piinv = 1) :
    I (-((-1) ^ k) * apinv * (R * R) * (h2 * h2) - (-1) ^ k * (pibar * piinv) * (L * L) * (cinv * cinv)) := by
  have hsq : ((-1 : A) ^ k) * ((-1) ^ k) = 1 := by
    rw [← CommSemiring.mul_pow]
    have : (-1 : A) * -1 = 1 := by grind
    rw [this, Semiring.one_pow]
  have hΩ : Ωp ^ (2 * k) = Ωp ^ k * Ωp ^ k := by
    rw [Nat.two_mul, Semiring.pow_add]
  -- X² ≡ Y²
  let X := (-1) ^ k * (fac k : A) * Ωp ^ k * R * h2
  let Y := lam * epsInv * L * cinv
  have hXY : I (X * X - Y * Y) := by
    have := hI.mul (X + Y) _ theoremC
    have e : X * X - Y * Y = (X + Y) * (X - Y) := by grind
    rw [e]
    exact this
  have hY : Y * Y = (-1) ^ k * (pibar * piinv) * (L * L) * (cinv * cinv) := by
    have : Y * Y = (lam * lam) * (epsInv * epsInv * pi) * piinv * (L * L) * (cinv * cinv) := by
      have : epsInv * epsInv = epsInv * epsInv * (pi * piinv) := by rw [hpi]; grind
      show (lam * epsInv * L * cinv) * (lam * epsInv * L * cinv) = _
      rw [show (lam * epsInv * L * cinv) * (lam * epsInv * L * cinv)
        = (lam * lam) * (epsInv * epsInv) * (L * L) * (cinv * cinv) by grind, this]
      grind
    rw [this, lam_sq, tate_gauss_sq]
    grind
  have e : -((-1) ^ k) * apinv * (R * R) * (h2 * h2) - (-1) ^ k * (pibar * piinv) * (L * L) * (cinv * cinv)
      = (X * X - Y * Y) + (-(Ωp ^ (2 * k) * (R * R) * (h2 * h2))) * ((fac k : A) * (fac k : A) + (-1) ^ k)
        + ((-1) ^ k * (R * R) * (h2 * h2)) * (Ωp ^ (2 * k) - apinv) := by
    rw [hY]
    show _ = (((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2)
      - (-1) ^ k * (pibar * piinv) * (L * L) * (cinv * cinv)) + _ + _
    rw [hΩ]
    have : ((-1 : A) ^ k * (fac k : A) * Ωp ^ k * R * h2) * ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2)
        = ((-1) ^ k * (-1) ^ k) * ((fac k : A) * (fac k : A)) * (Ωp ^ k * Ωp ^ k) * (R * R) * (h2 * h2) := by
      grind
    rw [this, hsq]
    grind
  rw [e]
  exact hI.add _ _ (hI.add _ _ hXY (hI.mul _ _ wilson_half)) (hI.mul _ _ lemmaH)

end ThetaLaws.Congruences.TheoremC
