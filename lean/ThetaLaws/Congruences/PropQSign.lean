import ThetaLaws.Congruent.GIRing
import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Congruent.QSymModel

/-!
# Lemma J's sign and the symbols of Lemma P, from the residue ring at `π`

`PropQ.lean` states `lemmaJ_sign` with `irelandRosen_residue : sym = leg (-2 * A)` and the symbols `leg`, `jac` as
hypotheses, and `lemmaP_split` and `lemmaP_inert` with `euler_m1 : s1 = sD`, `cm1 = s2` and `s2 * s2 = 1`. This file
proves them. It does not import `PropQ`: that module imports `Quartic`, whose check needs more than 4.5 GB, so the
statements and the algebra of the three lemmas are restated here with their hypotheses on symbols replaced by proofs.

* `IsQuad π α s`: the quadratic residue symbol of `ℤ[i]` at `π`, by Euler's criterion in `ℤ[i]/π`: `s ∈ {0, 1, -1}` and
  `α^{(N π - 1)/2} ≡ s (mod π)` in `ℤ[i]`. `quad_unique` (two symbols of one `α` agree when `N π ≥ 5`), `quad_mul`,
  `quad_neg_one` (`(-1/π)₂ = 1` at `N π ≡ 1 (mod 4)`) and `quad_sign_free`.
* `quad_residue`: `irelandRosen_residue`. `-π̄ = -2A + π`, so `(-π̄)^{(p-1)/2} ≡ (-2A)^{(p-1)/2} ≡ (-2A/p) (mod π)` by
  `leg_euler`, since `π ∣ p`.
* `sign_core`: `(-2A/p) = (-1)^{(p-1)/4}` with `leg` of `Legendre.lean` and `jac` of `Jacobi.model`: multiplicativity,
  `(-1/p) = 1`, `(2/p)`, reciprocity `(|A|/p) = (p/|A|)` at `p ≡ 1 (mod 4)`, the period of `jac` and `(B²/|A|) = 1`.
* `lemmaJ_sign_proved`: `(-π̄/π)₂ = (-1)^{(p-1)/4}` with no hypothesis on a symbol.
* `quartic_neg_one`: `χ(-1) = (-1)^{(p-1)/4}` for the quartic symbol of `QSymModel.lean`, as `-1 = i²`.
* `lemmaP_split_proved`, `lemmaP_inert_proved`: `lemmaP_split` and `lemmaP_inert` of `PropQ` without `euler_m1`, `cm1 = s2`
  and `s2 * s2 = 1`; `s1`, `sD`, `s2`, `cm1` are images in `R` of `IsQuad` symbols and of `χ(-1)`.

See `docs/lean.md` and `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.PropQSign

open Lean.Grind ThetaLaws.Congruent GI

attribute [local instance] Semiring.natCast Ring.intCast

/-- `π ∣ x` in `ℤ[i]` -/
def Dv (π x : GI) : Prop := ∃ w, x = π * w

/-- `s = (α/π)₂`, the quadratic residue symbol of `ℤ[i]` by Euler's criterion in the residue ring `ℤ[i]/π`:
`s ∈ {0, 1, -1}` and `α^{(N π - 1)/2} ≡ s (mod π)` -/
def IsQuad (π α : GI) (s : Int) : Prop :=
  (s = 0 ∨ s = 1 ∨ s = -1) ∧ Dv π (α ^ ((π.norm.natAbs - 1) / 2) - ofInt s)

theorem dv_zero (π : GI) : Dv π 0 := ⟨0, by apply ext' <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> grind⟩

theorem dv_add {π x y : GI} (hx : Dv π x) (hy : Dv π y) : Dv π (x + y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [ha, hb]; grind⟩

theorem dv_sub {π x y : GI} (hx : Dv π x) (hy : Dv π y) : Dv π (x - y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by rw [ha, hb]; grind⟩

theorem dv_mul_left {π x : GI} (y : GI) (hx : Dv π x) : Dv π (y * x) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨y * a, by rw [ha]; grind⟩

theorem dv_mul_right {π x : GI} (y : GI) (hx : Dv π x) : Dv π (x * y) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a * y, by rw [ha]; grind⟩

theorem dv_pow_sub {π x y : GI} (h : Dv π (x - y)) : ∀ k : Nat, Dv π (x ^ k - y ^ k)
  | 0 => by simp only [Semiring.pow_zero]; rw [show (1 : GI) - 1 = 0 by grind]; exact dv_zero π
  | k + 1 => by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := dv_pow_sub ⟨a, ha⟩ k
    exact ⟨x * b + y ^ k * a, by
      simp only [Semiring.pow_succ]
      have e : x ^ k * x - y ^ k * y = x * (x ^ k - y ^ k) + y ^ k * (x - y) := by grind
      rw [e, ha, hb]; grind⟩

theorem dv_of_norm_dvd {π : GI} {a : Int} (h : π.norm ∣ a) : Dv π (ofInt a) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨conj π * ofInt t, ?_⟩
  apply ext' <;> simp only [norm, conj, ofInt, mul_re, mul_im] <;> grind

theorem int_of_dv {π : GI} {a : Int} (h : Dv π (ofInt a)) : π.norm ∣ a * a := by
  obtain ⟨w, hw⟩ := h
  have := congrArg GI.norm hw
  rw [norm_mul] at this
  exact ⟨w.norm, by simpa [GI.norm, ofInt] using this⟩

theorem small_unique {π : GI} (h5 : 5 ≤ π.norm) {s t : Int} (hs : s = 0 ∨ s = 1 ∨ s = -1)
    (ht : t = 0 ∨ t = 1 ∨ t = -1) (h : Dv π (ofInt s - ofInt t)) : s = t := by
  have e : ofInt s - ofInt t = ofInt (s - t) := by apply ext' <;> simp [ofInt]
  rw [e] at h
  obtain ⟨c, hc⟩ := int_of_dv h
  have hsq : (s - t) * (s - t) ≤ 4 := by rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide
  have hnn : 0 ≤ (s - t) * (s - t) := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hc0 : 0 ≤ c := by
    by_cases hz : c < 0
    · have : π.norm * c < 0 := Int.mul_neg_of_pos_of_neg (by omega) hz
      omega
    · omega
  by_cases hc1 : c = 0
  · rw [hc1] at hc
    have : (s - t) * (s - t) = 0 := by omega
    rcases Int.mul_eq_zero.1 this with h | h <;> omega
  · have : π.norm * 1 ≤ π.norm * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem quad_unique {π α : GI} (h5 : 5 ≤ π.norm) {s t : Int} (hs : IsQuad π α s) (ht : IsQuad π α t) : s = t := by
  apply small_unique h5 hs.1 ht.1
  have := dv_sub ht.2 hs.2
  rwa [show α ^ ((π.norm.natAbs - 1) / 2) - ofInt t - (α ^ ((π.norm.natAbs - 1) / 2) - ofInt s) =
    ofInt s - ofInt t by grind] at this

theorem quad_mul {π α β : GI} {s t : Int} (hs : IsQuad π α s) (ht : IsQuad π β t) : IsQuad π (α * β) (s * t) := by
  refine ⟨?_, ?_⟩
  · rcases hs.1 with rfl | rfl | rfl <;> rcases ht.1 with rfl | rfl | rfl <;> decide
  · have e : (α * β) ^ ((π.norm.natAbs - 1) / 2) - ofInt (s * t) =
        (α ^ ((π.norm.natAbs - 1) / 2) - ofInt s) * β ^ ((π.norm.natAbs - 1) / 2) +
        ofInt s * (β ^ ((π.norm.natAbs - 1) / 2) - ofInt t) := by
      rw [CommSemiring.mul_pow]
      apply ext' <;> simp only [ofInt, sub_re, sub_im, mul_re, mul_im, add_re, add_im] <;> grind
    rw [e]
    exact dv_add (dv_mul_right _ hs.2) (dv_mul_left _ ht.2)

theorem ofInt_pow (a : Int) : ∀ k : Nat, (ofInt a : GI) ^ k = ofInt (a ^ k)
  | 0 => by
    simp only [Semiring.pow_zero]
    apply ext' <;> simp [ofInt]
  | k + 1 => by
    rw [Semiring.pow_succ, ofInt_pow a k, Int.pow_succ]
    apply ext' <;> simp only [ofInt, mul_re, mul_im] <;> grind

theorem neg_one_pow_even : ∀ k : Nat, (ofInt (-1) : GI) ^ (2 * k) = 1
  | 0 => by simp only [Nat.mul_zero, Semiring.pow_zero]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Semiring.pow_succ, Semiring.pow_succ, neg_one_pow_even k]
    apply ext' <;> simp only [ofInt, mul_re, mul_im, one_re, one_im] <;> grind

/-- `(-1/π)₂ = 1` when `N π ≡ 1 (mod 4)` -/
theorem quad_neg_one {π : GI} (h4 : π.norm % 4 = 1) : IsQuad π (ofInt (-1)) 1 := by
  refine ⟨Or.inr (Or.inl rfl), ?_⟩
  have h0 := π.norm_nonneg
  obtain ⟨k, hk⟩ : ∃ k, (π.norm.natAbs - 1) / 2 = 2 * k := ⟨(π.norm.natAbs - 1) / 4, by omega⟩
  rw [hk, neg_one_pow_even]
  rw [show (1 : GI) - ofInt 1 = 0 by apply ext' <;> simp [ofInt]]
  exact dv_zero π

theorem norm_ge_five {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B) (hp4 : p % 4 = 1) :
    5 ≤ (⟨A, B⟩ : GI).norm := by
  have := hpr.two_le
  have h : (⟨A, B⟩ : GI).norm = p := by simp only [norm]; omega
  omega

/-- **`irelandRosen_residue`**: `(-π̄/π)₂ = (-2A/p)` for `π = A + Bi` of prime norm `p ≡ 1 (mod 4)`, from the residue
ring `ℤ[i]/π`: `-π̄ = -2A + π`, so `(-π̄)^{(p-1)/2} ≡ (-2A)^{(p-1)/2} ≡ (-2A/p) (mod π)` -/
theorem quad_residue {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B) (hp4 : p % 4 = 1)
    {s : Int} (hs : IsQuad ⟨A, B⟩ (-(conj ⟨A, B⟩)) s) : s = leg (-2 * A) p := by
  have hodd : p % 2 = 1 := by omega
  have hN : (⟨A, B⟩ : GI).norm = p := by simp only [norm]; omega
  have h5 := norm_ge_five hpr hp hp4
  have hpn : ((⟨A, B⟩ : GI).norm.natAbs - 1) / 2 = (p - 1) / 2 := by omega
  have hd : Dv ⟨A, B⟩ (-(conj ⟨A, B⟩) - ofInt (-2 * A)) :=
    ⟨1, by apply ext' <;> simp only [conj, ofInt, neg_re, neg_im, sub_re, sub_im, mul_re, mul_im, one_re, one_im] <;> grind⟩
  have h1 := dv_pow_sub hd ((p - 1) / 2)
  rw [ofInt_pow] at h1
  have h2 : Dv ⟨A, B⟩ (ofInt ((-2 * A) ^ ((p - 1) / 2) - leg (-2 * A) p)) :=
    dv_of_norm_dvd (by rw [hN]; exact leg_euler hpr hodd _)
  have h3 := dv_add h1 h2
  have hq : IsQuad ⟨A, B⟩ (-(conj ⟨A, B⟩)) (leg (-2 * A) p) := by
    refine ⟨leg_cases _ _, ?_⟩
    rw [hpn]
    rwa [show (-(conj (⟨A, B⟩ : GI))) ^ ((p - 1) / 2) - ofInt (leg (-2 * A) p) =
      (-(conj (⟨A, B⟩ : GI))) ^ ((p - 1) / 2) - ofInt ((-2 * A) ^ ((p - 1) / 2)) +
        ofInt ((-2 * A) ^ ((p - 1) / 2) - leg (-2 * A) p) by
      apply ext' <;> simp only [ofInt, sub_re, sub_im, add_re, add_im] <;> grind]
  exact quad_unique h5 hs hq

theorem not_dvd_A {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B) (hA0 : A ≠ 0) :
    ¬ p ∣ A.natAbs := by
  intro h
  have h1 := Nat.le_of_dvd (by omega) h
  have h2 : (A.natAbs : Int) * A.natAbs = A * A := by
    have := sq_natAbs A; exact_mod_cast this
  have h3 : 0 ≤ B * B := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have h4 : (p : Int) * p ≤ A.natAbs * A.natAbs := Int.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h1)
    (by have := hpr.two_le; omega) (by omega)
  have := hpr.two_le
  have h5 : (2 : Int) ≤ p := by exact_mod_cast this
  have h6 : 2 * (p : Int) ≤ (p : Int) * p := Int.mul_le_mul_of_nonneg_right h5 (by omega)
  omega

theorem coprime_BA {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B) (hA0 : A ≠ 0) :
    Nat.Coprime B.natAbs A.natAbs := by
  have hg1 : Nat.gcd B.natAbs A.natAbs ∣ A.natAbs := Nat.gcd_dvd_right _ _
  have hg2 : Nat.gcd B.natAbs A.natAbs ∣ B.natAbs := Nat.gcd_dvd_left _ _
  have hp' : p = A.natAbs * A.natAbs + B.natAbs * B.natAbs := by
    have h1 := sq_natAbs A; have h2 := sq_natAbs B; omega
  have hgp : Nat.gcd B.natAbs A.natAbs ∣ p := by
    rw [hp']; exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hg1 _) (Nat.dvd_mul_right_of_dvd hg2 _)
  rcases hpr.2 _ hgp with h | h
  · exact h
  · exfalso; apply not_dvd_A hpr hp hA0; rw [← h]; exact hg1

/-- `(-2A/p) = (-1)^{(p-1)/4}` for `p = A² + B²` prime, `A` odd, `p ≡ 1 (mod 4)`: with multiplicativity, `(-1/p) = 1`,
the supplement for 2, reciprocity `(|A|/p) = (p/|A|)`, the Jacobi symbol mod `|A|` and `(B²/|A|) = 1` -/
theorem sign_core {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B) (hp4 : p % 4 = 1)
    (hA : A % 2 = 1) : leg (-2 * A) p = if ((p : Int) - 1) / 4 % 2 = 0 then 1 else -1 := by
  have hodd : p % 2 = 1 := by omega
  have hA0 : A ≠ 0 := by omega
  have hAodd : A.natAbs % 2 = 1 := by omega
  have hcop := hpr.coprime (not_dvd_A hpr hp hA0)
  have hBA := coprime_BA hpr hp hA0
  have hm1 : leg (-1) p = 1 := by rw [leg_neg_one hpr hodd]; simp [hp4]
  have h2 : leg 2 p = if p % 8 = 1 then 1 else -1 := by
    rw [leg_two hpr hodd]
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with h | h <;> simp [h]
  have hrec : leg (A.natAbs : Int) p = jac (p : Int) A.natAbs := by
    have h := jac_recip hAodd hodd hcop.symm
    rw [ite_eq_right (by omega)] at h
    rw [← jac_prime hpr]
    have s1 := jac_sign hodd (A.natAbs : Int) (by simpa using hcop.symm)
    have s2 := jac_sign hAodd (p : Int) (by simpa using hcop)
    rcases s1 with h1 | h1 <;> rcases s2 with h3 | h3 <;> rw [h1, h3] at h <;> omega
  have hmod : jac (p : Int) A.natAbs = jac (B * B) A.natAbs := by
    have e : (p : Int) = B * B + (A.natAbs : Int) * (A.natAbs : Int) := by
      have := sq_natAbs A; have h' : (A.natAbs : Int) * A.natAbs = A * A := by exact_mod_cast this
      omega
    rw [e]; exact jac_period hAodd (B * B) (A.natAbs : Int)
  have hsq : jac (B * B) A.natAbs = 1 := Jacobi.sq Jacobi.model hAodd hBA
  have hA' : leg A p = leg (A.natAbs : Int) p := by
    rcases Int.natAbs_eq A with h | h
    · rw [← h]
    · have e : A = -1 * (A.natAbs : Int) := by omega
      rw [e, leg_mul hpr hodd, hm1, Int.one_mul]
      congr 1
      omega
  rw [show -2 * A = -1 * (2 * A) by omega, leg_mul hpr hodd, leg_mul hpr hodd, hm1, hA', hrec, hmod, hsq, h2]
  by_cases h8 : p % 8 = 1
  · have : ((p : Int) - 1) / 4 % 2 = 0 := by omega
    simp only [h8, this, ↓reduceIte]
    omega
  · have : ¬ ((p : Int) - 1) / 4 % 2 = 0 := by omega
    simp only [h8, this, ↓reduceIte]
    omega

/-- **Lemma J, third claim, with no hypothesis on the symbols**: `(-π̄/π)₂ = (-1)^{(p-1)/4}` for the quadratic residue
symbol of `ℤ[i]` at `π = A + Bi` of prime norm `p ≡ 1 (mod 4)`, `A` odd -/
theorem lemmaJ_sign_proved {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B)
    (hp4 : p % 4 = 1) (hA : A % 2 = 1) {sym : Int} (hs : IsQuad ⟨A, B⟩ (-(conj ⟨A, B⟩)) sym) :
    sym = if ((p : Int) - 1) / 4 % 2 = 0 then 1 else -1 := by
  rw [quad_residue hpr hp hp4 hs]
  exact sign_core hpr hp hp4 hA

/-- `χ(-1) = (-1)^{(p-1)/4}` for the quartic symbol `χ` at a prime of norm `p ≡ 1 (mod 4)`: `-1 = i²` -/
theorem quartic_neg_one (S : QModel.Setting) :
    S.chi (ofInt (-1)) = ofInt (if S.m % 2 = 0 then 1 else -1) := by
  have e : (ofInt (-1) : GI) = I * I := by apply ext' <;> simp [ofInt, I]
  rw [e, QModel.chi_mul, QModel.chi_I, ← CommSemiring.mul_pow, ← e, ofInt_pow, neg_one_pow]

theorem quad_one {π : GI} : IsQuad π 1 1 := by
  refine ⟨Or.inr (Or.inl rfl), ?_⟩
  simp only [Semiring.one_pow]
  rw [show (1 : GI) - ofInt 1 = 0 by apply ext' <;> simp [ofInt]]
  exact dv_zero π

/-- `(-1)^{e+1} (-D)` and `D` have the same symbol at `π` of norm `≡ 1 (mod 4)`: `(-1/π)₂ = 1` -/
theorem quad_sign_free {π D : GI} (h4 : π.norm % 4 = 1) (h5 : 5 ≤ π.norm) (e : Nat) {s1 sD : Int}
    (hs1 : IsQuad π (ofInt ((-1) ^ (e + 1)) * D) s1) (hsD : IsQuad π D sD) : s1 = sD := by
  have hu : IsQuad π (ofInt ((-1) ^ (e + 1))) 1 := by
    rw [neg_one_pow]
    split
    · exact quad_one
    · exact quad_neg_one h4
  have := quad_mul hu hsD
  rw [Int.one_mul] at this
  exact quad_unique h5 hs1 this

theorem int_sq_one {R : Type} [CommRing R] {s : Int} (h : s = 1 ∨ s = -1) : ((s : Int) : R) * ((s : Int) : R) = 1 := by
  rcases h with rfl | rfl <;> grind

variable {R : Type} [CommRing R]

/-- **Lemma P at a split `πⱼ`**, as `PropQ.lemmaP_split`, with its hypotheses `euler_m1 : s1 = sD`, `cm1 = s2` and
`s2 * s2 = 1` proved from the symbols. `π = A + Bi` is `⟨QS.c, QS.d⟩` of norm `p`; `s1 = ((-1)^{e+1} D/π)₂`,
`sD = (D/π)₂` and `s2 = (-π̄/π)₂` are the images in `R` of `IsQuad` symbols, and `cm1 = χ(-1)` for the quartic symbol at
`π`. What is left of `lemmaJ` is `g² = ...` (`lemmaJ_gauss` of `PropQ`). -/
theorem lemmaP_split_proved (e : Nat) (he : e = 1 ∨ e = 2 ∨ e = 3)
    (E z zb kap Φu τ xa g absτ p pinv cm1 s1 s2 sD : R)
    (tate_3_2_6_2 : E * absτ = Φu * τ ∧ absτ * absτ = p) (hp : p * pinv = 1)
    (hecke_tame : Φu = z * kap ∧ kap * kap = s1)
    (trace_split : τ = xa * g ∧ xa * xa = s2 ^ e)
    (gsq : g * g = (if e = 2 then p else if e = 1 then -cm1 * zb * p else -cm1 * z * p))
    (hz : z * zb = 1)
    (QS : QModel.Setting) (hodd : QS.c % 2 = 1) (D : GI) (s1' sD' sym c : Int)
    (hs1 : IsQuad ⟨QS.c, QS.d⟩ (ofInt ((-1) ^ (e + 1)) * D) s1') (hsD : IsQuad ⟨QS.c, QS.d⟩ D sD')
    (hs1R : s1 = ((s1' : Int) : R)) (hsDR : sD = ((sD' : Int) : R))
    (hsym : IsQuad ⟨QS.c, QS.d⟩ (-(conj ⟨QS.c, QS.d⟩)) sym) (hs2R : s2 = ((sym : Int) : R))
    (hχ : QS.chi (ofInt (-1)) = ofInt c) (hcm1 : cm1 = ((c : Int) : R)) :
    E * E = z ^ e * (if e = 2 then sD else -sD) := by
  have hn : (⟨QS.c, QS.d⟩ : GI).norm = QS.p := by simp only [norm]; have := QS.norm; omega
  have h4 : (⟨QS.c, QS.d⟩ : GI).norm % 4 = 1 := by rw [hn]; have := QS.mod4; omega
  have h5 : 5 ≤ (⟨QS.c, QS.d⟩ : GI).norm := by rw [hn]; have := QModel.p_ge QS; omega
  have hsign := lemmaJ_sign_proved QS.prime (by have := QS.norm; omega) QS.mod4 hodd hsym
  have hcm : c = sym := by
    rw [quartic_neg_one] at hχ
    have : c = if QS.m % 2 = 0 then 1 else -1 := by
      have := congrArg GI.re hχ
      simpa [ofInt] using this.symm
    rw [this, hsign]
    unfold QModel.Setting.m
    split <;> split <;> omega
  have hsq : sym = 1 ∨ sym = -1 := by rw [hsign]; split <;> simp
  have hcs : cm1 = s2 := by rw [hcm1, hs2R, hcm]
  have hs2 : s2 * s2 = 1 := by rw [hs2R]; exact int_sq_one hsq
  have euler_m1 : s1 = sD := by rw [hs1R, hsDR, quad_sign_free h4 h5 e hs1 hsD]
  obtain ⟨hE, hτ⟩ := tate_3_2_6_2
  obtain ⟨hΦ, hk⟩ := hecke_tame
  obtain ⟨hτs, hx⟩ := trace_split
  have key : E * E * p = z * z * sD * s2 ^ e * (g * g) := by
    rw [← hτ]
    have : E * absτ * (E * absτ) = Φu * τ * (Φu * τ) := by rw [hE]
    have h2 : Φu * τ * (Φu * τ) = z * z * (kap * kap) * (xa * xa) * (g * g) := by rw [hΦ, hτs]; grind
    rw [h2, hk, hx, euler_m1] at this
    grind
  have hEE : E * E = E * E * p * pinv := by rw [Semiring.mul_assoc, hp, Semiring.mul_one]
  rw [hEE, key, gsq, hcs]
  rcases he with rfl | rfl | rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind
  · simp only [↓reduceIte]
    grind
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind

/-- **Lemma P at an inert `πⱼ = -q`**, as `PropQ.lemmaP_inert`, with `euler_m1 : s1 = sD` proved: `π = -q` has norm
`q² ≡ 1 (mod 4)` and `s1 = ((-1)^{e+1} D/π)₂`, `sD = (D/π)₂` are images of `IsQuad` symbols -/
theorem lemmaP_inert_proved (e : Nat) (he : e = 1 ∨ e = 2 ∨ e = 3) (E kap Φu τ xi absτ q qinv s1 sD : R)
    (tate_3_2_6_2 : E * absτ = Φu * τ ∧ absτ * absτ = q * q) (hq : q * qinv = 1)
    (hecke_tame : Φu = -kap ∧ kap * kap = s1)
    (trace_inert : τ = q * xi ∧ xi * xi = 1)
    (qn : Nat) (hqn : qn % 2 = 1) (h3 : 3 ≤ qn) (D : GI) (s1' sD' : Int)
    (hs1 : IsQuad (ofInt (-(qn : Int))) (ofInt ((-1) ^ (e + 1)) * D) s1') (hsD : IsQuad (ofInt (-(qn : Int))) D sD')
    (hs1R : s1 = ((s1' : Int) : R)) (hsDR : sD = ((sD' : Int) : R)) :
    E * E = (-1 : R) ^ e * (if e = 2 then sD else -sD) := by
  have hn : (ofInt (-(qn : Int)) : GI).norm = (qn : Int) * qn := by simp only [norm, ofInt]; grind
  have h4 : (ofInt (-(qn : Int)) : GI).norm % 4 = 1 := by
    rw [hn]
    obtain ⟨k, hk⟩ : ∃ k, qn = 2 * k + 1 := ⟨qn / 2, by omega⟩
    have : (qn : Int) * qn = 4 * ((k : Int) * k + k) + 1 := by rw [hk]; push_cast; grind
    omega
  have h5 : 5 ≤ (ofInt (-(qn : Int)) : GI).norm := by
    rw [hn]
    have : (3 : Int) ≤ qn := by exact_mod_cast h3
    have := Int.mul_le_mul this this (by omega) (by omega)
    omega
  have euler_m1 : s1 = sD := by rw [hs1R, hsDR, quad_sign_free h4 h5 e hs1 hsD]
  obtain ⟨hE, hτ⟩ := tate_3_2_6_2
  obtain ⟨hΦ, hk⟩ := hecke_tame
  obtain ⟨hτs, hx⟩ := trace_inert
  have key : E * E * (q * q) = sD * (q * q) := by
    rw [← hτ]
    have : E * absτ * (E * absτ) = Φu * τ * (Φu * τ) := by rw [hE]
    have h2 : Φu * τ * (Φu * τ) = (kap * kap) * (xi * xi) * (q * q) := by rw [hΦ, hτs]; grind
    rw [h2, hk, hx, euler_m1] at this
    grind
  have hEE : E * E = E * E * (q * q) * (qinv * qinv) := by
    have : q * q * (qinv * qinv) = 1 := by grind
    rw [Semiring.mul_assoc, this, Semiring.mul_one]
  have hs : sD = sD * (q * q) * (qinv * qinv) := by
    have : q * q * (qinv * qinv) = 1 := by grind
    rw [Semiring.mul_assoc, this, Semiring.mul_one]
  rw [hEE, key, ← hs]
  rcases he with rfl | rfl | rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind
  · simp only [↓reduceIte]
    grind
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    grind

/-- the symbol at `π = 1 + 2i` of norm 5: `(-π̄/π)₂ = -1 = (-1)^{(5-1)/4}` -/
theorem isQuad_five : IsQuad ⟨1, 2⟩ (-(conj ⟨1, 2⟩)) (-1) :=
  ⟨Or.inr (Or.inr rfl), ⟨ofInt (-2), by decide⟩⟩

theorem sign_five : (-1 : Int) = if (((5 : Nat) : Int) - 1) / 4 % 2 = 0 then 1 else -1 :=
  lemmaJ_sign_proved (A := 1) (B := 2) (p := 5) (QModel.prime_of_bdd (by decide) (by decide)) (by decide) (by decide) (by decide) isQuad_five

/-- the other value does not satisfy Euler's criterion at `π = 1 + 2i` -/
theorem not_isQuad_five : ¬ IsQuad ⟨1, 2⟩ (-(conj ⟨1, 2⟩)) 1 := fun h =>
  absurd (quad_unique (by decide) h isQuad_five) (by decide)

end ThetaLaws.Congruences.PropQSign

#print axioms ThetaLaws.Congruences.PropQSign.dv_zero
#print axioms ThetaLaws.Congruences.PropQSign.dv_add
#print axioms ThetaLaws.Congruences.PropQSign.dv_sub
#print axioms ThetaLaws.Congruences.PropQSign.dv_mul_left
#print axioms ThetaLaws.Congruences.PropQSign.dv_mul_right
#print axioms ThetaLaws.Congruences.PropQSign.dv_pow_sub
#print axioms ThetaLaws.Congruences.PropQSign.dv_of_norm_dvd
#print axioms ThetaLaws.Congruences.PropQSign.int_of_dv
#print axioms ThetaLaws.Congruences.PropQSign.small_unique
#print axioms ThetaLaws.Congruences.PropQSign.quad_unique
#print axioms ThetaLaws.Congruences.PropQSign.quad_mul
#print axioms ThetaLaws.Congruences.PropQSign.ofInt_pow
#print axioms ThetaLaws.Congruences.PropQSign.neg_one_pow_even
#print axioms ThetaLaws.Congruences.PropQSign.quad_neg_one
#print axioms ThetaLaws.Congruences.PropQSign.norm_ge_five
#print axioms ThetaLaws.Congruences.PropQSign.quad_residue
#print axioms ThetaLaws.Congruences.PropQSign.not_dvd_A
#print axioms ThetaLaws.Congruences.PropQSign.coprime_BA
#print axioms ThetaLaws.Congruences.PropQSign.sign_core
#print axioms ThetaLaws.Congruences.PropQSign.lemmaJ_sign_proved
#print axioms ThetaLaws.Congruences.PropQSign.quartic_neg_one
#print axioms ThetaLaws.Congruences.PropQSign.quad_one
#print axioms ThetaLaws.Congruences.PropQSign.quad_sign_free
#print axioms ThetaLaws.Congruences.PropQSign.int_sq_one
#print axioms ThetaLaws.Congruences.PropQSign.lemmaP_split_proved
#print axioms ThetaLaws.Congruences.PropQSign.lemmaP_inert_proved
#print axioms ThetaLaws.Congruences.PropQSign.isQuad_five
#print axioms ThetaLaws.Congruences.PropQSign.sign_five
#print axioms ThetaLaws.Congruences.PropQSign.not_isQuad_five
