import ThetaLaws.Ternary.JacobiLaws
import ThetaLaws.Congruent.QuarticGauss

/-!
# Biquadratic reciprocity for `λ = -3`, and (26) without it

`quartic_neg3` of `Biquadratic.lean` takes `BiquadraticReciprocity` for the one pair it needs: `λ = -3` and a primary
prime `π` of prime norm `p ≡ 1 (mod 12)`. This file proves that case, in core Lean, by the Gauss-sum proof of
Ireland and Rosen (Ch. 9, §9) in the group algebra `ℤ[i][ℤ/p]` (`ThetaLaws.Congruent.QuarticGauss`):

* `bqr_neg3`: if `π ≡ 1 (mod 1 + i)³` has prime norm `p ≡ 1 (mod 12)`, `(-3)^{(p-1)/4} ≡ s` and `π² ≡ e (mod 3)`
  with `s, e = ±1`, then `s = e`. That is `χ_π(-3) = χ_{-3}(π)`, with `χ_{-3}(π) = π² mod 3` by `f9_step`;
* `quartic_neg3'`: `quartic_neg3` with no `bqr`;
* `Law26HypB`: `Law26Hyp` without its fourth field, proved by `law26HypB`;
* `v_symbol'`, `quartic_eq_two_h'`, `law26_first_line'`, `law26_first_line_M'`: the theorems of `Biquadratic.lean` that
  take `Law26Hyp`, with `Law26HypB`, so with every hypothesis proved.

The general `BiquadraticReciprocity` (any two primary primes, including those of norm `q²` with `q ≡ 3 (mod 4)`) is
not proved; see the section `Classical inputs` of `docs/lean.md`.
-/

namespace ThetaLaws.Ternary

open ThetaLaws.Congruences

/-- the first three fields of `Law26Hyp`, which are theorems (`eulerCriterion_leg`, `jacobiReciprocity`,
`secondSupplement`) -/
structure Law26HypB : Prop where
  euler : EulerCriterion
  jacobi : JacobiReciprocity
  second : SecondSupplement

theorem law26HypB : Law26HypB := ⟨eulerCriterion_leg, jacobiReciprocity, secondSupplement⟩

/-- **Biquadratic reciprocity for `λ = -3`** -/
theorem bqr_neg3 {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) (π : ZI) (hπ : π.norm = p) (hpr : ZI.Primary π)
    {s e : Int} (hs : IsSign s) (he : IsSign e) (hd : (p : Int) ∣ (-3) ^ ((p - 1) / 4) - s)
    (hf : ZI.ModEq ⟨-3, 0⟩ (π.pow 2) (ZI.ofInt e)) : s = e := by
  have hp2 := hp.1
  have h5 : 5 ≤ p := by omega
  let S : Congruent.QModel.Setting := ⟨π.re, π.im, p, hp, by have := hπ; unfold ZI.norm at this; exact this, by omega⟩
  obtain ⟨g, hg⟩ := hpr.2
  obtain ⟨w, hw⟩ := hf
  have hprim : ∃ g' : Congruent.GI, (⟨S.c, S.d⟩ : Congruent.GI) - 1 = 2 * g' := by
    refine ⟨⟨-g.re - g.im, g.re - g.im⟩, ?_⟩
    have r := congrArg ZI.re hg
    have i := congrArg ZI.im hg
    simp only [ZI.sub_re, ZI.sub_im, ZI.mul_re, ZI.mul_im, ZI.ofInt] at r i
    apply Congruent.GI.ext'
    · show π.re - 1 = 2 * (-g.re - g.im) - 0 * (g.re - g.im)
      omega
    · show π.im - 0 = 2 * (g.re - g.im) + 0 * (-g.re - g.im)
      omega
  have hf9 : ∃ w' : Congruent.GI, (⟨S.c, S.d⟩ : Congruent.GI) * ⟨S.c, S.d⟩ - Congruent.GI.ofInt e = ⟨-3, 0⟩ * w' := by
    refine ⟨⟨w.re, w.im⟩, ?_⟩
    have e2 : π.pow 2 = π * π := by
      apply ZI.ext' <;> simp only [ZI.pow, ZI.ofInt, ZI.mul_re, ZI.mul_im] <;> grind
    rw [e2] at hw
    have r := congrArg ZI.re hw
    have i := congrArg ZI.im hw
    simp only [ZI.sub_re, ZI.sub_im, ZI.mul_re, ZI.mul_im, ZI.ofInt] at r i
    apply Congruent.GI.ext'
    · simp only [Congruent.GI.sub_re, Congruent.GI.mul_re, Congruent.GI.ofInt]
      show π.re * π.re - π.im * π.im - e = -3 * w.re - 0 * w.im
      grind
    · simp only [Congruent.GI.sub_im, Congruent.GI.mul_im, Congruent.GI.ofInt]
      show π.re * π.im + π.im * π.re - 0 = -3 * w.im + 0 * w.re
      grind
  exact Congruent.QuarticGauss.neg3_sign S h5 hprim hs he hd hf9

/-- **Step 3, the symbol, without `bqr`**: if `(-3)^{(p-1)/4} ≡ s = ±1 (mod p)` then `s = -1` exactly when `3 ∣ a`,
for `p = a² + b²` with `a` odd and `p ≡ 1 (mod 12)` -/
theorem quartic_neg3' {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b : Int}
    (T : TwoSquares p a b) {s : Int} (hs : IsSign s) (hd : (p : Int) ∣ (-3) ^ ((p - 1) / 4) - s) :
    s = if a % 3 = 0 then -1 else 1 := by
  have h3 := T.three (by omega)
  have hp2 := hp.1
  have hn : (⟨a, b⟩ : ZI).norm = p := by unfold ZI.norm; exact T.eq.symm
  have hw : IsSign (if a % 3 = 0 then -1 else 1) := by unfold IsSign; split <;> simp
  have key : ∀ π : ZI, π.norm = p → ZI.Primary π →
      ZI.ModEq ⟨-3, 0⟩ (π.pow 2) (ZI.ofInt (if a % 3 = 0 then -1 else 1)) → s = if a % 3 = 0 then -1 else 1 :=
    fun π hπ hpr hf => bqr_neg3 hp h12 π hπ hpr hs hw hd hf
  rcases ZI.primary_assoc T.a_odd T.b_even (by rw [hn]; omega) with ⟨_, hpr⟩ | ⟨_, hpr⟩
  · exact key _ hn hpr (f9_step a b h3)
  · have hn' : (⟨-a, -b⟩ : ZI).norm = p := by rw [← hn]; unfold ZI.norm; simp only [Int.neg_mul_neg]
    have hf := f9_step (-a) (-b) (by omega)
    have e : (if (-a) % 3 = 0 then (-1 : Int) else 1) = (if a % 3 = 0 then -1 else 1) := by
      by_cases h : a % 3 = 0
      · simp [h, show (-a) % 3 = 0 by omega]
      · simp [h, show (-a) % 3 ≠ 0 by omega]
    rw [e] at hf
    exact key _ hn' hpr hf

section reduction

variable {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {h v : Int} (hhv : h * h + 3 * (v * v) = p)
include hp h12 hhv

/-- `(v/p) = (2/p)`: `v = ±2^e v'` with `v'` odd and `e ≥ 1`, `(v'/p) = 1` by Jacobi reciprocity, and `e ≥ 2`
forces `p ≡ 1 (mod 8)`, where `(2/p) = 1`. -/
theorem v_symbol' (H : Law26HypB) : (p : Int) ∣ v ^ ((p - 1) / 2) - 2 ^ ((p - 1) / 2) := by
  have hp2 := hp.1
  obtain ⟨hh2, hv2⟩ := hv_parity h12 hhv
  have hv0 := v_ne_zero hp hhv
  obtain ⟨e, v', he, hv'⟩ := two_adic v.natAbs (Int.natAbs_pos.2 hv0)
  have hm : (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega
  generalize (p - 1) / 4 = m at hm
  rw [hm]
  have hvv : v ^ (2 * m) = ((2 : Int) ^ (2 * m)) ^ e * (v' : Int) ^ (2 * m) := by
    rw [← pow_two_mul, ← Int.natAbs_mul_self' v, pow_two_mul, he, Int.natCast_mul, Int.natCast_pow, Int.mul_pow,
      ← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm e]
    rfl
  have hv'd : (v' : Int) ∣ v := natCast_dvd_iff.2 ⟨2 ^ e, by rw [he, Nat.mul_comm]⟩
  have jac := H.jacobi p v' h hp (by omega) hv'
    (by rw [show (p : Int) - h * h = 3 * (v * v) by omega]; exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left hv'd))
    (gcd_h hp hhv (by omega) hv'd)
  rw [hm] at jac
  rw [hvv]
  have he1 : 1 ≤ e := by
    rcases (by omega : e = 0 ∨ 1 ≤ e) with e0 | e0
    · subst e0; simp at he; omega
    · exact e0
  rcases (by omega : e = 1 ∨ 2 ≤ e) with e1 | e2
  · subst e1
    have := dvd_sub_mul (⟨0, by simp⟩ : (p : Int) ∣ (2 : Int) ^ (2 * m) - 2 ^ (2 * m)) jac
    rw [Int.mul_one] at this; rwa [Int.pow_one]
  · have h8 : p % 8 = 1 := by
      have h4 : v % 4 = 0 := by
        have : 4 ∣ v.natAbs := ⟨2 ^ (e - 2) * v', by
          rw [he, show e = 2 + (e - 2) by omega, Nat.pow_add]; simp [Nat.mul_assoc]⟩
        have := natCast_dvd_iff.2 this; omega
      obtain ⟨w, rfl⟩ : ∃ w, v = 4 * w := ⟨v / 4, by omega⟩
      have := sq_mod8_odd hh2
      have : (p : Int) = h * h + 48 * (w * w) := by rw [← hhv]; grind
      omega
    have sec := H.second p hp (by omega)
    simp only [show p % 8 = 1 ∨ p % 8 = 7 from Or.inl h8, ↓reduceIte] at sec
    rw [hm] at sec
    have t1 : (p : Int) ∣ ((2 : Int) ^ (2 * m)) ^ e - 1 := by
      have := dvd_sub_pow sec e; rwa [Int.one_pow] at this
    have t2 := dvd_sub_mul t1 jac
    rw [Int.mul_one] at t2
    exact dvd_sub_trans t2 (dvd_sub_symm sec)

/-- **Step 3, the doc's form.** `(-3/p)₄ = (h/p)(v/p) = (2h/p)`: there is a sign `s` with
`(-3)^{(p-1)/4} ≡ s ≡ (2h)^{(p-1)/2} (mod p)`. -/
theorem quartic_eq_two_h' (H : Law26HypB) :
    ∃ s, IsSign s ∧ (p : Int) ∣ (-3) ^ ((p - 1) / 4) - s ∧ (p : Int) ∣ (2 * h) ^ ((p - 1) / 2) - s := by
  have hp2 := hp.1
  have hodd : p % 2 = 1 := by omega
  have hle_h : h * h ≤ p := by have := sq_nonneg v; omega
  have hle_v : v * v ≤ p := by have := sq_nonneg h; omega
  obtain ⟨sh, hsh, eh⟩ := H.euler p h hp hodd (not_dvd_of_le hp h12 (h_ne_zero h12 hhv) hle_h)
  obtain ⟨sv, hsv, ev⟩ := H.euler p v hp hodd (not_dvd_of_le hp h12 (v_ne_zero hp hhv) (by omega))
  have e2 := v_symbol' hp h12 hhv H
  have hm : (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega
  rw [hm] at eh ev e2 ⊢
  generalize (p - 1) / 4 = m at eh ev e2 ⊢
  have base : (p : Int) ∣ h * h - (-3) * (v * v) := ⟨1, by omega⟩
  have k1 := dvd_sub_pow base m
  rw [pow_two_mul, Int.mul_pow, pow_two_mul] at k1
  -- k1 : (-3)^m v^{2m} ≡ h^{2m}
  refine ⟨sh * sv, hsh.mul hsv, ?_, ?_⟩
  · have a1 := dvd_sub_mul (dvd_sub_symm k1) (show (p : Int) ∣ sv - sv from ⟨0, by simp⟩)
    have a2 := dvd_sub_mul eh (show (p : Int) ∣ sv - sv from ⟨0, by simp⟩)
    have a4 := dvd_sub_mul (dvd_sub_mul (show (p : Int) ∣ (-3) ^ m - (-3) ^ m from ⟨0, by simp⟩) ev)
      (show (p : Int) ∣ sv - sv from ⟨0, by simp⟩)
    -- a4 : (-3)^m v^{2m} sv ≡ (-3)^m sv sv
    rw [Int.mul_assoc ((-3) ^ m) sv sv, hsv.mul_self, Int.mul_one] at a4
    have := dvd_sub_trans (dvd_sub_symm a4) (dvd_sub_trans a1 a2)
    rwa [Int.mul_comm sh sv] at this ⊢
  · rw [Int.mul_pow]
    have := dvd_sub_mul (dvd_sub_trans (dvd_sub_symm e2) ev) eh
    rwa [Int.mul_comm sv sh] at this

end reduction

/-! ## The first line of (26) -/

/-- **The first line of (26), Step 3** (`twists-28.md`): for a prime `p ≡ 1 (mod 12)`, `p = a² + b²` with `a` odd
and `a, b > 0`, and `p = h² + 3v²`:

* `(J - 2K)/4` is an integer, and it is odd exactly when `3 ∣ a`;
* `3 ∣ a` exactly when `(-3/p)₄ = -1`, read as `(-3)^{(p-1)/4} ≡ -1 (mod p)`;
* `(-3/p)₄ = -1` exactly when `(2h/p) = -1`, read as `(2h)^{(p-1)/2} ≡ -1 (mod p)`.

Weaker than Step 3 in one way: the link `M_p/√c₂ = ±(J - 2K)/4` is Step 2, which rests on Waldspurger and is not
formalized; `law26_first_line_M` takes it as a hypothesis. The sign of `h` does not matter, so `h ≡ 1 (mod 3)` is
not assumed. -/
theorem law26_first_line' (H : Law26HypB) {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b h v : Int}
    (hab : a * a + b * b = p) (ha : 0 < a) (hb : 0 < b) (ha2 : a % 2 = 1) (hb2 : b % 2 = 0)
    (hhv : h * h + 3 * (v * v) = p) :
    (J p - 2 * K p) % 4 = 0 ∧ (((J p - 2 * K p) / 4) % 2 = 1 ↔ a % 3 = 0) ∧
      (a % 3 = 0 ↔ (p : Int) ∣ (-3) ^ ((p - 1) / 4) + 1) ∧
      ((p : Int) ∣ (-3) ^ ((p - 1) / 4) + 1 ↔ (p : Int) ∣ (2 * h) ^ ((p - 1) / 2) + 1) := by
  have T := TwoSquares.ofPrime hp hab ha hb ha2 hb2
  have hp2 := hp.1
  have hp3 : 2 < p := by omega
  obtain ⟨hJ, hpar⟩ := T.parity (by omega) (hp.not_sq)
  obtain ⟨s, hs, e1, e2⟩ := quartic_eq_two_h' hp h12 hhv H
  have hq := quartic_neg3' hp h12 T hs e1
  -- `p ∣ x + 1` exactly when `x ≡ s` with `s = -1`
  have conv : ∀ x : Int, (p : Int) ∣ x - s → ((p : Int) ∣ x + 1 ↔ s = -1) := fun x hx => by
    constructor
    · intro h1
      exact IsSign.eq_of_dvd hp3 hs (Or.inr rfl) (by
        have := dvd_sub_trans (dvd_sub_symm hx) (show (p : Int) ∣ x - (-1) by rwa [Int.sub_neg])
        exact this)
    · intro h1; rw [h1] at hx; rwa [Int.sub_neg] at hx
  refine ⟨hJ, ?_, ?_, ?_⟩
  · rw [hpar]; split <;> simp_all
  · rw [conv _ e1, hq]; split <;> simp_all
  · rw [conv _ e1, conv _ e2]

/-- the same with Step 2 as a hypothesis: if `M = ±(J - 2K)/4`, which Step 2 proves for `M = M_p/√c₂`, then `M` is
odd exactly when `(2h)^{(p-1)/2} ≡ -1 (mod p)`.
Weaker: Step 2 enters as the hypothesis `step2`, `M = ±(J - 2K)/4`, with `M` an integer. -/
theorem law26_first_line_M' (H : Law26HypB) {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b h v M : Int}
    (hab : a * a + b * b = p) (ha : 0 < a) (hb : 0 < b) (ha2 : a % 2 = 1) (hb2 : b % 2 = 0)
    (hhv : h * h + 3 * (v * v) = p) (step2 : M = (J p - 2 * K p) / 4 ∨ M = -((J p - 2 * K p) / 4)) :
    (M % 2 = 1 ↔ (p : Int) ∣ (2 * h) ^ ((p - 1) / 2) + 1) := by
  obtain ⟨_, h1, h2, h3⟩ := law26_first_line' H hp h12 hab ha hb ha2 hb2 hhv
  rw [← h3, ← h2, ← h1]
  rcases step2 with rfl | rfl <;> omega


/-- **The first line of (26)** with every hypothesis proved -/
theorem law26_first_line_proved {p : Nat} (hp : IsPrime p) (h12 : p % 12 = 1) {a b h v : Int}
    (hab : a * a + b * b = p) (ha : 0 < a) (hb : 0 < b) (ha2 : a % 2 = 1) (hb2 : b % 2 = 0)
    (hhv : h * h + 3 * (v * v) = p) :
    (J p - 2 * K p) % 4 = 0 ∧ (((J p - 2 * K p) / 4) % 2 = 1 ↔ a % 3 = 0) ∧
      (a % 3 = 0 ↔ (p : Int) ∣ (-3) ^ ((p - 1) / 4) + 1) ∧
      ((p : Int) ∣ (-3) ^ ((p - 1) / 4) + 1 ↔ (p : Int) ∣ (2 * h) ^ ((p - 1) / 2) + 1) :=
  law26_first_line' law26HypB hp h12 hab ha hb ha2 hb2 hhv

end ThetaLaws.Ternary

#print axioms ThetaLaws.Ternary.law26HypB
#print axioms ThetaLaws.Ternary.bqr_neg3
#print axioms ThetaLaws.Ternary.quartic_neg3'
#print axioms ThetaLaws.Ternary.v_symbol'
#print axioms ThetaLaws.Ternary.quartic_eq_two_h'
#print axioms ThetaLaws.Ternary.law26_first_line'
#print axioms ThetaLaws.Ternary.law26_first_line_M'
#print axioms ThetaLaws.Ternary.law26_first_line_proved
