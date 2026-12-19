import ThetaLaws.Sqrt2.Law160

/-!
# Law (186): the sign of the products of the `λ`-division values over `ℚ(√-7)`

`proofs/sqrt-7-division.md`. On `E : y² = x³ - 35x - 98`, with 2-torsion `7`, `e` and `ē`, the products
`R_e = Π (x(P) - e)` over `(E[λ] ∖ 0)/±` have `λ R_e = s c_e^m` with `c_7 = 4√-7`, `c_e = θ̄²√-7` and `s = ±1`.
Reduction modulo a prime `λ`, Deuring's theorem and the Grössencharakter `ψ(λ) = λ` at `λ ≡ □ (mod √-7)` give
`s = (xy/n)` for `λ = x + y√-7`, `n = x² + 7y²`, and the product over the primes of `n` keeps this form. Lean proves
`(xy/n) = χ₋₄(x + y)` at `(x/7) = 1`. The formal group, Deuring's theorem, the character and the laws of the Jacobi
symbol are cited.
-/

namespace ThetaLaws.Sqrt7

open ThetaLaws.Congruent ThetaLaws.Sqrt2

/-- `(a/7) = 1` at `a ≡ 1, 2, 4 (mod 7)` -/
theorem qr7 (S : Jacobi) {a : Int} (h : a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4) : S.J a 7 = 1 := by
  have hp := S.period (a % 7) (a / 7) 7 (by decide)
  rw [show a % 7 + a / 7 * ((7 : Nat) : Int) = a by omega] at hp
  rw [hp]
  rcases h with h | h | h <;> rw [h]
  · exact S.one (by decide)
  · rw [S.two 7 (by decide)]; decide
  · rw [show (4 : Int) = 2 * 2 by decide, S.mul _ _ _ (by decide), S.two 7 (by decide)]; decide

theorem coprime_seven {m : Nat} (h : m % 7 ≠ 0) : Nat.Coprime 7 m := by
  rw [Nat.Coprime, Nat.gcd_rec]
  have : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
  rcases this with h | h | h | h | h | h <;> rw [h] <;> decide

theorem natAbs_mod7 {a : Int} (h : a % 7 ≠ 0) : a.natAbs % 7 ≠ 0 := by omega

/-- `(7/|a|) = χ₋₄(a)` for odd `a` with `(a/7) = 1`, by reciprocity -/
theorem seven_sym (S : Jacobi) {a : Int} (ha : a % 2 = 1) (h7 : a % 7 ≠ 0) (hJ : S.J a 7 = 1) :
    S.J 7 a.natAbs = Sqrt2.chi4 a := by
  have hA : a.natAbs % 2 = 1 := by omega
  have hc : Nat.Coprime 7 a.natAbs := coprime_seven (by omega)
  have hr : S.J 7 a.natAbs * S.J a.natAbs 7 = if a.natAbs % 4 = 3 then -1 else 1 := by
    have := S.recip 7 a.natAbs (by decide) hA hc; simpa using this
  have hv : S.J (sgn a) 7 = if 0 < a then 1 else -1 := by rw [S.sgn_val a (by decide)]; split <;> decide
  have hs := S.split_sgn a (n := 7) (by decide)
  have h7s := S.sign 7 a.natAbs hA (by simpa using hc)
  have hAs := S.sign (a.natAbs : Int) 7 (by decide) (by simpa using hc.symm)
  rw [hJ, hv] at hs
  simp only [Sqrt2.chi4]
  rcases h7s with h1 | h1 <;> rcases hAs with h2 | h2 <;> rw [h1] <;> rw [h1, h2] at hr <;> rw [h2] at hs <;>
    by_cases P : 0 < a <;> simp only [P, ↓reduceIte] at hs <;> split at hr <;> split <;> omega

set_option maxHeartbeats 1000000 in
/-- **Law (186), the symbol.** At `n = x² + 7y²` odd with `gcd(x, y) = 1` and `x ≡ 1, 2, 4 (mod 7)`,
`(xy/n) = χ₋₄(x + y)`: `χ₋₄(x)` times `(2/n) = -1` at `y ≡ 2 (mod 4)` for `y` even, and `χ₋₄(y)` times
`(2/n) = -1` at `x ≡ 2 (mod 4)` for `y` odd, with `(x'/n) = 1` for the odd part `x'` of `x`. -/
theorem law186_symbol (S : Jacobi) {x y : Int} (hx7 : x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4)
    (hodd : (x + y) % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    S.J (x * y) (x * x + 7 * (y * y)).natAbs = Sqrt2.chi4 (x + y) := by
  have hxx : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hyy0 : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hJx7 := qr7 S hx7
  generalize hN : (x * x + 7 * (y * y)).natAbs = N
  have hNi : (N : Int) = x * x + 7 * (y * y) := by omega
  by_cases hy : y % 2 = 0
  · have hx : x % 2 = 1 := by omega
    have hx8 := odd_sq_mod8 hx
    have hy16 := sq_even_mod16 hy
    have hNodd : N % 2 = 1 := by omega
    have hN4 : N % 4 = 1 := by split at hy16 <;> omega
    have hJ2 : S.J 2 N = if y % 4 = 2 then -1 else 1 := by
      rw [S.two N hNodd]
      by_cases hy2 : y % 4 = 2 <;> simp only [hy2, ↓reduceIte] at hy16 ⊢
      · have : N % 8 = 5 := by omega
        simp [this]
      · have : N % 8 = 1 := by omega
        simp [this]
    obtain ⟨e, y', hye, hy'⟩ := two_pow_mul_odd y.natAbs y (Nat.le_refl _) hy0
    have he : 1 ≤ e := by
      rcases e with _ | e
      · simp at hye; omega
      · omega
    have hy4 := two_pow_mul_mod4 hy' he
    rw [← hye] at hy4
    have hY'Y : y'.natAbs ∣ y.natAbs := by rw [hye, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
    have hX7 : Nat.Coprime x.natAbs 7 := (coprime_seven (by omega)).symm
    have hcX : Nat.Coprime x.natAbs N := by
      apply coprime_of (c := 7 * (y.natAbs * y.natAbs)) (Nat.Coprime.mul_right hX7 (Nat.Coprime.mul_right hg hg))
      intro g ga gd
      have h1 : (g : Int) ∣ x := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ 7 * (y * y) := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ x * x)
        rwa [show (N : Int) - x * x = 7 * (y * y) by omega] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hgY : Nat.Coprime y'.natAbs x.natAbs := Nat.Coprime.coprime_dvd_left hY'Y hg.symm
    have hcY : Nat.Coprime y'.natAbs N := by
      apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hgY hgY)
      intro g ga gd
      have h1 : (g : Int) ∣ y' := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ x * x := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ 7 * y * 2 ^ e * y')
        rwa [show (N : Int) - 7 * y * 2 ^ e * y' = x * x by rw [hNi]; grind] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hJX := signed_residue S hx hNodd hcX (k := 7) (t := y) (K := x) (by rw [hNi]; grind) hg.symm
    have hJY := signed_residue S hy' hNodd hcY (k := 1) (t := x) (K := 7 * y * 2 ^ e)
      (by rw [hNi]; grind) hgY.symm
    have h7 := seven_sym S hx (by omega) hJx7
    have hsplit : S.J (x * y) N = S.J x N * (S.J 2 N ^ e * S.J y' N) := by
      rw [S.mul _ _ _ hNodd, hye, S.two_pow_mul e y' hNodd]
    rw [hsplit, hJX, hJY, h7, S.one (by omega : y'.natAbs % 2 = 1), hJ2]
    have hN43 : ¬ N % 4 = 3 := by omega
    simp only [hN43, and_false, ↓reduceIte, Int.one_mul, Int.mul_one, Sqrt2.chi4]
    by_cases he1 : e = 1
    · subst he1
      have hy2 : y % 4 = 2 := by simpa using hy4
      simp only [hy2, ↓reduceIte, Int.pow_one]
      split <;> split <;> omega
    · have hy2 : y % 4 ≠ 2 := by simp only [he1, ↓reduceIte] at hy4; omega
      simp only [hy2, ↓reduceIte, Int.one_pow, Int.mul_one]
      split <;> split <;> omega
  · have hy1 : y % 2 = 1 := by omega
    have hxe : x % 2 = 0 := by omega
    have hy8 := odd_sq_mod8 hy1
    have hx16 := sq_even_mod16 hxe
    have hNodd : N % 2 = 1 := by omega
    have hN4 : N % 4 = 3 := by split at hx16 <;> omega
    have hJ2 : S.J 2 N = if x % 4 = 2 then -1 else 1 := by
      rw [S.two N hNodd]
      by_cases hx2 : x % 4 = 2 <;> simp only [hx2, ↓reduceIte] at hx16 ⊢
      · have : N % 8 = 3 := by omega
        simp [this]
      · have : N % 8 = 7 := by omega
        simp [this]
    obtain ⟨a, x', hxa, hx'⟩ := two_pow_mul_odd x.natAbs x (Nat.le_refl _) (by omega)
    have ha : 1 ≤ a := by
      rcases a with _ | a
      · simp at hxa; omega
      · omega
    have hx4 := two_pow_mul_mod4 hx' ha
    rw [← hxa] at hx4
    have hX'X : x'.natAbs ∣ x.natAbs := by rw [hxa, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
    have hx'7 : x' % 7 ≠ 0 := by
      intro h
      have h1 : (7 : Int) ∣ x' := Int.dvd_of_emod_eq_zero h
      have h2 : (7 : Int) ∣ x := hxa ▸ Int.dvd_mul_of_dvd_right h1
      omega
    have hJx'7 : S.J x' 7 = 1 := by
      have h27 : S.J 2 7 = 1 := by rw [S.two 7 (by decide)]; decide
      have := S.two_pow_mul a x' (n := 7) (by decide)
      rw [← hxa, hJx7, h27, Int.one_pow, Int.one_mul] at this
      exact this.symm
    have hX7 : Nat.Coprime x'.natAbs 7 := (coprime_seven (natAbs_mod7 hx'7)).symm
    have hgX : Nat.Coprime x'.natAbs y.natAbs := Nat.Coprime.coprime_dvd_left hX'X hg
    have hcX : Nat.Coprime x'.natAbs N := by
      apply coprime_of (c := 7 * (y.natAbs * y.natAbs)) (Nat.Coprime.mul_right hX7 (Nat.Coprime.mul_right hgX hgX))
      intro g ga gd
      have h1 : (g : Int) ∣ x' := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ 7 * (y * y) := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ 2 ^ a * 2 ^ a * x' * x')
        rwa [show (N : Int) - 2 ^ a * 2 ^ a * x' * x' = 7 * (y * y) by rw [hNi, hxa]; grind] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hcY : Nat.Coprime y.natAbs N := by
      apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hg.symm hg.symm)
      intro g ga gd
      have h1 : (g : Int) ∣ y := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ x * x := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ 7 * y * y)
        rwa [show (N : Int) - 7 * y * y = x * x by rw [hNi]; grind] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hJX := signed_residue S hx' hNodd hcX (k := 7) (t := y) (K := 2 ^ a * 2 ^ a * x')
      (by rw [hNi, hxa]; grind) hgX.symm
    have hJY := signed_residue S hy1 hNodd hcY (k := 1) (t := x) (K := 7 * y) (by rw [hNi]; grind) hg
    have h7 := seven_sym S hx' hx'7 hJx'7
    have hsplit : S.J (x * y) N = S.J 2 N ^ a * S.J x' N * S.J y N := by
      rw [S.mul _ _ _ hNodd, hxa, S.two_pow_mul a x' hNodd]
    rw [hsplit, hJX, hJY, h7, S.one (by omega : y.natAbs % 2 = 1), hJ2]
    simp only [hN4, and_true, Int.mul_one, Sqrt2.chi4]
    by_cases ha1 : a = 1
    · subst ha1
      have hx2 : x % 4 = 2 := by simpa using hx4
      simp only [hx2, ↓reduceIte, Int.pow_one]
      repeat' split
      all_goals omega
    · have hx2 : x % 4 ≠ 2 := by simp only [ha1, ↓reduceIte] at hx4; omega
      simp only [hx2, ↓reduceIte, Int.one_pow, Int.one_mul]
      repeat' split
      all_goals omega

end ThetaLaws.Sqrt7
