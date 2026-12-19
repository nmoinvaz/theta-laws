import ThetaLaws.Sqrt2.Law160

/-!
# Law (187): the sign of `λ³ Π ℘'(P)²` on Gross's curves `A(d)`

`proofs/class-one-division.md`. On `A(d)`, `d = 7, 11, 19, 43, 67, 163`, the product of `℘'(P)²` over
`(E[λ] ∖ 0)/±` has `λ³ Π ℘'(P)² = s (d√-d)^m` with `s = (d·ac/n)` for `λ = (a + c√-d)/2` with `(2a/d) = 1` and
`4n = a² + dc²`. Lean proves the closed form of `s` at every `d ≡ 3 (mod 4)`: `χ₋₄(x - y)` at `a = 2x`, `c = 2y`, and
at `a`, `c` odd and `d ≡ 3 (mod 8)`, `-χ₋₄(a)` at `n ≡ 1` and `χ₋₄(c)` at `n ≡ 3 (mod 4)`. The formal group,
Deuring's theorem, the Grössencharakter and the laws of the Jacobi symbol are cited.
-/

namespace ThetaLaws.ClassOne

open ThetaLaws.Congruent ThetaLaws.Sqrt2

/-- `(d/|a|) = χ₋₄(a) (a/d)` for odd `a` and `d ≡ 3 (mod 4)`, by reciprocity -/
theorem d_sym (S : Jacobi) {d : Nat} (hd : d % 4 = 3) {a : Int} (ha : a % 2 = 1) (hc : Nat.Coprime d a.natAbs) :
    S.J d a.natAbs = Sqrt2.chi4 a * S.J a d := by
  have hA : a.natAbs % 2 = 1 := by omega
  have hdo : d % 2 = 1 := by omega
  have hr := S.recip d a.natAbs hdo hA hc
  have hs := S.split_sgn a (n := d) hdo
  have hv : S.J (sgn a) d = if 0 < a then 1 else -1 := by
    rw [S.sgn_val a hdo]; split <;> simp [show d % 4 ≠ 1 by omega]
  have h1 := S.sign d a.natAbs hA (by simpa using hc)
  have h2 := S.sign (a.natAbs : Int) d hdo (by simpa using hc.symm)
  rw [hs, hv]
  simp only [Sqrt2.chi4]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hr <;> rw [h1, h2] <;>
    by_cases P : 0 < a <;> simp only [P, ↓reduceIte] <;> split at hr <;> split <;> omega

/-- `(-d/N) = 1` where `M N = u² + d v²` with `u`, `v` prime to `N` -/
theorem neg_d (S : Jacobi) {d N : Nat} {u v M : Int} (hN : N % 2 = 1) (hu : Nat.Coprime u.natAbs N)
    (hv : Nat.Coprime v.natAbs N) (h : M * N = u * u + d * (v * v)) : S.J (-(d : Int)) N = 1 := by
  have h1 : S.J (-(d : Int) * (v * v)) N = 1 := by
    rw [show -(d : Int) * (v * v) = u * u + (-M) * (N : Int) by grind, S.period _ _ _ hN, S.sq hN hu]
  rw [S.mul _ _ _ hN, S.sq hN hv, Int.mul_one] at h1
  exact h1

theorem mul_mod8 {d u : Int} (hd : d % 8 = 3 ∨ d % 8 = 7) (r : Int) (hu : u % 8 = r) :
    d * u % 8 = if d % 8 = 3 then 3 * r % 8 else 7 * r % 8 := by
  rw [Int.mul_emod, hu]; rcases hd with h | h <;> simp [h]

set_option maxHeartbeats 2000000 in
/-- `(xy/n) = χ₋₄(x + y)` at `n = x² + dy²` odd, `d ≡ 3 (mod 4)`, `(x/d) = 1`; at `d = 7` it is law186_symbol -/
theorem symbol_xy (S : Jacobi) {d : Nat} (hd : d % 4 = 3) {x y : Int} (hdx : Nat.Coprime d x.natAbs)
    (hJx : S.J x d = 1) (hodd : (x + y) % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    S.J (x * y) (x * x + d * (y * y)).natAbs = Sqrt2.chi4 (x + y) := by
  have hxx : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hyy0 : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hdy0 : 0 ≤ (d : Int) * (y * y) := Int.mul_nonneg (Int.natCast_nonneg _) hyy0
  have hd8 : (d : Int) % 8 = 3 ∨ (d : Int) % 8 = 7 := by omega
  have hdo : d % 2 = 1 := by omega
  generalize hN : (x * x + d * (y * y)).natAbs = N
  have hNi : (N : Int) = x * x + d * (y * y) := by omega
  by_cases hy : y % 2 = 0
  · have hx : x % 2 = 1 := by omega
    have hx8 := odd_sq_mod8 hx
    have hy16 := sq_even_mod16 hy
    have hdy : (d : Int) * (y * y) % 8 = if y % 4 = 2 then 4 else 0 := by
      by_cases hy2 : y % 4 = 2 <;> simp only [hy2, ↓reduceIte] at hy16 ⊢
      · rw [mul_mod8 hd8 4 (by omega)]; split <;> omega
      · rw [mul_mod8 hd8 0 (by omega)]; split <;> omega
    have hNodd : N % 2 = 1 := by split at hdy <;> omega
    have hN4 : N % 4 = 1 := by split at hdy <;> omega
    have hJ2 : S.J 2 N = if y % 4 = 2 then -1 else 1 := by
      rw [S.two N hNodd]
      by_cases hy2 : y % 4 = 2 <;> simp only [hy2, ↓reduceIte] at hdy ⊢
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
    have hcX : Nat.Coprime x.natAbs N := by
      apply coprime_of (c := d * (y.natAbs * y.natAbs))
        (Nat.Coprime.mul_right hdx.symm (Nat.Coprime.mul_right hg hg))
      intro g ga gd
      have h1 : (g : Int) ∣ x := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ d * (y * y) := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ x * x)
        rwa [show (N : Int) - x * x = d * (y * y) by omega] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hgY : Nat.Coprime y'.natAbs x.natAbs := Nat.Coprime.coprime_dvd_left hY'Y hg.symm
    have hcY : Nat.Coprime y'.natAbs N := by
      apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hgY hgY)
      intro g ga gd
      have h1 : (g : Int) ∣ y' := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ x * x := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ d * y * 2 ^ e * y')
        rwa [show (N : Int) - d * y * 2 ^ e * y' = x * x by rw [hNi]; grind] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hJX := signed_residue S hx hNodd hcX (k := d) (t := y) (K := x) (by rw [hNi]; grind) hg.symm
    have hJY := signed_residue S hy' hNodd hcY (k := 1) (t := x) (K := d * y * 2 ^ e)
      (by rw [hNi]; grind) hgY.symm
    have hD := d_sym S hd hx hdx
    rw [hJx, Int.mul_one] at hD
    have hsplit : S.J (x * y) N = S.J x N * (S.J 2 N ^ e * S.J y' N) := by
      rw [S.mul _ _ _ hNodd, hye, S.two_pow_mul e y' hNodd]
    rw [hsplit, hJX, hJY, hD, S.one (by omega : y'.natAbs % 2 = 1), hJ2]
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
    have hdy : (d : Int) * (y * y) % 8 = (d : Int) % 8 := by
      rw [mul_mod8 hd8 1 hy8]; split <;> omega
    have hNodd : N % 2 = 1 := by split at hx16 <;> omega
    have hN4 : N % 4 = 3 := by split at hx16 <;> omega
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hdx
      omega
    obtain ⟨a, x', hxa, hx'⟩ := two_pow_mul_odd x.natAbs x (Nat.le_refl _) hx0
    have ha : 1 ≤ a := by
      rcases a with _ | a
      · simp at hxa; omega
      · omega
    have hx4 := two_pow_mul_mod4 hx' ha
    rw [← hxa] at hx4
    have hX'X : x'.natAbs ∣ x.natAbs := by rw [hxa, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
    have hdx' : Nat.Coprime d x'.natAbs := Nat.Coprime.coprime_dvd_right hX'X hdx
    have hgX : Nat.Coprime x'.natAbs y.natAbs := Nat.Coprime.coprime_dvd_left hX'X hg
    have hcX : Nat.Coprime x'.natAbs N := by
      apply coprime_of (c := d * (y.natAbs * y.natAbs))
        (Nat.Coprime.mul_right hdx'.symm (Nat.Coprime.mul_right hgX hgX))
      intro g ga gd
      have h1 : (g : Int) ∣ x' := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ d * (y * y) := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ 2 ^ a * 2 ^ a * x' * x')
        rwa [show (N : Int) - 2 ^ a * 2 ^ a * x' * x' = d * (y * y) by rw [hNi, hxa]; grind] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hcY : Nat.Coprime y.natAbs N := by
      apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hg.symm hg.symm)
      intro g ga gd
      have h1 : (g : Int) ∣ y := Int.ofNat_dvd_left.mpr ga
      have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
      have h3 : (g : Int) ∣ x * x := by
        have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ d * y * y)
        rwa [show (N : Int) - d * y * y = x * x by rw [hNi]; grind] at this
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
    have hJX := signed_residue S hx' hNodd hcX (k := d) (t := y) (K := 2 ^ a * 2 ^ a * x')
      (by rw [hNi, hxa]; grind) hgX.symm
    have hJY := signed_residue S hy1 hNodd hcY (k := 1) (t := x) (K := d * y) (by rw [hNi]; grind) hg
    have hD := d_sym S hd hx' hdx'
    have hpow := S.two_pow_mul a x' (n := d) hdo
    rw [← hxa, hJx] at hpow
    have h2d := S.two d hdo
    have h2N := S.two N hNodd
    have hx'd := S.sign x' d hdo hdx'.symm
    have key : S.J 2 N ^ a * S.J x' d = if a = 1 then -1 else 1 := by
      by_cases ha1 : a = 1
      · subst ha1
        have hx2 : x % 4 = 2 := by simpa using hx4
        have hx16' : x * x % 16 = 4 := by simpa [hx2] using hx16
        simp only [Int.pow_one, ↓reduceIte] at hpow ⊢
        rw [h2N]; rw [h2d] at hpow
        rcases hx'd with h | h <;> rw [h] at hpow ⊢ <;> split at hpow <;> split <;> omega
      · have hx2 : x % 4 ≠ 2 := by simp only [ha1, ↓reduceIte] at hx4; omega
        have hx16' : x * x % 16 = 0 := by simpa [hx2] using hx16
        have hsame : S.J 2 N = S.J 2 d := by rw [h2N, h2d]; split <;> split <;> omega
        simp only [ha1, ↓reduceIte]
        rw [hsame, hpow]
    have hsplit : S.J (x * y) N = S.J 2 N ^ a * S.J x' N * S.J y N := by
      rw [S.mul _ _ _ hNodd, hxa, S.two_pow_mul a x' hNodd]
    rw [hsplit, hJX, hD, hJY, S.one (by omega : y.natAbs % 2 = 1)]
    have e : ∀ P Q A B C : Int, P * (A * (B * Q)) * (C * 1) = (P * Q) * (A * B) * C := by intros; grind
    rw [e, key]
    simp only [hN4, and_true, Sqrt2.chi4]
    by_cases ha1 : a = 1
    · subst ha1
      have hx2 : x % 4 = 2 := by simpa using hx4
      simp only [↓reduceIte]
      repeat' split
      all_goals omega
    · have hx2 : x % 4 ≠ 2 := by simp only [ha1, ↓reduceIte] at hx4; omega
      simp only [ha1, ↓reduceIte]
      repeat' split
      all_goals omega

/-- **Law (187), `a`, `c` even.** At `a = 2x`, `c = 2y`, `(d·4xy/n) = (d·xy/n) = χ₋₄(x - y)`, as `(d/n) = χ₋₄(n)`. -/
theorem law187_even (S : Jacobi) {d : Nat} (hd : d % 4 = 3) {x y : Int} (hdx : Nat.Coprime d x.natAbs)
    (hJx : S.J x d = 1) (hodd : (x + y) % 2 = 1) (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    S.J (d * (x * y)) (x * x + d * (y * y)).natAbs = Sqrt2.chi4 (x - y) := by
  have hxy := symbol_xy S hd hdx hJx hodd hg hy0
  have hxx : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hyy0 : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hdy0 : 0 ≤ (d : Int) * (y * y) := Int.mul_nonneg (Int.natCast_nonneg _) hyy0
  generalize hN : (x * x + d * (y * y)).natAbs = N at hxy ⊢
  have hNi : (N : Int) = x * x + d * (y * y) := by omega
  have hd8 : (d : Int) % 8 = 3 ∨ (d : Int) % 8 = 7 := by omega
  have hN4 : (N : Int) % 4 = if y % 2 = 0 then 1 else 3 := by
    by_cases hy : y % 2 = 0
    · have hx8 := odd_sq_mod8 (show x % 2 = 1 by omega)
      have := sq_even_mod4 hy
      have hdy : (d : Int) * (y * y) % 8 =
          if (d : Int) % 8 = 3 then 3 * (y * y % 8) % 8 else 7 * (y * y % 8) % 8 :=
        mul_mod8 hd8 _ rfl
      simp only [hy, ↓reduceIte]; split at hdy <;> omega
    · have hy8 := odd_sq_mod8 (show y % 2 = 1 by omega)
      have hx4 := sq_even_mod4 (show x % 2 = 0 by omega)
      have hdy := mul_mod8 hd8 1 hy8
      simp only [hy, ↓reduceIte]; split at hdy <;> omega
  have hNodd : N % 2 = 1 := by split at hN4 <;> omega
  have hcx : Nat.Coprime x.natAbs N := by
    apply coprime_of (c := d * (y.natAbs * y.natAbs)) (Nat.Coprime.mul_right hdx.symm (Nat.Coprime.mul_right hg hg))
    intro g ga gd
    have h1 : (g : Int) ∣ x := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
    have h3 : (g : Int) ∣ d * (y * y) := by
      have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ x * x)
      rwa [show (N : Int) - x * x = d * (y * y) by omega] at this
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
  have hcy : Nat.Coprime y.natAbs N := by
    apply coprime_of (c := x.natAbs * x.natAbs) (Nat.Coprime.mul_right hg.symm hg.symm)
    intro g ga gd
    have h1 : (g : Int) ∣ y := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ (N : Int) := Int.natCast_dvd_natCast.mpr gd
    have h3 : (g : Int) ∣ x * x := by
      have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ d * y * y)
      rwa [show (N : Int) - d * y * y = x * x by rw [hNi]; grind] at this
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
  have hnd := neg_d S (d := d) (M := 1) hNodd hcx hcy (by rw [hNi]; grind)
  have hdN : S.J d N = S.J (-1) N := by
    rw [show (d : Int) = -1 * -(d : Int) by grind, S.mul _ _ _ hNodd, hnd, Int.mul_one]
  rw [S.mul _ _ _ hNodd, hdN, hxy, S.neg_one N hNodd]
  simp only [Sqrt2.chi4]
  by_cases hy : y % 2 = 0
  · simp only [hy, ↓reduceIte] at hN4
    have hx8 := odd_sq_mod8 (show x % 2 = 1 by omega)
    repeat' split
    all_goals omega
  · simp only [hy, ↓reduceIte] at hN4
    repeat' split
    all_goals omega

set_option maxHeartbeats 2000000 in
/-- **Law (187), `a`, `c` odd.** At `4n = a² + dc²` with `a`, `c` odd, `d ≡ 3 (mod 8)` and `(2a/d) = 1`,
`(d·ac/n)` is `-χ₋₄(a)` at `n ≡ 1` and `χ₋₄(c)` at `n ≡ 3 (mod 4)`: `(d/n) = χ₋₄(n)`, `(a/n)` is `(2/d) χ₋₄(a)` or
`(2/d)` from `n ≡ d t₁² (mod a)` with `t₁ = c(a + 1)/2`, and `(c/n)` is `1` or `χ₋₄(c)` from `n ≡ t₂² (mod c)` with
`t₂ = a(c + 1)/2`. -/
theorem law187_odd (S : Jacobi) {d : Nat} (hd : d % 8 = 3) {a c : Int} {N : Nat}
    (hN : 4 * (N : Int) = a * a + d * (c * c)) (ha : a % 2 = 1) (hc : c % 2 = 1)
    (hg : Nat.Coprime a.natAbs c.natAbs) (hda : Nat.Coprime d a.natAbs) (hJ : S.J (2 * a) d = 1) :
    S.J (d * (a * c)) N = if N % 4 = 1 then -Sqrt2.chi4 a else Sqrt2.chi4 c := by
  have hdo : d % 2 = 1 := by omega
  have ha8 := odd_sq_mod8 ha
  have hc8 := odd_sq_mod8 hc
  have hd8 : (d : Int) % 8 = 3 ∨ (d : Int) % 8 = 7 := by omega
  have hdc := mul_mod8 hd8 1 hc8
  have hdc3 : (d : Int) * (c * c) % 8 = 3 := by
    rw [hdc]; simp [show (d : Int) % 8 = 3 by omega]
  have hNodd : N % 2 = 1 := by omega
  obtain ⟨α, rfl⟩ : ∃ α, a = 2 * α + 1 := ⟨a / 2, by omega⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, c = 2 * γ + 1 := ⟨c / 2, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : Int, (d : Int) = 4 * D + 3 := ⟨((d : Int) - 3) / 4, by omega⟩
  have hcA : Nat.Coprime (2 * α + 1).natAbs N := by
    apply coprime_of (c := d * ((2 * γ + 1).natAbs * (2 * γ + 1).natAbs))
      (Nat.Coprime.mul_right hda.symm (Nat.Coprime.mul_right hg hg))
    intro g ga gd
    have h1 : (g : Int) ∣ 2 * α + 1 := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ 4 * (N : Int) := Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr gd)
    have h3 : (g : Int) ∣ d * ((2 * γ + 1) * (2 * γ + 1)) := by
      have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ (2 * α + 1) * (2 * α + 1))
      rwa [show 4 * (N : Int) - (2 * α + 1) * (2 * α + 1) = d * ((2 * γ + 1) * (2 * γ + 1)) by omega] at this
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
  have hcC : Nat.Coprime (2 * γ + 1).natAbs N := by
    apply coprime_of (c := (2 * α + 1).natAbs * (2 * α + 1).natAbs) (Nat.Coprime.mul_right hg.symm hg.symm)
    intro g ga gd
    have h1 : (g : Int) ∣ 2 * γ + 1 := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ 4 * (N : Int) := Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr gd)
    have h3 : (g : Int) ∣ (2 * α + 1) * (2 * α + 1) := by
      have := Int.dvd_sub h2 (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ d * (2 * γ + 1) * (2 * γ + 1))
      rwa [show 4 * (N : Int) - d * (2 * γ + 1) * (2 * γ + 1) = (2 * α + 1) * (2 * α + 1) by rw [hN]; grind]
        at this
    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h3
  have hunit : ∀ u : Int, Nat.Coprime (u + 1).natAbs (2 * u + 1).natAbs := by
    intro u
    apply coprime_of (c := 1) (Nat.coprime_one_right _)
    intro g ga gb
    have h1 : (g : Int) ∣ u + 1 := Int.ofNat_dvd_left.mpr ga
    have h2 : (g : Int) ∣ 2 * u + 1 := Int.ofNat_dvd_left.mpr gb
    have := Int.dvd_sub (Int.dvd_mul_of_dvd_right h1 : (g : Int) ∣ 2 * (u + 1)) h2
    rw [show 2 * (u + 1) - (2 * u + 1) = 1 by omega] at this
    exact Int.ofNat_dvd_left.mp this
  have ht1 : Nat.Coprime ((2 * γ + 1) * (α + 1)).natAbs (2 * α + 1).natAbs := by
    rw [Int.natAbs_mul]; exact (Nat.Coprime.mul_right hg (hunit α).symm).symm
  have ht2 : Nat.Coprime ((2 * α + 1) * (γ + 1)).natAbs (2 * γ + 1).natAbs := by
    rw [Int.natAbs_mul]; exact (Nat.Coprime.mul_right hg.symm (hunit γ).symm).symm
  have hJA := signed_residue S ha hNodd hcA (k := d) (t := (2 * γ + 1) * (α + 1))
    (K := -(α + 2 + 2 * D * α + 3 * D) - (γ * γ + γ) * d * (2 * α + 3)) (by
      have : 4 * ((N : Int) - (d * (((2 * γ + 1) * (α + 1)) * ((2 * γ + 1) * (α + 1))) +
          (-(α + 2 + 2 * D * α + 3 * D) - (γ * γ + γ) * d * (2 * α + 3)) * (2 * α + 1))) = 0 := by
        rw [Int.mul_sub, hN]; rw [hD]; grind
      omega) ht1
  have hJC := signed_residue S hc hNodd hcC (k := 1) (t := (2 * α + 1) * (γ + 1))
    (K := 2 * D * γ + D + γ - (α * α + α) * ((2 * γ + 1) + 2)) (by
      have : 4 * ((N : Int) - (1 * (((2 * α + 1) * (γ + 1)) * ((2 * α + 1) * (γ + 1))) +
          (2 * D * γ + D + γ - (α * α + α) * ((2 * γ + 1) + 2)) * (2 * γ + 1))) = 0 := by
        rw [Int.mul_sub, hN]; rw [hD]; grind
      omega) ht2
  have hDA := d_sym S (by omega) ha hda
  have hAd : S.J (2 * α + 1) d = -1 := by
    have h2 := S.two d hdo
    rw [S.mul _ _ _ hdo, h2] at hJ
    simp only [show ¬ (d % 8 = 1 ∨ d % 8 = 7) by omega, ↓reduceIte] at hJ
    omega
  have hnd := neg_d S (d := d) (M := 4) hNodd hcA hcC hN
  have hdN : S.J d N = S.J (-1) N := by
    rw [show (d : Int) = -1 * -(d : Int) by grind, S.mul _ _ _ hNodd, hnd, Int.mul_one]
  rw [S.mul _ _ _ hNodd, S.mul _ _ _ hNodd, hdN, hJA, hDA, hAd, hJC, S.one (by omega), S.neg_one N hNodd]
  simp only [Sqrt2.chi4]
  repeat' split
  all_goals omega

end ThetaLaws.ClassOne
