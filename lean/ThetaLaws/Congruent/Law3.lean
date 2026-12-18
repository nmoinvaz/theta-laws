import ThetaLaws.Congruent.Law2

/-!
# Law (3), even: Shimura's multiplier at `w = τ_n + ½`

`proofs/congruent-hexagonal.md`, "## Law (3) up to sign, even", second bullet: `θ₀(w) = (2/n) π_n θ₄(i)`.
Conjugating law (2)'s `γ` by `τ ↦ τ + ½` gives `γ' = T^{1/2} γ T^{-1/2} ∈ Γ₀(4)`, which maps `(1 + i)/2` to `w`
with the same `c` and the same `cτ + d`, and `d' = d - c/2`. Lean proves that `γ'` is integral of determinant 1,
that `d' ≡ d (mod 4)`, that Shimura's sign never applies (`d' < 0` forces `c > 0`), that
`(c/d') = (c/d)(2/n)` by reciprocity, and that `j(γ') = (2/n) π_n`.
-/

namespace ThetaLaws.Congruent

open GI

/-- **Law (3), even, the matrix.** For `γ = (α, δ; c, d)` with `αd - δc = 1` and `c ≡ 0 (mod 4)`,
`γ' = (α + c/2, δ + (d - α)/2 - c/4; c, d - c/2)` has integer entries and determinant 1, and
`4γ' = (2, 1; 0, 2) γ (2, -1; 0, 2)`, so `γ' = T^{1/2} γ T^{-1/2}` maps `i/2 + ½` to `γ(i/2) + ½`. -/
theorem law3_even_matrix {α δ c d : Int} (hdet : α * d - δ * c = 1) (hc : c % 4 = 0) :
    (d - α) % 2 = 0 ∧ (α + c / 2) * (d - c / 2) - (δ + (d - α) / 2 - c / 4) * c = 1 ∧
      4 * (α + c / 2) = 2 * (2 * α + c) ∧
      4 * (δ + (d - α) / 2 - c / 4) = -(2 * α + c) + 2 * (2 * δ + d) ∧
      4 * (d - c / 2) = -(2 * c) + 2 * (2 * d) := by
  obtain ⟨k, hk⟩ : ∃ k, c = 4 * k := ⟨c / 4, by omega⟩
  subst hk
  have h1 : α * d = 1 + 4 * (δ * k) := by grind
  have hp : α * d % 2 = 1 := by omega
  have hα : α % 2 = 1 ∧ d % 2 = 1 := by
    rw [Int.mul_emod] at hp
    rcases (by omega : α % 2 = 0 ∨ α % 2 = 1) with ha | ha <;>
      rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd | hd <;> rw [ha, hd] at hp <;> simp_all
  obtain ⟨m, hm⟩ : ∃ m, d - α = 2 * m := ⟨(d - α) / 2, by omega⟩
  have h2 : 4 * k / 2 = 2 * k := by omega
  have h4 : 4 * k / 4 = k := by omega
  have hm2 : (d - α) / 2 = m := by omega
  refine ⟨by omega, ?_, by omega, by omega, by omega⟩
  rw [h2, h4, hm2]
  have : 2 * m = d - α := hm.symm
  grind

set_option maxHeartbeats 4000000 in
/-- **Law (3), even, Shimura's symbol.** With `s`, `c = 4sxy` as in law (2) and `d' = s(x² - 2xy - y²) = d - c/2`:
`d' ≡ s (mod 8)`, Shimura's sign does not apply, and `(c/|d'|)` is law (2)'s `(c/d)` times `(2/n)`, which is `-1`
exactly when `y ≡ 2 (mod 4)`. -/
theorem law3_even_symbol (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    let s : Int := if y.natAbs < x.natAbs then 1 else -1
    let c := 4 * s * x * y
    let d' := s * (x * x - 2 * x * y - y * y)
    d' % 8 = (if y.natAbs < x.natAbs then 1 else 7) ∧ ¬ (c < 0 ∧ d' < 0) ∧
      shimura S c d' = (if y.natAbs < x.natAbs then sgn x else -sgn y) * (if y % 4 = 2 then -1 else 1) := by
  intro s c d'
  have hy : y % 2 = 0 := by omega
  have hsv : s = if y.natAbs < x.natAbs then 1 else -1 := rfl
  -- `0 ≤ s (x² - y²)`, so `c < 0` makes `d' = s (x² - y²) - c/2` positive
  have hd0 : 0 ≤ s * (x * x - y * y) := by
    have h1 := sq_natAbs x; have h2 := sq_natAbs y
    have : (x.natAbs * x.natAbs < y.natAbs * y.natAbs ↔ x.natAbs < y.natAbs) := Nat.mul_self_lt_mul_self_iff
    have : (y.natAbs * y.natAbs < x.natAbs * x.natAbs ↔ y.natAbs < x.natAbs) := Nat.mul_self_lt_mul_self_iff
    simp only [s]; split <;> omega
  have hcd : c = 4 * (s * x * y) := by simp only [c]; grind
  have hdX : d' = s * (x * x - 2 * x * y - y * y) := rfl
  have hdd : d' = s * (x * x - y * y) - 2 * (s * x * y) := by rw [hdX]; grind
  have hns : ¬ (c < 0 ∧ d' < 0) := by omega
  -- `x² - 2xy - y² ≡ 1 (mod 8)`
  have hx8 := odd_sq_mod8 hx
  have h8 : (x * x - 2 * x * y - y * y) % 8 = 1 := by
    rcases (by omega : y % 4 = 0 ∨ y % 4 = 2) with h | h
    · obtain ⟨k, hk⟩ : ∃ k, y = 4 * k := ⟨y / 4, by omega⟩
      rw [show x * x - 2 * x * y - y * y = x * x - 8 * (x * k) - 16 * (k * k) by rw [hk]; grind]; omega
    · obtain ⟨k, hk⟩ : ∃ k, y = 4 * k + 2 := ⟨y / 4, by omega⟩
      have hx4 : x % 4 = 3 := by omega
      rw [show x * x - 2 * x * y - y * y = x * x - 8 * (x * k) - 4 * x - 16 * (k * k) - 16 * k - 4 by
        rw [hk]; grind]; omega
  have hd8 : d' % 8 = if y.natAbs < x.natAbs then 1 else 7 := by
    rw [hdX, hsv]
    by_cases hlt : y.natAbs < x.natAbs <;> simp only [hlt, ↓reduceIte] <;> omega
  -- `y = 2^e y'`
  obtain ⟨e, y', hye, hy'⟩ := two_pow_mul_odd y.natAbs y (Nat.le_refl _) hy0
  have he : 1 ≤ e := by
    rcases e with _ | e
    · simp at hye; omega
    · omega
  have hE : (y % 4 = 2 ↔ e = 1) := by
    have := two_pow_mul_mod4 hy' he; rw [← hye] at this
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte, iff_true, iff_false] at this ⊢ <;> omega
  have hx4 : x % 4 = if e = 1 then 3 else 1 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte, iff_true, iff_false] at hE ⊢ <;> omega
  -- the symbols at `D = |d'|`
  have hD : d'.natAbs % 2 = 1 := by split at hd8 <;> omega
  have hd0' : d' ≠ 0 := by split at hd8 <;> omega
  have hX : x.natAbs % 2 = 1 := by omega
  have hY' : y'.natAbs % 2 = 1 := by omega
  have hs2 : (-s) * (-s) = 1 := by simp only [s]; split <;> decide
  have hs2' : s * s = 1 := by simp only [s]; split <;> decide
  have hY'Y : y'.natAbs ∣ y.natAbs := by rw [hye, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
  have hgY' : Nat.Coprime y'.natAbs x.natAbs := Nat.Coprime.coprime_dvd_left hY'Y hg.symm
  have eX : d' = (-s) * (y * y) + (s * x - 2 * s * y) * x := by rw [hdX]; grind
  have eY : d' = s * (x * x) + (-(s * 2 ^ e * (2 * x + y))) * y' := by rw [hdX]; rw [hye]; grind
  have cX := Jacobi.coprime_of_lin (-s) _ hs2 eX hg
  have cY := Jacobi.coprime_of_lin s _ hs2' eY hgY'
  have hJx := S.of_residue_int hX hD cX eX hg.symm hd0'
  have hJy := S.of_residue_int hY' hD cY eY hgY'.symm hd0'
  have hc' : c = 2 ^ (e + 2) * (s * (x * y')) := by rw [hcd, hye, Int.pow_succ, Int.pow_succ]; grind
  have hJc : S.J c d'.natAbs = S.J 2 d'.natAbs ^ (e + 2) *
      (S.J s d'.natAbs * ((S.J (sgn x) d'.natAbs * S.J x.natAbs d'.natAbs) *
        (S.J (sgn y') d'.natAbs * S.J y'.natAbs d'.natAbs))) := by
    rw [hc', S.two_pow_mul _ _ hD, S.mul _ _ _ hD, S.mul _ _ _ hD, S.split_sgn x hD, S.split_sgn y' hD]
  -- the sign of `c`, and `d' < 0` only where `c > 0`
  have hcn : c < 0 ↔ (s < 0 ↔ ¬ (x < 0 ↔ ¬ y' < 0)) := by
    have hp : (0 : Int) < 2 ^ (e + 2) := Int.pow_pos (by decide)
    have hs0 : s ≠ 0 := by simp only [s]; split <;> decide
    have hx0 : x ≠ 0 := by omega
    have hy0' : y' ≠ 0 := by omega
    rw [← mul_neg_iff' hx0 hy0', ← mul_neg_iff' hs0 (Int.mul_ne_zero hx0 hy0'), hc']
    constructor
    · intro h
      rcases Int.lt_or_le (s * (x * y')) 0 with h' | h'
      · exact h'
      · have := Int.mul_nonneg (Int.le_of_lt hp) h'; omega
    · intro h; exact Int.mul_neg_of_pos_of_neg hp h
  have hcon : ¬ 0 < d' → ¬ (s < 0 ↔ ¬ (x < 0 ↔ ¬ y' < 0)) := by
    intro h; rw [← hcn]; intro hc; exact hns ⟨hc, by omega⟩
  have na : x < 0 ↔ ¬ 0 < x := by omega
  have nt : y' < 0 ↔ ¬ 0 < y' := by omega
  have hJ2 : S.J 2 d'.natAbs = 1 := by
    rw [S.two _ hD]; split at hd8 <;> split <;> omega
  have hsy : sgn y = sgn y' := by
    simp only [sgn]; rw [hye]
    have hp : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
    by_cases h : 0 < y'
    · simp [h, Int.mul_pos hp h]
    · have : ¬ 0 < 2 ^ e * y' := by
        have : 2 ^ e * y' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) (by omega)
        omega
      simp [h, this]
  -- residues by signs, `s` and `e`
  have rD4 : d'.natAbs % 4 = if 0 < d' then (if y.natAbs < x.natAbs then 1 else 3)
      else (if y.natAbs < x.natAbs then 3 else 1) := by
    by_cases P3 : 0 < d' <;> by_cases hlt : y.natAbs < x.natAbs <;>
      simp only [P3, hlt, ↓reduceIte] at hd8 ⊢ <;> omega
  have rX4 : x.natAbs % 4 = if 0 < x then (if e = 1 then 3 else 1) else (if e = 1 then 1 else 3) := by
    by_cases P1 : 0 < x <;> by_cases E1 : e = 1 <;> simp only [P1, E1, ↓reduceIte] at hx4 ⊢ <;> omega
  rw [shimura]
  simp only [hns, ↓reduceIte, Int.mul_one]
  rw [hJc, hJ2, Int.one_pow, Int.one_mul, hJx, hJy, hsy]
  simp only [hE]
  refine ⟨hd8, by simp, ?_⟩
  simp only [S.sgn_val _ hD, S.sgn_val _ hX, S.sgn_val _ hY', rD4, rX4]
  simp only [na, nt] at hcon
  revert hcon
  rcases (by omega : y'.natAbs % 4 = 1 ∨ y'.natAbs % 4 = 3) with hT4 | hT4 <;>
    by_cases hlt : y.natAbs < x.natAbs <;> by_cases P1 : 0 < x <;> by_cases P2 : 0 < y' <;>
    by_cases P3 : 0 < d' <;> by_cases E1 : e = 1 <;>
    simp only [hsv, sgn, hT4, hlt, P1, P2, P3, E1, ↓reduceIte, Int.neg_neg, S.one hX, S.one hY', S.one hD,
      S.neg_one _ hX, S.neg_one _ hY', S.neg_one _ hD, rD4, rX4] <;> decide

/-- **Law (3), even, the multiplier.** `j(γ') = ε_{d'}⁻¹ (c/d') √(s π²) = (2/n) π_n`, with `ε_{d'} = ε_d` as
`d' ≡ d (mod 4)`, the root of `law2_root`, and `(2/n) = -1` exactly when `y ≡ 2 (mod 4)`. With
`law3_even_matrix`, Shimura's formula at `(1 + i)/2` gives `θ₀(w) = (2/n) π_n θ₀((1 + i)/2) = (2/n) π_n θ₄(i)`. -/
theorem law3_even_multiplier (S : Jacobi) {x y : Int} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hg : Nat.Coprime x.natAbs y.natAbs) (hy0 : y ≠ 0) :
    let s : Int := if y.natAbs < x.natAbs then 1 else -1
    let c := 4 * s * x * y
    let d : Nat := (x * x - y * y).natAbs
    let d' := s * (x * x - 2 * x * y - y * y)
    d' = d - c / 2 ∧ d' % 4 = (d : Int) % 4 ∧
      (⟨d' + c / 2, c / 2⟩ : GI) = ofInt s * (⟨x, y⟩ * ⟨x, y⟩) ∧
      S.J 2 (x * x + y * y).natAbs = (if y % 4 = 2 then -1 else 1) ∧
      epsInv d * ofInt (shimura S c d') * root x y = ofInt (S.J 2 (x * x + y * y).natAbs) * ⟨x, y⟩ := by
  intro s c d d'
  have hy : y % 2 = 0 := by omega
  have ⟨hd4, _⟩ := law2_symbol S hx hxy hg hy0
  have ⟨_, _, hsh⟩ := law3_even_symbol S hx hxy hg hy0
  have hsd : (d : Int) = s * (x * x - y * y) := by
    have h1 := sq_natAbs x; have h2 := sq_natAbs y
    have : (x.natAbs * x.natAbs < y.natAbs * y.natAbs ↔ x.natAbs < y.natAbs) := Nat.mul_self_lt_mul_self_iff
    have : (y.natAbs * y.natAbs < x.natAbs * x.natAbs ↔ y.natAbs < x.natAbs) := Nat.mul_self_lt_mul_self_iff
    simp only [d, s]; split <;> omega
  have hc2 : c / 2 = 2 * (s * x * y) := by simp only [c]; rw [show 4 * s * x * y = 2 * (2 * (s * x * y)) by grind]; omega
  have hdd : d' = d - c / 2 := by rw [hc2, hsd]; simp only [d']; grind
  have hc4 : (c / 2) % 4 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    rw [hc2, hk, show 2 * (s * x * (2 * k)) = 4 * (s * x * k) by grind]; simp
  -- `n = x² + y²` is `1 (mod 8)` or `5` as `y ≡ 0` or `2 (mod 4)`
  have hx8 := odd_sq_mod8 hx
  have hn8 : (x * x + y * y).natAbs % 8 = if y % 4 = 2 then 5 else 1 := by
    have hyy : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    have hxx : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    have hN := Int.natAbs_of_nonneg (by omega : 0 ≤ x * x + y * y)
    rcases (by omega : y % 4 = 0 ∨ y % 4 = 2) with h | h
    · obtain ⟨k, hk⟩ : ∃ k, y = 4 * k := ⟨y / 4, by omega⟩
      have : y * y = 16 * (k * k) := by rw [hk]; grind
      simp only [h, show (0 : Int) ≠ 2 by decide, ↓reduceIte]; omega
    · obtain ⟨k, hk⟩ : ∃ k, y = 4 * k + 2 := ⟨y / 4, by omega⟩
      have : y * y = 16 * (k * k) + 16 * k + 4 := by rw [hk]; grind
      simp only [h, ↓reduceIte]; omega
  have hN : (x * x + y * y).natAbs % 2 = 1 := by split at hn8 <;> omega
  have h2n : S.J 2 (x * x + y * y).natAbs = if y % 4 = 2 then -1 else 1 := by
    rw [S.two _ hN]
    by_cases Y2 : y % 4 = 2 <;> simp only [Y2, ↓reduceIte] at hn8 ⊢ <;> split <;> omega
  refine ⟨hdd, by rw [hdd]; omega, ?_, h2n, ?_⟩
  · apply ext' <;> simp only [ofInt, mul_re, mul_im]
    · rw [hdd, hsd]; grind
    · rw [hc2]; grind
  · rw [hsh, h2n]
    simp only [epsInv, root, sgn] at hd4 ⊢
    by_cases hlt : y.natAbs < x.natAbs <;> by_cases P1 : 0 < x <;> by_cases P2 : 0 < y <;>
      by_cases Y2 : y % 4 = 2 <;>
      simp only [hlt, ↓reduceIte] at hd4 <;>
      simp only [hlt, P1, P2, Y2, ↓reduceIte] <;>
      apply ext' <;> simp only [ofInt, I, mul_re, mul_im] <;> grind

end ThetaLaws.Congruent
