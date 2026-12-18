import ThetaLaws.Congruent.Jacobi

/-!
# Law (8): Shimura's multiplier at `τ`

`proofs/congruent-hexagonal.md`, "## Law (8)". `q* = s + tω` with `s` odd, `t` even and `s + t ≡ 1 (mod 3)`, so
`q* ≡ 1 (mod 2√-3)`. `τ₀ = (1 + √-3)/2 = 1 + ω`. With `b` odd and `ν = (b + √-3)/(2 q̄*²) = ατ₀ + δ` and
`q*² = cτ₀ + d`, `γ = (α, δ; c, d)` has determinant 1 and lies in `Γ₀(4)`, with `c = t(2s - t)` and
`d = s(s - 2t) ≡ 1 (mod 4)`. Shimura's multiplier `(c/d) ε_d⁻¹ √(cτ₀ + d)` is `q*`: reciprocity gives
`(c/|d|) = sign s`, Shimura's sign `(c/d) = -(c/|d|)` applies where `c < 0` and `d < 0`, and the branch is
`√(q*²) = sign(2s - t) q*`.

The second line of (8), at `τ + ½`, is `law8_half_matrix` and `law8_half`: `γ' = T^{1/2} γ T^{1/2}`, and with
`q* = a + t₁√-3`, `c = 4at₁` and `d' = a² - 3t₁²`, `(c/d') = sign(a) (-2/p)`, `p = N(q*)`.
-/

namespace ThetaLaws.Congruent

/-- `ℤ[ω]`: `a + bω`, `ω² = -1 - ω` -/
structure GW where
  a : Int
  b : Int
deriving DecidableEq

namespace GW

instance : Mul GW := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

@[simp] theorem mul_a (x y : GW) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : GW) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

theorem ext' {x y : GW} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

/-- the rational integer `n` -/
def ofInt (n : Int) : GW := ⟨n, 0⟩

/-- the conjugate, `ω̄ = -1 - ω` -/
def conj (x : GW) : GW := ⟨x.a - x.b, -x.b⟩

end GW

open GW

/-- Shimura's `(c/d)` for odd `d`: the Jacobi symbol at `|d|`, negated where `c < 0` and `d < 0` -/
def shimura (S : Jacobi) (c d : Int) : Int := S.J c d.natAbs * (if c < 0 ∧ d < 0 then -1 else 1)

/-- **Law (8), the matrix.** With `b + √-3 = 2ν q̄*²` (`√-3 = 1 + 2ω`) and `ν = ατ₀ + δ`, so `α = ν.b` and
`δ = ν.a - ν.b`: `q*² = cτ₀ + d`, `αd - δc = 1`, `c ≡ 0` and `d ≡ 1 (mod 4)`. -/
theorem law8_matrix {s t b : Int} {ν : GW} (hs : s % 2 = 1) (ht : t % 2 = 0)
    (hν : ν * (conj ⟨s, t⟩ * conj ⟨s, t⟩) * ofInt 2 = ⟨b + 1, 2⟩) :
    let c := t * (2 * s - t)
    let d := s * (s - 2 * t)
    (⟨s, t⟩ * ⟨s, t⟩ : GW) = ⟨c + d, c⟩ ∧ ν.b * d - (ν.a - ν.b) * c = 1 ∧ c % 4 = 0 ∧ d % 4 = 1 := by
  intro c d
  have hb := congrArg GW.b hν
  simp only [conj, ofInt, mul_a, mul_b] at hb
  refine ⟨ext' (by simp only [mul_a, c, d]; grind) (by simp only [mul_b, c]; grind), by simp only [c, d]; grind, ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
    simp only [c]; rw [hk, show 2 * k * (2 * s - 2 * k) = 4 * (k * (s - k)) by grind]; simp
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, s = 2 * j + 1 := ⟨s / 2, by omega⟩
    simp only [d]; rw [hk, hj, show (2 * j + 1) * (2 * j + 1 - 2 * (2 * k)) = 4 * (j * j + j - 2 * k * j - k) + 1 by
      grind]
    omega

set_option maxHeartbeats 1000000 in
/-- **Law (8), the multiplier.** `(c/|d|) = sign s`, and Shimura's `(c/d) · sign(2s - t) = 1`, so with
`ε_d = 1` and the branch `sign(2s - t) q*` (positive real part `s - t/2`) the multiplier is `q*`. -/
theorem law8_multiplier (S : Jacobi) {s t : Int} (hs : s % 2 = 1) (ht : t % 2 = 0) (h3 : (s + t) % 3 = 1)
    (hg : Nat.Coprime s.natAbs t.natAbs) (ht0 : t ≠ 0) :
    let c := t * (2 * s - t)
    let d := s * (s - 2 * t)
    let root : GW := ofInt (sgn (2 * s - t)) * ⟨s, t⟩
    S.J c d.natAbs = sgn s ∧ root * root = ⟨s, t⟩ * ⟨s, t⟩ ∧ 0 < 2 * root.a - root.b ∧
      ofInt (shimura S c d) * root = ⟨s, t⟩ := by
  intro c d root
  have hs0 : s ≠ 0 := by omega
  have hu0 : 2 * s - t ≠ 0 := by omega
  have hv0 : s - 2 * t ≠ 0 := by omega
  have hS : s.natAbs % 2 = 1 := by omega
  have hM : (s - 2 * t).natAbs % 2 = 1 := by omega
  have hM3 : (s - 2 * t).natAbs % 3 ≠ 0 := by omega
  -- coprimality
  have hcT : Nat.Coprime t.natAbs (s - 2 * t).natAbs := by
    apply coprime_of hg.symm; intro g g1 g2
    have h1 : (g : Int) ∣ t := Int.ofNat_dvd_left.mpr g1
    have h2 : (g : Int) ∣ s - 2 * t := Int.ofNat_dvd_left.mpr g2
    have : (g : Int) ∣ s := by
      have := Int.dvd_add h2 (Int.dvd_trans h1 (Int.dvd_mul_left 2 t))
      rwa [show s - 2 * t + 2 * t = s by omega] at this
    exact Int.ofNat_dvd_left.mp this
  -- `(c/|s|) = (-1/|s|)`: `c ≡ -t² (mod |s|)`
  have hJs : S.J c s.natAbs = S.J (-1) s.natAbs := by
    have : c = -1 * (t * t) + (2 * t * sgn s) * (s.natAbs : Int) := by
      simp only [c]; rw [show (s.natAbs : Int) = sgn s * s by simp only [sgn]; split <;> omega]
      have : sgn s * sgn s = 1 := by simp only [sgn]; split <;> decide
      grind
    rw [this, S.period _ _ _ hS, S.mul _ _ _ hS, S.sq hS hg.symm, Int.mul_one]
  -- `(c/m) = (3/m)`, `m = |s - 2t|`: `c ≡ 3t² (mod m)`
  have hJm : S.J c (s - 2 * t).natAbs = S.J 3 (s - 2 * t).natAbs := by
    have : c = 3 * (t * t) + (2 * t * sgn (s - 2 * t)) * ((s - 2 * t).natAbs : Int) := by
      simp only [c]
      rw [show ((s - 2 * t).natAbs : Int) = sgn (s - 2 * t) * (s - 2 * t) by simp only [sgn]; split <;> omega]
      have : sgn (s - 2 * t) * sgn (s - 2 * t) = 1 := by simp only [sgn]; split <;> decide
      grind
    rw [this, S.period _ _ _ hM, S.mul _ _ _ hM, S.sq hM hcT, Int.mul_one]
  have hJ3 := S.three hM hM3
  have hd : d.natAbs = s.natAbs * (s - 2 * t).natAbs := by simp only [d]; exact Int.natAbs_mul _ _
  have hJ : S.J c d.natAbs = sgn s := by
    rw [hd, S.mul_mod _ _ _ hS hM, hJs, hJm, hJ3, S.neg_one _ hS]
    simp only [sgn]
    by_cases P1 : 0 < s <;> by_cases P2 : 0 < s - 2 * t <;> simp only [P1, ↓reduceIte] <;>
      repeat' split
    all_goals omega
  -- signs of `c` and `d`
  have hcn := mul_neg_iff' (a := t) (b := 2 * s - t) ht0 hu0
  have hdn := mul_neg_iff' (a := s) (b := s - 2 * t) hs0 hv0
  have hss : sgn s * sgn s = 1 := by simp only [sgn]; split <;> decide
  have huu : sgn (2 * s - t) * sgn (2 * s - t) = 1 := by simp only [sgn]; split <;> decide
  have hfin : shimura S c d * sgn (2 * s - t) = 1 := by
    simp only [shimura, hJ, sgn]
    simp only [c, d] at hcn hdn ⊢
    by_cases P1 : 0 < s <;> by_cases P2 : 0 < t <;> by_cases P3 : 0 < 2 * s - t <;> by_cases P4 : 0 < s - 2 * t <;>
      simp only [P1, P3, ↓reduceIte] <;> split <;> omega
  refine ⟨hJ, ?_, ?_, ?_⟩
  · apply ext' <;> simp only [root, ofInt, mul_a, mul_b] <;> grind
  · simp only [root, ofInt, mul_a, mul_b, sgn]; split <;> omega
  · have : ofInt (shimura S c d) * root = ofInt (shimura S c d * sgn (2 * s - t)) * ⟨s, t⟩ := by
      apply ext' <;> simp only [root, ofInt, mul_a, mul_b] <;> grind
    rw [this, hfin]; apply ext' <;> simp [ofInt]

/-! ## The second line, at `τ + ½` -/

/-- `natAbs` of a product of three -/
theorem natAbs_three_sq (t : Int) : (3 * (t * t)).natAbs = 3 * (t.natAbs * t.natAbs) := by
  rw [Int.natAbs_mul, Int.natAbs_mul]; rfl

theorem dvd_natAbs_of {g : Nat} {x : Int} (h : g ∣ x.natAbs) : (g : Int) ∣ x := Int.ofNat_dvd_left.mpr h

set_option maxHeartbeats 4000000 in
/-- **(8) at `τ + ½`, `t₁` even.** `(c/d') sign a = (-2/p)` with `c = 4at₁`, `d' = a² - 3t₁²`, `p = a² + 3t₁²`. -/
theorem half_even (S : Jacobi) {a t1 : Int} (ha3 : a % 3 = 1) (ha : a % 2 = 1) (ht : t1 % 2 = 0)
    (hg : Nat.Coprime a.natAbs t1.natAbs) (ht0 : t1 ≠ 0) :
    shimura S (4 * a * t1) (a * a - 3 * (t1 * t1)) * sgn a = S.J (-2) (a * a + 3 * (t1 * t1)).natAbs := by
  obtain ⟨e, t', hte, ht'⟩ := two_pow_mul_odd t1.natAbs t1 (Nat.le_refl _) ht0
  have he : 1 ≤ e := by
    rcases e with _ | e
    · simp at hte; omega
    · omega
  have hq := sq_two_pow_mod ht' he
  rw [← hte] at hq
  have ha8 := odd_sq_mod8 ha
  have hA0 : 0 ≤ a * a := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hT0 : 0 ≤ t1 * t1 := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  obtain ⟨d, hd⟩ : ∃ d, d = a * a - 3 * (t1 * t1) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a * a + 3 * (t1 * t1) := ⟨_, rfl⟩
  rw [← hd, ← hp]
  have h3t : 3 * (t1 * t1) % 8 = if e = 1 then 4 else 0 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte] at hq ⊢ <;> omega
  have hd8 : d % 8 = if e = 1 then 5 else 1 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte] at h3t ⊢ <;> omega
  have hp8 : p % 8 = if e = 1 then 5 else 1 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte] at h3t ⊢ <;> omega
  have hp0 : 0 < p := by omega
  have hd0 : d ≠ 0 := by split at hd8 <;> omega
  have hD : d.natAbs % 2 = 1 := by split at hd8 <;> omega
  have hP : p.natAbs % 2 = 1 := by split at hp8 <;> omega
  have hX : a.natAbs % 2 = 1 := by omega
  have hT' : t'.natAbs % 2 = 1 := by omega
  have hX3 : a.natAbs % 3 ≠ 0 := by omega
  have hT'T : t'.natAbs ∣ t1.natAbs := by rw [hte, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
  have hgT' : Nat.Coprime a.natAbs t'.natAbs := Nat.Coprime.coprime_dvd_right hT'T hg
  -- coprimality with `|d|`
  have cA : Nat.Coprime a.natAbs d.natAbs := by
    apply coprime_of (c := 3 * (t1.natAbs * t1.natAbs))
      (Nat.Coprime.mul_right (Jacobi.coprime_three hX3).symm (Nat.Coprime.mul_right hg hg))
    intro g g1 g2
    have h1 := dvd_natAbs_of g1; have h2 := dvd_natAbs_of g2
    have : (g : Int) ∣ 3 * (t1 * t1) := by
      have := Int.dvd_sub (Int.dvd_trans h1 (Int.dvd_mul_left a a)) h2
      rwa [show a * a - d = 3 * (t1 * t1) by omega] at this
    rw [← natAbs_three_sq]; exact Int.ofNat_dvd_left.mp this
  have cT : Nat.Coprime t'.natAbs d.natAbs := by
    apply coprime_of (c := a.natAbs * a.natAbs) (Nat.Coprime.mul_right hgT'.symm hgT'.symm)
    intro g g1 g2
    have h1 := dvd_natAbs_of (Nat.dvd_trans g1 hT'T); have h2 := dvd_natAbs_of g2
    have : (g : Int) ∣ a * a := by
      have := Int.dvd_add h2 (Int.dvd_trans h1 ⟨3 * t1, by grind⟩ : (g : Int) ∣ 3 * (t1 * t1))
      rwa [show d + 3 * (t1 * t1) = a * a by omega] at this
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp this
  -- the symbols
  have hsa : (a.natAbs : Int) = sgn a * a := by simp only [sgn]; split <;> omega
  have hsa2 : sgn a * sgn a = 1 := by simp only [sgn]; split <;> decide
  have hst' : (t'.natAbs : Int) = sgn t' * t' := by simp only [sgn]; split <;> omega
  have hst2 : sgn t' * sgn t' = 1 := by simp only [sgn]; split <;> decide
  have hJa := S.of_residue_abs (u := a) (d₀ := d) (k := -3) (w := t1) (K := sgn a * a) hX hD cA
    (by rw [hd, hsa]; grind) hg.symm hd0
  have h4e : t1 * t1 = 4 ^ e * (t'.natAbs * t'.natAbs) := by
    rw [hte, Int.natAbs_mul_self', show (4 : Int) ^ e = 2 ^ e * 2 ^ e by
      rw [show (4 : Int) = 2 * 2 from rfl, Int.mul_pow]]; grind
  have hJt := S.of_residue_abs (u := t') (d₀ := d) (k := 1) (w := a) (K := -3 * 4 ^ e * t'.natAbs) hT' hD cT
    (by rw [hd, h4e]; grind) hgT' hd0
  have hc : 4 * a * t1 = 2 ^ (e + 2) * (a * t') := by rw [hte, Int.pow_succ, Int.pow_succ]; grind
  have hJc : S.J (4 * a * t1) d.natAbs = S.J 2 d.natAbs ^ (e + 2) *
      ((S.J (sgn a) d.natAbs * S.J a.natAbs d.natAbs) * (S.J (sgn t') d.natAbs * S.J t'.natAbs d.natAbs)) := by
    rw [hc, S.two_pow_mul _ _ hD, S.mul _ _ _ hD, S.split_sgn a hD,
      S.split_sgn t' hD]
  have hJ3 := S.three hX hX3
  have hm3 : S.J (-3) a.natAbs = S.J (-1) a.natAbs * S.J 3 a.natAbs := by
    rw [show (-3 : Int) = -1 * 3 from rfl, S.mul _ _ _ hX]
  have hm2 : S.J (-2) p.natAbs = S.J (-1) p.natAbs * S.J 2 p.natAbs := by
    rw [show (-2 : Int) = -1 * 2 from rfl, S.mul _ _ _ hP]
  have hpow : S.J 2 d.natAbs ^ (e + 2) =
      if e = 1 then (if d.natAbs % 8 = 1 ∨ d.natAbs % 8 = 7 then 1 else -1) else 1 := by
    have h2 := S.two _ hD
    by_cases E1 : e = 1
    · subst E1; simp only [↓reduceIte, h2]; split <;> decide
    · simp only [E1, ↓reduceIte] at hd8 ⊢
      have : S.J 2 d.natAbs = 1 := by rw [h2]; split <;> omega
      rw [this, Int.one_pow]
  have hcn : 4 * a * t1 < 0 ↔ (a < 0 ↔ ¬ t' < 0) := by
    have h1 := mul_neg_iff' (a := 4 * a) (b := t1) (by omega) ht0
    have hp2 : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
    have : t1 < 0 ↔ t' < 0 := by
      rw [hte]; constructor
      · intro h
        rcases Int.lt_or_le t' 0 with h' | h'
        · exact h'
        · have := Int.mul_nonneg (Int.le_of_lt hp2) h'; omega
      · intro h; exact Int.mul_neg_of_pos_of_neg hp2 h
    rw [h1, this]; omega
  -- the residues, by the signs and `e`
  have rD8 : d.natAbs % 8 = if 0 < d then (if e = 1 then 5 else 1) else (if e = 1 then 3 else 7) := by
    by_cases P3 : 0 < d <;> by_cases E1 : e = 1 <;> simp only [P3, E1, ↓reduceIte] at hd8 ⊢ <;> omega
  have rD4 : d.natAbs % 4 = if 0 < d then 1 else 3 := by
    by_cases P3 : 0 < d <;> simp only [P3, ↓reduceIte] <;> split at hd8 <;> omega
  have rP8 : p.natAbs % 8 = if e = 1 then 5 else 1 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte] at hp8 ⊢ <;> omega
  have rP4 : p.natAbs % 4 = 1 := by split at hp8 <;> omega
  have rA3 : a.natAbs % 3 = if 0 < a then 1 else 2 := by split <;> omega
  have na : a < 0 ↔ ¬ 0 < a := by omega
  have nt : t' < 0 ↔ ¬ 0 < t' := by omega
  have nd : d < 0 ↔ ¬ 0 < d := by omega
  rw [shimura, hJc, hpow, hJa, hJt, hm3, hJ3, hm2]
  simp only [S.sgn_val _ hD, S.sgn_val _ hX, S.sgn_val _ hT', S.one hT', S.neg_one _ hX, S.neg_one _ hP,
    S.two _ hP, Int.mul_one, hcn, na, nt, nd, rD8, rD4, rP8, rP4, rA3]
  rcases (by omega : a.natAbs % 4 = 1 ∨ a.natAbs % 4 = 3) with hA4 | hA4 <;>
    rcases (by omega : t'.natAbs % 4 = 1 ∨ t'.natAbs % 4 = 3) with hT4 | hT4 <;>
    by_cases P1 : 0 < a <;> by_cases P2 : 0 < t' <;> by_cases P3 : 0 < d <;> by_cases E1 : e = 1 <;>
    simp only [sgn, hA4, hT4, P1, P2, P3, E1, ↓reduceIte] <;> decide

set_option maxHeartbeats 4000000 in
/-- **(8) at `τ + ½`, `a` even.** As `half_even`, with `a = 2^e a'`: `(2/|d'|)^{e+2}` and `a' mod 3` both turn on the
parity of `e`. -/
theorem half_odd (S : Jacobi) {a t1 : Int} (ha3 : a % 3 = 1) (ha : a % 2 = 0) (ht : t1 % 2 = 1)
    (hg : Nat.Coprime a.natAbs t1.natAbs) (ha0 : a ≠ 0) :
    shimura S (4 * a * t1) (a * a - 3 * (t1 * t1)) * sgn a = S.J (-2) (a * a + 3 * (t1 * t1)).natAbs := by
  obtain ⟨e, a', hae, ha'⟩ := two_pow_mul_odd a.natAbs a (Nat.le_refl _) ha0
  have he : 1 ≤ e := by
    rcases e with _ | e
    · simp at hae; omega
    · omega
  have hq := sq_two_pow_mod ha' he
  rw [← hae] at hq
  have ht8 := odd_sq_mod8 ht
  have hA0 : 0 ≤ a * a := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  have hT0 : 0 ≤ t1 * t1 := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
  obtain ⟨d, hd⟩ : ∃ d, d = a * a - 3 * (t1 * t1) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a * a + 3 * (t1 * t1) := ⟨_, rfl⟩
  rw [← hd, ← hp]
  have hd8 : d % 8 = if e = 1 then 1 else 5 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte] at hq ⊢ <;> omega
  have hp8 : p % 8 = if e = 1 then 7 else 3 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte] at hq ⊢ <;> omega
  have hp0 : 0 < p := by omega
  have hd0 : d ≠ 0 := by split at hd8 <;> omega
  have hD : d.natAbs % 2 = 1 := by split at hd8 <;> omega
  have hP : p.natAbs % 2 = 1 := by split at hp8 <;> omega
  have hA' : a'.natAbs % 2 = 1 := by omega
  have hT : t1.natAbs % 2 = 1 := by omega
  -- `a' mod 3`, from `2^e a' ≡ 1`
  have ha'3 : a' % 3 = if e % 2 = 0 then 1 else 2 := by
    have h := two_pow_mod3 e
    have : (2 ^ e * a') % 3 = 1 := by rw [← hae]; exact ha3
    rw [Int.mul_emod] at this
    by_cases E2 : e % 2 = 0 <;> simp only [E2, ↓reduceIte] at h ⊢ <;> rw [h] at this <;> omega
  have hA3 : a'.natAbs % 3 ≠ 0 := by split at ha'3 <;> omega
  have hA'A : a'.natAbs ∣ a.natAbs := by rw [hae, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
  have hgA' : Nat.Coprime a'.natAbs t1.natAbs := Nat.Coprime.coprime_dvd_left hA'A hg
  -- coprimality with `|d|`
  have cA : Nat.Coprime a'.natAbs d.natAbs := by
    apply coprime_of (c := 3 * (t1.natAbs * t1.natAbs))
      (Nat.Coprime.mul_right (Jacobi.coprime_three hA3).symm (Nat.Coprime.mul_right hgA' hgA'))
    intro g g1 g2
    have h1 := dvd_natAbs_of (Nat.dvd_trans g1 hA'A); have h2 := dvd_natAbs_of g2
    have : (g : Int) ∣ 3 * (t1 * t1) := by
      have := Int.dvd_sub (Int.dvd_trans h1 (Int.dvd_mul_left a a)) h2
      rwa [show a * a - d = 3 * (t1 * t1) by omega] at this
    rw [← natAbs_three_sq]; exact Int.ofNat_dvd_left.mp this
  have cT : Nat.Coprime t1.natAbs d.natAbs := by
    apply coprime_of (c := a.natAbs * a.natAbs) (Nat.Coprime.mul_right hg.symm hg.symm)
    intro g g1 g2
    have h1 := dvd_natAbs_of g1; have h2 := dvd_natAbs_of g2
    have : (g : Int) ∣ a * a := by
      have := Int.dvd_add h2 (Int.dvd_trans h1 ⟨3 * t1, by grind⟩ : (g : Int) ∣ 3 * (t1 * t1))
      rwa [show d + 3 * (t1 * t1) = a * a by omega] at this
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp this
  -- the symbols
  have h4e : a * a = 4 ^ e * (a'.natAbs * a'.natAbs) := by
    rw [hae, Int.natAbs_mul_self', show (4 : Int) ^ e = 2 ^ e * 2 ^ e by
      rw [show (4 : Int) = 2 * 2 from rfl, Int.mul_pow]]; grind
  have hJa := S.of_residue_abs (u := a') (d₀ := d) (k := -3) (w := t1) (K := 4 ^ e * a'.natAbs) hA' hD cA
    (by rw [hd, h4e]; grind) hgA'.symm hd0
  have hJt := S.of_residue_abs (u := t1) (d₀ := d) (k := 1) (w := a) (K := -3 * t1.natAbs) hT hD cT
    (by rw [hd, ← Int.natAbs_mul_self' t1]; grind) hg hd0
  have hc : 4 * a * t1 = 2 ^ (e + 2) * (a' * t1) := by rw [hae, Int.pow_succ, Int.pow_succ]; grind
  have hJc : S.J (4 * a * t1) d.natAbs = S.J 2 d.natAbs ^ (e + 2) *
      ((S.J (sgn a') d.natAbs * S.J a'.natAbs d.natAbs) * (S.J (sgn t1) d.natAbs * S.J t1.natAbs d.natAbs)) := by
    rw [hc, S.two_pow_mul _ _ hD, S.mul _ _ _ hD, S.split_sgn a' hD,
      S.split_sgn t1 hD]
  have hJ3 := S.three hA' hA3
  have hm3 : S.J (-3) a'.natAbs = S.J (-1) a'.natAbs * S.J 3 a'.natAbs := by
    rw [show (-3 : Int) = -1 * 3 from rfl, S.mul _ _ _ hA']
  have hm2 : S.J (-2) p.natAbs = S.J (-1) p.natAbs * S.J 2 p.natAbs := by
    rw [show (-2 : Int) = -1 * 2 from rfl, S.mul _ _ _ hP]
  have hpow : S.J 2 d.natAbs ^ (e + 2) = if e = 1 then 1 else (if e % 2 = 0 then 1 else -1) := by
    have h2 := S.two _ hD
    by_cases E1 : e = 1
    · subst E1; simp only [↓reduceIte] at hd8 ⊢
      have : S.J 2 d.natAbs = 1 := by rw [h2]; split <;> omega
      rw [this]; rfl
    · simp only [E1, ↓reduceIte] at hd8 ⊢
      have : S.J 2 d.natAbs = -1 := by rw [h2]; split <;> omega
      rw [this, neg_one_pow]
      by_cases E2 : e % 2 = 0 <;> simp only [E2, ↓reduceIte] <;> split <;> omega
  have hsg : sgn a = sgn a' := by
    simp only [sgn]; rw [hae]
    have hp2 : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
    by_cases h : 0 < a'
    · simp [h, Int.mul_pos hp2 h]
    · have : ¬ 0 < 2 ^ e * a' := by
        have : 2 ^ e * a' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp2) (by omega)
        omega
      simp [h, this]
  have hcn : 4 * a * t1 < 0 ↔ (a' < 0 ↔ ¬ t1 < 0) := by
    have h1 := mul_neg_iff' (a := 4 * a) (b := t1) (by omega) (by omega)
    have hp2 : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
    have : 4 * a < 0 ↔ a' < 0 := by
      rw [hae]; constructor
      · intro h
        rcases Int.lt_or_le a' 0 with h' | h'
        · exact h'
        · have := Int.mul_nonneg (Int.le_of_lt hp2) h'; omega
      · intro h; have := Int.mul_neg_of_pos_of_neg hp2 h; omega
    rw [h1, this]
  -- the residues
  have rD4 : d.natAbs % 4 = if 0 < d then 1 else 3 := by
    by_cases P3 : 0 < d <;> simp only [P3, ↓reduceIte] <;> split at hd8 <;> omega
  have rP8 : p.natAbs % 8 = if e = 1 then 7 else 3 := by
    by_cases E1 : e = 1 <;> simp only [E1, ↓reduceIte] at hp8 ⊢ <;> omega
  have rP4 : p.natAbs % 4 = 3 := by split at hp8 <;> omega
  have rA3 : a'.natAbs % 3 = if 0 < a' then (if e % 2 = 0 then 1 else 2) else (if e % 2 = 0 then 2 else 1) := by
    by_cases P1 : 0 < a' <;> by_cases E2 : e % 2 = 0 <;> simp only [P1, E2, ↓reduceIte] at ha'3 ⊢ <;> omega
  have na : a' < 0 ↔ ¬ 0 < a' := by omega
  have nt : t1 < 0 ↔ ¬ 0 < t1 := by omega
  have nd : d < 0 ↔ ¬ 0 < d := by omega
  rw [shimura, hJc, hpow, hJa, hJt, hm3, hJ3, hm2, hsg]
  simp only [S.sgn_val _ hD, S.sgn_val _ hA', S.sgn_val _ hT, S.one hT, S.neg_one _ hA', S.neg_one _ hP,
    S.two _ hP, Int.mul_one, hcn, na, nt, nd, rD4, rP8, rP4, rA3]
  rcases (by omega : a'.natAbs % 4 = 1 ∨ a'.natAbs % 4 = 3) with hA4 | hA4 <;>
    rcases (by omega : t1.natAbs % 4 = 1 ∨ t1.natAbs % 4 = 3) with hT4 | hT4 <;>
    by_cases P1 : 0 < a' <;> by_cases P2 : 0 < t1 <;> by_cases P3 : 0 < d <;> by_cases E1 : e = 1 <;>
    by_cases E2 : e % 2 = 0 <;>
    simp only [sgn, hA4, hT4, P1, P2, P3, E1, E2, ↓reduceIte] <;> decide

/-- **Law (8), the matrix at `τ + ½`.** For `γ = (α, δ; c, d)` with `αd - δc = 1`, `c ≡ 0` and `d ≡ 1 (mod 4)`,
`γ' = (α + c/2, (α + d)/2 + c/4 + δ; c, d + c/2)` has integer entries, determinant 1 and `c ≡ 0 (mod 4)`, and
`4γ' = (2, 1; 0, 2) γ (2, 1; 0, 2)`, so `γ' = T^{1/2} γ T^{1/2}` maps `τ₀ - ½ = z₁` to `γτ₀ + ½`. -/
theorem law8_half_matrix {α δ c d : Int} (hdet : α * d - δ * c = 1) (hc : c % 4 = 0) (hd : d % 4 = 1) :
    (α + d) % 2 = 0 ∧ (α + c / 2) * (d + c / 2) - ((α + d) / 2 + c / 4 + δ) * c = 1 ∧
      4 * (α + c / 2) = 2 * (2 * α + c) ∧
      4 * ((α + d) / 2 + c / 4 + δ) = (2 * α + c) + 2 * (2 * δ + d) ∧
      4 * (d + c / 2) = 2 * (2 * d) + 2 * c := by
  obtain ⟨k, hk⟩ : ∃ k, c = 4 * k := ⟨c / 4, by omega⟩
  subst hk
  have hα : α % 4 = 1 := by
    have h1 : α * d = 1 + 4 * (δ * k) := by grind
    have : α * d % 4 = 1 := by omega
    rw [Int.mul_emod, hd] at this
    omega
  obtain ⟨m, hm⟩ : ∃ m, α + d = 2 * m := ⟨(α + d) / 2, by omega⟩
  have h2 : 4 * k / 2 = 2 * k := by omega
  have h4 : 4 * k / 4 = k := by omega
  have hm2 : (α + d) / 2 = m := by omega
  refine ⟨by omega, ?_, by omega, by omega, by omega⟩
  rw [h2, h4, hm2]
  have : 2 * m = α + d := hm.symm
  grind

/-- **Law (8), the second line.** With `t₁ = t/2`, `a = s - t₁`, so `q* = a + t₁√-3`: `c = t(2s - t) = 4at₁`,
`d' = a² - 3t₁² ≡ 1 (mod 4)`, `c z₁ + d' = q*²` at `z₁ = √-3/2`, and Shimura's `(c/d') sign a = (-2/p)` with
`p = N(q*) = a² + 3t₁²`. As `√(q*²) = sign(a) q*`, the multiplier at `z₁` is `(-2/p) q*`. -/
theorem law8_half (S : Jacobi) {s t : Int} (hs : s % 2 = 1) (ht : t % 2 = 0) (h3 : (s + t) % 3 = 1)
    (hg : Nat.Coprime s.natAbs t.natAbs) (ht0 : t ≠ 0) :
    let t1 := t / 2
    let a := s - t1
    let c := t * (2 * s - t)
    let d' := a * a - 3 * (t1 * t1)
    c = 4 * a * t1 ∧ d' % 4 = 1 ∧ (⟨d' + 2 * a * t1, c⟩ : GW) = ⟨s, t⟩ * ⟨s, t⟩ ∧
      s * s - s * t + t * t = a * a + 3 * (t1 * t1) ∧
      ofInt (shimura S c d') * (ofInt (sgn a) * ⟨s, t⟩) = ofInt (S.J (-2) (s * s - s * t + t * t).natAbs) * ⟨s, t⟩ := by
  intro t1 a c d'
  have htt : t = 2 * t1 := by simp only [t1]; omega
  have hc : c = 4 * a * t1 := by simp only [c, a]; rw [htt]; grind
  have ha3 : a % 3 = 1 := by simp only [a]; omega
  have hp : s * s - s * t + t * t = a * a + 3 * (t1 * t1) := by simp only [a]; rw [htt]; grind
  have hgA : Nat.Coprime a.natAbs t1.natAbs := by
    have hT1 : t1.natAbs ∣ t.natAbs := by rw [htt, Int.natAbs_mul]; exact Nat.dvd_mul_left _ _
    have hg1 : Nat.Coprime s.natAbs t1.natAbs := Nat.Coprime.coprime_dvd_right hT1 hg
    have : Nat.Coprime t1.natAbs a.natAbs := by
      apply coprime_of (c := s.natAbs) hg1.symm
      intro g g1 g2
      have h1 := dvd_natAbs_of g1; have h2 := dvd_natAbs_of g2
      have : (g : Int) ∣ s := by
        have := Int.dvd_add h2 h1; rwa [show a + t1 = s by simp only [a]; omega] at this
      exact Int.ofNat_dvd_left.mp this
    exact this.symm
  have hmain : shimura S c d' * sgn a = S.J (-2) (a * a + 3 * (t1 * t1)).natAbs := by
    rw [hc]
    rcases (by omega : t1 % 2 = 0 ∨ t1 % 2 = 1) with h | h
    · exact half_even S ha3 (by simp only [a]; omega) h hgA (by omega)
    · exact half_odd S ha3 (by simp only [a]; omega) h hgA (by simp only [a]; omega)
  have hd4 : d' % 4 = 1 := by
    have hq := odd_sq_mod8 (x := s) hs
    rcases (by omega : t1 % 2 = 0 ∨ t1 % 2 = 1) with h | h
    · have h1 : a % 2 = 1 := by simp only [a]; omega
      have := odd_sq_mod8 h1
      obtain ⟨k, hk⟩ : ∃ k, t1 = 2 * k := ⟨t1 / 2, by omega⟩
      simp only [d']; rw [hk, show 3 * (2 * k * (2 * k)) = 4 * (3 * (k * k)) by grind]; omega
    · have h1 := odd_sq_mod8 h
      obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by simp only [a]; omega⟩
      simp only [d']; rw [hk, show 2 * k * (2 * k) = 4 * (k * k) by grind]; omega
  refine ⟨hc, hd4, ?_, hp, ?_⟩
  · apply ext' <;> simp only [mul_a, mul_b, d', a] <;> rw [htt] <;> grind
  · rw [hp, ← hmain]
    apply ext' <;> simp only [ofInt, mul_a, mul_b] <;> grind

end ThetaLaws.Congruent
