import ThetaLaws.Congruent.CubicTwo
import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Congruent.Law1112Classical

/-!
# The twelfth-power symbol of 2 in `third_lines`

At `q` of prime norm `p = 12k + 1`, `e = (2/𝔓₀)₁₂²` is the sixth root of 1 in `ℤ[ω]` with `e ≡ 2^{(p-1)/6} = 2^{2k}
(mod q)`: the square of the twelfth-power symbol lies in `ℤ[ω]` and is fixed by this congruence, since the six units
of norm 1 are distinct mod `q`.

`sext2` builds it from the two symbols already in the library: `e = (2/p) · (2/q)₃²`, with `(2/p)` the Jacobi symbol of
`Jacobi` and `(2/q)₃ = CSym.model.χ 2`. With `N = 2^{2k}`, Euler's criteria give `(2/p) ≡ N³ (mod p)` and
`(2/q)₃ ≡ N² (mod q)`, so `e ≡ N⁷ = N · N⁶ ≡ N` since `N⁶ ≡ (2/p)² = 1 (mod p)`.

* `sext2_norm`: `N(e) = 1`;
* `sext2_euler`: `e - 2^{2k} ∈ qℤ[ω]`, the congruence `heq` of `third_lines`;
* `sext2_cube`, `sext2_sq`: `e³ = (2/p)` and `e² = (2/q)₃`, so `e` is the sixth root of 1 with the cube and the square
  that the page uses;
* `sext2_unique`: any unit `e'` of norm 1 with the same congruence equals `e`, so `e` is the symbol;
* `model13` (`p = 13`, `q = 1 - 3ω`, `(2/p) = -1`, `(2/q)₃ = ω²`) gives `e = -ω ≡ 4 = 2²`; `mutant_sign` (the sign of `(2/p)`
  flipped) and `mutant_cube` (`(2/q)₃` alone) are not `≡ 4`;
* `third_lines_13` applies `third_lines_sext` at `q = 1 - 3ω`, `u = ω²`, `q* = 3 + 4ω`;
* `third_lines_sext`: `third_lines_proved` of `CubicTwo.lean` without `e`, `he` and `heq`, for `e = sext2`.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.SexticTwo

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent ThetaLaws.Congruent.CModel ThetaLaws.Congruent.CubicTwo GW

/-- the sixth root of 1 `(2/p) · (2/q)₃²`, `c` being `(2/q)₃` -/
def sext2 (J : Jacobi) (c : GW) (p : Nat) : GW := ofInt (J.J 2 p) * c * c

theorem sext2_norm (J : Jacobi) {p : Nat} (hj : J.J 2 p = 1 ∨ J.J 2 p = -1) {c : GW} (hc : c.IsCube) :
    (sext2 J c p).norm = 1 := by
  unfold sext2
  rw [norm_mul, norm_mul]
  rcases hc with h | h | h <;> subst h <;> rcases hj with h' | h' <;> rw [h'] <;> decide

theorem sext2_cube (J : Jacobi) {p : Nat} (hj : J.J 2 p = 1 ∨ J.J 2 p = -1) {c : GW} (hc : c.IsCube) :
    sext2 J c p * sext2 J c p * sext2 J c p = ofInt (J.J 2 p) := by
  unfold sext2
  rcases hc with h | h | h <;> subst h <;> rcases hj with h' | h' <;> rw [h'] <;> decide

theorem sext2_sq (J : Jacobi) {p : Nat} (hj : J.J 2 p = 1 ∨ J.J 2 p = -1) {c : GW} (hc : c.IsCube) :
    sext2 J c p * sext2 J c p = c := by
  unfold sext2
  rcases hc with h | h | h <;> subst h <;> rcases hj with h' | h' <;> rw [h'] <;> decide

theorem ofInt_mul' (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply ext' <;> simp [ofInt]

theorem ofInt_sub' (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  apply ext' <;> simp [ofInt]

/-- `e = j c²` with `j² = 1`, `j ≡ N³ (mod p)` and `c ≡ N² (mod q)`, `p = N(q)`, gives `e ≡ N (mod q)` -/
theorem cong_core {q c g1 : GW} {j N t : Int} (hjj : j * j = 1) (ht : j - N * N * N = q.norm * t)
    (hg1 : c - ofInt (N * N) = q * g1) :
    ∃ γ, ofInt j * c * c - ofInt N = q * γ := by
  have hP : ofInt q.norm = conj q * q := (conj_mul_self q).symm
  have hc : c = ofInt (N * N) + q * g1 := by grind
  have h1 : ofInt j - ofInt N * ofInt N * ofInt N = (conj q * q) * ofInt t := by
    rw [← hP, ← ofInt_mul', ← ofInt_mul', ← ofInt_mul', ← ofInt_sub', ht]
  have h2 : ofInt j * ofInt j = 1 := by rw [← ofInt_mul', hjj]; rfl
  refine ⟨ofInt j * g1 * (c + ofInt (N * N)) - conj q * (ofInt N * ofInt j * ofInt t), ?_⟩
  rw [ofInt_mul'] at hc ⊢
  grind

/-- **the Euler congruence of the twelfth-power symbol, squared**: `e ≡ 2^{(p-1)/6} (mod q)` -/
theorem sext2_euler (J : Jacobi) {q c : GW} (Wq : WSym J q) {k : Nat} (hp : q.norm = 12 * k + 1)
    (hcq : ∃ γ, c - ofInt (2 ^ (4 * k)) = q * γ) (hj : J.J 2 q.norm.natAbs = 1 ∨ J.J 2 q.norm.natAbs = -1) :
    ∃ γ, sext2 J c q.norm.natAbs - ofInt (2 ^ (2 * k)) = q * γ := by
  have hk4 : (q.norm.natAbs - 1) / 4 = 3 * k := by have := Wq.odd; omega
  have hE2 := Wq.euler_sq (ofInt 2) 4 (by decide)
  rw [Wq.rat] at hE2
  have h4 : (4 : Int) ^ ((q.norm.natAbs - 1) / 4) = 2 ^ (2 * k) * 2 ^ (2 * k) * 2 ^ (2 * k) := by
    rw [hk4, show (4 : Int) = 2 ^ 2 from rfl, ← Int.pow_mul, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  rw [h4] at hE2
  have hc4 : ∃ γ, c - ofInt (2 ^ (2 * k) * 2 ^ (2 * k)) = q * γ := by
    rw [← Int.pow_add, show 2 * k + 2 * k = 4 * k by omega]; exact hcq
  obtain ⟨g1, hg1⟩ := hc4
  obtain ⟨t, ht⟩ := hE2
  unfold sext2
  generalize (2 : Int) ^ (2 * k) = N at hg1 ht ⊢
  generalize J.J 2 q.norm.natAbs = j at hj ht ⊢
  have hjj : j * j = 1 := by rcases hj with h | h <;> rw [h] <;> rfl
  exact cong_core hjj (by omega) hg1

/-- `e` is the only unit of norm 1 with this congruence: two distinct units differ by an element of norm 3 or 4,
which `q` of norm above 4 does not divide -/
theorem sext2_unique {q e e' : GW} (hp : 4 < q.norm) (he : e.norm = 1) (he' : e'.norm = 1) {N : Int}
    (h : ∃ γ, e - ofInt N = q * γ) (h' : ∃ γ, e' - ofInt N = q * γ) : e = e' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  have hd : e - e' = q * (g - g') := by grind
  rcases norm_one he with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases norm_one he' with h2 | h2 | h2 | h2 | h2 | h2 <;>
    subst h1 h2 <;>
    first | rfl | exact (not_dvd_small hd hp (by decide) (by decide)).elim

/-- **`third_lines_proved` of `CubicTwo.lean` with `e = (2/𝔓₀)₁₂²` the symbol `sext2`**: no hypothesis on `e` -/
theorem third_lines_sext (J : Jacobi) {q qs u : GW} (Wq : WSym J q) {p k : Nat} (hp : IsPrime p)
    (hn : q.norm = p) (h3 : p % 3 = 1) (hk12 : p = 12 * k + 1) (hk : 0 < k)
    (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0) (hu : u.IsCube) (hqu : q = u * qs)
    (hqs : qs.a % 2 = 1 ∧ qs.b % 2 = 0) :
    let c := (CSym.model hp hn h3).χ (ofInt 2)
    let e := sext2 J c q.norm.natAbs
    c = u ∧ e * e * e = ofInt (J.J 2 q.norm.natAbs) ∧ e * e = c ∧ e * u = ofInt (J.J 2 q.norm.natAbs) ∧
      c * c * u = ofInt 1 ∧ J.J (-2) q.norm.natAbs * J.J 2 q.norm.natAbs = 1 ∧
      q.norm ∣ J.J 2 q.norm.natAbs * Wq.χ (ofInt (-1) * sqrt3) - (-12) ^ ((q.norm.natAbs - 1) / 4) := by
  intro c e
  have hqk : q.norm = 12 * k + 1 := by rw [hn, hk12]; push_cast; rfl
  have hodd := Wq.odd
  have hj : J.J 2 q.norm.natAbs = 1 ∨ J.J 2 q.norm.natAbs = -1 := by
    rw [J.two _ hodd]; split <;> simp
  have hcube : c.IsCube := chi_two_cube _
  have hSp : (setOf hp hn h3).p = 12 * k + 1 := hk12
  have hcq : ∃ γ, c - ofInt (2 ^ (4 * k)) = q * γ := by
    obtain ⟨γ, hγ⟩ := chi_two_euler (setOf hp hn h3) hSp
    rw [setOf_pi] at hγ
    exact ⟨γ, hγ⟩
  exact third_lines_proved J Wq hp hn h3 hk12 hk hprim rfl hu hqu hqs
    (by simp only [e]; exact sext2_norm J hj hcube) (by simp only [e]; exact sext2_euler J Wq hqk hcq hj)

/-! ## A model at `p = 13` and two mutants -/

section Model

def q13 : GW := ⟨1, -3⟩

theorem q13_norm : q13.norm = 13 := by decide

theorem q13_prime : IsPrime 13 := Law1112.isPrime_of_bdd (by decide) (by decide)

/-- `(2/q)₃ = ω²`, `(2/13) = -1` and `e = -ω`, with `e ≡ 2² (mod q)` -/
theorem model13 : sext2 Jacobi.model ⟨-1, -1⟩ 13 = ⟨0, -1⟩ ∧
    ofInt (Jacobi.model.J 2 13) = ofInt (-1) ∧ ⟨0, -1⟩ - ofInt (2 ^ 2) = q13 * ⟨-1, -1⟩ := by
  refine ⟨?_, ?_, by decide⟩
  · unfold sext2; rw [show Jacobi.model.J 2 13 = -1 by decide]; decide
  · rw [show Jacobi.model.J 2 13 = -1 by decide]

theorem not_dvd_norm {x γ : GW} (h : x = q13 * γ) {m : Int} (hx : x.norm = m) (hm : m % 13 ≠ 0) : False := by
  have hn := congrArg GW.norm h
  rw [norm_mul, hx, q13_norm] at hn
  omega

/-- the sign of `(2/p)` flipped: `ω⁴ = ω`, not `≡ 4` -/
theorem mutant_sign : ¬ ∃ γ, (ofInt (- Jacobi.model.J 2 13) * ⟨-1, -1⟩ * ⟨-1, -1⟩ : GW) - ofInt (2 ^ 2) = q13 * γ := by
  rw [show Jacobi.model.J 2 13 = -1 by decide]
  rintro ⟨γ, hγ⟩
  exact not_dvd_norm hγ (m := 21) (by decide) (by decide)

/-- the cubic symbol itself in place of `(2/p) (2/q)₃²`: `ω² ≡ 3`, not `≡ 4` -/
theorem mutant_cube : ¬ ∃ γ, (⟨-1, -1⟩ : GW) - ofInt (2 ^ 2) = q13 * γ := by
  rintro ⟨γ, hγ⟩
  exact not_dvd_norm hγ (m := 21) (by decide) (by decide)

/-- `third_lines_sext` at `q = 1 - 3ω`, `p = 13`, `u = ω²`, `q* = 3 + 4ω`: its hypotheses hold, `(2/q)₃ = ω²` and `e = -ω` -/
theorem third_lines_13 :
    (CSym.model q13_prime (p := 13) q13_norm (by decide)).χ (ofInt 2) = ⟨-1, -1⟩ ∧
      sext2 Jacobi.model ((CSym.model q13_prime (p := 13) q13_norm (by decide)).χ (ofInt 2)) 13 = ⟨0, -1⟩ := by
  have h := third_lines_sext Jacobi.model (q := q13) (qs := ⟨3, 4⟩) (u := ⟨-1, -1⟩)
    (WSym.model q13 (by rw [q13_norm]; exact q13_prime) (by rw [q13_norm]; decide)) (p := 13) (k := 1)
    q13_prime q13_norm (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h.1, ?_⟩
  rw [h.1]
  exact model13.1

end Model

end ThetaLaws.Congruent.SexticTwo

#print axioms ThetaLaws.Congruent.SexticTwo.sext2_norm
#print axioms ThetaLaws.Congruent.SexticTwo.sext2_cube
#print axioms ThetaLaws.Congruent.SexticTwo.sext2_sq
#print axioms ThetaLaws.Congruent.SexticTwo.ofInt_mul'
#print axioms ThetaLaws.Congruent.SexticTwo.ofInt_sub'
#print axioms ThetaLaws.Congruent.SexticTwo.cong_core
#print axioms ThetaLaws.Congruent.SexticTwo.sext2_euler
#print axioms ThetaLaws.Congruent.SexticTwo.sext2_unique
#print axioms ThetaLaws.Congruent.SexticTwo.third_lines_sext
#print axioms ThetaLaws.Congruent.SexticTwo.q13_norm
#print axioms ThetaLaws.Congruent.SexticTwo.q13_prime
#print axioms ThetaLaws.Congruent.SexticTwo.model13
#print axioms ThetaLaws.Congruent.SexticTwo.third_lines_13
#print axioms ThetaLaws.Congruent.SexticTwo.not_dvd_norm
#print axioms ThetaLaws.Congruent.SexticTwo.mutant_sign
#print axioms ThetaLaws.Congruent.SexticTwo.mutant_cube
