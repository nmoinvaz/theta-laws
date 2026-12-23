import ThetaLaws.Congruent.CubicGauss
import ThetaLaws.Congruent.WSymModel

/-!
# Cubic reciprocity for 2

For `π = a + bω ≡ 2 (mod 3)` of prime norm `p ≡ 1 (mod 3)`, `J(χ, χ) = π` (`CubicGauss.J_eq_pi`) and
`J ≡ χ(2) (mod 2)` (`CubicGauss.J_mod2`), so `(2/π)₃ ≡ π (mod 2)`. This file proves:

* `chi_two_cong`: `(2/π)₃ - π ∈ 2ℤ[ω]`;
* `chi_two_iff`: `(2/π)₃ = 1` exactly when `π ≡ 1 (mod 2)`, that is `a` odd and `b` even;
* `x27_iff`: this holds exactly when `p = x² + 27y²` (a primary prime of norm `p` is `π` or `π̄`,
  `primary_unique`);
* `cubic_two_proved`, `third_lines_proved`: `cubic_two` and `third_lines` of `Law910.lean` with the hypotheses `hc`,
  `hc2` and the Euler congruence `hcq` of the cubic symbol proved.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CubicTwo

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent ThetaLaws.Congruent.CModel ThetaLaws.Congruent.CubicGauss GW

variable (S : CModel.Setting)

theorem chi_two_cong (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) : ∃ w : GW, S.chi (ofInt 2) - S.pi = 2 * w := by
  obtain ⟨w, hw⟩ := J_mod2 S
  rw [J_eq_pi S hprim] at hw
  refine ⟨-w, ?_⟩
  show (chiCh S).f 2 - S.pi = _
  grind

theorem chi_two_cube : (S.chi (ofInt 2)).IsCube := by
  rcases chi_cases S 2 with h | h
  · exfalso
    have : S.P ∣ 2 := ((chiCh S).zero_iff 2).1 h
    have := Int.le_of_dvd (by omega) this
    have := p_ge S
    unfold Setting.P at *
    omega
  · exact h

/-- **Cubic reciprocity for 2.** `(2/π)₃ = 1` exactly when `π ≡ 1 (mod 2)` -/
theorem chi_two_iff (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) :
    S.chi (ofInt 2) = 1 ↔ (S.a % 2 = 1 ∧ S.b % 2 = 0) := by
  obtain ⟨w, hw⟩ := chi_two_cong S hprim
  have ea := congrArg GW.a hw
  have eb := congrArg GW.b hw
  simp only [GW.sub_a, GW.sub_b, GW.mul_a, GW.mul_b, Setting.pi] at ea eb
  have t2a : (2 : GW).a = 2 := rfl
  have t2b : (2 : GW).b = 0 := rfl
  rw [t2a, t2b] at ea eb
  have hc := chi_two_cube S
  rcases hc with h | h | h <;> rw [h] at ea eb <;> simp only at ea eb
  · constructor
    · intro _; omega
    · intro _; exact h.trans rfl
  · constructor
    · intro h'; rw [h] at h'; exact absurd h' (by decide)
    · intro h'; omega
  · constructor
    · intro h'; rw [h] at h'; exact absurd h' (by decide)
    · intro h'; omega

theorem a_odd (hb : S.b % 2 = 0) : S.a % 2 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, S.b = 2 * k := ⟨S.b / 2, by omega⟩
  by_cases ha : S.a % 2 = 1
  · exact ha
  · exfalso
    obtain ⟨j, hj⟩ : ∃ j, S.a = 2 * j := ⟨S.a / 2, by omega⟩
    have hn := S.norm
    rw [hk, hj] at hn
    have : (S.p : Int) = 2 * (2 * j * j - 2 * j * k + 2 * k * k) := by grind
    have h2 : 2 ∣ S.p := Int.natCast_dvd_natCast.1 ⟨_, this⟩
    rcases S.prime.2 2 h2 with h | h <;> have := p_ge S <;> omega

/-- `π ≡ 1 (mod 2)` and `π ≡ 2 (mod 3)` give `p = x² + 27 y²` -/
theorem x27_of_primary (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) (hb : S.b % 2 = 0) :
    ∃ x y : Int, (S.p : Int) = x * x + 27 * (y * y) := by
  obtain ⟨y, hy⟩ : ∃ y, S.b = 6 * y := ⟨S.b / 6, by omega⟩
  refine ⟨S.a - 3 * y, y, ?_⟩
  have := S.norm
  rw [hy] at this
  grind

theorem primary_of_x27 {x y : Int} (hp : (S.p : Int) = x * x + 27 * (y * y)) :
    ∃ ρ : GW, ρ.a % 3 = 2 ∧ ρ.b % 3 = 0 ∧ ρ.b % 2 = 0 ∧ ρ.norm = (S.p : Int) := by
  have hx3 : x % 3 ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ : ∃ k, x = 3 * k := ⟨x / 3, by omega⟩
    have h3 : (3 : Int) ∣ (S.p : Int) := ⟨3 * k * k + 9 * (y * y), by rw [hp, hk]; grind⟩
    have h3' : 3 ∣ S.p := Int.natCast_dvd_natCast.1 h3
    rcases S.prime.2 3 h3' with h | h <;> have := p_ge S <;> omega
  by_cases h2 : x % 3 = 2
  · exact ⟨⟨x + 3 * y, 6 * y⟩, by simp only; omega, by simp only; omega, by simp only; omega, by
      simp only [GW.norm]; rw [hp]; grind⟩
  · exact ⟨⟨-x + 3 * y, 6 * y⟩, by simp only; omega, by simp only; omega, by simp only; omega, by
      simp only [GW.norm]; rw [hp]; grind⟩

theorem unit_primary {x γ : GW} (hx : x.a % 3 = 2 ∧ x.b % 3 = 0) (hg : γ.norm = 1)
    (hxy : (x * γ).a % 3 = 2 ∧ (x * γ).b % 3 = 0) : γ = 1 := by
  rcases GW.norm_one hg with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals exfalso; simp only [GW.mul_a, GW.mul_b] at hxy; omega

theorem conj_primary {x : GW} (hx : x.a % 3 = 2 ∧ x.b % 3 = 0) :
    (conj x).a % 3 = 2 ∧ (conj x).b % 3 = 0 := by
  simp only [GW.conj]; omega

/-- a primary element of norm `p` is `π` or `π̄` -/
theorem primary_unique (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) {ρ : GW} (hρ : ρ.a % 3 = 2 ∧ ρ.b % 3 = 0)
    (hn : ρ.norm = (S.p : Int)) : ρ = S.pi ∨ ρ = conj S.pi := by
  have hpi : S.pi.a % 3 = 2 ∧ S.pi.b % 3 = 0 := hprim
  have hρρ : ρ * conj ρ = ofInt (S.p : Int) := by
    rw [GW.mul_conj, hn]; rfl
  have hd : S.P ∣ S.phi ρ * S.phi (conj ρ) := by
    have h1 := phi_mul S ρ (conj ρ)
    rw [hρρ, phi_ofInt] at h1
    have h2 : S.P ∣ S.P := Int.dvd_refl _
    have e : S.phi ρ * S.phi (conj ρ) = S.P - ((S.p : Int) - S.phi ρ * S.phi (conj ρ)) := by
      unfold Setting.P; omega
    rw [e]; exact Int.dvd_sub h2 h1
  have hnc : (conj ρ).norm = (S.p : Int) := by rw [GW.norm_conj]; exact hn
  have hgn : ∀ {γ : GW}, S.pi * γ = ρ → γ.norm = 1 := by
    intro γ h
    have := GW.norm_mul S.pi γ
    rw [h, hn, pi_norm S] at this
    have hp0 : (0 : Int) < S.p := by have := p_ge S; omega
    have : (S.p : Int) * 1 = (S.p : Int) * γ.norm := by rw [Int.mul_one]; exact this
    exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
  rcases S.prime.int_dvd_mul hd with h | h
  · obtain ⟨γ, hγ⟩ := (phi_dvd_iff S ρ).1 h
    left
    have hg := hgn hγ.symm
    have := unit_primary hpi hg (by rw [← hγ]; exact hρ)
    rw [hγ, this]; exact (Lean.Grind.Semiring.mul_one _)
  · obtain ⟨γ, hγ⟩ := (phi_dvd_iff S (conj ρ)).1 h
    right
    have hg : γ.norm = 1 := by
      have := GW.norm_mul S.pi γ
      rw [← hγ, hnc, pi_norm S] at this
      have hp0 : (0 : Int) < S.p := by have := p_ge S; omega
      have : (S.p : Int) * 1 = (S.p : Int) * γ.norm := by rw [Int.mul_one]; exact this
      exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
    have := unit_primary hpi hg (by rw [← hγ]; exact conj_primary hρ)
    have e : conj ρ = S.pi := by rw [hγ, this]; exact (Lean.Grind.Semiring.mul_one _)
    rw [← e, GW.conj_conj]

/-- `2` is a cube mod `π` exactly when `p = x² + 27 y²` -/
theorem x27_iff (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) :
    S.chi (ofInt 2) = 1 ↔ ∃ x y : Int, (S.p : Int) = x * x + 27 * (y * y) := by
  rw [chi_two_iff S hprim]
  constructor
  · rintro ⟨_, hb⟩
    exact x27_of_primary S hprim hb
  · rintro ⟨x, y, h⟩
    obtain ⟨ρ, h1, h2, h3, h4⟩ := primary_of_x27 S h
    have hs : S.pi.a % 3 = 2 ∧ S.pi.b % 3 = 0 := hprim
    rcases primary_unique S hprim ⟨h1, h2⟩ h4 with e | e
    · rw [e] at h3
      have hb : S.b % 2 = 0 := h3
      exact ⟨a_odd S hb, hb⟩
    · rw [e] at h3
      simp only [GW.conj, Setting.pi] at h3
      have hb : S.b % 2 = 0 := by omega
      exact ⟨a_odd S hb, hb⟩

theorem phi_sub (α β : GW) : S.phi (α - β) = S.phi α - S.phi β := by
  simp only [Setting.phi, GW.sub_a, GW.sub_b]; grind

/-- Euler's congruence for `(2/q)₃` at `p = 12 k + 1`: `(2/π)₃ ≡ 2^{4k} (mod π)` -/
theorem chi_two_euler {k : Nat} (hp : S.p = 12 * k + 1) :
    ∃ γ : GW, S.chi (ofInt 2) - ofInt (2 ^ (4 * k)) = S.pi * γ := by
  rw [← phi_dvd_iff, phi_sub, phi_ofInt]
  have := chi_euler S (ofInt 2)
  rw [phi_ofInt] at this
  have hm : S.m = 4 * k := by unfold Setting.m; omega
  rw [hm] at this; exact this

/-- `-π` as a setting -/
def negS : CModel.Setting :=
  ⟨-S.a, -S.b, S.p, S.prime, by have := S.norm; grind, S.mod3⟩

theorem neg_pow_odd (b : Int) : ∀ k : Nat, (-b) ^ (2 * k + 1) = -(b ^ (2 * k + 1))
  | 0 => by simp only [Nat.mul_zero, Nat.zero_add, Int.pow_succ, Int.pow_zero]; grind
  | k + 1 => by
    have ih := neg_pow_odd b k
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Int.pow_succ, Int.pow_succ, ih]
    grind

theorem negS_kap : (negS S).kap = S.kap := by
  have hp7 := p_ge S
  have hodd : S.p % 2 = 1 := by
    have h2 : ¬ S.p % 2 = 0 := fun h => by
      have := S.prime.2 2 (Nat.dvd_of_mod_eq_zero h)
      omega
    omega
  obtain ⟨k, hk⟩ : ∃ k, S.p - 2 = 2 * k + 1 := ⟨(S.p - 3) / 2, by omega⟩
  unfold Setting.kap negS
  simp only [hk]
  rw [neg_pow_odd]
  grind

theorem negS_phi (α : GW) : (negS S).phi α = S.phi α := by
  unfold Setting.phi
  rw [negS_kap]

theorem negS_chi (α : GW) : (negS S).chi α = S.chi α := by
  unfold Setting.chi
  rw [negS_phi, negS_kap]
  rfl

theorem negS_pi : (negS S).pi = -S.pi := rfl

theorem chi_two_cong' (hprim : (S.a % 3 = 2 ∨ S.a % 3 = 1) ∧ S.b % 3 = 0) :
    ∃ w : GW, S.chi (ofInt 2) - S.pi = 2 * w := by
  rcases hprim with ⟨h | h, hb⟩
  · exact chi_two_cong S ⟨h, hb⟩
  · obtain ⟨w, hw⟩ := chi_two_cong (negS S) ⟨by show (-S.a) % 3 = 2; omega, by show (-S.b) % 3 = 0; omega⟩
    rw [negS_chi, negS_pi] at hw
    refine ⟨w - S.pi, ?_⟩
    grind

theorem chi_two_iff' (hprim : (S.a % 3 = 2 ∨ S.a % 3 = 1) ∧ S.b % 3 = 0) :
    S.chi (ofInt 2) = 1 ↔ (S.a % 2 = 1 ∧ S.b % 2 = 0) := by
  rcases hprim with ⟨h | h, hb⟩
  · exact chi_two_iff S ⟨h, hb⟩
  · have := chi_two_iff (negS S) ⟨by show (-S.a) % 3 = 2; omega, by show (-S.b) % 3 = 0; omega⟩
    rw [negS_chi] at this
    rw [this]
    show (-S.a) % 2 = 1 ∧ (-S.b) % 2 = 0 ↔ _
    omega

theorem x27_iff' (hprim : (S.a % 3 = 2 ∨ S.a % 3 = 1) ∧ S.b % 3 = 0) :
    S.chi (ofInt 2) = 1 ↔ ∃ x y : Int, (S.p : Int) = x * x + 27 * (y * y) := by
  rcases hprim with ⟨h | h, hb⟩
  · exact x27_iff S ⟨h, hb⟩
  · have := x27_iff (negS S) ⟨by show (-S.a) % 3 = 2; omega, by show (-S.b) % 3 = 0; omega⟩
    rw [negS_chi] at this
    exact this

/-- the setting of a prime `q` of norm `p ≡ 1 (mod 3)` -/
def setOf {q : GW} {p : Nat} (hp : IsPrime p) (hn : q.norm = p) (h3 : p % 3 = 1) : CModel.Setting :=
  ⟨q.a, q.b, p, hp, by have := hn; unfold GW.norm at this; exact this, h3⟩

theorem setOf_pi {q : GW} {p : Nat} (hp : IsPrime p) (hn : q.norm = p) (h3 : p % 3 = 1) :
    (setOf hp hn h3).pi = q := by cases q; rfl

theorem model_chi {q : GW} {p : Nat} (hp : IsPrime p) (hn : q.norm = p) (h3 : p % 3 = 1) :
    (CSym.model hp hn h3).χ = (setOf hp hn h3).chi := rfl

theorem cong_two {q : GW} {p : Nat} (hp : IsPrime p) (hn : q.norm = p) (h3 : p % 3 = 1)
    (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0) :
    ((CSym.model hp hn h3).χ (ofInt 2) - q).a % 2 = 0 ∧ ((CSym.model hp hn h3).χ (ofInt 2) - q).b % 2 = 0 := by
  obtain ⟨w, hw⟩ := chi_two_cong' (setOf hp hn h3) hprim
  rw [setOf_pi] at hw
  rw [model_chi, hw]
  simp only [GW.mul_a, GW.mul_b]
  have t2a : (2 : GW).a = 2 := rfl
  have t2b : (2 : GW).b = 0 := rfl
  rw [t2a, t2b]
  omega

/-- **`cubic_two` of `Law910.lean` without `hc` and `hc2`.** For `q ≡ ±1 (mod 3)` of prime norm `p ≡ 1 (mod 3)`,
`(2/q)₃ = u` when `q = u q*` with `u` a cube root of 1 and `q* ≡ 1 (mod 2)` -/
theorem cubic_two_proved {q qs u : GW} {p : Nat} (hp : IsPrime p) (hn : q.norm = p) (h3 : p % 3 = 1)
    (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0) (hu : u.IsCube) (hq : q = u * qs)
    (hqs : qs.a % 2 = 1 ∧ qs.b % 2 = 0) : (CSym.model hp hn h3).χ (ofInt 2) = u := by
  rw [model_chi]
  exact cubic_two (chi_two_cube (setOf hp hn h3)) hu hq hqs (by rw [← model_chi]; exact cong_two hp hn h3 hprim)

/-- **`third_lines` of `Law910.lean`** with `cubic_two`'s `hc` and `hc2` and the Euler congruence `hcq` of the cubic
symbol proved: `c` is the cubic symbol `(2/q)₃`. The Euler congruence for `e`, the twelfth-power symbol, stays a
hypothesis here; `third_lines_sext` of `SexticTwo.lean` proves it -/
theorem third_lines_proved (J : Jacobi) {q qs c u e : GW} (Wq : WSym J q) {p k : Nat} (hp : IsPrime p)
    (hn : q.norm = p) (h3 : p % 3 = 1) (hk12 : p = 12 * k + 1) (hk : 0 < k) (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0)
    (hc : c = (CSym.model hp hn h3).χ (ofInt 2)) (hu : u.IsCube) (hqu : q = u * qs)
    (hqs : qs.a % 2 = 1 ∧ qs.b % 2 = 0) (he : e.norm = 1) (heq : ∃ γ, e - ofInt (2 ^ (2 * k)) = q * γ) :
    c = u ∧ e * e * e = ofInt (J.J 2 q.norm.natAbs) ∧ e * e = c ∧ e * u = ofInt (J.J 2 q.norm.natAbs) ∧
      c * c * u = ofInt 1 ∧ J.J (-2) q.norm.natAbs * J.J 2 q.norm.natAbs = 1 ∧
      q.norm ∣ J.J 2 q.norm.natAbs * Wq.χ (ofInt (-1) * sqrt3) - (-12) ^ ((q.norm.natAbs - 1) / 4) := by
  have hSp : (setOf hp hn h3).p = 12 * k + 1 := hk12
  have hqk : q.norm = 12 * k + 1 := by rw [hn, hk12]; push_cast; rfl
  have hcq : ∃ γ, c - ofInt (2 ^ (4 * k)) = q * γ := by
    rw [hc, model_chi]
    obtain ⟨γ, hγ⟩ := chi_two_euler (setOf hp hn h3) hSp
    rw [setOf_pi] at hγ
    exact ⟨γ, hγ⟩
  have hc2 : (c - q).a % 2 = 0 ∧ (c - q).b % 2 = 0 := by rw [hc]; exact cong_two hp hn h3 hprim
  have hcube : c.IsCube := by rw [hc, model_chi]; exact chi_two_cube _
  exact third_lines J Wq hqk hk hcube hu hqu hqs hc2 hcq he heq

end ThetaLaws.Congruent.CubicTwo

#print axioms ThetaLaws.Congruent.CubicTwo.chi_two_cong
#print axioms ThetaLaws.Congruent.CubicTwo.chi_two_cube
#print axioms ThetaLaws.Congruent.CubicTwo.chi_two_iff
#print axioms ThetaLaws.Congruent.CubicTwo.a_odd
#print axioms ThetaLaws.Congruent.CubicTwo.x27_of_primary
#print axioms ThetaLaws.Congruent.CubicTwo.primary_of_x27
#print axioms ThetaLaws.Congruent.CubicTwo.unit_primary
#print axioms ThetaLaws.Congruent.CubicTwo.conj_primary
#print axioms ThetaLaws.Congruent.CubicTwo.primary_unique
#print axioms ThetaLaws.Congruent.CubicTwo.x27_iff
#print axioms ThetaLaws.Congruent.CubicTwo.phi_sub
#print axioms ThetaLaws.Congruent.CubicTwo.chi_two_euler
#print axioms ThetaLaws.Congruent.CubicTwo.negS
#print axioms ThetaLaws.Congruent.CubicTwo.neg_pow_odd
#print axioms ThetaLaws.Congruent.CubicTwo.negS_kap
#print axioms ThetaLaws.Congruent.CubicTwo.negS_phi
#print axioms ThetaLaws.Congruent.CubicTwo.negS_chi
#print axioms ThetaLaws.Congruent.CubicTwo.negS_pi
#print axioms ThetaLaws.Congruent.CubicTwo.chi_two_cong'
#print axioms ThetaLaws.Congruent.CubicTwo.chi_two_iff'
#print axioms ThetaLaws.Congruent.CubicTwo.x27_iff'
#print axioms ThetaLaws.Congruent.CubicTwo.setOf
#print axioms ThetaLaws.Congruent.CubicTwo.setOf_pi
#print axioms ThetaLaws.Congruent.CubicTwo.model_chi
#print axioms ThetaLaws.Congruent.CubicTwo.cong_two
#print axioms ThetaLaws.Congruent.CubicTwo.cubic_two_proved
#print axioms ThetaLaws.Congruent.CubicTwo.third_lines_proved
