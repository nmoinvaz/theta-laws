import ThetaLaws.Congruent.GWRing
import ThetaLaws.Congruent.QSymModel
import ThetaLaws.Congruent.PowerSums

/-!
# The cubic residue symbol at a prime of prime norm

`(α/π)₃` for `π = a + bω` of prime norm `p ≡ 1 (mod 3)` is the cube root of 1 with `(α/π)₃ ≡ α^{(p-1)/3} (mod π)`,
and `0` if `π ∣ α`. `ℤ[ω]/π ≅ ℤ/p` is the map `φ(x + yω) = x + yκ` with `κ = -a b^{p-2}`, so `b κ ≡ -a` and
`κ² + κ + 1 ≡ 0 (mod p)` (`kap_mul`, `kap_sq`). The symbol is the unit `u` among `1, ω, ω²` with
`φ(u) ≡ φ(α)^{(p-1)/3}`; it exists since `φ(α)^{p-1} ≡ 1` splits as `(z - 1)(z - κ)(z + 1 + κ)`, and is unique since
`φ` is injective on `{1, ω, ω²}` (`unit_inj`). The file proves:

* `chi_spec`, `chi_euler`: the Euler congruence, and `chi_mul`: multiplicativity;
* `phi_dvd_iff`, `chi_zero_iff`: `p ∣ φ(α)` exactly when `π ∣ α`;
* `chi_omega`: `(ω/π)₃ = ω^{(p-1)/3}`;
* `exists_noncube`: a cubic nonresidue exists, by the power sums of `PowerSums.lean`;
* `chiCh`: the symbol on rational integers is a character mod `p` in the sense of `CharSumW.ChW`.

`CSym.model` packs the laws as a structure. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences GW

namespace CModel

open ThetaLaws.Congruent.QModel (dsm dsp dst dss dsa)

/-- the data: `π = a + bω` of prime norm `p ≡ 1 (mod 3)` -/
structure Setting where
  a : Int
  b : Int
  p : Nat
  prime : IsPrime p
  norm : a * a - a * b + b * b = p
  mod3 : p % 3 = 1

variable (S : Setting)

/-- `π` -/
def Setting.pi : GW := ⟨S.a, S.b⟩

/-- `p` as an integer -/
def Setting.P : Int := (S.p : Int)

/-- the image of `ω` in `ℤ/p` -/
def Setting.kap : Int := -S.a * S.b ^ (S.p - 2)

/-- the reduction `ℤ[ω] → ℤ/π ≅ ℤ/p` -/
def Setting.phi (α : GW) : Int := α.a + α.b * S.kap

/-- `(p-1)/3` -/
def Setting.m : Nat := (S.p - 1) / 3

theorem p_ge : 7 ≤ S.p := by
  have h2 := S.prime.two_le; have h3 := S.mod3
  have h4 : S.p ≠ 4 := fun h => by
    have := S.prime.2 2 (by rw [h]; decide)
    omega
  omega

theorem pi_norm : S.pi.norm = (S.p : Int) := by
  have := S.norm; unfold Setting.pi GW.norm; exact this

theorem prime_sq_form {p : Nat} (hp7 : 7 ≤ p) {a b : Int} (hn : a * a - a * b + b * b = p) (hc : (p : Int) ∣ a)
    (hd : (p : Int) ∣ b) : False := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨l, hl⟩ := hd
  have h0 : (0 : Int) < p := by omega
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * (k * k - k * l + l * l)) := by
    rw [Int.mul_one]; conv => lhs; rw [← hn, hk, hl]
    grind
  have h1 := Int.eq_of_mul_eq_mul_left (by omega) e
  have h2 : (p : Int) ∣ 1 := ⟨k * k - k * l + l * l, h1⟩
  have := Int.le_of_dvd (by omega) h2
  omega

theorem not_dvd_b : ¬ S.P ∣ S.b := by
  intro h
  have hP : S.P ∣ S.a * S.a := by
    have : S.a * S.a = S.P + S.a * S.b - S.b * S.b := by have := S.norm; unfold Setting.P; omega
    rw [this]
    exact Int.dvd_sub (Int.dvd_add (Int.dvd_refl _) (Int.dvd_mul_of_dvd_right h)) (Int.dvd_mul_of_dvd_left h)
  have hc : (S.p : Int) ∣ S.a := (S.prime.int_dvd_mul hP).elim id id
  exact prime_sq_form (p_ge S) S.norm hc h

theorem kap_mul : S.P ∣ S.b * S.kap + S.a := by
  have hnd : ¬ S.P ∣ S.b := not_dvd_b S
  have hf := fermat_int_unit S.prime hnd
  unfold Setting.P at hf ⊢
  have e : S.b * S.kap + S.a = -S.a * (S.b ^ (S.p - 1) - 1) := by
    unfold Setting.kap
    have : S.b ^ (S.p - 1) = S.b * S.b ^ (S.p - 2) := by
      rw [← Int.pow_succ']; congr 1; have := p_ge S; omega
    rw [this]; grind
  rw [e]
  exact Int.dvd_mul_of_dvd_right hf

theorem kap_sq : S.P ∣ S.kap * S.kap + S.kap + 1 := by
  have hm := kap_mul S
  have hnd : ¬ S.P ∣ S.b := not_dvd_b S
  have h1 : S.P ∣ S.b * S.b * (S.kap * S.kap + S.kap + 1) := by
    obtain ⟨k, hk⟩ := hm
    have hn := S.norm
    unfold Setting.P at hk ⊢
    have e : S.b * S.b * (S.kap * S.kap + S.kap + 1) =
        (S.b * S.kap + S.a) * (S.b * S.kap + S.a) + (S.b * S.kap + S.a) * (S.b - 2 * S.a) + S.p := by
      rw [← hn]; grind
    rw [e, hk]
    exact ⟨k * (S.P * k + S.b - 2 * S.a) + 1, by unfold Setting.P at *; grind⟩
  rcases S.prime.int_dvd_mul h1 with h | h
  · exact absurd (by rcases S.prime.int_dvd_mul h with h | h <;> exact h) hnd
  · exact h

theorem kap_cube : S.P ∣ S.kap * S.kap * S.kap - 1 := by
  obtain ⟨k, hk⟩ := kap_sq S
  exact ⟨(S.kap - 1) * k, by grind⟩

theorem phi_mul (α β : GW) : S.P ∣ S.phi (α * β) - S.phi α * S.phi β := by
  obtain ⟨k, hk⟩ := kap_sq S
  refine ⟨-(α.b * β.b) * k, ?_⟩
  unfold Setting.phi
  simp only [GW.mul_a, GW.mul_b]
  have : S.kap * S.kap = S.P * k - S.kap - 1 := by omega
  grind

theorem phi_pi : S.P ∣ S.phi S.pi := by
  have := kap_mul S
  unfold Setting.phi Setting.pi
  simp only
  have e : S.a + S.b * S.kap = S.b * S.kap + S.a := by omega
  rw [e]; exact this

theorem phi_ofInt (a : Int) : S.phi (ofInt a) = a := by simp [Setting.phi, ofInt]

theorem phi_pow (α : GW) : ∀ k : Nat, S.P ∣ S.phi (α ^ k) - (S.phi α) ^ k
  | 0 => by
    have : S.phi (α ^ 0) = 1 := by
      show S.phi (ofInt 1) = 1
      exact phi_ofInt S 1
    rw [this]; simp
  | k + 1 => by
    rw [GW.pow_succ', Int.pow_succ]
    have h1 := phi_mul S (α ^ k) α
    have h2 := dsm (phi_pow α k) (show S.P ∣ S.phi α - S.phi α by simp)
    exact dst h1 h2

theorem unit_diff {A B : Int} (h : S.P ∣ A + B * S.kap) : S.P ∣ A * A - A * B + B * B := by
  have h2 := kap_sq S
  have h1 : S.P ∣ (A + B * S.kap) * (A - B - B * S.kap) := Int.dvd_mul_of_dvd_left h
  have e : A * A - A * B + B * B = (A + B * S.kap) * (A - B - B * S.kap) + B * B * (S.kap * S.kap + S.kap + 1) := by
    grind
  rw [e]
  exact Int.dvd_add h1 (Int.dvd_mul_of_dvd_right h2)

/-- `φ` is injective on the cube roots of 1 -/
theorem unit_inj {u w : GW} (hu : u.IsCube) (hw : w.IsCube) (h : S.P ∣ S.phi u - S.phi w) : u = w := by
  have h7 := p_ge S
  have key : S.P ∣ (u.a - w.a) * (u.a - w.a) - (u.a - w.a) * (u.b - w.b) + (u.b - w.b) * (u.b - w.b) := by
    apply unit_diff
    have e : S.phi u - S.phi w = (u.a - w.a) + (u.b - w.b) * S.kap := by unfold Setting.phi; grind
    rwa [e] at h
  have hP : (7 : Int) ≤ S.P := by unfold Setting.P; omega
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; dsimp only at key
       have := Int.le_of_dvd (by decide) key
       omega)

theorem three_roots {z : Int} (h : S.P ∣ z ^ 3 - 1) :
    S.P ∣ z - 1 ∨ S.P ∣ z - S.kap ∨ S.P ∣ z + 1 + S.kap := by
  have h2 := kap_sq S
  have h1 : S.P ∣ (z - 1) * ((z - S.kap) * (z + 1 + S.kap)) := by
    have e : (z - 1) * ((z - S.kap) * (z + 1 + S.kap)) =
        (z ^ 3 - 1) - (z - 1) * (S.kap * S.kap + S.kap + 1) := by
      simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [e]
    exact Int.dvd_sub h (Int.dvd_mul_of_dvd_right h2)
  rcases S.prime.int_dvd_mul h1 with h | h
  · exact Or.inl h
  rcases S.prime.int_dvd_mul h with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- the symbol: the cube root `u` of 1 with `φ(u) ≡ φ(α)^m (mod p)`, and `0` when `p ∣ φ(α)` -/
def Setting.chi (α : GW) : GW :=
  if S.P ∣ S.phi α then ⟨0, 0⟩
  else if S.P ∣ S.phi α ^ S.m - 1 then ⟨1, 0⟩
  else if S.P ∣ S.phi α ^ S.m - S.kap then ⟨0, 1⟩
  else ⟨-1, -1⟩

theorem chi_zero {α : GW} (h : S.P ∣ S.phi α) : S.chi α = ⟨0, 0⟩ := by
  unfold Setting.chi; simp only [h, ↓reduceIte]

theorem z_three (α : GW) (h : ¬ S.P ∣ S.phi α) : S.P ∣ (S.phi α ^ S.m) ^ 3 - 1 := by
  have hf := fermat_int_unit S.prime h
  have e : (S.phi α ^ S.m) ^ 3 = S.phi α ^ (S.p - 1) := by
    rw [← Int.pow_mul]; congr 1; have := S.mod3; have := p_ge S; unfold Setting.m; omega
  rw [e]; exact hf

/-- the symbol is a cube root of 1 congruent to `φ(α)^m` -/
theorem chi_spec {α : GW} (h : ¬ S.P ∣ S.phi α) :
    (S.chi α).IsCube ∧ S.P ∣ S.phi (S.chi α) - S.phi α ^ S.m := by
  have h4 := z_three S α h
  have hr := three_roots S h4
  unfold Setting.chi
  simp only [h, ↓reduceIte]
  by_cases h1 : S.P ∣ S.phi α ^ S.m - 1
  · simp only [h1, ↓reduceIte]
    refine ⟨Or.inl rfl, ?_⟩
    have : S.phi ⟨1, 0⟩ = 1 := by simp [Setting.phi]
    rw [this]; exact dss h1
  by_cases h2 : S.P ∣ S.phi α ^ S.m - S.kap
  · simp only [h1, h2, ↓reduceIte]
    refine ⟨Or.inr (Or.inl rfl), ?_⟩
    have : S.phi ⟨0, 1⟩ = S.kap := by simp [Setting.phi]
    rw [this]; exact dss h2
  · simp only [h1, h2, ↓reduceIte]
    have h5 : S.P ∣ S.phi α ^ S.m + 1 + S.kap := by
      rcases hr with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    refine ⟨Or.inr (Or.inr rfl), ?_⟩
    have : S.phi ⟨-1, -1⟩ = -1 - S.kap := by simp [Setting.phi]; grind
    rw [this]
    have := Int.dvd_neg.2 h5
    rwa [show -(S.phi α ^ S.m + 1 + S.kap) = -1 - S.kap - S.phi α ^ S.m by omega] at this

theorem IsCube.cube {u : GW} (h : u.IsCube) : u * u * u = 1 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem IsCube.mul {u w : GW} (hu : u.IsCube) (hw : w.IsCube) : (u * w).IsCube := by
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide

theorem IsCube.norm {u : GW} (h : u.IsCube) : u.norm = 1 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem IsCube.conj_mul {u : GW} (h : u.IsCube) : u * conj u = 1 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem dvd_phi_mul {α β : GW} (h : S.P ∣ S.phi α) : S.P ∣ S.phi (α * β) := by
  have h1 := phi_mul S α β
  have h2 : S.P ∣ S.phi α * S.phi β := Int.dvd_mul_of_dvd_left h
  have := Int.dvd_add h1 h2
  rwa [show S.phi (α * β) - S.phi α * S.phi β + S.phi α * S.phi β = S.phi (α * β) by omega] at this

theorem zero_mul_gw (x : GW) : (⟨0, 0⟩ : GW) * x = ⟨0, 0⟩ := by apply GW.ext' <;> simp
theorem mul_zero_gw (x : GW) : x * (⟨0, 0⟩ : GW) = ⟨0, 0⟩ := by apply GW.ext' <;> simp

theorem chi_mul (α β : GW) : S.chi (α * β) = S.chi α * S.chi β := by
  by_cases ha : S.P ∣ S.phi α
  · rw [chi_zero S ha, zero_mul_gw, chi_zero S (dvd_phi_mul S ha)]
  by_cases hb : S.P ∣ S.phi β
  · have : S.P ∣ S.phi (α * β) := by
      have e : α * β = β * α := Lean.Grind.CommSemiring.mul_comm α β
      rw [e]; exact dvd_phi_mul S hb
    rw [chi_zero S hb, mul_zero_gw, chi_zero S this]
  have hab : ¬ S.P ∣ S.phi (α * β) := by
    intro h
    have h1 := phi_mul S α β
    have h2 : S.P ∣ S.phi α * S.phi β := by
      have := Int.dvd_sub h h1
      rwa [show S.phi (α * β) - (S.phi (α * β) - S.phi α * S.phi β) = S.phi α * S.phi β by omega] at this
    exact (S.prime.int_dvd_mul h2).elim ha hb
  obtain ⟨n1, s1⟩ := chi_spec S ha
  obtain ⟨n2, s2⟩ := chi_spec S hb
  obtain ⟨n3, s3⟩ := chi_spec S hab
  apply unit_inj S n3 (IsCube.mul n1 n2)
  have t2 := dsp (phi_mul S α β) S.m
  have t3 : (S.phi α * S.phi β) ^ S.m = S.phi α ^ S.m * S.phi β ^ S.m := Int.mul_pow
  have t4 := dsm (dss s1) (dss s2)
  have t5 := dss (phi_mul S (S.chi α) (S.chi β))
  rw [t3] at t2
  exact dst s3 (dst t2 (dst t4 t5))

theorem chi_congr {α β : GW} (h : S.P ∣ S.phi α - S.phi β) : S.chi α = S.chi β := by
  have hP : ∀ α β : GW, S.P ∣ S.phi α - S.phi β → S.P ∣ S.phi α → S.P ∣ S.phi β := by
    intro α β h hα
    have := Int.dvd_sub hα h
    rwa [show S.phi α - (S.phi α - S.phi β) = S.phi β by omega] at this
  by_cases hα : S.P ∣ S.phi α
  · rw [chi_zero S hα, chi_zero S (hP α β h hα)]
  · have hβ : ¬ S.P ∣ S.phi β := fun hb => hα (by
      have := Int.dvd_add h hb
      rwa [show S.phi α - S.phi β + S.phi β = S.phi α by omega] at this)
    obtain ⟨n1, s1⟩ := chi_spec S hα
    obtain ⟨n2, s2⟩ := chi_spec S hβ
    apply unit_inj S n1 n2
    have t := dsp h S.m
    exact dst s1 (dst t (dss s2))

/-- Euler's criterion for the cubic symbol: `χ(α) ≡ α^{(p-1)/3} (mod π)` -/
theorem chi_euler (α : GW) : S.P ∣ S.phi (S.chi α) - S.phi α ^ S.m := by
  by_cases h : S.P ∣ S.phi α
  · rw [chi_zero S h]
    have : S.phi ⟨0, 0⟩ = 0 := by simp [Setting.phi]
    rw [this]
    have hm : 0 < S.m := by have := S.mod3; have := p_ge S; unfold Setting.m; omega
    obtain ⟨k, hk⟩ : ∃ k, S.m = k + 1 := ⟨S.m - 1, by omega⟩
    rw [hk, Int.pow_succ]
    have : S.P ∣ S.phi α ^ k * S.phi α := Int.dvd_mul_of_dvd_right h
    simpa using this
  · exact (chi_spec S h).2

theorem phi_omega : S.phi om = S.kap := by simp [Setting.phi, om]

theorem chi_omega : S.chi om = om ^ S.m := by
  have hn : ¬ S.P ∣ S.phi om := by
    rw [phi_omega]
    intro h
    obtain ⟨k, hk⟩ := kap_sq S
    obtain ⟨l, hl⟩ := h
    have h1 : S.P ∣ 1 := ⟨k - l * S.kap - l, by grind⟩
    have := Int.le_of_dvd (by omega) h1
    have := p_ge S
    unfold Setting.P at *
    omega
  have hcube : ∀ k : Nat, (om ^ k).IsCube := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => rw [GW.pow_succ']; exact IsCube.mul ih (Or.inr (Or.inl rfl))
  obtain ⟨n1, s1⟩ := chi_spec S hn
  apply unit_inj S n1 (hcube S.m)
  rw [phi_omega] at s1
  have t := dss (phi_pow S om S.m)
  rw [phi_omega] at t
  exact dst s1 t

theorem pi_dvd_phi (γ : GW) : S.P ∣ S.phi (S.pi * γ) := dvd_phi_mul S (phi_pi S)

/-- `p ∣ φ(α)` exactly when `π ∣ α` in `ℤ[ω]` -/
theorem phi_dvd_iff (α : GW) : S.P ∣ S.phi α ↔ ∃ γ : GW, α = S.pi * γ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    obtain ⟨r, hr⟩ := kap_mul S
    obtain ⟨u, hu⟩ := kap_sq S
    have hn := S.norm
    have hx : α.a = S.P * k - α.b * S.kap := by unfold Setting.phi at hk; omega
    have ha : S.a = S.P * r - S.b * S.kap := by omega
    have hA : α.a * (S.a - S.b) + α.b * S.b = S.P * (S.P * k * r - k * S.b * (S.kap + 1) - α.b * S.kap * r +
        α.b * S.b * u) := by
      rw [hx, ha]; grind
    have hB : α.b * S.a - α.a * S.b = S.P * (α.b * r - k * S.b) := by
      rw [hx, ha]; grind
    refine ⟨⟨S.P * k * r - k * S.b * (S.kap + 1) - α.b * S.kap * r + α.b * S.b * u, α.b * r - k * S.b⟩, ?_⟩
    have hne : S.P ≠ 0 := by have := p_ge S; unfold Setting.P; omega
    have hnP : S.a * S.a - S.a * S.b + S.b * S.b = S.P := hn
    apply GW.ext'
    · simp only [Setting.pi, GW.mul_a]
      apply Int.eq_of_mul_eq_mul_left hne
      have : S.P * α.a = S.a * (α.a * (S.a - S.b) + α.b * S.b) - S.b * (α.b * S.a - α.a * S.b) := by
        rw [← hnP]; grind
      rw [this, hA, hB]; grind
    · simp only [Setting.pi, GW.mul_b]
      apply Int.eq_of_mul_eq_mul_left hne
      have : S.P * α.b = S.a * (α.b * S.a - α.a * S.b) + S.b * (α.a * (S.a - S.b) + α.b * S.b) -
          S.b * (α.b * S.a - α.a * S.b) := by
        rw [← hnP]; grind
      rw [this, hA, hB]; grind
  · rintro ⟨γ, rfl⟩
    exact pi_dvd_phi S γ

theorem chi_zero_iff (α : GW) : S.chi α = ⟨0, 0⟩ ↔ ∃ γ : GW, α = S.pi * γ := by
  rw [← phi_dvd_iff]
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have := (chi_spec S hn).1
    rw [h] at this
    exact absurd this (by decide)
  · exact chi_zero S

open ThetaLaws.Congruent.RSum in
/-- a cubic nonresidue exists -/
theorem exists_noncube : ∃ a : Nat, 1 ≤ a ∧ a < S.p ∧ ¬ S.P ∣ ((a : Nat) : Int) ^ S.m - 1 := by
  have hp7 := p_ge S
  have hm : S.m + 2 ≤ S.p := by have := S.mod3; unfold Setting.m; omega
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ x, x < S.p → S.P ∣ ((x : Nat) : Int) ^ S.m - (if x = 0 then 0 else 1) := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      obtain ⟨k, hk⟩ : ∃ k, S.m = k + 1 := ⟨S.m - 1, by have := S.mod3; unfold Setting.m; omega⟩
      rw [hk, Int.pow_succ]; simp
    · simp only [h0, ↓reduceIte]
      refine Classical.byContradiction fun hc => hne ⟨x, by omega, hx, hc⟩
  have h1 := power_sum S.prime (k := S.m) hm
  have h2 : S.P ∣ rsum (fun x => ((x : Nat) : Int) ^ S.m - (if x = 0 then (0 : Int) else 1)) S.p :=
    rsum_dvd (fun x hx => hall x hx)
  rw [rsum_sub] at h2
  have h3 := Int.dvd_sub h1 h2
  rw [show rsum (fun x => ((x : Nat) : Int) ^ S.m) S.p - (rsum (fun x => ((x : Nat) : Int) ^ S.m) S.p -
      rsum (fun x => if x = 0 then (0 : Int) else 1) S.p) = rsum (fun x => if x = 0 then (0 : Int) else 1) S.p by
    grind] at h3
  have hs := rsum_nonzero (S.p - 1)
  rw [show S.p - 1 + 1 = S.p by omega] at hs
  rw [hs] at h3
  have h4 : S.P ∣ 1 := by
    have := Int.dvd_sub (Int.dvd_refl S.P) h3
    rwa [show S.P - ((S.p - 1 : Nat) : Int) = 1 by unfold Setting.P; omega] at this
  have := Int.le_of_dvd (by omega) h4
  unfold Setting.P at this
  omega

theorem ofInt_mul' (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply GW.ext' <;> simp [ofInt]

end CModel

/-- the cubic residue symbol at `π`: multiplicative, `0` exactly on multiples of `π`, a cube root of 1 elsewhere,
and `(ω/π)₃ = ω^{(N π - 1)/3}` -/
structure CSym (π : GW) where
  χ : GW → GW
  mul : ∀ α β, χ (α * β) = χ α * χ β
  cube : ∀ α, χ α = 0 ∨ (χ α).IsCube
  zero_iff : ∀ α, χ α = 0 ↔ ∃ γ, π * γ = α
  omega : χ om = om ^ ((π.norm.natAbs - 1) / 3)

open CModel in
/-- **A model of the cubic symbol**: at `π` of prime norm `p ≡ 1 (mod 3)`, `(α/π)₃` is the cube root of 1
`≡ α^{(p-1)/3} (mod π)`, and `0` when `π ∣ α` -/
def CSym.model {π : GW} {p : Nat} (hp : IsPrime p) (hn : π.norm = p) (h3 : p % 3 = 1) : CSym π :=
  let S : Setting := ⟨π.a, π.b, p, hp, by have := hn; unfold GW.norm at this; exact this, h3⟩
  have hna : π.norm.natAbs = p := by rw [hn]; rfl
  have hpi : S.pi = π := by cases π; rfl
  { χ := S.chi
    mul := chi_mul S
    cube := fun α => by
      by_cases h : S.P ∣ S.phi α
      · exact Or.inl (chi_zero S h)
      · exact Or.inr (chi_spec S h).1
    zero_iff := fun α => by
      show S.chi α = ⟨0, 0⟩ ↔ _
      rw [chi_zero_iff S, hpi]
      constructor <;> rintro ⟨γ, h⟩ <;> exact ⟨γ, h.symm⟩
    omega := by rw [hna]; exact chi_omega S }

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.CModel.Setting
#print axioms ThetaLaws.Congruent.CModel.Setting.pi
#print axioms ThetaLaws.Congruent.CModel.Setting.P
#print axioms ThetaLaws.Congruent.CModel.Setting.kap
#print axioms ThetaLaws.Congruent.CModel.Setting.phi
#print axioms ThetaLaws.Congruent.CModel.Setting.m
#print axioms ThetaLaws.Congruent.CModel.p_ge
#print axioms ThetaLaws.Congruent.CModel.pi_norm
#print axioms ThetaLaws.Congruent.CModel.prime_sq_form
#print axioms ThetaLaws.Congruent.CModel.not_dvd_b
#print axioms ThetaLaws.Congruent.CModel.kap_mul
#print axioms ThetaLaws.Congruent.CModel.kap_sq
#print axioms ThetaLaws.Congruent.CModel.kap_cube
#print axioms ThetaLaws.Congruent.CModel.phi_mul
#print axioms ThetaLaws.Congruent.CModel.phi_pi
#print axioms ThetaLaws.Congruent.CModel.phi_ofInt
#print axioms ThetaLaws.Congruent.CModel.phi_pow
#print axioms ThetaLaws.Congruent.CModel.unit_diff
#print axioms ThetaLaws.Congruent.CModel.unit_inj
#print axioms ThetaLaws.Congruent.CModel.three_roots
#print axioms ThetaLaws.Congruent.CModel.Setting.chi
#print axioms ThetaLaws.Congruent.CModel.chi_zero
#print axioms ThetaLaws.Congruent.CModel.z_three
#print axioms ThetaLaws.Congruent.CModel.chi_spec
#print axioms ThetaLaws.Congruent.CModel.IsCube.cube
#print axioms ThetaLaws.Congruent.CModel.IsCube.mul
#print axioms ThetaLaws.Congruent.CModel.IsCube.norm
#print axioms ThetaLaws.Congruent.CModel.IsCube.conj_mul
#print axioms ThetaLaws.Congruent.CModel.dvd_phi_mul
#print axioms ThetaLaws.Congruent.CModel.zero_mul_gw
#print axioms ThetaLaws.Congruent.CModel.mul_zero_gw
#print axioms ThetaLaws.Congruent.CModel.chi_mul
#print axioms ThetaLaws.Congruent.CModel.chi_congr
#print axioms ThetaLaws.Congruent.CModel.chi_euler
#print axioms ThetaLaws.Congruent.CModel.phi_omega
#print axioms ThetaLaws.Congruent.CModel.chi_omega
#print axioms ThetaLaws.Congruent.CModel.pi_dvd_phi
#print axioms ThetaLaws.Congruent.CModel.phi_dvd_iff
#print axioms ThetaLaws.Congruent.CModel.chi_zero_iff
#print axioms ThetaLaws.Congruent.CModel.exists_noncube
#print axioms ThetaLaws.Congruent.CModel.ofInt_mul'
#print axioms ThetaLaws.Congruent.CSym
#print axioms ThetaLaws.Congruent.CSym.model
