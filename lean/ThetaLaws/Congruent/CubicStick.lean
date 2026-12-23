import ThetaLaws.Congruent.CubicRecip
import ThetaLaws.Congruences.Wilson

/-!
# Stickelberger's congruence at the cubic character

For `π = a + bω ≡ 2 (mod 3)` of prime norm `p = 3ℓ + 1`, `ℓ!³ (2a - b) ≡ 1 (mod p)` (`stick_int`). This is the
step `ℓ!³ π̄₁ ≡ -1` of Step 4 of `proofs/cubic.md`, with `π₁ = -π` and `π̄₁ ≡ -(2a - b) (mod 𝔓)`.

The proof reads `J(χ, χ) = π` (`CubicGauss.J_eq_pi`) modulo `π̄`. There `χ(x) ≡ x^{2ℓ}`, so `2a - b ≡ π ≡ J ≡
Σ_t t^{2ℓ} (1 - t)^{2ℓ} (mod p)`. The power sums `Σ_x x^k` vanish mod `p` except at `k = p - 1`, where they are
`-1`, so the sum is `(-1)^{ℓ+1} C(2ℓ, ℓ)`. Then `C(2ℓ, ℓ) ℓ!² = (2ℓ)!` and Wilson's pairing
`ℓ! (2ℓ)! ≡ -(-1)^ℓ` finish. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CubicStick

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruences.TheoremC ThetaLaws.Congruent.RSum
  ThetaLaws.Congruent.Frobenius

theorem bn_fac : ∀ n k, k ≤ n → bn n k * (fac k * fac (n - k)) = fac n
  | 0, 0, _ => by decide
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by rw [bn_zero]; simp [fac]
  | n + 1, k + 1, h => by
    rw [bn_succ, Nat.add_sub_add_right]
    by_cases hk : k = n
    · subst hk
      rw [bn_gt k (k + 1) (by omega), bn_self]
      simp [fac]
    · have h1 := bn_fac n k (by omega)
      have h2 := bn_fac n (k + 1) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
      have e : n - k = m + 1 := by omega
      have e2 : n - (k + 1) = m := by omega
      rw [e] at h1
      rw [e2] at h2
      have f1 : fac (k + 1) = (k + 1) * fac k := rfl
      have f2 : fac (m + 1) = (m + 1) * fac m := rfl
      have f3 : fac (n + 1) = (n + 1) * fac n := rfl
      rw [f2] at h1
      rw [f1] at h2
      rw [e, f3, f1, f2]
      have key : (bn n k + bn n (k + 1)) * ((k + 1) * fac k * ((m + 1) * fac m)) =
          (k + 1) * (bn n k * (fac k * ((m + 1) * fac m))) + (m + 1) * (bn n (k + 1) * ((k + 1) * fac k * fac m)) := by
        grind
      rw [key, h1, h2]
      grind

open ThetaLaws.Congruent (power_sum rsum_dvd rsum_nonzero)

theorem pow_zero_pos {k : Nat} (h : 0 < k) : (0 : Int) ^ k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [Int.pow_succ]

theorem not_dvd_nat {p x : Nat} (h0 : x ≠ 0) (hx : x < p) : ¬ (p : Int) ∣ (x : Int) := fun h => by
  have := Int.le_of_dvd (by omega) h; omega

/-- `Σ_{x<p} x^{p-1} ≡ -1 (mod p)` -/
theorem sum_pm1 {p : Nat} (hp : IsPrime p) : (p : Int) ∣ rsum (fun x => ((x : Nat) : Int) ^ (p - 1)) p + 1 := by
  have hp2 := hp.two_le
  have hall : ∀ x, x < p → (p : Int) ∣ ((x : Nat) : Int) ^ (p - 1) - (if x = 0 then 0 else 1) := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp only [ite_true]; rw [show ((0 : Nat) : Int) = 0 from rfl, pow_zero_pos (by omega)]; simp
    · simp only [h0, ↓reduceIte]
      exact fermat_int_unit hp (not_dvd_nat h0 hx)
  have h2 := rsum_dvd (m := (p : Int)) hall
  rw [rsum_sub] at h2
  have hs := rsum_nonzero (p - 1)
  rw [show p - 1 + 1 = p by omega] at hs
  rw [hs] at h2
  have := Int.dvd_add h2 (Int.dvd_refl (p : Int))
  rwa [show rsum (fun x => ((x : Nat) : Int) ^ (p - 1)) p - ((p - 1 : Nat) : Int) + (p : Int) =
    rsum (fun x => ((x : Nat) : Int) ^ (p - 1)) p + 1 by omega] at this

/-- `Σ_{x<p} x^k ≡ 0 (mod p)` for `p - 1 < k` and `k - (p - 1) + 2 ≤ p` -/
theorem sum_shift {p : Nat} (hp : IsPrime p) {k : Nat} (hk1 : p - 1 < k) (hk2 : k - (p - 1) + 2 ≤ p) :
    (p : Int) ∣ rsum (fun x => ((x : Nat) : Int) ^ k) p := by
  have hall : ∀ x, x < p → (p : Int) ∣ ((x : Nat) : Int) ^ k - ((x : Nat) : Int) ^ (k - (p - 1)) := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0; rw [show ((0 : Nat) : Int) = 0 from rfl, pow_zero_pos (by omega), pow_zero_pos (by omega)]; simp
    · have hf := fermat_int_unit hp (not_dvd_nat h0 hx)
      have e : k = (k - (p - 1)) + (p - 1) := by omega
      have : ((x : Nat) : Int) ^ k - ((x : Nat) : Int) ^ (k - (p - 1)) =
          ((x : Nat) : Int) ^ (k - (p - 1)) * (((x : Nat) : Int) ^ (p - 1) - 1) := by
        conv => lhs; rw [e, Int.pow_add]
        grind
      rw [this]
      exact Int.dvd_mul_of_dvd_right hf
  have h2 := rsum_dvd (m := (p : Int)) hall
  rw [rsum_sub] at h2
  have h3 := power_sum hp (k := k - (p - 1)) hk2
  have := Int.dvd_add h2 h3
  rwa [Int.sub_add_cancel] at this

theorem expand_pt (t : Int) (n : Nat) :
    t ^ n * (1 - t) ^ n = rsum (fun j => ((bn n j : Nat) : Int) * (-1) ^ j * t ^ (n + j)) (n + 1) := by
  have h := binom_thm (-t) 1 n
  rw [show -t + 1 = 1 - t by grind] at h
  rw [h, ← rsum_mul_left]
  apply rsum_congr; intro j _
  unfold term
  have e : (-t) ^ j = (-1) ^ j * t ^ j := by
    rw [show -t = (-1) * t by grind, Int.mul_pow]
  rw [e, Int.one_pow, Int.pow_add]
  have : ((bn n j : Nat) : Int) = (bn n j : Int) := rfl
  grind

/-- `Σ_{t<p} t^{2ℓ} (1 - t)^{2ℓ} ≡ -(-1)^ℓ C(2ℓ, ℓ) (mod p)` for `p = 3ℓ + 1` -/
theorem T_eval {p l : Nat} (hp : IsPrime p) (hl : p = 3 * l + 1) (hl2 : 2 ≤ l) :
    (p : Int) ∣ rsum (fun t => ((t : Nat) : Int) ^ (2 * l) * (1 - ((t : Nat) : Int)) ^ (2 * l)) p +
      ((bn (2 * l) l : Nat) : Int) * (-1) ^ l := by
  have hT : rsum (fun t => ((t : Nat) : Int) ^ (2 * l) * (1 - ((t : Nat) : Int)) ^ (2 * l)) p =
      rsum (fun j => ((bn (2 * l) j : Nat) : Int) * (-1) ^ j * rsum (fun t => ((t : Nat) : Int) ^ (2 * l + j)) p)
        (2 * l + 1) := by
    rw [rsum_congr (g := fun t => rsum (fun j => ((bn (2 * l) j : Nat) : Int) * (-1) ^ j *
      ((t : Nat) : Int) ^ (2 * l + j)) (2 * l + 1)) (fun t _ => expand_pt _ _)]
    rw [rsum_swap]
    apply rsum_congr; intro j _
    rw [rsum_mul_left]
  rw [hT]
  have hall : ∀ j, j < 2 * l + 1 → (p : Int) ∣ ((bn (2 * l) j : Nat) : Int) * (-1) ^ j *
      rsum (fun t => ((t : Nat) : Int) ^ (2 * l + j)) p -
      (if j = l then -(((bn (2 * l) l : Nat) : Int) * (-1) ^ l) else 0) := by
    intro j hj
    by_cases hjl : j = l
    · subst hjl
      simp only [ite_true]
      have h1 : (p : Int) ∣ rsum (fun t => ((t : Nat) : Int) ^ (2 * j + j)) p + 1 := by
        have e : 2 * j + j = p - 1 := by omega
        rw [e]; exact sum_pm1 hp
      have : (p : Int) ∣ ((bn (2 * j) j : Nat) : Int) * (-1) ^ j * (rsum (fun t => ((t : Nat) : Int) ^ (2 * j + j)) p + 1) :=
        Int.dvd_mul_of_dvd_right h1
      rwa [show ((bn (2 * j) j : Nat) : Int) * (-1) ^ j * (rsum (fun t => ((t : Nat) : Int) ^ (2 * j + j)) p + 1) =
        ((bn (2 * j) j : Nat) : Int) * (-1) ^ j * rsum (fun t => ((t : Nat) : Int) ^ (2 * j + j)) p -
        -(((bn (2 * j) j : Nat) : Int) * (-1) ^ j) by grind] at this
    · simp only [hjl, ↓reduceIte]
      have h1 : (p : Int) ∣ rsum (fun t => ((t : Nat) : Int) ^ (2 * l + j)) p := by
        rcases Nat.lt_or_gt_of_ne hjl with h | h
        · exact power_sum hp (by omega)
        · exact sum_shift hp (by omega) (by omega)
      have : (p : Int) ∣ ((bn (2 * l) j : Nat) : Int) * (-1) ^ j * rsum (fun t => ((t : Nat) : Int) ^ (2 * l + j)) p :=
        Int.dvd_mul_of_dvd_right h1
      simpa using this
  have h2 := rsum_dvd (m := (p : Int)) hall
  rw [rsum_sub, rsum_single _ (by omega : l < 2 * l + 1)] at h2
  rwa [Int.sub_neg] at h2

open ThetaLaws.Congruent.CModel ThetaLaws.Congruent.CubicGauss ThetaLaws.Congruent.CubicRecip GW
open ThetaLaws.Congruent.GaussSumW (jacobiSum)
open ThetaLaws.Congruent.QModel (dsm dst dss)

section gauss

variable (S : CModel.Setting)

/-- the reduction mod `π̄` -/
def phit (z : GW) : Int := S.phi (conj z)

theorem phit_mul (α β : GW) : S.P ∣ phit S (α * β) - phit S α * phit S β := by
  unfold phit; rw [conj_mul']; exact phi_mul S (conj α) (conj β)

theorem phit_rsum (F : Nat → GW) (n : Nat) : phit S (rsum F n) = rsum (fun x => phit S (F x)) n := by
  unfold phit; rw [conj_rsum, phi_rsum]

theorem chi_phit (x : Int) : S.P ∣ phit S (S.chi (ofInt x)) - x ^ (2 * S.m) := by
  have hm : 0 < S.m := by have := S.mod3; have := p_ge S; unfold Setting.m; omega
  by_cases h : S.P ∣ S.phi (ofInt x)
  · rw [chi_zero S h]
    rw [phi_ofInt] at h
    have e : phit S ⟨0, 0⟩ = 0 := by simp [phit, Setting.phi, GW.conj]
    rw [e]
    obtain ⟨k, hk⟩ : ∃ k, 2 * S.m = k + 1 := ⟨2 * S.m - 1, by omega⟩
    rw [hk, Int.pow_succ]
    have : S.P ∣ x ^ k * x := Int.dvd_mul_of_dvd_right h
    have := Int.dvd_neg.2 this
    simpa using this
  · obtain ⟨hc, hE⟩ := chi_spec S h
    rw [phi_ofInt] at hE
    have hsq := cube_sq_conj hc
    have : phit S (S.chi (ofInt x)) = S.phi (S.chi (ofInt x) * S.chi (ofInt x)) := by
      unfold phit; rw [hsq]
    rw [this]
    have h1 := phi_mul S (S.chi (ofInt x)) (S.chi (ofInt x))
    have h2 := dsm hE hE
    rw [← Int.pow_add, ← Nat.two_mul] at h2
    exact dst h1 h2

theorem phit_J : S.P ∣ phit S (Jx S) - rsum (fun t => ((t : Nat) : Int) ^ (2 * S.m) * (1 - ((t : Nat) : Int)) ^ (2 * S.m)) S.p := by
  have hterm : ∀ t, t < S.p → S.P ∣ phit S ((chiCh S).f (t : Nat) * (chiCh S).f ((1 : Int) - (t : Nat))) -
      ((((t : Nat) : Int)) ^ (2 * S.m) * (1 - ((t : Nat) : Int)) ^ (2 * S.m)) := by
    intro t _
    have h1 := phit_mul S ((chiCh S).f (t : Nat)) ((chiCh S).f ((1 : Int) - (t : Nat)))
    have h2 := chi_phit S ((t : Nat) : Int)
    have h3 := chi_phit S ((1 : Int) - (t : Nat))
    exact dst h1 (dsm h2 h3)
  have hd := rsum_dvd (m := S.P) hterm
  rw [rsum_sub] at hd
  unfold Jx jacobiSum
  rw [phit_rsum]
  exact hd

theorem phit_pi : S.P ∣ phit S S.pi - (2 * S.a - S.b) := by
  have h := kap_mul S
  have h' := Int.dvd_neg.2 h
  unfold phit Setting.pi Setting.phi GW.conj
  simp only
  rw [show S.a - S.b + -S.b * S.kap - (2 * S.a - S.b) = -(S.b * S.kap + S.a) by grind]
  exact h'

/-- **Stickelberger's congruence at the cubic character.** `ℓ!³ (2a - b) ≡ 1 (mod p)` for `π = a + bω ≡ 2 (mod 3)`
of prime norm `p = 3ℓ + 1` -/
theorem stick_int (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) :
    S.P ∣ ((fac S.m : Nat) : Int) ^ 3 * (2 * S.a - S.b) - 1 := by
  have hp7 := p_ge S
  have hl : S.p = 3 * S.m + 1 := by have := S.mod3; unfold Setting.m; omega
  have hl2 : 2 ≤ S.m := by omega
  have h1 := phit_J S
  rw [J_eq_pi S hprim] at h1
  have h2 := T_eval S.prime hl hl2
  have h3 := phit_pi S
  have h2' : S.P ∣ rsum (fun t => ((t : Nat) : Int) ^ (2 * S.m) * (1 - ((t : Nat) : Int)) ^ (2 * S.m)) S.p +
      ((bn (2 * S.m) S.m : Nat) : Int) * (-1) ^ S.m := h2
  have h4 : S.P ∣ (2 * S.a - S.b) + ((bn (2 * S.m) S.m : Nat) : Int) * (-1) ^ S.m := by
    have := Int.dvd_add (Int.dvd_sub h2' h3) h1
    rwa [show rsum (fun t => ((t : Nat) : Int) ^ (2 * S.m) * (1 - ((t : Nat) : Int)) ^ (2 * S.m)) S.p +
      ((bn (2 * S.m) S.m : Nat) : Int) * (-1) ^ S.m - (phit S S.pi - (2 * S.a - S.b)) +
      (phit S S.pi - rsum (fun t => ((t : Nat) : Int) ^ (2 * S.m) * (1 - ((t : Nat) : Int)) ^ (2 * S.m)) S.p) =
      (2 * S.a - S.b) + ((bn (2 * S.m) S.m : Nat) : Int) * (-1) ^ S.m by grind] at this
  have h5 : ((bn (2 * S.m) S.m : Nat) : Int) * (((fac S.m : Nat) : Int) * ((fac S.m : Nat) : Int)) =
      ((fac (2 * S.m) : Nat) : Int) := by
    have := bn_fac (2 * S.m) S.m (by omega)
    rw [show 2 * S.m - S.m = S.m by omega] at this
    exact_mod_cast this
  have h6 := reflection S.prime (wilson S.prime) S.m (by omega)
  rw [show S.p - 1 - S.m = 2 * S.m by omega] at h6
  have h6' : S.P ∣ ((fac S.m : Nat) : Int) * ((fac (2 * S.m) : Nat) : Int) + (-1) ^ S.m := by
    have : (((fac S.m * fac (2 * S.m) : Nat) : Int)) = ((fac S.m : Nat) : Int) * ((fac (2 * S.m) : Nat) : Int) := by
      push_cast; rfl
    rw [this] at h6
    exact h6
  have he : ((-1 : Int) ^ S.m) * ((-1 : Int) ^ S.m) = 1 := by
    rw [← Int.mul_pow, show (-1 : Int) * -1 = 1 by decide, Int.one_pow]
  have key : ((fac S.m : Nat) : Int) ^ 3 * (2 * S.a - S.b) - 1 =
      ((fac S.m : Nat) : Int) ^ 3 * ((2 * S.a - S.b) + ((bn (2 * S.m) S.m : Nat) : Int) * (-1) ^ S.m) -
      (-1 : Int) ^ S.m * (((fac S.m : Nat) : Int) * ((fac (2 * S.m) : Nat) : Int) + (-1) ^ S.m) := by
    generalize ((fac S.m : Nat) : Int) = F at *
    generalize ((fac (2 * S.m) : Nat) : Int) = G at *
    generalize ((bn (2 * S.m) S.m : Nat) : Int) = C at *
    generalize ((-1 : Int) ^ S.m) = e at *
    simp only [Int.pow_succ, Int.pow_zero]
    grind
  rw [key]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h4) (Int.dvd_mul_of_dvd_right h6')

end gauss

end ThetaLaws.Congruent.CubicStick

#print axioms ThetaLaws.Congruent.CubicStick.bn_fac
#print axioms ThetaLaws.Congruent.CubicStick.pow_zero_pos
#print axioms ThetaLaws.Congruent.CubicStick.not_dvd_nat
#print axioms ThetaLaws.Congruent.CubicStick.sum_pm1
#print axioms ThetaLaws.Congruent.CubicStick.sum_shift
#print axioms ThetaLaws.Congruent.CubicStick.expand_pt
#print axioms ThetaLaws.Congruent.CubicStick.T_eval
#print axioms ThetaLaws.Congruent.CubicStick.phit
#print axioms ThetaLaws.Congruent.CubicStick.phit_mul
#print axioms ThetaLaws.Congruent.CubicStick.phit_rsum
#print axioms ThetaLaws.Congruent.CubicStick.chi_phit
#print axioms ThetaLaws.Congruent.CubicStick.phit_J
#print axioms ThetaLaws.Congruent.CubicStick.phit_pi
#print axioms ThetaLaws.Congruent.CubicStick.stick_int
