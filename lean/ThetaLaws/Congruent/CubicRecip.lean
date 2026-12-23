import ThetaLaws.Congruent.CubicGauss
import ThetaLaws.Congruent.Frobenius

/-!
# Cubic reciprocity

Let `π` be primary (`π ≡ 2 (mod 3)`) of prime norm `p ≡ 1 (mod 3)`, `g = Σ_x χ(x) X^x ∈ ℤ[ω][ℤ/p]` and `q ≠ p` a
prime with `q ≡ 1 (mod 3)`. From `g³ = π D`, `D g = p g` and `D² = p D` (`CubicGauss.lean`, `J = π`), `g^{3k+1} =
(π p)^k g` (`g_pow_3k1`). Frobenius for the prime `q` (`Frobenius.frobq`) and `χ^q = χ` give
`g^q = conj χ(q) g + q r` (`g_pow_q`), and the coefficient of `X` gives `lemmaA`: with `m = (q-1)/3`,

  `π^m p^m = conj (χ_π(q)) + q r`  in `ℤ[ω]`.

At a prime `λ` of norm `q`, reduced by `φ_λ` and with Euler's criterion for `χ_λ`, this is `half`:

  `(π/λ)₃ (p/λ)₃ = conj (q/π)₃`.

Applied to `(π, λ)` and to `(λ, π)` for two primary primes, it gives `cubic_reciprocity`:
`(π/λ)₃ = (λ/π)₃`. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CubicRecip

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent
  ThetaLaws.Congruent.CharSum ThetaLaws.Congruent.CharSumW ThetaLaws.Congruent.GaussSumW ThetaLaws.Congruent.CModel
  ThetaLaws.Congruent.CubicGauss ThetaLaws.Congruent.Frobenius GW

open ThetaLaws.Congruent.QModel (dsm dsp dst dss dsa)

theorem pow_add_gen {R : Type} [CommRing R] (x : R) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [← Nat.add_assoc, Semiring.pow_succ, ih, Semiring.pow_succ]; grind

theorem mono_pow_gen {p : Nat} [NeZero p] (c : GW) (k n : Nat) :
    (GA.mono c k : GA p GW) ^ n = GA.mono (c ^ n) (n * k) := by
  induction n with
  | zero =>
    apply GA.ext; intro z
    show (GA.C (1 : GW) : GA p GW).f z = (GA.mono (ofInt 1) (0 * k) : GA p GW).f z
    rw [GA.C_co, GA.mono_co, Nat.zero_mul, Nat.zero_mod]
    rfl
  | succ n ih =>
    rw [Semiring.pow_succ, ih, mono_mul]
    have e : (n + 1) * k = n * k + k := by grind
    rw [e]
    rfl

theorem pow_three_k_one {c : GW} (hc : c = 0 ∨ c.IsCube) : ∀ k : Nat, c ^ (3 * k + 1) = c
  | 0 => by simp only [Nat.mul_zero, Nat.zero_add, Semiring.pow_succ, Semiring.pow_zero]; grind
  | k + 1 => by
    have ih := pow_three_k_one hc k
    rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add_gen, ih]
    have h3 : c ^ 3 = c * c * c := by simp only [Semiring.pow_succ, Semiring.pow_zero]; grind
    rw [h3]
    rcases hc with h | h
    · rw [h]; decide
    · rw [IsCube.cube h]; grind

theorem natCast_mul_co {p : Nat} [NeZero p] (n : Nat) (a : GA p GW) (z : Nat) :
    (((n : Nat) : GA p GW) * a).f z = (n : GW) * a.f z := by
  have : ((n : Nat) : GA p GW) = GA.C ((n : Nat) : GW) := rfl
  rw [this, C_mul_co]

variable (S : CModel.Setting)

theorem not_dvd_of_ne {q : Nat} (hq : IsPrime q) (hne : S.p ≠ q) : ¬ S.p ∣ q := by
  intro h
  rcases hq.2 S.p h with h | h
  · have := p_ge S; omega
  · exact hne h

/-- **`g^q = conj χ(q) g + q r`** for a prime `q ≡ 1 (mod 3)` other than `p` -/
theorem g_pow_q {q : Nat} (hq : IsPrime q) (hq3 : q % 3 = 1) (hpq : ¬ S.p ∣ q) :
    ∃ r : GA S.p GW, gauss (chiCh S) ^ q =
      GA.C (conj ((chiCh S).f (q : Nat))) * gauss (chiCh S) + (q : GA S.p GW) * r := by
  obtain ⟨r, hr⟩ := frobq hq (fun x => (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GW)) S.p
  refine ⟨r, ?_⟩
  unfold gauss
  rw [hr]
  congr 1
  let G : Nat → GA S.p GW := fun y => GA.mono (conj ((chiCh S).f (q : Nat)) * (chiCh S).f (y : Nat)) y
  have hperm := rsum_mul_perm S.prime (a := q) hpq G
  have hpoint : ∀ x, x < S.p → (GA.mono ((chiCh S).f (x : Nat)) x : GA S.p GW) ^ q = G ((q * x) % S.p) := by
    intro x _
    rw [mono_pow_gen]
    have hcq : (chiCh S).f (x : Nat) ^ q = (chiCh S).f (x : Nat) := by
      have := pow_three_k_one (chi_cases S (x : Nat)) (q / 3)
      rwa [show 3 * (q / 3) + 1 = q by omega] at this
    rw [hcq]
    have e1 : (chiCh S).f ((((q * x) % S.p : Nat)) : Int) = (chiCh S).f (q : Nat) * (chiCh S).f (x : Nat) := by
      rw [← (chiCh S).mul]; apply (chiCh S).per
      have := Ch.nat_cong (p := S.p) (q * x)
      simpa using this
    have hu := (chiCh S).unit (q : Nat) (fun h => hpq (Int.natCast_dvd_natCast.1 h))
    show _ = GA.mono (conj ((chiCh S).f (q : Nat)) * (chiCh S).f (((q * x) % S.p : Nat) : Int)) ((q * x) % S.p)
    rw [e1, mono_mod]
    have : conj ((chiCh S).f (q : Nat)) * ((chiCh S).f (q : Nat) * (chiCh S).f (x : Nat)) = (chiCh S).f (x : Nat) := by
      generalize (chiCh S).f (q : Nat) = A at *
      generalize conj A = Ac at *
      generalize (chiCh S).f (x : Nat) = B
      grind
    rw [this, Nat.mul_comm]
  rw [rsum_congr hpoint, hperm]
  rw [← rsum_mul_left]
  apply rsum_congr; intro y _
  exact (C_mul_mono _ _ _).symm

theorem p_ge3 : 3 ≤ S.p := by have := p_ge S; omega

theorem pi_conj : S.pi * conj S.pi = (S.p : GW) := by
  rw [GW.mul_conj, pi_norm S]; rfl

section primary

variable (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0)

include hprim

theorem g_sq' : gauss (chiCh S) * gauss (chiCh S) = GA.C S.pi * gauss (chiCh S).bar := by
  rw [R2 S, J_eq_pi S hprim]

theorem gbar_sq' : gauss (chiCh S).bar * gauss (chiCh S).bar = GA.C (conj S.pi) * gauss (chiCh S) := by
  rw [R3 S, J_eq_pi S hprim]

/-- `D g = p g` -/
theorem D_mul_g : (Dd : GA S.p GW) * gauss (chiCh S) = GA.C (S.p : GW) * gauss (chiCh S) := by
  have h3 := p_ge3 S
  calc (Dd : GA S.p GW) * gauss (chiCh S) = (gauss (chiCh S) * gauss (chiCh S).bar) * gauss (chiCh S) := by
        rw [R1 S h3]
    _ = (gauss (chiCh S) * gauss (chiCh S)) * gauss (chiCh S).bar := by grind
    _ = (GA.C S.pi * gauss (chiCh S).bar) * gauss (chiCh S).bar := by rw [g_sq' S hprim]
    _ = GA.C S.pi * (gauss (chiCh S).bar * gauss (chiCh S).bar) := by grind
    _ = GA.C S.pi * (GA.C (conj S.pi) * gauss (chiCh S)) := by rw [gbar_sq' S hprim]
    _ = (GA.C S.pi * GA.C (conj S.pi)) * gauss (chiCh S) := by grind
    _ = GA.C (S.pi * conj S.pi) * gauss (chiCh S) := by rw [C_mul_C]
    _ = GA.C (S.p : GW) * gauss (chiCh S) := by rw [pi_conj S]

theorem g_cube' : gauss (chiCh S) ^ 3 = GA.C S.pi * Dd := by
  rw [g_cube_eq S (p_ge3 S), J_eq_pi S hprim]

/-- `g^{3k+1} = (π p)^k g` -/
theorem g_pow_3k1 : ∀ k : Nat, gauss (chiCh S) ^ (3 * k + 1) =
    GA.C (S.pi ^ k * (S.p : GW) ^ k) * gauss (chiCh S)
  | 0 => by
    have : (S.pi ^ 0 * (S.p : GW) ^ 0 : GW) = 1 := by simp only [Semiring.pow_zero]; decide
    rw [this, C_one]
    simp only [Nat.mul_zero, Nat.zero_add, Semiring.pow_succ, Semiring.pow_zero]
  | k + 1 => by
    have ih := g_pow_3k1 k
    rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add_gen, ih, g_cube' S hprim]
    have e : (GA.C (S.pi ^ (k + 1) * (S.p : GW) ^ (k + 1)) : GA S.p GW) =
        GA.C (S.pi ^ k * (S.p : GW) ^ k) * GA.C S.pi * GA.C (S.p : GW) := by
      rw [C_mul_C, C_mul_C]
      congr 1
      simp only [Semiring.pow_succ]
      grind
    have h2 := D_mul_g S hprim
    calc GA.C (S.pi ^ k * (S.p : GW) ^ k) * gauss (chiCh S) * (GA.C S.pi * Dd)
        = GA.C (S.pi ^ k * (S.p : GW) ^ k) * GA.C S.pi * (Dd * gauss (chiCh S)) := by grind
      _ = GA.C (S.pi ^ k * (S.p : GW) ^ k) * GA.C S.pi * (GA.C (S.p : GW) * gauss (chiCh S)) := by rw [h2]
      _ = GA.C (S.pi ^ (k + 1) * (S.p : GW) ^ (k + 1)) * gauss (chiCh S) := by rw [e]; grind

/-- **`π^m p^m ≡ conj χ_π(q) (mod q)`** in `ℤ[ω]`, `m = (q-1)/3` -/
theorem lemmaA {q : Nat} (hq : IsPrime q) (hq3 : q % 3 = 1) (hpq : ¬ S.p ∣ q) :
    ∃ r : GW, S.pi ^ ((q - 1) / 3) * (S.p : GW) ^ ((q - 1) / 3) = conj (S.chi (ofInt (q : Int))) + (q : GW) * r := by
  obtain ⟨r, hr⟩ := g_pow_q S hq hq3 hpq
  have e := g_pow_3k1 S hprim ((q - 1) / 3)
  rw [show 3 * ((q - 1) / 3) + 1 = q by omega, hr] at e
  have h := congrArg (fun A : GA S.p GW => A.f 1) e
  have h1 : 1 % S.p = 1 := Nat.mod_eq_of_lt (by have := p_ge S; omega)
  simp only [GA.add_co, C_mul_co, natCast_mul_co, gauss_co, h1] at h
  have hone : (chiCh S).f (((1 : Nat)) : Int) = 1 := ChW.one S.prime (chiCh S)
  rw [hone] at h
  refine ⟨r.f 1, ?_⟩
  have hq' : (chiCh S).f (q : Nat) = S.chi (ofInt (q : Int)) := rfl
  rw [hq'] at h
  grind

end primary

theorem phi_add (x y : GW) : S.phi (x + y) = S.phi x + S.phi y := by
  simp only [Setting.phi, GW.add_a, GW.add_b]; grind

theorem cube_not_dvd {u : GW} (hu : u.IsCube) : ¬ S.P ∣ S.phi u := by
  intro h
  obtain ⟨γ, hγ⟩ := (phi_dvd_iff S u).1 h
  have hn := GW.norm_mul S.pi γ
  rw [← hγ, IsCube.norm hu, pi_norm S] at hn
  have : (S.p : Int) ∣ 1 := ⟨γ.norm, hn⟩
  have := Int.le_of_dvd (by omega) this
  have := p_ge S
  omega

theorem ofInt_ne {S₁ S₂ : CModel.Setting} (hne : S₁.p ≠ S₂.p) : ¬ S₂.P ∣ S₂.phi (ofInt (S₁.p : Int)) := by
  rw [phi_ofInt]
  intro h
  have h' : S₂.p ∣ S₁.p := Int.natCast_dvd_natCast.1 h
  rcases S₁.prime.2 S₂.p h' with h | h
  · have := p_ge S₂; omega
  · exact hne h.symm

theorem chi_cube_of_ne {S₁ S₂ : CModel.Setting} (hne : S₁.p ≠ S₂.p) : (S₂.chi (ofInt (S₁.p : Int))).IsCube :=
  (chi_spec S₂ (ofInt_ne hne)).1

/-- **Half of cubic reciprocity.** For `π ≡ 2 (mod 3)` of prime norm `p` and `λ` of prime norm `q ≠ p`, both `≡ 1
(mod 3)`: `(π/λ)₃ (p/λ)₃ = conj (q/π)₃` -/
theorem half (S₁ S₂ : CModel.Setting) (h1 : S₁.a % 3 = 2 ∧ S₁.b % 3 = 0) (hne : S₁.p ≠ S₂.p) :
    S₂.chi S₁.pi * S₂.chi (ofInt (S₁.p : Int)) = conj (S₁.chi (ofInt (S₂.p : Int))) := by
  have hpq := not_dvd_of_ne S₁ S₂.prime hne
  obtain ⟨r, hr⟩ := lemmaA S₁ h1 S₂.prime S₂.mod3 hpq
  have hm0 : 0 < S₂.m := by have := S₂.mod3; have := p_ge S₂; unfold Setting.m; omega
  have hcq : (S₁.chi (ofInt (S₂.p : Int))).IsCube := by
    rcases chi_cases S₁ (S₂.p : Int) with h | h
    · exfalso
      have := ((chiCh S₁).zero_iff (S₂.p : Int)).1 h
      exact hpq (Int.natCast_dvd_natCast.1 this)
    · exact h
  have hu : (conj (S₁.chi (ofInt (S₂.p : Int)))).IsCube := isCube_conj hcq
  have hphi : S₂.phi (S₁.pi ^ S₂.m * (S₁.p : GW) ^ S₂.m) =
      S₂.phi (conj (S₁.chi (ofInt (S₂.p : Int)))) + S₂.phi ((S₂.p : GW) * r) := by
    have := congrArg S₂.phi hr
    rw [phi_add] at this
    exact this
  have t1 := phi_mul S₂ (S₁.pi ^ S₂.m) ((S₁.p : GW) ^ S₂.m)
  have t2 := phi_pow S₂ S₁.pi S₂.m
  have t3 := phi_pow S₂ (ofInt (S₁.p : Int)) S₂.m
  rw [phi_ofInt] at t3
  have t4 := phi_mul S₂ (S₂.p : GW) r
  have t5 : S₂.phi (S₂.p : GW) = (S₂.p : Int) := phi_ofInt S₂ (S₂.p : Int)
  rw [t5] at t4
  have t6 : S₂.P ∣ (S₂.p : Int) * S₂.phi r := ⟨S₂.phi r, rfl⟩
  have hqr : S₂.P ∣ S₂.phi ((S₂.p : GW) * r) := by
    have := Int.dvd_add t4 t6
    rwa [show S₂.phi ((S₂.p : GW) * r) - (S₂.p : Int) * S₂.phi r + (S₂.p : Int) * S₂.phi r =
      S₂.phi ((S₂.p : GW) * r) by omega] at this
  have c1 : S₂.P ∣ S₂.phi (S₁.pi ^ S₂.m * (S₁.p : GW) ^ S₂.m) - S₂.phi S₁.pi ^ S₂.m * (S₁.p : Int) ^ S₂.m :=
    dst t1 (dsm t2 t3)
  have c2 : S₂.P ∣ S₂.phi (S₁.pi ^ S₂.m * (S₁.p : GW) ^ S₂.m) - S₂.phi (conj (S₁.chi (ofInt (S₂.p : Int)))) := by
    rw [hphi]
    have e : S₂.phi (conj (S₁.chi (ofInt (S₂.p : Int)))) + S₂.phi ((S₂.p : GW) * r) -
        S₂.phi (conj (S₁.chi (ofInt (S₂.p : Int)))) = S₂.phi ((S₂.p : GW) * r) := by omega
    rw [e]; exact hqr
  have hmain : S₂.P ∣ S₂.phi S₁.pi ^ S₂.m * (S₁.p : Int) ^ S₂.m - S₂.phi (conj (S₁.chi (ofInt (S₂.p : Int)))) :=
    dst (dss c1) c2
  have hnz1 : ¬ S₂.P ∣ S₂.phi S₁.pi := by
    intro h
    obtain ⟨k, hk⟩ : ∃ k, S₂.m = k + 1 := ⟨S₂.m - 1, by omega⟩
    have hX : S₂.P ∣ S₂.phi S₁.pi ^ S₂.m * (S₁.p : Int) ^ S₂.m := by
      rw [hk, Int.pow_succ]
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h)
    have := Int.dvd_sub hX hmain
    rw [show S₂.phi S₁.pi ^ S₂.m * (S₁.p : Int) ^ S₂.m -
      (S₂.phi S₁.pi ^ S₂.m * (S₁.p : Int) ^ S₂.m - S₂.phi (conj (S₁.chi (ofInt (S₂.p : Int))))) =
      S₂.phi (conj (S₁.chi (ofInt (S₂.p : Int)))) by omega] at this
    exact cube_not_dvd S₂ hu this
  have hc1 := (chi_spec S₂ hnz1).1
  have hc2 := chi_cube_of_ne hne
  apply unit_inj S₂ (IsCube.mul hc1 hc2) hu
  have e1 := phi_mul S₂ (S₂.chi S₁.pi) (S₂.chi (ofInt (S₁.p : Int)))
  have e2 := chi_euler S₂ S₁.pi
  have e3 := chi_euler S₂ (ofInt (S₁.p : Int))
  rw [phi_ofInt] at e3
  exact dst (dst e1 (dsm e2 e3)) hmain

/-- **Cubic reciprocity.** For primary `π`, `λ` of distinct prime norms `p`, `q ≡ 1 (mod 3)`, `(π/λ)₃ = (λ/π)₃` -/
theorem cubic_reciprocity (S₁ S₂ : CModel.Setting) (h1 : S₁.a % 3 = 2 ∧ S₁.b % 3 = 0)
    (h2 : S₂.a % 3 = 2 ∧ S₂.b % 3 = 0) (hne : S₁.p ≠ S₂.p) : S₂.chi S₁.pi = S₁.chi S₂.pi := by
  have hA := half S₁ S₂ h1 hne
  have hB := half S₂ S₁ h2 (Ne.symm hne)
  have hb := chi_cube_of_ne hne
  have hc : (S₁.chi (ofInt (S₂.p : Int))).IsCube := chi_cube_of_ne (Ne.symm hne)
  have hbb := IsCube.conj_mul hb
  have hcc := IsCube.conj_mul hc
  generalize S₂.chi S₁.pi = a at *
  generalize S₁.chi S₂.pi = d at *
  generalize S₂.chi (ofInt (S₁.p : Int)) = b at *
  generalize S₁.chi (ofInt (S₂.p : Int)) = c at *
  have e1 : a = conj c * conj b := by
    calc a = a * (b * conj b) := by rw [hbb]; grind
      _ = (a * b) * conj b := by grind
      _ = conj c * conj b := by rw [hA]
  have e2 : d = conj b * conj c := by
    calc d = d * (c * conj c) := by rw [hcc]; grind
      _ = (d * c) * conj c := by grind
      _ = conj b * conj c := by rw [hB]
  rw [e1, e2]; grind

end ThetaLaws.Congruent.CubicRecip

#print axioms ThetaLaws.Congruent.CubicRecip.pow_add_gen
#print axioms ThetaLaws.Congruent.CubicRecip.mono_pow_gen
#print axioms ThetaLaws.Congruent.CubicRecip.pow_three_k_one
#print axioms ThetaLaws.Congruent.CubicRecip.natCast_mul_co
#print axioms ThetaLaws.Congruent.CubicRecip.not_dvd_of_ne
#print axioms ThetaLaws.Congruent.CubicRecip.g_pow_q
#print axioms ThetaLaws.Congruent.CubicRecip.p_ge3
#print axioms ThetaLaws.Congruent.CubicRecip.pi_conj
#print axioms ThetaLaws.Congruent.CubicRecip.g_sq'
#print axioms ThetaLaws.Congruent.CubicRecip.gbar_sq'
#print axioms ThetaLaws.Congruent.CubicRecip.D_mul_g
#print axioms ThetaLaws.Congruent.CubicRecip.g_cube'
#print axioms ThetaLaws.Congruent.CubicRecip.g_pow_3k1
#print axioms ThetaLaws.Congruent.CubicRecip.lemmaA
#print axioms ThetaLaws.Congruent.CubicRecip.phi_add
#print axioms ThetaLaws.Congruent.CubicRecip.cube_not_dvd
#print axioms ThetaLaws.Congruent.CubicRecip.ofInt_ne
#print axioms ThetaLaws.Congruent.CubicRecip.chi_cube_of_ne
#print axioms ThetaLaws.Congruent.CubicRecip.half
#print axioms ThetaLaws.Congruent.CubicRecip.cubic_reciprocity
