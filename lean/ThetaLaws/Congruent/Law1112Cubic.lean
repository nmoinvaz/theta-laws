import ThetaLaws.Congruent.CubicTwo
import ThetaLaws.Congruent.CubicRecip
import ThetaLaws.Congruent.Law1112Classical

/-!
# Laws (11) and (12): `ε` as a power of `ω`, from cubic reciprocity for 2

`Law1112.lean` reads `ε = q*/q` in the chains of (11) and (12) as `ω^{e3}`, with `ω^{e3} = 2^{4n}` in the residue
ring `R` at `𝔓 ∣ q̄`. Here `q ≡ 2 (mod 3)` has norm `p = 12 n + 1`, `q = u q*` with `u` a cube root of 1 and
`q* = s + tω ≡ 1 (mod 2)`, so `ε = u⁻¹ = conj u`. `rho` is the reduction `ℤ[ω] → R`, `ω ↦ om`.

* `eps_value`: `rho (conj u) = 2^{4n}`. By `CubicTwo.cubic_two_proved`, `u = (2/q)₃`; its Euler congruence
  `(2/q)₃ ≡ 2^{4n} (mod q)` conjugated gives `conj u ≡ 2^{4n} (mod q̄)`, and `rho` kills `q̄ = conj u · q̄*`, since
  `s + t ω² = 0` in `R` (`BaseC.hq`).
* `eps_reading`: `rho (conj u) = om^e` for the exponents `e` with `om^e = 2^{4n}`, which is the reading of `ε`.
* `law11_eps`, `law12_eps`: `law11_classical` and `law12_classical` with the chains written in `ε`.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.Law1112

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent ThetaLaws.Congruent.CModel GW

local instance instIntCastRE {R : Type} [CommRing R] : IntCast R := Ring.intCast

local instance instNatCastRE {R : Type} [CommRing R] : NatCast R := Semiring.natCast

variable {R : Type} [CommRing R]

/-- the reduction `ℤ[ω] → R`, `x + yω ↦ x + y om` -/
def rho (om : R) (x : GW) : R := (x.a : R) + (x.b : R) * om

theorem rho_mul (om : R) (h : om * om + om + 1 = 0) (x y : GW) : rho om (x * y) = rho om x * rho om y := by
  unfold rho
  simp only [GW.mul_a, GW.mul_b, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_mul]
  grind

theorem rho_sub (om : R) (x y : GW) : rho om (x - y) = rho om x - rho om y := by
  unfold rho
  simp only [GW.sub_a, GW.sub_b, Ring.intCast_sub]
  grind

theorem rho_ofInt (om : R) (n : Int) : rho om (ofInt n) = (n : R) := by
  unfold rho
  simp only [ofInt, Ring.intCast_zero]
  grind

theorem conj_sub' (x y : GW) : conj (x - y) = conj x - conj y := by
  apply ext' <;> simp only [conj, GW.sub_a, GW.sub_b] <;> grind

variable (B : BaseC R)

/-- `q̄* ↦ 0` -/
theorem rho_conj_qs (hqs : (qs : GW) = ⟨B.s, B.t⟩) : rho B.om (conj qs) = 0 := by
  subst hqs
  have h := B.hq
  have h2 := B.om_rel
  unfold rho conj
  simp only [Ring.intCast_sub, Ring.intCast_neg]
  grind

/-- **`ε` at `𝔓`.** `conj u ↦ 2^{4n}` -/
theorem eps_value {q qs u : GW} (hqn : q.norm = ((12 * B.n + 1 : Nat) : Int)) (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0)
    (hu : u.IsCube) (hqu : q = u * qs) (hqs : qs = ⟨B.s, B.t⟩) : rho B.om (conj u) = (2 : R) ^ (4 * B.n) := by
  have hp := B.prime
  have h3 : (12 * B.n + 1) % 3 = 1 := by omega
  have hqs2 : qs.a % 2 = 1 ∧ qs.b % 2 = 0 := by
    subst hqs; exact ⟨B.s_odd, B.t_even⟩
  have hc := CubicTwo.cubic_two_proved hp hqn h3 hprim hu hqu hqs2
  obtain ⟨γ, hγ⟩ := CubicTwo.chi_two_euler (CubicTwo.setOf hp hqn h3) (k := B.n) rfl
  rw [CubicTwo.setOf_pi] at hγ
  rw [← CubicTwo.model_chi, hc] at hγ
  have hc' := congrArg conj hγ
  rw [conj_sub', GW.conj_mul, conj_ofInt] at hc'
  have hr := congrArg (rho B.om) hc'
  rw [rho_sub, rho_mul B.om B.om_rel, rho_ofInt, Ring.intCast_pow] at hr
  have hq0 : rho B.om (conj q) = 0 := by
    rw [hqu, GW.conj_mul, rho_mul B.om B.om_rel, rho_conj_qs B hqs]; grind
  rw [hq0] at hr
  have e2 : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
  rw [e2] at hr
  grind

/-- **`ε = ω^{e3}`**: for every `e` with `ω^e = 2^{4n}` in `R`, `rho ε = ω^e` -/
theorem eps_reading {q qs u : GW} (hqn : q.norm = ((12 * B.n + 1 : Nat) : Int)) (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0)
    (hu : u.IsCube) (hqu : q = u * qs) (hqs : qs = ⟨B.s, B.t⟩) (e : Nat) (he : B.om ^ e = (2 : R) ^ (4 * B.n)) :
    rho B.om (conj u) = B.om ^ e := by
  rw [he]; exact eps_value B hqn hprim hu hqu hqs

/-- `(11)` from the chain written with `ε` -/
theorem law11_eps {q qs u : GW} (hqn : q.norm = ((12 * B.n + 1 : Nat) : Int)) (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0)
    (hu : u.IsCube) (hqu : q = u * qs) (hqs : qs = ⟨B.s, B.t⟩) (j : Nat)
    (hj : B.zeta ^ j = (2 : R) ^ B.n) (M T : R) (hcase : B.iu = B.be ∨ (B.iu = -B.be ∧ B.n % 2 = 0))
    (chain11 : (-B.iu * B.om) ^ j * B.Q ^ B.n * ((jac (-B.b) (12 * B.n + 1) : Int) : R) * (2 * B.sg * M) =
      (2 : R) ^ (3 * B.n) * rho B.om (conj u) * ((jac (2 * B.s - B.t) (12 * B.n + 1) : Int) : R) * T) :
    2 * B.sg * M = ((3 : R) * (-B.iu)) ^ (3 * B.n) * T := by
  obtain ⟨e, he⟩ := B.exists_e3
  rw [eps_reading B hqn hprim hu hqu hqs e he] at chain11
  exact B.law11_classical j e hj he M T hcase chain11

/-- `(12)` from the chain written with `ε`, where `ε²` is `ε / (2/q)₃` -/
theorem law12_eps {q qs u : GW} (hqn : q.norm = ((12 * B.n + 1 : Nat) : Int)) (hprim : (q.a % 3 = 2 ∨ q.a % 3 = 1) ∧ q.b % 3 = 0)
    (hu : u.IsCube) (hqu : q = u * qs) (hqs : qs = ⟨B.s, B.t⟩) (j : Nat)
    (hj : B.zeta ^ j = (2 : R) ^ B.n) (M' T3 : R)
    (chain12 : (rho B.om (conj u) * rho B.om (conj u)) * B.Q ^ B.n * ((jac (-B.b) (12 * B.n + 1) : Int) : R) *
        (2 : R) ^ (3 * B.n) * (2 * M') =
      ((jac (-2) (12 * B.n + 1) : Int) : R) * ((jac (2 * (2 * B.s - B.t)) (12 * B.n + 1) : Int) : R) *
        rho B.om (conj u) * T3) :
    2 * M' = ((jac 2 (12 * B.n + 1) : Int) : R) * ((96 : R) * B.iu) ^ (3 * B.n) * T3 := by
  obtain ⟨e, he⟩ := B.exists_e3
  rw [eps_reading B hqn hprim hu hqu hqs e he] at chain12
  have e2 : B.om ^ (2 * e) = B.om ^ e * B.om ^ e := by
    rw [Nat.two_mul, CubicRecip.pow_add_gen]
  exact B.law12_classical j e hj he M' T3 (by rw [e2]; exact chain12)

end ThetaLaws.Congruent.Law1112

#print axioms ThetaLaws.Congruent.Law1112.rho
#print axioms ThetaLaws.Congruent.Law1112.rho_mul
#print axioms ThetaLaws.Congruent.Law1112.rho_sub
#print axioms ThetaLaws.Congruent.Law1112.rho_ofInt
#print axioms ThetaLaws.Congruent.Law1112.conj_sub'
#print axioms ThetaLaws.Congruent.Law1112.rho_conj_qs
#print axioms ThetaLaws.Congruent.Law1112.eps_value
#print axioms ThetaLaws.Congruent.Law1112.eps_reading
#print axioms ThetaLaws.Congruent.Law1112.law11_eps
#print axioms ThetaLaws.Congruent.Law1112.law12_eps
