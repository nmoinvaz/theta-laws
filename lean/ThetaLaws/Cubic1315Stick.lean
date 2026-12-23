import ThetaLaws.Cubic1315
import ThetaLaws.Congruent.CubicStick
import ThetaLaws.Congruent.Law1112Cubic

/-!
# Stickelberger's congruence in the residue ring of (15)

`Cubic1315.lean` takes `ℓ!³ π̄₁ = -1` (`Hyp15.step4b`) in the residue ring `R` at `𝔓 ∣ π₁` as a hypothesis, with
`p = 9k + 1`, `ℓ = 3k` and `π₁ = -π` for `π ≡ 2 (mod 3)` primary. `CubicStick.stick_int` proves
`ℓ!³ (2a - b) ≡ 1 (mod p)` for `π = a + bω`, from the Gauss sum in `GA p ℤ[ω]`.

* `stick_ring`: in any commutative ring `R` with `p = 0`, `ℓ!³ · (-(2a - b)) = -1`.
* `pib_eq`: in `R` with `ω ↦ om` and `π ↦ 0`, the image of `π̄₁ = conj (-π)` is `-(2a - b)`.
* `Hyp15.ofStick`: `Hyp15 R` with `lf = (3k)!`, `pib` the image of `π̄₁`, and `step4b` proved, from the other
  fields.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Cubic1315

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruences.TheoremC ThetaLaws.Congruent ThetaLaws.Congruent.Law1112
  ThetaLaws.Congruent.CModel

local instance instIntCastCS {R : Type} [CommRing R] : IntCast R := Ring.intCast

local instance instNatCastCS {R : Type} [CommRing R] : NatCast R := Semiring.natCast

variable {R : Type} [CommRing R]

theorem cast_zero_of_dvd {p : Nat} (hp : (p : R) = 0) {k : Int} (h : (p : Int) ∣ k) : (k : R) = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [Ring.intCast_mul, Ring.intCast_natCast, hp]
  grind

/-- **Stickelberger's congruence** `ℓ!³ π̄₁ = -1` in a ring where `p = 0`, with `π̄₁ ↦ -(2a - b)` -/
theorem stick_ring (S : CModel.Setting) (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) (hp : (S.p : R) = 0) :
    ((fac S.m : Nat) : R) ^ 3 * ((-(2 * S.a - S.b) : Int) : R) = -1 := by
  have h := cast_zero_of_dvd hp (CubicStick.stick_int S hprim)
  simp only [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_pow, Ring.intCast_natCast] at h
  have e : ((1 : Int) : R) = 1 := Ring.intCast_ofNat 1
  rw [e] at h
  simp only [Ring.intCast_neg]
  grind

/-- the image of `π̄₁ = conj (-π)` at `𝔓 ∣ π₁`, where `π ↦ 0` and `ω ↦ om` -/
theorem pib_eq (S : CModel.Setting) (om : R)
    (hpi : (S.a : R) + (S.b : R) * om = 0) :
    rho om (GW.conj (-S.pi)) = ((-(2 * S.a - S.b) : Int) : R) := by
  unfold rho Setting.pi GW.conj
  simp only [GW.neg_a, GW.neg_b, Ring.intCast_sub, Ring.intCast_neg, Ring.intCast_mul]
  grind

/-- `Hyp15` with `lf = (3k)!` and `pib` the image of `π̄₁`, and `step4b` proved from Stickelberger's congruence -/
def Hyp15.ofStick (S : CModel.Setting) (hprim : S.a % 3 = 2 ∧ S.b % 3 = 0) (k : Nat) (hk : S.p = 9 * k + 1)
    (hp : (S.p : R) = 0) (om : R) (hpi : (S.a : R) + (S.b : R) * om = 0)
    (sg A Bk Y t : R) (eps3 : Int) (k_pos : 0 < k) (sg_sq : sg * sg = -3) (sg_p : sg ^ (9 * k) = 1)
    (step1 : 81 * (-sg) * t ^ 3 = rho om (GW.conj (-S.pi)) * Y) (step3 : Y * A ^ 2 = Bk ^ 3)
    (step4a : A = (eps3 : R) * rho om (GW.conj (-S.pi))) (eps3_sq : (eps3 : R) * (eps3 : R) = 1)
    (red : ∀ x : R, x * x = 0 → x = 0) : Hyp15 R where
  k := k
  sg := sg
  lf := ((fac (3 * k) : Nat) : R)
  pib := rho om (GW.conj (-S.pi))
  A := A
  Bk := Bk
  Y := Y
  t := t
  eps3 := eps3
  k_pos := k_pos
  sg_sq := sg_sq
  sg_p := sg_p
  step1 := step1
  step3 := step3
  step4a := step4a
  eps3_sq := eps3_sq
  step4b := by
    have hm : S.m = 3 * k := by unfold Setting.m; omega
    have h := stick_ring (R := R) S hprim hp
    rw [hm, ← pib_eq S om hpi] at h
    exact h
  red := red

/-- `p = 19`: `π = 2 - 3ω`, `ω ↦ 7` -/
def S19 : CModel.Setting := ⟨2, -3, 19, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩

/-- `p = 73`: `π = -1 - 9ω`, `ω ↦ 8` -/
def S73 : CModel.Setting := ⟨-1, -9, 73, isPrime_of_bdd (by decide) (by decide), by decide, by decide⟩

/-- `ℓ! = 6! = 17` and `π̄₁ ↦ 12` satisfy `ℓ!³ π̄₁ = -1` in `ℤ/19`, the `lf` and `pib` of `model19` -/
theorem stick19 : ((fac S19.m : Nat) : Fin 19) ^ 3 * ((-(2 * S19.a - S19.b) : Int) : Fin 19) = -1 :=
  stick_ring S19 (by decide) (by decide)

theorem stick19_data : ((fac S19.m : Nat) : Fin 19) = model19.lf ∧
    ((-(2 * S19.a - S19.b) : Int) : Fin 19) = model19.pib ∧ rho (7 : Fin 19) (GW.conj (-S19.pi)) = model19.pib := by
  decide

/-- `p = 73`: `ℓ! = 24! = 33` and `π̄₁ ↦ 66` -/
theorem stick73 : ((fac S73.m : Nat) : Fin 73) ^ 3 * ((-(2 * S73.a - S73.b) : Int) : Fin 73) = -1 :=
  stick_ring S73 (by decide) (by decide)

theorem stick73_data : ((fac S73.m : Nat) : Fin 73) = model73.lf ∧
    ((-(2 * S73.a - S73.b) : Int) : Fin 73) = model73.pib ∧ rho (8 : Fin 73) (GW.conj (-S73.pi)) = model73.pib := by
  decide

end ThetaLaws.Cubic1315

#print axioms ThetaLaws.Cubic1315.cast_zero_of_dvd
#print axioms ThetaLaws.Cubic1315.stick_ring
#print axioms ThetaLaws.Cubic1315.pib_eq
#print axioms ThetaLaws.Cubic1315.Hyp15.ofStick
#print axioms ThetaLaws.Cubic1315.S19
#print axioms ThetaLaws.Cubic1315.S73
#print axioms ThetaLaws.Cubic1315.stick19
#print axioms ThetaLaws.Cubic1315.stick19_data
#print axioms ThetaLaws.Cubic1315.stick73
#print axioms ThetaLaws.Cubic1315.stick73_data
