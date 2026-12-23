import ThetaLaws.Congruences.Wilson

/-!
# Corollary Q squared with Wilson's theorem proved

`corollaryQ_sq` of `TheoremC.lean` takes `wilson_half : I (k! k! + (-1)^k)` for `k = (p - 1)/2`, with `I` the ideal
`p𝔇`. `Wilson.lean` proves `((p-1)/2)!² + (-1)^{(p-1)/2} ≡ 0 (mod p)` in `ℤ`.

* `wilson_half_ideal`: if `p` lies in the ideal `I`, so does `k! k! + (-1)^k`;
* `corollaryQ_sq_proved`: `corollaryQ_sq` with `wilson_half` replaced by `p ∈ I` and the primality of `p`.

See `docs/lean-2.md`, the section "Classical inputs in the congruence rows".
-/

namespace ThetaLaws.Congruences.TheoremC

open Lean.Grind

variable {A : Type} [CommRing A]
attribute [local instance] Semiring.natCast Ring.intCast

theorem wilson_half_ideal (I : A → Prop) (hI : Ideal I) {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hpI : I (p : A)) : I ((fac ((p - 1) / 2) : A) * (fac ((p - 1) / 2) : A) + (-1) ^ ((p - 1) / 2)) := by
  obtain ⟨m, hm⟩ := wilson_half hp hodd
  have h := congrArg (fun x : Int => (x : A)) hm
  simp only [Int.natCast_mul, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_pow, Ring.intCast_neg,
    Ring.intCast_one, Ring.intCast_natCast] at h
  have := hI.mul (m : A) _ hpI
  rw [h]
  rwa [CommSemiring.mul_comm] at this

/-- **Corollary Q, the square,** with `((p-1)/2)!² ≡ -(-1/p)` from Wilson's theorem -/
theorem corollaryQ_sq_proved (I : A → Prop) (hI : Ideal I) {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hpI : I (p : A)) (k : Nat) (hk : k = (p - 1) / 2) (Ωp cinv h2 R L lam epsInv apinv pi pibar piinv : A)
    (theoremC : I ((-1) ^ k * (fac k : A) * Ωp ^ k * R * h2 - lam * epsInv * L * cinv))
    (lemmaH : I (Ωp ^ (2 * k) - apinv))
    (lam_sq : lam * lam = 1) (tate_gauss_sq : epsInv * epsInv * pi = (-1) ^ k * pibar) (hpi : pi * piinv = 1) :
    I (-((-1) ^ k) * apinv * (R * R) * (h2 * h2) - (-1) ^ k * (pibar * piinv) * (L * L) * (cinv * cinv)) := by
  subst hk
  exact corollaryQ_sq I hI _ Ωp cinv h2 R L lam epsInv apinv pi pibar piinv theoremC
    (wilson_half_ideal I hI hp hodd hpI) lemmaH lam_sq tate_gauss_sq hpi

end ThetaLaws.Congruences.TheoremC

#print axioms ThetaLaws.Congruences.TheoremC.wilson_half_ideal
#print axioms ThetaLaws.Congruences.TheoremC.corollaryQ_sq_proved
