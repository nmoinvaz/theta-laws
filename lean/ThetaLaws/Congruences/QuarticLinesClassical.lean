import ThetaLaws.Congruences.QuarticLinesM
import ThetaLaws.Congruent.Reciprocity

/-!
# Lemma M: the Legendre symbol `Leg p` modeled

`QuarticLinesM.Leg p` collects the properties of the Legendre symbol that Ireland and Rosen prove (Ch. 5): it is
multiplicative, constant on residues, `±1` at nonzero residues, satisfies Euler's criterion and the second
supplement. `Leg.model` builds it for every odd prime from `leg` of `ThetaLaws.Congruent.Legendre` and
`Reciprocity`, so `lemmaM3` and the theorems that take `Leg p` hold at the Legendre symbol of every odd prime.
See the section `Classical inputs` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruences.QuarticLinesM

open ThetaLaws.Congruent

/-- the Legendre symbol of an odd prime `n` -/
def Leg.model (n : Nat) (hn : IsPrime n) (hodd : n % 2 = 1) : Leg (n : Int) where
  sym a := leg a n
  odd := by omega
  three := by have := three_le hn hodd; omega
  prime := fun a c h => hn.int_dvd_mul h
  mul := fun a b => leg_mul hn hodd a b
  cong := fun a b h => by
    obtain ⟨k, hk⟩ := h
    have : a = b + k * n := by rw [Int.mul_comm]; omega
    rw [this]; exact leg_period hn hodd b k
  pm := fun a h => leg_sq_cases h
  euler := fun a => by
    have := leg_euler hn hodd a
    have e : ((n : Int).toNat - 1) / 2 = (n - 1) / 2 := by rw [Int.toNat_natCast]
    rw [e]
    have := Int.dvd_neg.2 this
    rwa [show -(a ^ ((n - 1) / 2) - leg a n) = leg a n - a ^ ((n - 1) / 2) by omega] at this
  supp2 := by
    rw [leg_two hn hodd]; unfold jac2
    split <;> split <;> omega

/-- (3) of Lemma M at the Legendre symbol of the odd prime `n`: no `Leg` hypothesis -/
theorem lemmaM3_prime (S : Setting) {n : Nat} (hn : IsPrime n) (hodd : n % 2 = 1) (hp4 : (n : Int) % 4 = 1)
    (hpn : (n : Int) ∣ nn S.x S.y) (hxy : (n : Int) ∣ S.x + S.y * S.b) (hy : ¬ (n : Int) ∣ S.y) :
    leg (ff S.x S.y) n = 1 :=
  lemmaM3 S (Leg.model n hn hodd) hp4 hpn hxy hy

end ThetaLaws.Congruences.QuarticLinesM

#print axioms ThetaLaws.Congruences.QuarticLinesM.Leg.model
#print axioms ThetaLaws.Congruences.QuarticLinesM.lemmaM3_prime
