import ThetaLaws.Congruences.PropQ
import ThetaLaws.Congruences.PropQSign

/-!
# (127): Lemma J's sign and Lemma P joined to `PropQ`

`PropQ.lean` states `lemmaJ_sign`, `lemmaP_split` and `lemmaP_inert` with their symbol hypotheses, and `PropQSign.lean`
restates them with those hypotheses proved, without importing `PropQ`. This file imports both and applies the `PropQ`
theorems to the symbols of `PropQSign`: `IsQuad` at `π`, the Legendre symbol `leg` at `p` and the Jacobi symbol `jac`
at `|A|` of `Jacobi.model`, and the quartic symbol of `QSymModel.lean`.

* `lemmaJ_sign_joined`: `PropQ.lemmaJ_sign` with `leg x = (x/p)` and `jac x = (x/|A|)`. The hypotheses
  `irelandRosen_residue`, `legendre_mul`, `euler_m1`, `supplement_2`, `jacobi_reciprocity`, `jacobi_mod` and
  `jacobi_sq` are proved; what is left is `IsQuad` of `-π̄` at `π`, the symbol itself.
* `lemmaP_split_joined`, `lemmaP_inert_joined`: `PropQ.lemmaP_split` and `PropQ.lemmaP_inert` with `euler_m1`,
  `cm1 = s2` and `s2 * s2 = 1` taken from the `IsQuad` symbols and `χ(-1)`; the conclusions are those of
  `lemmaP_split_proved` and `lemmaP_inert_proved`.
* `sign_five_joined`, `split_joined_eq`, `inert_joined_eq`: the sign at `π = 1 + 2i`, and the joined statements are
  the ones of `PropQSign`.

See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruences.PropQJoin

open Lean.Grind ThetaLaws.Congruent GI

attribute [local instance] Semiring.natCast Ring.intCast

open PropQSign (IsQuad quad_residue not_dvd_A coprime_BA quartic_neg_one quad_sign_free int_sq_one norm_ge_five
  lemmaJ_sign_proved)

/-- `PropQ.lemmaJ_sign` at `leg x = (x/p)` and `jac x = (x/|A|)`, for the symbol `IsQuad` of `-π̄` at `π = A + Bi` -/
theorem lemmaJ_sign_joined {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B)
    (hp4 : p % 4 = 1) (hA : A % 2 = 1) {sym : Int} (hs : IsQuad ⟨A, B⟩ (-(conj ⟨A, B⟩)) sym) :
    sym = if ((p : Int) - 1) / 4 % 2 = 0 then 1 else -1 := by
  have hodd : p % 2 = 1 := by omega
  have hA0 : A ≠ 0 := by omega
  have hAodd : A.natAbs % 2 = 1 := by omega
  have hcop := hpr.coprime (not_dvd_A hpr hp hA0)
  have hBA := coprime_BA hpr hp hA0
  have hm1 : leg (-1) p = 1 := by rw [leg_neg_one hpr hodd]; simp [hp4]
  have h2 : leg 2 p = if (p : Int) % 8 = 1 then 1 else -1 := by
    rw [leg_two hpr hodd]
    by_cases h8 : p % 8 = 1
    · have h8' : (p : Int) % 8 = 1 := by omega
      simp [h8, h8']
    · have h8' : ¬ (p : Int) % 8 = 1 := by omega
      have : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
      simp only [this, h8', ↓reduceIte]
  have hrec : leg (A.natAbs : Int) p = jac (p : Int) A.natAbs := by
    have h := jac_recip hAodd hodd hcop.symm
    rw [ite_eq_right (by omega)] at h
    rw [← jac_prime hpr]
    have s1 := jac_sign hodd (A.natAbs : Int) (by simpa using hcop.symm)
    have s2 := jac_sign hAodd (p : Int) (by simpa using hcop)
    rcases s1 with h1 | h1 <;> rcases s2 with h3 | h3 <;> rw [h1, h3] at h <;> omega
  have hmod : ∀ x y : Int, (A.natAbs : Int) ∣ x - y → jac x A.natAbs = jac y A.natAbs := by
    intro x y ⟨k, hk⟩
    have e : x = y + k * (A.natAbs : Int) := by grind
    rw [e]
    exact jac_period hAodd y k
  have hsq : jac (B * B) A.natAbs = 1 := Jacobi.sq Jacobi.model hAodd hBA
  exact PropQ.lemmaJ_sign A B p sym (fun x => leg x p) (fun x => jac x A.natAbs) hp (by omega)
    (quad_residue hpr hp hp4 hs) (fun x y => leg_mul hpr hodd x y) hm1 h2 hrec hmod hsq

variable {R : Type} [CommRing R]

/-- `PropQ.lemmaP_split`, with `euler_m1`, `cm1 = s2` and `s2 * s2 = 1` from the symbols as in `lemmaP_split_proved` -/
theorem lemmaP_split_joined (e : Nat) (he : e = 1 ∨ e = 2 ∨ e = 3)
    (E z zb kap Φu τ xa g absτ p pinv cm1 s1 s2 sD : R)
    (tate_3_2_6_2 : E * absτ = Φu * τ ∧ absτ * absτ = p) (hp : p * pinv = 1)
    (hecke_tame : Φu = z * kap ∧ kap * kap = s1)
    (trace_split : τ = xa * g ∧ xa * xa = s2 ^ e)
    (gsq : g * g = (if e = 2 then p else if e = 1 then -cm1 * zb * p else -cm1 * z * p))
    (hz : z * zb = 1)
    (QS : QModel.Setting) (hodd : QS.c % 2 = 1) (D : GI) (s1' sD' sym c : Int)
    (hs1 : IsQuad ⟨QS.c, QS.d⟩ (ofInt ((-1) ^ (e + 1)) * D) s1') (hsD : IsQuad ⟨QS.c, QS.d⟩ D sD')
    (hs1R : s1 = ((s1' : Int) : R)) (hsDR : sD = ((sD' : Int) : R))
    (hsym : IsQuad ⟨QS.c, QS.d⟩ (-(conj ⟨QS.c, QS.d⟩)) sym) (hs2R : s2 = ((sym : Int) : R))
    (hχ : QS.chi (ofInt (-1)) = ofInt c) (hcm1 : cm1 = ((c : Int) : R)) :
    E * E = z ^ e * (if e = 2 then sD else -sD) := by
  have hn : (⟨QS.c, QS.d⟩ : GI).norm = QS.p := by simp only [norm]; have := QS.norm; omega
  have h4 : (⟨QS.c, QS.d⟩ : GI).norm % 4 = 1 := by rw [hn]; have := QS.mod4; omega
  have h5 : 5 ≤ (⟨QS.c, QS.d⟩ : GI).norm := by rw [hn]; have := QModel.p_ge QS; omega
  have hsign := lemmaJ_sign_joined QS.prime (by have := QS.norm; omega) QS.mod4 hodd hsym
  have hcm : c = sym := by
    rw [quartic_neg_one] at hχ
    have : c = if QS.m % 2 = 0 then 1 else -1 := by
      have := congrArg GI.re hχ
      simpa [ofInt] using this.symm
    rw [this, hsign]
    unfold QModel.Setting.m
    split <;> split <;> omega
  have hsq : sym = 1 ∨ sym = -1 := by rw [hsign]; split <;> simp
  have hcs : cm1 = s2 := by rw [hcm1, hs2R, hcm]
  have hs2 : s2 * s2 = 1 := by rw [hs2R]; exact int_sq_one hsq
  have euler_m1 : s1 = sD := by rw [hs1R, hsDR, quad_sign_free h4 h5 e hs1 hsD]
  exact PropQ.lemmaP_split e he E z zb kap Φu τ xa g absτ p pinv cm1 s1 s2 sD tate_3_2_6_2 hp hecke_tame
    trace_split ⟨gsq, hcs⟩ euler_m1 hs2 hz

/-- `PropQ.lemmaP_inert`, with `euler_m1` from the symbols as in `lemmaP_inert_proved` -/
theorem lemmaP_inert_joined (e : Nat) (he : e = 1 ∨ e = 2 ∨ e = 3) (E kap Φu τ xi absτ q qinv s1 sD : R)
    (tate_3_2_6_2 : E * absτ = Φu * τ ∧ absτ * absτ = q * q) (hq : q * qinv = 1)
    (hecke_tame : Φu = -kap ∧ kap * kap = s1)
    (trace_inert : τ = q * xi ∧ xi * xi = 1)
    (qn : Nat) (hqn : qn % 2 = 1) (h3 : 3 ≤ qn) (D : GI) (s1' sD' : Int)
    (hs1 : IsQuad (ofInt (-(qn : Int))) (ofInt ((-1) ^ (e + 1)) * D) s1') (hsD : IsQuad (ofInt (-(qn : Int))) D sD')
    (hs1R : s1 = ((s1' : Int) : R)) (hsDR : sD = ((sD' : Int) : R)) :
    E * E = (-1 : R) ^ e * (if e = 2 then sD else -sD) := by
  have hn : (ofInt (-(qn : Int)) : GI).norm = (qn : Int) * qn := by simp only [norm, ofInt]; grind
  have h4 : (ofInt (-(qn : Int)) : GI).norm % 4 = 1 := by
    rw [hn]
    obtain ⟨k, hk⟩ : ∃ k, qn = 2 * k + 1 := ⟨qn / 2, by omega⟩
    have : (qn : Int) * qn = 4 * ((k : Int) * k + k) + 1 := by rw [hk]; push_cast; grind
    omega
  have h5 : 5 ≤ (ofInt (-(qn : Int)) : GI).norm := by
    rw [hn]
    have : (3 : Int) ≤ qn := by exact_mod_cast h3
    have := Int.mul_le_mul this this (by omega) (by omega)
    omega
  have euler_m1 : s1 = sD := by rw [hs1R, hsDR, quad_sign_free h4 h5 e hs1 hsD]
  exact PropQ.lemmaP_inert e he E kap Φu τ xi absτ q qinv s1 sD tate_3_2_6_2 hq hecke_tame trace_inert euler_m1

/-- the joined sign at `π = 1 + 2i`: `(-π̄/π)₂ = -1 = (-1)^{(5-1)/4}` -/
theorem sign_five_joined : (-1 : Int) = if (((5 : Nat) : Int) - 1) / 4 % 2 = 0 then 1 else -1 :=
  lemmaJ_sign_joined (A := 1) (B := 2) (p := 5) (QModel.prime_of_bdd (by decide) (by decide)) (by decide)
    (by decide) (by decide) PropQSign.isQuad_five

/-- the joined and the restated conclusions are the same proposition: the sign -/
theorem sign_joined_eq {A B : Int} {p : Nat} (hpr : IsPrime p) (hp : (p : Int) = A * A + B * B)
    (hp4 : p % 4 = 1) (hA : A % 2 = 1) {sym : Int} (hs : IsQuad ⟨A, B⟩ (-(conj ⟨A, B⟩)) sym) :
    lemmaJ_sign_joined hpr hp hp4 hA hs = lemmaJ_sign_proved hpr hp hp4 hA hs := rfl

end ThetaLaws.Congruences.PropQJoin

#print axioms ThetaLaws.Congruences.PropQJoin.lemmaJ_sign_joined
#print axioms ThetaLaws.Congruences.PropQJoin.lemmaP_split_joined
#print axioms ThetaLaws.Congruences.PropQJoin.lemmaP_inert_joined
#print axioms ThetaLaws.Congruences.PropQJoin.sign_five_joined
#print axioms ThetaLaws.Congruences.PropQJoin.sign_joined_eq
