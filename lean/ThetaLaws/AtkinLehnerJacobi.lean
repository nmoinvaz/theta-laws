import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.AtkinLehner
import ThetaLaws.AtkinLehnerPair

/-!
# The Atkin–Lehner symbol lemmas with the Jacobi symbol proved

Each theorem here is a theorem of `AtkinLehner` or `AtkinLehnerPair` that takes `(S : Jacobi)`, at `Jacobi.model`
(`ThetaLaws.Congruent.JacobiModel`). The hypotheses left are the arithmetic ones of the original statements and,
in `law236_model`, `cross_of_232_model` and `law220_model`, the cited laws (232), Piccolo's criterion and the
Atkin–Lehner transformation. `quartic_eq_model` and `law220_model` also drop their Euler-criterion hypothesis,
which `jac_euler` proves. See the section `The Jacobi symbol` of `docs/lean.md`.

The statements are the types of the cited theorems at the model, so each is a `def` of that proof.
-/

set_option linter.defProp false

namespace ThetaLaws.AtkinLehner

open ThetaLaws.Congruent Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

def lemmaS_model := @lemmaS Jacobi.model

def sym_qN_model := @sym_qN Jacobi.model

def sym_v_model := @sym_v Jacobi.model

def lemmaP1_model := @lemmaP1 Jacobi.model

def lemmaP3_model := @lemmaP3 Jacobi.model

def cross_of_232_model := @cross_of_232 Jacobi.model

def jacobi_prod_model := jacobi_prod Jacobi.model

def pairing_symbol_model := @pairing_symbol Jacobi.model

def sign250_model := @sign250 Jacobi.model

def law236_model := @law236 Jacobi.model

def sym_y_model := @sym_y Jacobi.model

def lemmaP8_1_model := @lemmaP8_1 Jacobi.model

def lemmaP8_3_model := @lemmaP8_3 Jacobi.model

def law242_model := @law242 Jacobi.model

def sym_d_p_model := @sym_d_p Jacobi.model

def pair_const_model := @pair_const Jacobi.model

def eps_iff_model := @eps_iff Jacobi.model

/-- `q4 = (b/p)` from `(-d)^{(p-1)/4} ≡ q4` and `p ∣ b² + d`, with Euler's criterion proved -/
theorem quartic_eq_model {p d : Nat} {b q4 : Int} (hp4 : p % 4 = 1) (hp1 : 1 < p)
    (hpr : ∀ g : Nat, g ∣ p → g = 1 ∨ g = p) (hq : q4 = 1 ∨ q4 = -1)
    (hq4 : (p : Int) ∣ (-(d : Int)) ^ ((p - 1) / 4) - q4) (hb : (p : Int) ∣ b * b + d)
    (hpd : ¬ (p : Int) ∣ d) : q4 = jac b p :=
  quartic_eq Jacobi.model hp4 hp1 hpr (fun a _ => jac_euler (p := p) ⟨hp1, hpr⟩ (by omega) a) hq hq4 hb hpd

/-- **Law (220)** with the Jacobi symbol and Euler's criterion proved -/
theorem law220_model {d p h : Nat} {b b₁ c q4 : Int} {K C : Type} [CommRing K]
    (θ : C → K) (mulA : C → C) (χ : C → Int)
    (hd : d % 8 = 7 ∨ d % 8 = 3) (hp : p % 4 = 1) (hp1 : 1 < p) (hpr : ∀ g : Nat, g ∣ p → g = 1 ∨ g = p)
    (hpd : ¬ (p : Int) ∣ d) (hb : b = d * b₁) (hK : 4 * (p * c) = d * (b₁ * b₁) + 1)
    (hsplit : jac (-(d : Int)) p = 1) (hχ : ∀ Q, χ Q = 1 ∨ χ Q = -1)
    (AL : ∀ Q, θ Q = ((jac d p * jac (2 * p * c - b) (d * p) * χ Q : Int) : K) * θ (mulA Q))
    (hq : q4 = 1 ∨ q4 = -1) (hq4 : (p : Int) ∣ (-(d : Int)) ^ ((p - 1) / 4) - q4)
    (piccolo : 8 ∣ h ↔ q4 = 1) :
    (∀ Q, θ (mulA Q) = ((jac 2 d * q4 * χ Q : Int) : K) * θ Q) ∧ jac b p = q4 ∧
      (jac 2 d * q4 = 1 ↔ (d % 8 = 7 ∧ 8 ∣ h) ∨ (d % 8 = 3 ∧ ¬ 8 ∣ h)) :=
  law220 Jacobi.model θ mulA χ hd hp hp1 hpr hpd hb hK hsplit hχ AL
    (fun a _ => jac_euler (p := p) ⟨hp1, hpr⟩ (by omega) a) hq hq4 piccolo

end ThetaLaws.AtkinLehner

#print axioms ThetaLaws.AtkinLehner.lemmaS_model
#print axioms ThetaLaws.AtkinLehner.sym_qN_model
#print axioms ThetaLaws.AtkinLehner.sym_v_model
#print axioms ThetaLaws.AtkinLehner.lemmaP1_model
#print axioms ThetaLaws.AtkinLehner.lemmaP3_model
#print axioms ThetaLaws.AtkinLehner.cross_of_232_model
#print axioms ThetaLaws.AtkinLehner.jacobi_prod_model
#print axioms ThetaLaws.AtkinLehner.pairing_symbol_model
#print axioms ThetaLaws.AtkinLehner.sign250_model
#print axioms ThetaLaws.AtkinLehner.law236_model
#print axioms ThetaLaws.AtkinLehner.sym_y_model
#print axioms ThetaLaws.AtkinLehner.lemmaP8_1_model
#print axioms ThetaLaws.AtkinLehner.lemmaP8_3_model
#print axioms ThetaLaws.AtkinLehner.law242_model
#print axioms ThetaLaws.AtkinLehner.sym_d_p_model
#print axioms ThetaLaws.AtkinLehner.pair_const_model
#print axioms ThetaLaws.AtkinLehner.eps_iff_model
#print axioms ThetaLaws.AtkinLehner.quartic_eq_model
#print axioms ThetaLaws.AtkinLehner.law220_model
