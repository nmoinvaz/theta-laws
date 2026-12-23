import ThetaLaws.Ternary.Hopkins216

/-!
# Law (217): Hopkins's sum normalized by its principal term is the class number mod 4

`docs/sqrt-7.md`, (217) (the proof is the bullets under the statement); the same pairing as (216), in
`Hopkins216.lean`. Let `Q₀` be the principal class of discriminant `-p` and the classes be `Q₀` and `h - 1` others in pairs
`Q, Q⁻¹` (`rs` and `rs.map Form.inv`). `θ_{[a,-b,c]} = θ_{[a,b,c]}` (`Hopkins216.theta_inv`) and Hopkins's Corollary 3.9,
`θ_Q = ±θ_{Q₀}`, give

* `law217`: `Σ_Q θ_Q = h^ε θ_{Q₀}` with `h^ε = 1 + 2 Σ_{rs} ε_Q`, and `h^ε ≡ h (mod 4)` (`hEps_mod4`);
* `second_form`: with `h^* = ±h ≡ 1`, `H^* = ±H(p) ≡ 1 (mod 4)` and `|h^ε| = H(p)`, `h^ε = (h/h^*) H^*`.

The cited facts are hypotheses: Corollary 3.9 (`h39`), the structure of the classes, and `|h^ε| = H(p)`, `H^* ≡ 1 (mod 4)` from
(52) and Hecke's formula. Models: `p = 47` (`h = 5`) and `p = 23` (`h = 3`, `h^* = -3`). Mutants fail: a coefficient
`ε_Q = 2`, the sign of `h/h^*` dropped.
-/

namespace ThetaLaws.Ternary.Hopkins217

open Lean.Grind
open ThetaLaws.Ternary.Hopkins216

attribute [local instance] Semiring.natCast Ring.intCast

/-- `h^ε = 1 + 2 Σ_{Q ∈ rs} ε_Q` -/
def hEps (eps : Form → Int) (rs : List Form) : Int := 1 + 2 * (rs.map eps).sum

theorem sum_parity (eps : Form → Int) (heps : ∀ Q, eps Q = 1 ∨ eps Q = -1) :
    ∀ rs : List Form, (rs.map eps).sum % 2 = (rs.length : Int) % 2
  | [] => by simp
  | Q :: l => by
    have := sum_parity eps heps l
    have := heps Q
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- `h^ε ≡ 1 + 2 |rs| = h (mod 4)` -/
theorem hEps_mod4 (eps : Form → Int) (heps : ∀ Q, eps Q = 1 ∨ eps Q = -1) (rs : List Form) :
    hEps eps rs % 4 = (1 + 2 * (rs.length : Int)) % 4 := by
  have := sum_parity eps heps rs
  unfold hEps
  omega

theorem cast_sum {R : Type} [CommRing R] (eps : Form → Int) : ∀ rs : List Form,
    (((rs.map eps).sum : Int) : R) = (rs.map fun Q => (eps Q : R)).sum
  | [] => by simp [Ring.intCast_zero]
  | Q :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [Ring.intCast_add, cast_sum eps l]

theorem sum_theta {R : Type} [CommRing R] (θ : Form → R) (hsym : ∀ Q, θ Q.inv = θ Q) (rs : List Form) :
    (rs.map fun Q => θ Q.inv).sum = (rs.map θ).sum := by
  congr 1
  apply List.map_congr_left
  intro Q _; exact hsym Q

theorem sum_mul_left {R : Type} [CommRing R] (e : Form → R) (a : R) : ∀ rs : List Form,
    (rs.map fun Q => e Q * a).sum = (rs.map e).sum * a
  | [] => by simp [Lean.Grind.Semiring.zero_mul]
  | Q :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_mul_left e a l]; grind

/-- (217): `Σ_Q θ_Q = h^ε θ_{Q₀}`, `h^ε ≡ h (mod 4)` -/
theorem law217 {R : Type} [CommRing R] (Q0 : Form) (rs : List Form) (θ : Form → R) (eps : Form → Int)
    (heps : ∀ Q, eps Q = 1 ∨ eps Q = -1) (hsym : ∀ Q, θ Q.inv = θ Q)
    (h39 : ∀ Q ∈ rs, θ Q = (eps Q : R) * θ Q0) :
    ((Q0 :: (rs ++ rs.map Form.inv)).map θ).sum = (hEps eps rs : R) * θ Q0 ∧
      hEps eps rs % 4 = ((Q0 :: (rs ++ rs.map Form.inv)).length : Int) % 4 := by
  constructor
  · have h1 : (rs.map θ) = rs.map fun Q => (eps Q : R) * θ Q0 := List.map_congr_left h39
    have h2 : ((rs ++ rs.map Form.inv).map θ).sum = 2 * (rs.map θ).sum := by
      rw [List.map_append, List.sum_append, List.map_map]
      have : (θ ∘ Form.inv) = θ ∘ Form.inv := rfl
      have h3 : (rs.map (θ ∘ Form.inv)).sum = (rs.map θ).sum := sum_theta θ hsym rs
      rw [h3]; grind
    simp only [List.map_cons, List.sum_cons]
    rw [h2, h1, sum_mul_left (fun Q => (eps Q : R)) (θ Q0) rs]
    unfold hEps
    rw [Ring.intCast_add, Ring.intCast_mul, cast_sum eps rs]
    simp only [Ring.intCast_one]
    have : ((2 : Int) : R) = 2 := Ring.intCast_ofNat 2
    rw [this]; grind
  · have := hEps_mod4 eps heps rs
    simp only [List.length_cons, List.length_append, List.length_map]
    omega

/-- `h^ε = (h/h^*) H^*`: both are odd with `|h^ε| = |H^*| = H(p)`, `h^ε ≡ h`, `H^* ≡ h^* ≡ 1 (mod 4)`, `h = ±h^*` -/
theorem second_form (hE h hs Hs : Int) (hhs : hs = h ∨ hs = -h) (hs1 : hs % 4 = 1) (hH1 : Hs % 4 = 1)
    (hmod : hE % 4 = h % 4) (habs : hE.natAbs = Hs.natAbs) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ h = s * hs ∧ hE = s * Hs := by
  rcases hhs with h1 | h1
  · refine ⟨1, Or.inl rfl, by omega, ?_⟩
    omega
  · refine ⟨-1, Or.inr rfl, by omega, ?_⟩
    omega

/-! ## Models -/

def epsM (Q : Form) : Int := if Q.a = 3 then -1 else 1

/-- `p = 47`, `h = 5`, `rs = [[2,1,6], [3,1,4]]`, `θ_Q = ε_Q`: `Σ θ = 1 = h^ε θ_{Q₀}`, `h^ε = 1 + 2(1 - 1) = 1 ≡ 5` -/
theorem modelA :
    (((⟨1, 1, 12⟩ : Form) :: ([⟨2, 1, 6⟩, ⟨3, 1, 4⟩] ++ [⟨2, 1, 6⟩, ⟨3, 1, 4⟩].map Form.inv)).map epsM).sum
      = (hEps epsM [⟨2, 1, 6⟩, ⟨3, 1, 4⟩] : Int) * epsM ⟨1, 1, 12⟩ ∧
    hEps epsM [⟨2, 1, 6⟩, ⟨3, 1, 4⟩] % 4 = 5 % 4 :=
  law217 (R := Int) ⟨1, 1, 12⟩ [⟨2, 1, 6⟩, ⟨3, 1, 4⟩] epsM epsM
    (fun Q => by unfold epsM; split <;> simp) (fun Q => by unfold epsM Form.inv; rfl)
    (fun Q _ => by simp [Lean.Grind.Ring.intCast_ofNat]; unfold epsM; simp)

/-- `p = 23`, `h = 3`, `h^* = -3`, `H^* = 1`: `h = -h^*`, `h^ε = -1 = -H^*` -/
theorem modelB : second_form (-1) 3 (-3) 1 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
    = second_form (-1) 3 (-3) 1 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) := rfl

theorem modelB_s : ∃ s : Int, (s = 1 ∨ s = -1) ∧ (3 : Int) = s * (-3) ∧ (-1 : Int) = s * 1 :=
  second_form (-1) 3 (-3) 1 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)

/-! ## Mutants -/

/-- a coefficient `ε_Q = 2` gives `h^ε = 5 ≢ 3 (mod 4)` for `h = 3` -/
theorem mutant_eps : (1 + 2 * (2 : Int)) % 4 ≠ 3 % 4 := by decide

/-- without the sign `h/h^*`, `h^ε = H^*` fails at `h = 3`: `-1 ≠ 1` -/
theorem mutant_sign : ¬ ((-1 : Int) = 1) := by decide

end ThetaLaws.Ternary.Hopkins217

#print axioms ThetaLaws.Ternary.Hopkins217.law217
#print axioms ThetaLaws.Ternary.Hopkins217.second_form
#print axioms ThetaLaws.Ternary.Hopkins217.modelA
#print axioms ThetaLaws.Ternary.Hopkins217.modelB_s
