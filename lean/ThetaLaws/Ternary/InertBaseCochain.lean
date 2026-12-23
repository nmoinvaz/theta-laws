import ThetaLaws.Ternary.InertBaseG
import ThetaLaws.Ternary.InertBaseSum

/-!
# Step 0 of `inert-base.md`: `dM* = 0` for `M* = ψ_K ∪ b + c* ∪ ξ'`

`proofs/inert-base.md`, Theorem 0 and Step 0. The group, the action on `{0, 1, 2}`, `V = 𝔽₂³`, the dot product `e`,
the coboundary `d` and the cups are those of `InertBaseG.lean`. The coefficients of `M*` are `𝔽₂`: for `ψ = ψ_K` a
homomorphism `G → 𝔽₂`, `b : G → 𝔽₂`, and `c*, ξ' : G → V`,

* `(ψ ∪ b)(g, h) = ψ(g) b(h)` (`cupPsiS`), `(c* ∪ ξ')(g, h) = e(c*(g), g ξ'(h))` (`cup11`),
  `M*(g, h) = (ψ ∪ b)(g, h) + (c* ∪ ξ')(g, h)` (`Mstar`);
* `dT M (g, h, k) = M(h, k) + M(g h, k) + M(g, h k) + M(g, h)`, the coboundary of a 2-cochain with trivial coefficients.

`dM_star` proves `dT M* = 0` for every group, from `db = ξ ∪ ξ'` (`dS b = cup11 ξ ξ'`), `dc* = ψ ∪ ξ`
(`dC c* = cupPsi ψ ξ`) and that `ξ'` is a cocycle (`ξ'(g h) = ξ'(g) + g ξ'(h)`, a class of `H¹`): `d(ψ ∪ b) = ψ ∪ db`
and `d(c* ∪ ξ') = dc* ∪ ξ'`, which are equal.

`theorem0_cochain` joins it to `InertBaseSum.theorem0`: the two laws on the local invariants `inv M` of a 2-cochain,
that for a 2-cocycle they add to 0 over the places `U` (reciprocity for `H²(ℚ, μ₂)`) and vanish outside `S ∪ {∞}`
(inflation from the unramified quotient, where `H² = 0`), are hypotheses; with `dM* = 0` they give
`Σ_{v ∈ S ∪ {∞}} a_v = 0` for `a_v = inv_v M*`.

`mdl_*` is a model on `ℤ/4` (trivial action) with `ψ` the reduction mod 2, `ξ = ψ v₀`, `ξ' = ψ w'`, `c*(n) = ⌊n/2⌋ v₀`,
`b(n) = ⌊n/2⌋ e(v₀, w')`, where every hypothesis holds and `M* ≠ 0` (`M*(1, 2) = 1`); the invariants on `ℤ/4` meet
both laws and the sum over `S ∪ {∞}` has two terms equal to 1. The `mutant_*` theorems drop `ψ ∪ b` or `c* ∪ ξ'` from
`M*`, and `dT` is nonzero at `(1, 1, 1)`.
-/

namespace ThetaLaws.Ternary.InertBaseCochain

open ThetaLaws.Ternary.InertBaseG
open Grp Act

section Cochain
variable {G : Type} [Grp G] [Act G]

/-- the coboundary of a 2-cochain with values in `𝔽₂` -/
def dT (M : G → G → Bool) (g h k : G) : Bool := xor (M h k) (xor (M (mul g h) k) (xor (M g (mul h k)) (M g h)))

/-- `M* = ψ_K ∪ b + c* ∪ ξ'` -/
def Mstar (ψ : G → Bool) (b : G → Bool) (c ξ' : G → V) (g h : G) : Bool :=
  xor (cupPsiS ψ b g h) (cup11 c ξ' g h)

theorem dM_star (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (b : G → Bool) (ξ ξ' c : G → V)
    (hb : ∀ g h, dS b g h = cup11 ξ ξ' g h) (hc : ∀ g h, dC c g h = cupPsi ψ ξ g h)
    (hξ' : ∀ g h, ξ' (mul g h) = vadd (ξ' g) (gact g (ξ' h))) (g h k : G) :
    dT (Mstar ψ b c ξ') g h k = false := by
  have A : e (c g) (gact g (ξ' (mul h k))) =
      xor (e (c g) (gact g (ξ' h))) (e (c g) (gact (mul g h) (ξ' k))) := by
    rw [hξ' h k, gact_vadd, e_xor_right, gact_mul]
  have B : e (c h) (gact h (ξ' k)) = e (gact g (c h)) (gact (mul g h) (ξ' k)) := by
    rw [← gact_mul, e_gact]
  have C : e (dC c g h) (gact (mul g h) (ξ' k)) =
      xor (e (c g) (gact (mul g h) (ξ' k)))
        (xor (e (gact g (c h)) (gact (mul g h) (ξ' k))) (e (c (mul g h)) (gact (mul g h) (ξ' k)))) := by
    simp only [dC, e_xor_left]
  have D : e (dC c g h) (gact (mul g h) (ξ' k)) = (ψ g && cup11 ξ ξ' h k) := by
    rw [hc]
    simp only [cupPsi, cup11, e_sc_left, ← gact_mul, e_gact]
  have hD : xor (e (c g) (gact (mul g h) (ξ' k)))
      (xor (e (gact g (c h)) (gact (mul g h) (ξ' k))) (e (c (mul g h)) (gact (mul g h) (ξ' k)))) =
      (ψ g && cup11 ξ ξ' h k) := by rw [← C, D]
  have hE : xor (b h) (xor (b k) (b (mul h k))) = cup11 ξ ξ' h k := hb h k
  rw [← hE] at hD
  simp only [dT, Mstar, cupPsiS, cup11]
  rw [hψ g h, A, B]
  generalize e (c g) (gact g (ξ' h)) = x
  generalize e (c g) (gact (mul g h) (ξ' k)) = y at hD ⊢
  generalize e (gact g (c h)) (gact (mul g h) (ξ' k)) = z at hD ⊢
  generalize e (c (mul g h)) (gact (mul g h) (ξ' k)) = w at hD ⊢
  generalize ψ g = p at hD ⊢
  generalize ψ h = q
  generalize b h = bh at hD ⊢
  generalize b k = bk at hD ⊢
  generalize b (mul h k) = bhk at hD ⊢
  revert x y z w p q bh bk bhk hD
  decide

end Cochain

section Join
open ThetaLaws.Ternary.InertBaseSum (ssum theorem0)
variable {G : Type} [Grp G] [Act G] {ι : Type}

/-- `Σ_{v ∈ S ∪ {∞}} inv_v M* = 0`: `theorem0` for the 2-cocycle `M*` -/
theorem theorem0_cochain (ψ : G → Bool) (hψ : ∀ g h, ψ (mul g h) = xor (ψ g) (ψ h)) (b : G → Bool)
    (ξ ξ' c : G → V) (hb : ∀ g h, dS b g h = cup11 ξ ξ' g h) (hc : ∀ g h, dC c g h = cupPsi ψ ξ g h)
    (hξ' : ∀ g h, ξ' (mul g h) = vadd (ξ' g) (gact g (ξ' h)))
    (U : List ι) (inS : ι → Bool) (invOf : (G → G → Bool) → ι → Bool)
    (recipLaw : ∀ M : G → G → Bool, (∀ g h k, dT M g h k = false) → ssum U (invOf M) = false)
    (unramLaw : ∀ M : G → G → Bool, (∀ g h k, dT M g h k = false) → ∀ v ∈ U, inS v = false → invOf M v = false) :
    ssum U (fun v => inS v && invOf (Mstar ψ b c ξ') v) = false :=
  theorem0 U inS (invOf (Mstar ψ b c ξ')) (recipLaw _ (dM_star ψ hψ b ξ ξ' c hb hc hξ'))
    (unramLaw _ (dM_star ψ hψ b ξ ξ' c hb hc hξ'))

end Join

/-! ## A model on `ℤ/4` -/

section Model

instance instGrpZ4 : Grp (Fin 4) where
  one := 0
  mul := fun a b => a + b
  inv := fun a => 0 - a
  mul_assoc := by decide
  one_mul := by decide
  inv_mul := by decide

instance instActZ4 : Act (Fin 4) where
  act _ i := i
  act_one := by decide
  act_mul := by decide

def ψ4 : Fin 4 → Bool := fun n => decide (n.val % 2 = 1)
def half4 : Fin 4 → Bool := fun n => decide (n.val / 2 = 1)
def v0 : V := fun i => decide (i = 0)
def w0 : V := fun i => decide (i = 0)
def ξ4 : Fin 4 → V := fun n => sc (ψ4 n) v0
def ξ'4 : Fin 4 → V := fun n => sc (ψ4 n) w0
def c4 : Fin 4 → V := fun n => sc (half4 n) v0
def b4 : Fin 4 → Bool := fun n => half4 n && e v0 w0

theorem ψ4_hom : ∀ g h : Fin 4, ψ4 (mul g h) = xor (ψ4 g) (ψ4 h) := by decide
theorem hb4 : ∀ g h : Fin 4, dS b4 g h = cup11 ξ4 ξ'4 g h := by decide
theorem hc4' : ∀ (g h : Fin 4) (j : Fin 3), dC c4 g h j = cupPsi ψ4 ξ4 g h j := by decide

theorem hc4 : ∀ g h : Fin 4, dC c4 g h = cupPsi ψ4 ξ4 g h := fun g h => funext (hc4' g h)
theorem hξ'4' : ∀ (g h : Fin 4) (j : Fin 3), ξ'4 (mul g h) j = vadd (ξ'4 g) (gact g (ξ'4 h)) j := by decide

theorem hξ'4 : ∀ g h : Fin 4, ξ'4 (mul g h) = vadd (ξ'4 g) (gact g (ξ'4 h)) := fun g h => funext (hξ'4' g h)

theorem model_cocycle : ∀ g h k : Fin 4, dT (Mstar ψ4 b4 c4 ξ'4) g h k = false :=
  fun g h k => dM_star ψ4 ψ4_hom b4 ξ4 ξ'4 c4 hb4 hc4 hξ'4 g h k

/-- `M*` is not zero: `M*(1, 1) = 0` and `M*(1, 2) = 1` -/
theorem model_nonzero : Mstar ψ4 b4 c4 ξ'4 1 1 = false ∧ Mstar ψ4 b4 c4 ξ'4 1 2 = true := by decide

def Ucoch : List InertBaseSum.Pl := [.two, .inf, .q 0, .d, .o 0]

def inSc : InertBaseSum.Pl → Bool
  | .two => true
  | .inf => true
  | .q _ => true
  | .d => true
  | _ => false

/-- the invariants at 2 and at `q` are the value of `M` at `(1, 2)`; elsewhere 0 -/
def invc (M : Fin 4 → Fin 4 → Bool) : InertBaseSum.Pl → Bool
  | .two => M 1 2
  | .q 0 => M 1 2
  | _ => false

theorem model_recip : ∀ M : Fin 4 → Fin 4 → Bool, (∀ g h k, dT M g h k = false) →
    InertBaseSum.ssum Ucoch (invc M) = false := by
  intro M _
  simp [InertBaseSum.ssum, Ucoch, invc]

theorem model_unram : ∀ M : Fin 4 → Fin 4 → Bool, (∀ g h k, dT M g h k = false) →
    ∀ v ∈ Ucoch, inSc v = false → invc M v = false := by
  intro M _ v hv hs
  simp only [Ucoch, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp_all [inSc, invc]

theorem model_theorem0 :
    InertBaseSum.ssum Ucoch (fun v => inSc v && invc (Mstar ψ4 b4 c4 ξ'4) v) = false :=
  theorem0_cochain ψ4 ψ4_hom b4 ξ4 ξ'4 c4 hb4 hc4 hξ'4 Ucoch inSc invc model_recip model_unram

/-- the two terms at `2` and at `q` are 1 -/
theorem model_terms : invc (Mstar ψ4 b4 c4 ξ'4) .two = true ∧ invc (Mstar ψ4 b4 c4 ξ'4) (.q 0) = true := by
  decide

/-- `ψ ∪ b` dropped -/
theorem mutant_no_psi_b : dT (fun g h => cup11 c4 ξ'4 g h) 1 1 1 = true := by decide

/-- `c* ∪ ξ'` dropped -/
theorem mutant_no_c_xi : dT (fun g h => cupPsiS ψ4 b4 g h) 1 1 1 = true := by decide

/-- `b` of the wrong coboundary, `b = 0`: `db ≠ ξ ∪ ξ'` and `dT ≠ 0` -/
theorem mutant_b_zero : ¬ (∀ g h : Fin 4, dS (fun _ : Fin 4 => false) g h = cup11 ξ4 ξ'4 g h) ∧
    dT (Mstar ψ4 (fun _ => false) c4 ξ'4) 1 1 1 = true := by decide

end Model

end ThetaLaws.Ternary.InertBaseCochain

#print axioms ThetaLaws.Ternary.InertBaseCochain.dM_star
#print axioms ThetaLaws.Ternary.InertBaseCochain.theorem0_cochain
#print axioms ThetaLaws.Ternary.InertBaseCochain.model_cocycle
#print axioms ThetaLaws.Ternary.InertBaseCochain.model_nonzero
#print axioms ThetaLaws.Ternary.InertBaseCochain.model_theorem0
#print axioms ThetaLaws.Ternary.InertBaseCochain.model_terms
#print axioms ThetaLaws.Ternary.InertBaseCochain.mutant_no_psi_b
#print axioms ThetaLaws.Ternary.InertBaseCochain.mutant_no_c_xi
#print axioms ThetaLaws.Ternary.InertBaseCochain.mutant_b_zero
