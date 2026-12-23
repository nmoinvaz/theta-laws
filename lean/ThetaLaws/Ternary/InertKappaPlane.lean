import ThetaLaws.Ternary.InertKappaFormula

/-!
# Theorem 2, step (b) and (c) of `inert-kappa-2.md`: `ζ = 1`

`proofs/inert-kappa-2.md`, proof of Theorem 2, steps (b) and (c). `V` is an `AGrp` of exponent 2 (`InertBaseHalves.lean`).

* `Plane V`: a plane over `𝔽₂` with a bilinear `b`, spanned by `u`, `v`, nondegenerate on the left. `Plane.orth`: for `x ≠ 0` with
  `b x x = 0` the orthogonal of `x` is `{0, x}` (`orth_iff` is the iff). The proof: if `y` is neither `0` nor `x`, the
  vector `z` with `b x z = 1` is neither, and `x, y, z` are three distinct nonzero vectors of a plane, so `x + z = y`
  (`third`) and `b x y = b x x + b x z = 1`.
* `ZDat`, `ZHyp`: `A` the classes of `L(S, 2)` with its subgroup `inS` of `L(S₀, 2)`, `X = F(S₀, 2)` with `nmX = N_{F/L}`, the
  planes `P w` at the places `w` over 2 and `d`, the local maps `loc w`, the line `lam w` of the image of `E^{(D)}(ℚ_w)/2`.
  Hypotheses: `ξ_E` is nonzero and isotropic at `w`; `N g` is orthogonal to `ξ_E` (the projection formula); `ξ''` and `ξ_E` lie
  in the line `lam w`; both are positive at `∞`; step (c), the finite check: the classes of `L(S₀, 2)` that are positive and locally
  in `⟨ξ_E⟩` at every `w` are `{1, ξ_E}` (`pFin`), and `ξ_E ∉ N_{F/L} F(S₀, 2)` (`pNotNorm`).
* `loc_in_line` (step (b)): `ζ = N g + ξ''` is in `{0, ξ_E}` at every `w`. `zeta_one`: `ζ = 0` when `ζ ∈ L(S₀, 2)` and
  `ζ = N u`.
* `model` meets every hypothesis (`model_hyp`) at the hyperbolic plane at two places, with `ζ = 0` and `ξ_E ≠ 0` (`model_zeta`).
  Mutants: the plane with the dot product has `x` non-isotropic and `x^⊥ ≠ {0, x}` (`mutant_dot`); `ξ_E` a norm gives `ζ = ξ_E` (`mutant_norm`); a class invisible to the places gives `ζ ≠ 0` with `pFin` the only
  field that fails (`mutant_fin`).

Not proved: the hypotheses (the pairing on the plane, the projection formula, the lines, the PARI check of step (c)).
-/

namespace ThetaLaws.Ternary.InertKappaPlane

open ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertKappaFormula
open AGrp

structure Plane (V : Type) [AGrp V] where
  u : V
  v : V
  all : ∀ x : V, x = zero ∨ x = u ∨ x = v ∨ x = add u v
  dbl : ∀ x : V, add x x = zero
  b : V → V → Bool
  b_add_r : ∀ x y z, b x (add y z) = xor (b x y) (b x z)
  nondeg : ∀ x, x ≠ zero → ∃ y, b x y = true

namespace Plane
variable {V : Type} [AGrp V]

theorem b_zero_r (P : Plane V) (x : V) : P.b x zero = false := by
  have h := P.b_add_r x zero zero
  rw [AGrp.zero_add] at h
  revert h; cases P.b x zero <;> decide

theorem L1 (P : Plane V) (a b : V) : add a (add a b) = b := by rw [← AGrp.add_assoc, P.dbl, AGrp.zero_add]

theorem L2 (P : Plane V) (a b : V) : add (add a b) b = a := by rw [AGrp.add_assoc, P.dbl, AGrp.add_zero]

theorem L3 (P : Plane V) (a b : V) : add a (add b a) = b := by rw [AGrp.add_comm b a, P.L1]

theorem L4 (P : Plane V) (a b : V) : add (add a b) a = b := by rw [AGrp.add_comm a b, P.L2]

/-- three distinct nonzero vectors of a plane: `x + z = y` -/
theorem third (P : Plane V) {x y z : V} (hx : x ≠ zero) (hy : y ≠ zero) (hz : z ≠ zero) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : add x z = y := by
  rcases P.all x with rfl | rfl | rfl | rfl <;> rcases P.all y with rfl | rfl | rfl | rfl <;>
    rcases P.all z with rfl | rfl | rfl | rfl <;>
    first
    | exact (hx rfl).elim | exact (hy rfl).elim | exact (hz rfl).elim
    | exact (hxy rfl).elim | exact (hxz rfl).elim | exact (hyz rfl).elim
    | exact P.L1 _ _ | exact P.L2 _ _ | exact P.L3 _ _ | exact P.L4 _ _ | rfl | exact AGrp.add_comm _ _

/-- **Step (b)**: the orthogonal of an isotropic nonzero vector is the line it spans -/
theorem orth (P : Plane V) {x : V} (hx : x ≠ zero) (hxx : P.b x x = false) {y : V} (hy : P.b x y = false) :
    y = zero ∨ y = x := by
  by_cases h0 : y = zero
  · exact Or.inl h0
  by_cases h1 : y = x
  · exact Or.inr h1
  exfalso
  obtain ⟨z, hz⟩ := P.nondeg x hx
  have hz0 : z ≠ zero := fun e => by rw [e, P.b_zero_r] at hz; exact Bool.noConfusion hz
  have hzx : x ≠ z := fun e => by rw [← e, hxx] at hz; exact Bool.noConfusion hz
  have hzy : y ≠ z := fun e => by rw [← e, hy] at hz; exact Bool.noConfusion hz
  have e := P.third hx h0 hz0 (fun e => h1 e.symm) hzx hzy
  have := P.b_add_r x x z
  rw [e, hy, hxx, hz] at this
  exact Bool.noConfusion this

theorem orth_iff (P : Plane V) {x : V} (hx : x ≠ zero) (hxx : P.b x x = false) (y : V) :
    P.b x y = false ↔ y = zero ∨ y = x := by
  refine ⟨P.orth hx hxx, ?_⟩
  rintro (rfl | rfl)
  · exact P.b_zero_r _
  · exact hxx

end Plane

/-! ## Step (c): `ζ = 1` -/

structure ZDat (W X A V : Type) [AGrp A] [AGrp V] where
  nmX : X → A
  nmg : A
  xi2 : A
  xiE : A
  loc : W → A → V
  P : W → Plane V
  lam : W → V
  inS : A → Bool
  sgn : A → Bool

namespace ZDat
variable {W X A V : Type} [AGrp A] [AGrp V]

abbrev pLoc (K : ZDat W X A V) : Prop := ∀ w a b, K.loc w (add a b) = add (K.loc w a) (K.loc w b)
abbrev pSgn (K : ZDat W X A V) : Prop := Chr K.sgn
abbrev pDbl (_ : ZDat W X A V) : Prop := ∀ a : A, add a a = zero
abbrev pXE (K : ZDat W X A V) : Prop :=
  ∀ w, K.loc w K.xiE ≠ zero ∧ (K.P w).b (K.loc w K.xiE) (K.loc w K.xiE) = false
abbrev pOrth (K : ZDat W X A V) : Prop := ∀ w, (K.P w).b (K.loc w K.xiE) (K.loc w K.nmg) = false
abbrev pLines (K : ZDat W X A V) : Prop :=
  ∀ w, (K.loc w K.xi2 = zero ∨ K.loc w K.xi2 = K.lam w) ∧ (K.loc w K.xiE = zero ∨ K.loc w K.xiE = K.lam w)
abbrev pPos (K : ZDat W X A V) : Prop := K.sgn K.nmg = false ∧ K.sgn K.xi2 = false
abbrev pFin (K : ZDat W X A V) : Prop :=
  ∀ a, K.inS a = true → K.sgn a = false → (∀ w, K.loc w a = zero ∨ K.loc w a = K.loc w K.xiE) →
    a = zero ∨ a = K.xiE
abbrev pNotNorm (K : ZDat W X A V) : Prop := ∀ u, K.nmX u ≠ K.xiE

end ZDat

structure ZHyp {W X A V : Type} [AGrp A] [AGrp V] (K : ZDat W X A V) : Prop where
  loc : K.pLoc
  sgn : K.pSgn
  dbl : K.pDbl
  xE : K.pXE
  orth : K.pOrth
  lines : K.pLines
  pos : K.pPos
  fin : K.pFin
  notNorm : K.pNotNorm

section Zeta
variable {W X A V : Type} [AGrp A] [AGrp V] {K : ZDat W X A V}

theorem loc_in_line (H : ZHyp K) (w : W) :
    K.loc w (add K.nmg K.xi2) = zero ∨ K.loc w (add K.nmg K.xi2) = K.loc w K.xiE := by
  obtain ⟨hne, hiso⟩ := H.xE w
  have h1 := (K.P w).orth hne hiso (H.orth w)
  have h2 : K.loc w K.xi2 = zero ∨ K.loc w K.xi2 = K.loc w K.xiE := by
    rcases (H.lines w).2 with h | h
    · exact absurd h hne
    · have h3 := (H.lines w).1
      rw [← h] at h3
      exact h3
  rw [H.loc]
  have hd := (K.P w).dbl
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
  · exact Or.inl (AGrp.zero_add _)
  · exact Or.inr (AGrp.zero_add _)
  · exact Or.inr (AGrp.add_zero _)
  · exact Or.inl (hd _)

/-- **`ζ = 1`**: the class `ζ = N_{F/L}(g) ξ''` of `L(S₀, 2)` that is a norm of `F(S₀, 2)` is trivial -/
theorem zeta_one (H : ZHyp K) (hS : K.inS (add K.nmg K.xi2) = true) (hu : ∃ u, K.nmX u = add K.nmg K.xi2) :
    add K.nmg K.xi2 = zero := by
  have hpos : K.sgn (add K.nmg K.xi2) = false := by rw [H.sgn, H.pos.1, H.pos.2]; rfl
  rcases H.fin _ hS hpos (loc_in_line H) with h | h
  · exact h
  · obtain ⟨u, hu⟩ := hu
    exact absurd (hu.trans h) (H.notNorm u)

end Zeta

/-! ## A model and the mutants -/

section Model

/-- the hyperbolic plane: `b((x₁, x₂), (y₁, y₂)) = x₁ y₂ + x₂ y₁` -/
def hyp : Plane B2 where
  u := (true, false)
  v := (false, true)
  all := by simp only [Prod.forall]; decide
  dbl := by simp only [Prod.forall]; decide
  b := fun x y => xor (x.1 && y.2) (x.2 && y.1)
  b_add_r := by simp only [Prod.forall]; decide
  nondeg := by
    intro x hx
    obtain ⟨a, b⟩ := x
    cases a <;> cases b
    · exact absurd rfl hx
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, false), rfl⟩

/-- the dot product: `(1, 0)` is not isotropic -/
def dot : Plane B2 where
  u := (true, false)
  v := (false, true)
  all := by simp only [Prod.forall]; decide
  dbl := by simp only [Prod.forall]; decide
  b := fun x y => xor (x.1 && y.1) (x.2 && y.2)
  b_add_r := by simp only [Prod.forall]; decide
  nondeg := by
    intro x hx
    obtain ⟨a, b⟩ := x
    cases a <;> cases b
    · exact absurd rfl hx
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(true, false), rfl⟩

/-- `A = (ℤ/2)³` (sign, a class of `L(S₀, 2)`, the valuation at `q`), `ξ_E = (0, 1, 0)`, `ξ'' = N g = (0, 0, 1)`, the planes at
two places are `hyp`, `ζ = 0` -/
def model : ZDat Bool Bool (Bool × Bool × Bool) B2 where
  nmX := fun u => (u, false, false)
  nmg := (false, false, true)
  xi2 := (false, false, true)
  xiE := (false, true, false)
  loc := fun _ a => (xor a.2.1 a.2.2, false)
  P := fun _ => hyp
  lam := fun _ => (true, false)
  inS := fun a => !a.2.2
  sgn := fun a => a.1

theorem model_hyp : ZHyp model where
  loc := by simp only [ZDat.pLoc, Prod.forall]; decide
  sgn := by simp only [ZDat.pSgn, Chr, Prod.forall]; decide
  dbl := by simp only [ZDat.pDbl, Prod.forall]; decide
  xE := by decide
  orth := by decide
  lines := by decide
  pos := by decide
  fin := by simp only [ZDat.pFin, Prod.forall]; decide
  notNorm := by decide

theorem model_zeta : add model.nmg model.xi2 = zero ∧ model.xiE ≠ zero :=
  ⟨zeta_one model_hyp (by decide) ⟨false, by decide⟩, by decide⟩

/-- the dot product: `x = (1, 0)` has `b x x = 1`, and `(0, 1)` is orthogonal to `x` but is not in `{0, x}` -/
theorem mutant_dot : dot.b (true, false) (true, false) = true ∧ dot.b (true, false) (false, true) = false ∧
    ¬ ((false, true) = (zero : B2) ∨ (false, true) = (true, false)) := by
  decide

/-- `ξ_E` is a norm: `ζ = ξ_E ≠ 0`, and every other field holds -/
def mutNorm : ZDat Bool Bool (Bool × Bool × Bool) B2 :=
  { model with nmX := fun u => (false, u, false), nmg := (false, true, true) }

theorem mutant_norm : ¬ mutNorm.pNotNorm ∧ mutNorm.pLoc ∧ mutNorm.pXE ∧ mutNorm.pOrth ∧ mutNorm.pLines ∧
    mutNorm.pPos ∧ mutNorm.pFin ∧ mutNorm.inS (add mutNorm.nmg mutNorm.xi2) = true ∧
    (∃ u, mutNorm.nmX u = add mutNorm.nmg mutNorm.xi2) ∧ add mutNorm.nmg mutNorm.xi2 ≠ zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨true, ?_⟩, ?_⟩
  · decide
  · simp only [ZDat.pLoc, Prod.forall]; decide
  · decide
  · decide
  · decide
  · decide
  · simp only [ZDat.pFin, Prod.forall]; decide
  · decide
  · decide
  · decide

/-- a class invisible to the places (a fourth coordinate): `ζ = (0, 0, 0, 1) ≠ 0` with only `pFin` failing -/
def mutFin : ZDat Bool Bool (Bool × Bool × Bool × Bool) B2 where
  nmX := fun u => (false, false, false, u)
  nmg := (false, false, true, true)
  xi2 := (false, false, true, false)
  xiE := (false, true, false, false)
  loc := fun _ a => (xor a.2.1 a.2.2.1, false)
  P := fun _ => hyp
  lam := fun _ => (true, false)
  inS := fun a => !a.2.2.1
  sgn := fun a => a.1

theorem mutant_fin : ¬ mutFin.pFin ∧ mutFin.pLoc ∧ mutFin.pXE ∧ mutFin.pOrth ∧ mutFin.pLines ∧ mutFin.pPos ∧
    mutFin.pNotNorm ∧ mutFin.inS (add mutFin.nmg mutFin.xi2) = true ∧
    (∃ u, mutFin.nmX u = add mutFin.nmg mutFin.xi2) ∧ add mutFin.nmg mutFin.xi2 ≠ zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨true, ?_⟩, ?_⟩
  · simp only [ZDat.pFin, Prod.forall]; decide
  · simp only [ZDat.pLoc, Prod.forall]; decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end Model

end ThetaLaws.Ternary.InertKappaPlane

#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.b_zero_r
#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.L1
#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.L2
#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.L3
#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.L4
#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.third
#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.orth
#print axioms ThetaLaws.Ternary.InertKappaPlane.Plane.orth_iff
#print axioms ThetaLaws.Ternary.InertKappaPlane.loc_in_line
#print axioms ThetaLaws.Ternary.InertKappaPlane.zeta_one
#print axioms ThetaLaws.Ternary.InertKappaPlane.hyp
#print axioms ThetaLaws.Ternary.InertKappaPlane.dot
#print axioms ThetaLaws.Ternary.InertKappaPlane.model
#print axioms ThetaLaws.Ternary.InertKappaPlane.model_hyp
#print axioms ThetaLaws.Ternary.InertKappaPlane.model_zeta
#print axioms ThetaLaws.Ternary.InertKappaPlane.mutant_dot
#print axioms ThetaLaws.Ternary.InertKappaPlane.mutNorm
#print axioms ThetaLaws.Ternary.InertKappaPlane.mutant_norm
#print axioms ThetaLaws.Ternary.InertKappaPlane.mutFin
#print axioms ThetaLaws.Ternary.InertKappaPlane.mutant_fin
