import ThetaLaws.Ternary.InertKappaFormula
import ThetaLaws.Ternary.InertKappaZd

/-!
# Theorem 4 of `inert-kappa-3.md`: `d = 19`

`proofs/inert-kappa-3.md`, section "`d = 19`". `D19Dat` joins the data of `InertKappaFormula.lean` (`kf : KDat`, the classes and the symbols
of the fit) to the data of `InertKappaZd.lean` (`zd : ZdDat`, the group `Z_d`), with `Z_d^ev = {0, ev0}` and `ev0 = c₈`.

* Part 1 (`thm4_1`): the real signs `s1r`, `s2r : X → Bool` (1 for negative) of a generator `g` of `𝔔₂'` agree, and `g` or `-g` is
  totally positive with the same `N_{F/L}`. The hypotheses: `g₁` is a generator with equal signs (`FK/F` is unramified, so `𝔔₂'`
  splits in `FK`, so it is trivial in the narrow class group), every generator is `g₁` times a unit (`pGen`), and every unit has equal
  signs (`pUnits`, the norm classes of the units are positive).
* Part 2 (`thm4_2`): for `ζ = N g ξ''` with `ν(ξ'') = 0`, `ζ ∈ {0, c₈}` (`thm3_even`), and `ζ = c₈` exactly where
  `b(g) = h2(N g) = 1`, with `h2` the symbol `(·, a₀)_{w₂}`: `(c₈, a₀) = -1`, `(ξ'', a₀) = 1` (`pSym`). The projection formula
  `h2(N x) = hW1 x + hW2 x` (`pProj`) is the second form of `b`.
* Part 3 (`thm4_3`): `g° = g η₀^{b(g)}` is totally positive and admissible for `ξ''`, and the fit of `inert-kappa-2.md` holds at `g°`
  with `R_s(g°) = 0`, by `theorem1_zero` of `InertKappaFormula.lean` (`η₀` totally positive unit with `N η₀ = c₈`, `pEta`).
* `model`: every field holds on `A = (ℤ/2)³` (`Z_d` is the four classes with `vq = 0`, `ζ = c₈`, `b = 1`), a generator with both
  signs negative, `-1`, and `η₀`; `model_hyp`, `model_values`. Mutants: a unit with unequal signs (`mutant_units`), `(ξ'', a₀) = -1`
  (`mutant_xi`), `(c₈, a₀) = 1` (`mutant_c8`), `N η₀ = 0` (`mutant_eta`).

Not proved: the hypotheses (the narrow class group, the signs of the units, the Hilbert symbols and `η₀` from PARI, the projection formula).
-/

namespace ThetaLaws.Ternary.InertKappa19

open ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertBaseSum ThetaLaws.Ternary.InertKappaFormula
  ThetaLaws.Ternary.InertKappaZd
open AGrp

structure D19Dat (X A Qc : Type) [AGrp X] [AGrp A] [AGrp Qc] where
  kf : KDat X A
  zd : ZdDat X A Qc
  s1r : X → Bool
  s2r : X → Bool
  gen : X → Bool
  unitE : X → Bool
  g1 : X
  m1 : X
  eta0 : X
  h2 : A → Bool
  hW1 : X → Bool
  hW2 : X → Bool

namespace D19Dat
variable {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc]

abbrev pLink (D : D19Dat X A Qc) : Prop := D.kf.nm = D.zd.nm ∧ D.kf.xi2 = D.zd.xi2 ∧ D.kf.Rs = D.s2r
abbrev pReal (D : D19Dat X A Qc) : Prop := Chr D.s1r ∧ Chr D.s2r
abbrev pUnits (D : D19Dat X A Qc) : Prop := ∀ ε, D.unitE ε = true → D.s1r ε = D.s2r ε
abbrev pGen (D : D19Dat X A Qc) : Prop := ∀ g, D.gen g = true → ∃ ε, D.unitE ε = true ∧ g = add D.g1 ε
abbrev pGenU (D : D19Dat X A Qc) : Prop := ∀ g ε, D.gen g = true → D.unitE ε = true → D.gen (add g ε) = true
abbrev pG1 (D : D19Dat X A Qc) : Prop := D.gen D.g1 = true ∧ D.s1r D.g1 = D.s2r D.g1
abbrev pM1 (D : D19Dat X A Qc) : Prop :=
  D.unitE D.m1 = true ∧ D.s1r D.m1 = true ∧ D.s2r D.m1 = true ∧ D.zd.nm D.m1 = zero
abbrev pEta (D : D19Dat X A Qc) : Prop :=
  D.unitE D.eta0 = true ∧ D.s1r D.eta0 = false ∧ D.s2r D.eta0 = false ∧ D.zd.nm D.eta0 = D.zd.ev0
abbrev pSym (D : D19Dat X A Qc) : Prop := Chr D.h2 ∧ D.h2 D.zd.ev0 = true ∧ D.h2 D.zd.xi2 = false
abbrev pProj (D : D19Dat X A Qc) : Prop :=
  Chr D.hW1 ∧ Chr D.hW2 ∧ ∀ x, D.h2 (D.zd.nm x) = xor (D.hW1 x) (D.hW2 x)
abbrev pNu (D : D19Dat X A Qc) : Prop := D.zd.nu = false
abbrev pUsup (D : D19Dat X A Qc) : Prop :=
  ∀ x, (D.gen x = true ∨ D.unitE x = true) → D.kf.unitQ x = true ∧ D.kf.supp x = true

/-- `b(g) = [(N_{F/L}(g), a₀)_{w₂} = -1]` -/
def b (D : D19Dat X A Qc) (g : X) : Bool := D.h2 (D.zd.nm g)

/-- `g° = g η₀^{b(g)}` -/
def gOf (D : D19Dat X A Qc) : X := if D.b D.zd.g = true then add D.zd.g D.eta0 else D.zd.g

end D19Dat

structure D19Hyp {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc] (D : D19Dat X A Qc) : Prop where
  zd : ZdHyp D.zd
  kf : KHyp D.kf
  link : D.pLink
  real : D.pReal
  units : D.pUnits
  gen : D.pGen
  genU : D.pGenU
  g1 : D.pG1
  m1 : D.pM1
  eta : D.pEta
  sym : D.pSym
  proj : D.pProj
  nu : D.pNu
  usup : D.pUsup

section Theorem4
variable {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc] {D : D19Dat X A Qc}

/-- **Theorem 4, part 1**: the real signs of a generator agree, and `g` or `-g` is totally positive with the same norm -/
theorem thm4_1 (H : D19Hyp D) (g : X) (hg : D.gen g = true) :
    D.s1r g = D.s2r g ∧ ∃ g', (g' = g ∨ g' = add g D.m1) ∧ D.s1r g' = false ∧ D.s2r g' = false ∧
      D.zd.nm g' = D.zd.nm g ∧ D.gen g' = true := by
  obtain ⟨ε, hε, rfl⟩ := H.gen g hg
  have hs := H.units ε hε
  have hq := H.g1.2
  have heq : D.s1r (add D.g1 ε) = D.s2r (add D.g1 ε) := by rw [H.real.1, H.real.2, hq, hs]
  refine ⟨heq, ?_⟩
  cases h1 : D.s1r (add D.g1 ε)
  · refine ⟨add D.g1 ε, Or.inl rfl, h1, by rw [← heq, h1], rfl, hg⟩
  · refine ⟨add (add D.g1 ε) D.m1, Or.inr rfl, ?_, ?_, ?_, H.genU _ _ hg H.m1.1⟩
    · rw [H.real.1, h1, H.m1.2.1]; rfl
    · rw [H.real.2, ← heq, h1, H.m1.2.2.1]; rfl
    · rw [H.zd.nm, H.m1.2.2.2, AGrp.add_zero]

theorem add_rcomm (a b c : A) : add (add a b) c = add (add a c) b := by
  rw [AGrp.add_assoc, AGrp.add_comm b c, ← AGrp.add_assoc]

/-- `ζ = c₈` exactly where `b(g) = 1` -/
theorem thm4_2a (H : D19Hyp D) : D.zd.zeta = D.zd.ev0 ↔ D.b D.zd.g = true := by
  have hc8 : D.zd.ev0 ≠ zero := fun e => by
    have := H.sym.2.1
    rw [e, H.sym.1.zero] at this
    exact Bool.noConfusion this
  have hzb : D.h2 D.zd.zeta = D.b D.zd.g := by
    unfold ZdDat.zeta D19Dat.b
    rw [H.sym.1, H.sym.2.2]
    exact Bool.xor_false _
  rcases thm3_even H.zd H.nu with h | h
  · rw [h, H.sym.1.zero] at hzb
    constructor
    · intro e; exact absurd (h.symm.trans e) (Ne.symm hc8)
    · intro e; rw [e] at hzb; exact Bool.noConfusion hzb
  · rw [h, H.sym.2.1] at hzb
    exact ⟨fun _ => hzb.symm, fun _ => h⟩

/-- **Theorem 4, part 2**: `b(g) = [ζ = c₈]` and `b(g)` is the symbol at the two primes over 2 -/
theorem thm4_2 (H : D19Hyp D) : (D.zd.zeta = D.zd.ev0 ↔ D.b D.zd.g = true) ∧
    D.b D.zd.g = xor (D.hW1 D.zd.g) (D.hW2 D.zd.g) :=
  ⟨thm4_2a H, H.proj.2.2 _⟩

/-- **Theorem 4, part 3**: `g°` is totally positive, admissible for `ξ''`, and the fit holds at `g°` with `R_s = 0` -/
theorem thm4_3 (H : D19Hyp D) (hok : D.kf.ok D.kf.xi2 = true) (hgen : D.gen D.zd.g = true)
    (hp1 : D.s1r D.zd.g = false) (hp2 : D.s2r D.zd.g = false) :
    D.s1r D.gOf = false ∧ D.s2r D.gOf = false ∧ D.kf.nm D.gOf = D.kf.xi2 ∧ D.kf.fit D.gOf ∧
      D.kf.Rs D.gOf = false := by
  have h2a := thm4_2a H
  have hu := H.usup D.zd.g (Or.inl hgen)
  have hRs : ∀ x, D.kf.Rs x = D.s2r x := fun x => by rw [H.link.2.2]
  by_cases hb : D.b D.zd.g = true
  · have hz := h2a.mpr hb
    have hgo : D.gOf = add D.zd.g D.eta0 := by simp only [D19Dat.gOf, hb, ↓reduceIte]
    have hs1 : D.s1r (add D.zd.g D.eta0) = false := by rw [H.real.1, hp1, H.eta.2.1]; rfl
    have hs2 : D.s2r (add D.zd.g D.eta0) = false := by rw [H.real.2, hp2, H.eta.2.2.1]; rfl
    have hz0 : D.kf.zeta (add D.zd.g D.eta0) = zero := by
      unfold KDat.zeta
      rw [H.link.1, H.link.2.1, H.zd.nm, H.eta.2.2.2, add_rcomm]
      unfold ZdDat.zeta at hz
      rw [hz]
      exact H.zd.dbl _
    have hunit := H.kf.unit _ _ hu.1 (H.usup D.eta0 (Or.inr H.eta.1)).1
    have hsupp := H.kf.supp _ _ hu.2 (H.usup D.eta0 (Or.inr H.eta.1)).2
    obtain ⟨hn, hf⟩ := theorem1_zero H.kf _ hunit hok hsupp hz0
    rw [hgo]
    exact ⟨hs1, hs2, hn, hf, by rw [hRs]; exact hs2⟩
  · have hgo : D.gOf = D.zd.g := by simp [D19Dat.gOf, hb]
    have hz0 : D.kf.zeta D.zd.g = zero := by
      unfold KDat.zeta
      rw [H.link.1, H.link.2.1]
      rcases thm3_even H.zd H.nu with h | h
      · exact h
      · exact absurd (h2a.mp h) hb
    obtain ⟨hn, hf⟩ := theorem1_zero H.kf _ hu.1 hok hu.2 hz0
    rw [hgo]
    exact ⟨hp1, hp2, hn, hf, by rw [hRs]; exact hp2⟩

end Theorem4

/-! ## A model, and the mutants -/

section Model

instance instAGrpUnit : AGrp Unit where
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl

/-- `A = (ℤ/2)³`: `(z₁, z₂, vq)`; `X = A × (ℤ/2)²` with the two real signs -/
abbrev B3 := Bool × Bool × Bool

abbrev X3 := B3 × Bool × Bool

/-- `Z_d` is the four classes with `vq = 0`, `Z_d^ev = {z₁ = 0}`, `c₈ = (0, 1, 0)`, `ξ'' = (0, 0, 1)`, `N g = (0, 1, 1)`: `ζ = c₈` -/
def zd19 : ZdDat X3 B3 Unit where
  nm := fun x => x.1
  g := ((false, true, true), false, false)
  pi := zero
  eps := zero
  g2 := zero
  xi2 := (false, false, true)
  xiE := (true, true, false)
  ev0 := (false, true, false)
  sgn := fun _ => false
  va := fun a => a.1
  vb := fun a => a.1
  vq := fun a => a.2.2
  N := fun _ => ()
  Z := [(false, false, false), (true, false, false), (false, true, false), (true, true, false)]
  Zev := [(false, false, false), (false, true, false)]
  nu := false

/-- the data of the fit: `R₂ = vq`, `R_s` the second real sign, `P₂ = 1`, `q ≡ 1 mod 4`, `κ = 1` -/
def kf19 : KDat X3 B3 where
  nm := fun x => x.1
  xi2 := (false, false, true)
  xiE := (true, true, false)
  chi := fun a => a.2.2
  R2 := fun x => x.1.2.2
  Rs := fun x => x.2.2
  s1 := fun x => x.2.2
  s2 := fun _ => false
  N30 := fun x => x.2.2
  N31 := fun x => xor x.2.2 x.1.2.2
  N32 := fun _ => false
  unitQ := fun _ => true
  supp := fun _ => true
  ok := fun a => decide (a = (false, false, true))
  P2 := true
  q1 := true
  q3 := false
  h := false
  κ := true
  dat := fun x => mdat x.1.2.2 x.2.2 x.2.2 false false

theorem kf19_c4 : ∀ ξ, kf19.ok ξ = true → ∀ α, kf19.supp α = true → kf19.nm α = ξ →
    C4 (kf19.dat α) kf19.κ (kf19.R2 α) (kf19.Rs α) (kf19.s1 α) (kf19.s2 α) kf19.h := by
  intro ξ hξ α _ hn
  have hξ' : ξ = (false, false, true) := by simpa [kf19] using hξ
  obtain ⟨⟨a, b, c⟩, r1, r2⟩ := α
  have h : (a, b, c) = (false, false, true) := hn.trans hξ'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  cases r2 <;> exact mdat_c4 _ _ _ _ _

theorem kf19_hyp : KHyp kf19 where
  nm := by simp only [KDat.pNm, Prod.forall]; decide
  dbl := by simp only [KDat.pDbl, Prod.forall]; decide
  chi := by simp only [KDat.pChi, Chr, Prod.forall]; decide
  R2 := by simp only [KDat.pR2, Chr, Prod.forall]; decide
  Rs := by simp only [KDat.pRs, Chr, Prod.forall]; decide
  s1 := by simp only [KDat.pS1, Chr, Prod.forall]; decide
  s2 := by simp only [KDat.pS2, Chr, Prod.forall]; decide
  q := by decide
  h := by decide
  xi2 := by decide
  sym := by simp only [KDat.pSym, Prod.forall]; decide
  leg := by simp only [KDat.pLeg, Prod.forall]; decide
  unit := by simp only [KDat.pUnit, Prod.forall]; decide
  supp := by simp only [KDat.pSupp, Prod.forall]; decide
  c4 := kf19_c4

theorem zd19_hyp : ZdHyp zd19 where
  nm := by simp only [ZdDat.pNm, Prod.forall]; decide
  dbl := by simp only [ZdDat.pDbl, Prod.forall]; decide
  N := by simp only [ZdDat.pN, Prod.forall]; decide
  chr := by simp only [ZdDat.pChr, Chr, Prod.forall]; decide
  Z := ⟨by decide, by decide, by simp only [Prod.forall]; decide⟩
  Zev := ⟨by decide, by decide, by simp only [Prod.forall]; decide, by simp only [Prod.forall]; decide⟩
  par := by simp only [ZdDat.pPar, Prod.forall]; decide
  G := by decide
  xi := by decide
  q := by decide

/-- `g` has both real signs positive, `-1 = (0, 1, 1)` in the signs, `η₀ = ((0, 1, 0), +, +)` with `N η₀ = c₈`; every class
with equal signs is a generator and a unit -/
def model : D19Dat X3 B3 Unit where
  kf := kf19
  zd := zd19
  s1r := fun x => x.2.1
  s2r := fun x => x.2.2
  gen := fun x => decide (x.2.1 = x.2.2)
  unitE := fun x => decide (x.2.1 = x.2.2)
  g1 := ((false, true, true), false, false)
  m1 := ((false, false, false), true, true)
  eta0 := ((false, true, false), false, false)
  h2 := fun a => a.2.1
  hW1 := fun x => x.1.2.1
  hW2 := fun _ => false

theorem model_hyp : D19Hyp model where
  zd := zd19_hyp
  kf := kf19_hyp
  link := ⟨rfl, rfl, rfl⟩
  real := by simp only [D19Dat.pReal, Chr, Prod.forall]; decide
  units := by simp only [D19Dat.pUnits, Prod.forall]; decide
  gen := by
    intro g hg
    refine ⟨add model.g1 g, ?_, ?_⟩
    · revert g; simp only [Prod.forall]; decide
    · revert g; simp only [Prod.forall]; decide
  genU := by simp only [D19Dat.pGenU, Prod.forall]; decide
  g1 := by decide
  m1 := by decide
  eta := by decide
  sym := by simp only [D19Dat.pSym, Chr, Prod.forall]; decide
  proj := by simp only [D19Dat.pProj, Chr, Prod.forall]; decide
  nu := by decide
  usup := by simp only [D19Dat.pUsup, Prod.forall]; decide

theorem model_values : model.zd.zeta = model.zd.ev0 ∧ model.b model.zd.g = true ∧ model.gOf ≠ model.zd.g ∧
    model.kf.nm model.gOf = model.kf.xi2 := by decide

theorem model_thm4 : model.s1r model.gOf = false ∧ model.s2r model.gOf = false ∧ model.kf.nm model.gOf = model.kf.xi2 ∧
    model.kf.fit model.gOf ∧ model.kf.Rs model.gOf = false :=
  thm4_3 model_hyp (by decide) (by decide) rfl rfl

/-- a unit with unequal signs: a generator `((0, 0, 0), -, +)` has unequal signs -/
def mutUnits : D19Dat X3 B3 Unit := { model with unitE := fun _ => true, gen := fun _ => true }

theorem mutant_units : ¬ mutUnits.pUnits ∧ mutUnits.pGen ∧ mutUnits.pM1 ∧ mutUnits.pEta ∧
    mutUnits.gen ((false, false, false), true, false) = true ∧
    ¬ (mutUnits.s1r ((false, false, false), true, false) = mutUnits.s2r ((false, false, false), true, false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [D19Dat.pUnits, Prod.forall]; decide
  · intro g _
    refine ⟨add mutUnits.g1 g, rfl, ?_⟩
    revert g; simp only [Prod.forall]; decide
  · decide
  · decide
  · decide
  · decide

/-- `(ξ'', a₀) = -1`: `b(g) = 0` while `ζ = c₈` -/
def mutXi : D19Dat X3 B3 Unit :=
  { model with h2 := fun a => xor a.2.1 a.2.2, hW1 := fun x => xor x.1.2.1 x.1.2.2 }

theorem mutant_xi : ¬ mutXi.pSym ∧ mutXi.pProj ∧ mutXi.pNu ∧ ¬ (mutXi.zd.zeta = mutXi.zd.ev0 ↔ mutXi.b mutXi.zd.g = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [D19Dat.pSym, Chr, Prod.forall]; decide
  · simp only [D19Dat.pProj, Chr, Prod.forall]; decide
  · decide
  · decide

/-- `(c₈, a₀) = +1`: `b(g) = 0` while `ζ = c₈` -/
def mutC8 : D19Dat X3 B3 Unit := { model with h2 := fun _ => false, hW1 := fun _ => false }

theorem mutant_c8 : ¬ mutC8.pSym ∧ mutC8.pProj ∧ mutC8.pNu ∧ ¬ (mutC8.zd.zeta = mutC8.zd.ev0 ↔ mutC8.b mutC8.zd.g = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [D19Dat.pSym, Chr, Prod.forall]; decide
  · simp only [D19Dat.pProj, Chr, Prod.forall]; decide
  · decide
  · decide

/-- `N η₀ = 0` in place of `c₈`: `g°` is not admissible -/
def mutEta : D19Dat X3 B3 Unit := { model with eta0 := ((false, false, false), false, false) }

theorem mutant_eta : ¬ mutEta.pEta ∧ mutEta.pSym ∧ mutEta.pM1 ∧ ¬ (mutEta.kf.nm mutEta.gOf = mutEta.kf.xi2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · simp only [D19Dat.pSym, Chr, Prod.forall]; decide
  · decide
  · decide

end Model

end ThetaLaws.Ternary.InertKappa19

#print axioms ThetaLaws.Ternary.InertKappa19.D19Dat.b
#print axioms ThetaLaws.Ternary.InertKappa19.D19Dat.gOf
#print axioms ThetaLaws.Ternary.InertKappa19.thm4_1
#print axioms ThetaLaws.Ternary.InertKappa19.add_rcomm
#print axioms ThetaLaws.Ternary.InertKappa19.thm4_2a
#print axioms ThetaLaws.Ternary.InertKappa19.thm4_2
#print axioms ThetaLaws.Ternary.InertKappa19.thm4_3
#print axioms ThetaLaws.Ternary.InertKappa19.zd19
#print axioms ThetaLaws.Ternary.InertKappa19.kf19
#print axioms ThetaLaws.Ternary.InertKappa19.kf19_c4
#print axioms ThetaLaws.Ternary.InertKappa19.kf19_hyp
#print axioms ThetaLaws.Ternary.InertKappa19.zd19_hyp
#print axioms ThetaLaws.Ternary.InertKappa19.model
#print axioms ThetaLaws.Ternary.InertKappa19.model_hyp
#print axioms ThetaLaws.Ternary.InertKappa19.model_values
#print axioms ThetaLaws.Ternary.InertKappa19.model_thm4
#print axioms ThetaLaws.Ternary.InertKappa19.mutUnits
#print axioms ThetaLaws.Ternary.InertKappa19.mutant_units
#print axioms ThetaLaws.Ternary.InertKappa19.mutXi
#print axioms ThetaLaws.Ternary.InertKappa19.mutant_xi
#print axioms ThetaLaws.Ternary.InertKappa19.mutC8
#print axioms ThetaLaws.Ternary.InertKappa19.mutant_c8
#print axioms ThetaLaws.Ternary.InertKappa19.mutEta
#print axioms ThetaLaws.Ternary.InertKappa19.mutant_eta
