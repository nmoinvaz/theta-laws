import ThetaLaws.Ternary.InertKappaFormula

/-!
# Lemma 6 of `inert-kappa-3.md`: `ν(ξ'')` is a Frobenius bit

`proofs/inert-kappa-3.md`, Lemma 6, the proof by Hilbert reciprocity in `L` applied to `ξ''` and `β`. `hs v` is the Hilbert symbol
`(ξ'', β)_v` as a bit, at the places of `Pl` of `InertBaseSum.lean`: `two` is `w₂`, `inf` the real place, `q 0`, `q 1` the primes
`𝔮₁`, `𝔮₂`, `d` the two primes `w_a`, `w_b` together, `o i` the others (`os` is a finite list of them).

* `SixDat`, `SixHyp`: the hypotheses. `pRecip`: the symbols add to 0 over the places (Hilbert reciprocity). `pInf`: the symbol at `∞` is
  `[ξ'' < 0][β < 0]` and `ξ'' > 0`. `pQ1`: both are units at `𝔮₁`. `pQ2`: `ξ''` has odd valuation at `𝔮₂` and `β` is a unit, so the
  symbol is `bnsq = [β nonsquare at 𝔮₂]`. `pOth`: units elsewhere. `pW2`: `ξ''_{w₂}` is `0` or the line `lam2 Dq` of
  `E^{(D)}(ℚ₂)/2`, and `β` is orthogonal to the four lines (part (i) of the lemma, `sw2 = (·, β)_{w₂}`, a character). `pD`: `ξ''_d`
  is `0` or `λ_d`, equal to `λ_d` exactly where `ν = 1`, and `sd = (·, β)_{w_a} (·, β)_{w_b}` has `sd λ_d = 1` (part (ii)).
* `lemma6`: `ν(ξ'') = [β nonsquare at 𝔮₂]`. `sum_os` is the sum over the other places.
* `model`: `ν = 1`, `ξ''_d = λ_d`, `ξ''_{w₂}` on the line, `β` a nonsquare at `𝔮₂` (`model_hyp`, `model_nu`). Mutants: `ν` not
  tied to `ξ''_d` (`mutant_nu`), `β` not orthogonal to the line at 2 (`mutant_line`), `ξ'' < 0` at `∞` (`mutant_inf`).

Not proved: the hypotheses (reciprocity, the local values, the finite checks (i), (ii) that give `β`).
-/

namespace ThetaLaws.Ternary.InertKappaSix

open ThetaLaws.Ternary.InertBaseSum ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertKappaFormula
open AGrp

structure SixDat (V2 Vd : Type) [AGrp V2] [AGrp Vd] where
  hs : Pl → Bool
  os : List Nat
  sgnXi : Bool
  sgnBeta : Bool
  bnsq : Bool
  nu : Bool
  x2 : V2
  sw2 : V2 → Bool
  lam2 : Fin 4 → V2
  Dq : Fin 4
  xd : Vd
  sd : Vd → Bool
  lamd : Vd

namespace SixDat
variable {V2 Vd : Type} [AGrp V2] [AGrp Vd]

/-- the places: `w₂`, `∞`, `𝔮₁`, `𝔮₂`, `d` and the others -/
def U (K : SixDat V2 Vd) : List Pl := [Pl.two, Pl.inf, Pl.q 0, Pl.q 1, Pl.d] ++ K.os.map Pl.o

abbrev pRecip (K : SixDat V2 Vd) : Prop := ssum K.U K.hs = false
abbrev pInf (K : SixDat V2 Vd) : Prop := K.hs Pl.inf = (K.sgnXi && K.sgnBeta) ∧ K.sgnXi = false
abbrev pQ1 (K : SixDat V2 Vd) : Prop := K.hs (Pl.q 0) = false
abbrev pQ2 (K : SixDat V2 Vd) : Prop := K.hs (Pl.q 1) = K.bnsq
abbrev pOth (K : SixDat V2 Vd) : Prop := ∀ i ∈ K.os, K.hs (Pl.o i) = false
abbrev pW2 (K : SixDat V2 Vd) : Prop :=
  K.hs Pl.two = K.sw2 K.x2 ∧ Chr K.sw2 ∧ (∀ D, K.sw2 (K.lam2 D) = false) ∧ (K.x2 = zero ∨ K.x2 = K.lam2 K.Dq)
abbrev pD (K : SixDat V2 Vd) : Prop :=
  K.hs Pl.d = K.sd K.xd ∧ Chr K.sd ∧ K.sd K.lamd = true ∧ (K.xd = zero ∨ K.xd = K.lamd) ∧
    (K.xd = K.lamd ↔ K.nu = true)

end SixDat

structure SixHyp {V2 Vd : Type} [AGrp V2] [AGrp Vd] (K : SixDat V2 Vd) : Prop where
  recip : K.pRecip
  inf : K.pInf
  q1 : K.pQ1
  q2 : K.pQ2
  oth : K.pOth
  w2 : K.pW2
  d : K.pD

section Lemma6
variable {V2 Vd : Type} [AGrp V2] [AGrp Vd] {K : SixDat V2 Vd}

theorem sum_os (hs : Pl → Bool) : ∀ os : List Nat, (∀ i ∈ os, hs (Pl.o i) = false) → ssum (os.map Pl.o) hs = false
  | [], _ => rfl
  | i :: os, h => by
    rw [List.map_cons, ssum_cons, h i List.mem_cons_self,
      sum_os hs os (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

/-- the symbol at `w₂` is 1 -/
theorem sym_two (H : SixHyp K) : K.hs Pl.two = false := by
  rw [H.w2.1]
  rcases H.w2.2.2.2 with h | h
  · rw [h, H.w2.2.1.zero]
  · rw [h]; exact H.w2.2.2.1 _

/-- the symbol at `d` is `[ξ''_d = λ_d]`, which is `ν` -/
theorem sym_d (H : SixHyp K) : K.hs Pl.d = K.nu := by
  rw [H.d.1]
  rcases H.d.2.2.2.1 with h | h
  · rw [h, H.d.2.1.zero]
    cases hn : K.nu
    · rfl
    · have : K.xd = K.lamd := H.d.2.2.2.2.mpr hn
      have h2 : (zero : Vd) = K.lamd := h.symm.trans this
      have := H.d.2.2.1
      rw [← h2, H.d.2.1.zero] at this
      exact Bool.noConfusion this
  · rw [h, H.d.2.2.1]
    exact (by
      have := H.d.2.2.2.2.mp h
      rw [this])

/-- **Lemma 6**: `ν(ξ'') = [β is a nonsquare at 𝔮₂]` -/
theorem lemma6 (H : SixHyp K) : K.nu = K.bnsq := by
  have hr : ssum ([Pl.two, Pl.inf, Pl.q 0, Pl.q 1, Pl.d] ++ K.os.map Pl.o) K.hs = false := H.recip
  rw [ssum_append, sum_os K.hs K.os H.oth] at hr
  simp only [ssum_cons, ssum_nil] at hr
  rw [sym_two H, H.inf.1, H.inf.2, H.q1, H.q2, sym_d H] at hr
  revert hr
  cases K.nu <;> cases K.bnsq <;> simp

end Lemma6

/-! ## A model and the mutants -/

section Model

/-- the symbols: `1` at `𝔮₂` and at `d` -/
def hsM : Pl → Bool
  | .q 1 => true
  | .d => true
  | _ => false

/-- `V₂ = V_d = (ℤ/2)²`; `sw2 = (a, b) ↦ a`, lines `(0, 1)`; `sd = (a, b) ↦ a + b`, `λ_d = (1, 0)`, `ξ''_d = λ_d`, `ν = 1` -/
def model : SixDat (Bool × Bool) (Bool × Bool) where
  hs := hsM
  os := [0, 1]
  sgnXi := false
  sgnBeta := true
  bnsq := true
  nu := true
  x2 := (false, true)
  sw2 := fun x => x.1
  lam2 := fun _ => (false, true)
  Dq := 0
  xd := (true, false)
  sd := fun x => xor x.1 x.2
  lamd := (true, false)

theorem model_hyp : SixHyp model where
  recip := by decide
  inf := by decide
  q1 := by decide
  q2 := by decide
  oth := by decide
  w2 := ⟨by decide, by simp only [Chr, Prod.forall]; decide, by decide, by decide⟩
  d := ⟨by decide, by simp only [Chr, Prod.forall]; decide, by decide, by decide, by decide⟩

theorem model_nu : model.nu = true ∧ model.bnsq = true := ⟨rfl, rfl⟩

theorem model_lemma6 : model.nu = model.bnsq := lemma6 model_hyp

/-- `ν = 0` although `ξ''_d = λ_d`: `ν` is not tied to the local class; the other fields hold and `ν ≠ bnsq` -/
def mutNu : SixDat (Bool × Bool) (Bool × Bool) := { model with nu := false }

theorem mutant_nu : ¬ mutNu.pD ∧ mutNu.pRecip ∧ mutNu.pW2 ∧ mutNu.pQ2 ∧ ¬ (mutNu.nu = mutNu.bnsq) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (h.2.2.2.2.mp rfl) (by decide)
  · decide
  · exact ⟨by decide, by simp only [Chr, Prod.forall]; decide, by decide, by decide⟩
  · decide
  · decide

/-- `β` not orthogonal to the line at 2: `sw2 (lam2 D) = 1`, so the symbol at `w₂` is 1 and `bnsq` is 0 by reciprocity -/
def hsL : Pl → Bool
  | .two => true
  | .d => true
  | _ => false

def mutLine : SixDat (Bool × Bool) (Bool × Bool) :=
  { model with hs := hsL, sw2 := fun x => x.2, bnsq := false }

theorem mutant_line : ¬ mutLine.pW2 ∧ mutLine.pRecip ∧ mutLine.pQ2 ∧ mutLine.pInf ∧ mutLine.pD ∧
    ¬ (mutLine.nu = mutLine.bnsq) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (h.2.2.1 0) (by decide)
  · decide
  · decide
  · decide
  · exact ⟨by decide, by simp only [Chr, Prod.forall]; decide, by decide, by decide, by decide⟩
  · decide

/-- `ξ'' < 0` at `∞` with `β < 0`: the symbol at `∞` is 1 -/
def hsI : Pl → Bool
  | .inf => true
  | .d => true
  | _ => false

def mutInf : SixDat (Bool × Bool) (Bool × Bool) :=
  { model with hs := hsI, sgnXi := true, bnsq := false }

theorem mutant_inf : ¬ mutInf.pInf ∧ mutInf.pRecip ∧ mutInf.pQ2 ∧ mutInf.pD ∧ ¬ (mutInf.nu = mutInf.bnsq) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd h.2 (by decide)
  · decide
  · decide
  · exact ⟨by decide, by simp only [Chr, Prod.forall]; decide, by decide, by decide, by decide⟩
  · decide

end Model

end ThetaLaws.Ternary.InertKappaSix

#print axioms ThetaLaws.Ternary.InertKappaSix.SixDat.U
#print axioms ThetaLaws.Ternary.InertKappaSix.sum_os
#print axioms ThetaLaws.Ternary.InertKappaSix.sym_two
#print axioms ThetaLaws.Ternary.InertKappaSix.sym_d
#print axioms ThetaLaws.Ternary.InertKappaSix.lemma6
#print axioms ThetaLaws.Ternary.InertKappaSix.hsM
#print axioms ThetaLaws.Ternary.InertKappaSix.model
#print axioms ThetaLaws.Ternary.InertKappaSix.model_hyp
#print axioms ThetaLaws.Ternary.InertKappaSix.model_nu
#print axioms ThetaLaws.Ternary.InertKappaSix.model_lemma6
#print axioms ThetaLaws.Ternary.InertKappaSix.mutNu
#print axioms ThetaLaws.Ternary.InertKappaSix.mutant_nu
#print axioms ThetaLaws.Ternary.InertKappaSix.hsL
#print axioms ThetaLaws.Ternary.InertKappaSix.mutLine
#print axioms ThetaLaws.Ternary.InertKappaSix.mutant_line
#print axioms ThetaLaws.Ternary.InertKappaSix.hsI
#print axioms ThetaLaws.Ternary.InertKappaSix.mutInf
#print axioms ThetaLaws.Ternary.InertKappaSix.mutant_inf
