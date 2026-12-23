import ThetaLaws.Ternary.Inert257
import ThetaLaws.Ternary.InertBaseSum

/-!
# Corollary 4 of `inert-base.md` without the hypothesis `λ_q(ξ') = 1`

`proofs/inert-base.md`, Corollary 4 and its remark on `λ_q(ξ')`, joined to `proofs/inert-257.md`, Step 4.
`InertBaseSum.corollary4` takes `λ_q(ξ') = 1` as a hypothesis. Here `λ_q(ξ') = [ξ' nonzero at q]` is read off the
Selmer group of (257): where `P_E ∈ 2E(𝔽_q)` (`P2`), `G_q = Sel₂(E^{(D)})` has rank 2 with kernel `⟨ξ_E⟩` at `q`
(`Inert257.line_at_q`), so every `ξ' ∈ G_q` outside `⟨ξ_E⟩`, in particular the second vector of a basis of a plane
holding `ξ_E`, is nonzero at `q`. `lam_one` proves `λ_q(ξ') = 1` and `corollary4_257` is `corollary4` with that
hypothesis replaced by the data of (257) (`Inert257.Hyp`), for any of the eight classes of `D`.

`cor_model_257` runs it on `Inert257.modelA` and the model of `cor_model`: `ξ' = e₂`, the class ramified at `q`. The
`mutant_*` theorems drop one hypothesis (`ξ' ≠ ξ_E`, `ξ' ≠ 0`, or `ξ' ∈ G_q`) and `λ_q(ξ') = 1` fails on `modelA`.
-/

namespace ThetaLaws.Ternary.Inert257Join

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.Inert257Dim
open ThetaLaws.Ternary.Inert257
open ThetaLaws.Ternary.InertBaseSum

/-- `λ_q(ξ') = [ξ' nonzero at q]` -/
def lamQ {n m2 md mq : Nat} (D : Data n m2 md mq) (ξ' : Vec n) : Bool := !isZ mq (D.locq ξ')

/-- `λ_q(ξ') = 1` for `ξ' ∈ G_q` outside `⟨ξ_E⟩`, where `P_E ∈ 2E(𝔽_q)` -/
theorem lam_one {n m2 md mq : Nat} {D : Data n m2 md mq} (H : Hyp D) (hP : D.P2 = true) (c : Fin 4) (e : Bool)
    (ξ' : Vec n) (hG : D.G c e ξ' = true) (h0 : ξ' ≠ zero n) (hE : ξ' ≠ D.xiE) : lamQ D ξ' = true := by
  have h := (line_at_q H hP c e).2.2 ξ' hG h0 hE
  unfold lamQ
  cases hz : isZ mq (D.locq ξ')
  · rfl
  · exact absurd ((isZ_iff _ _).mp hz) h

/-- Corollary 4 at `k = 1` with `λ_q(ξ')` from (257) -/
theorem corollary4_257 {n m2 md mq : Nat} {D : Data n m2 md mq} (HD : Hyp D) (hP : D.P2 = true) (c : Fin 4)
    (e : Bool) (ξ' : Vec n) (hG : D.G c e ξ' = true) (h0 : ξ' ≠ zero n) (hE : ξ' ≠ D.xiE)
    {U : List Pl} (hU : U.Nodup) {psi0 : Pl → Bool} {T inv N : Pl → Bool} {t : Bool}
    (H : InertBaseSum.Hyp U isP isB psi0 Pl.d T inv N t)
    (h2 : Pl.two ∈ U) (hinf : Pl.inf ∈ U) (hq : Pl.q 0 ∈ U)
    (honly : ∀ v ∈ U, isQ v = true → v = Pl.q 0) (hn : ∀ v ∈ U, isP v = false)
    {κ l2 ainf s1 s2 h : Bool} (hκ : κ = t)
    (t2 : Phi T inv Pl.two = l2) (tinf : Phi T inv Pl.inf = ainf)
    (tq : Phi T inv (Pl.q 0) = xor (xor s1 s2) (lamQ D ξ' && h)) :
    κ = xor l2 (xor ainf (xor s1 (xor s2 h))) :=
  corollary4 hU H h2 hinf hq honly hn hκ t2 tinf tq (lam_one HD hP c e ξ' hG h0 hE)

/-- the class `e₂`, ramified at `q` -/
def xi2 : Vec 3 := fun i => decide (i = 1)

theorem xi2_ok : modelA.G 0 false xi2 = true ∧ xi2 ≠ zero 3 ∧ xi2 ≠ modelA.xiE := by
  refine ⟨by decide, fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 1) (by decide)⟩

/-- `cor_model` again, with `λ_q(ξ') = 1` from `modelA` -/
theorem cor_model_257 : ssum U1 T1 = five true true true true true :=
  corollary4_257 (D := modelA) modelA_hyp rfl 0 false xi2 xi2_ok.1 xi2_ok.2.1 xi2_ok.2.2
    (by decide) cor_hyp (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (l2 := true) (ainf := true) (s1 := true) (s2 := true) (h := true)
    (by decide) (by decide) (by decide)

theorem lam_xi2 : lamQ modelA xi2 = true := lam_one modelA_hyp rfl 0 false xi2 xi2_ok.1 xi2_ok.2.1 xi2_ok.2.2

/-- `ξ' = ξ_E` is in `G_q` and zero at `q`: `λ_q = 0` -/
theorem mutant_xi_E : modelA.G 0 false modelA.xiE = true ∧ lamQ modelA modelA.xiE = false := by decide

/-- `ξ' = 0` -/
theorem mutant_zero : modelA.G 0 false (zero 3) = true ∧ lamQ modelA (zero 3) = false := by decide

/-- `ξ' ∉ G_q`: the class `e₃` is nonzero at 2 and `d`, and zero at `q` -/
theorem mutant_not_in_G : modelA.G 0 false (fun i => decide (i = 2)) = false ∧
    lamQ modelA (fun i => decide (i = 2)) = false := by decide

end ThetaLaws.Ternary.Inert257Join

#print axioms ThetaLaws.Ternary.Inert257Join.lam_one
#print axioms ThetaLaws.Ternary.Inert257Join.corollary4_257
#print axioms ThetaLaws.Ternary.Inert257Join.cor_model_257
#print axioms ThetaLaws.Ternary.Inert257Join.mutant_xi_E
#print axioms ThetaLaws.Ternary.Inert257Join.mutant_zero
#print axioms ThetaLaws.Ternary.Inert257Join.mutant_not_in_G
