import ThetaLaws.Ternary.InertKappaFormula

/-!
# Lemma 1 and Theorem 3 (the classes) of `inert-kappa-3.md`: the group `Z_d`

`proofs/inert-kappa-3.md`, section "The group `Z_d`", Lemma 1, and Theorem 3, parts 1 and 2. `A` is the group of classes of `L` that
are units outside `S₀ ∪ {𝔮₂}`, `vq : A → Bool` the parity of the valuation at `𝔮₂`, so `L(S₀, 2) = {vq = 0}`; `X = F(S₀, 2)`.
Both are `AGrp`s of exponent 2, `nm : X → A` is `N_{F/L}`, `sgn` is the sign at the real place of `L`, `N : A → Qc` is the norm to
`ℚ(S₀, 2)`, and `va`, `vb` are the parities of the valuations at `w_a`, `w_b` (all homomorphisms).
`Z_d = {a : vq a = 0, sgn a = 0, N a = 0}` and `Z_d^ev = {a ∈ Z_d : va a = vb a = 0}` are given as lists, the finite check of the page
(`pZ`, `pZev`: nodup, of length 4 and 2, with the stated membership), and `Z_d^ev = {0, ev0}` with `ev0 = ξ_E` at `d = 43, 163`.

* `ZdDat`, `ZdHyp`: the hypotheses. `g` is a totally positive generator of `𝔔₂'` and a unit at `d` (`pG`: `N g` is positive,
  has square norm, and even valuation at `w_a`, `w_b`); `ξ''` is positive with square norm and `vb ξ'' = ν` (`pXi`); `N g` and `ξ''` have
  odd valuation at `𝔮₂` (`pQ`); the parities agree where the norm is a square (`pPar`: the norms of uniformizers of `w_a`, `w_b`
  have valuation 1 at `d`). `ZdPi` holds the extra data of `d = 43, 163`: `π` has `N π` positive with square norm, valuation 1
  at both primes and none at `𝔮₂` (`pPi`, `pQpi`: `F/L` splits at `w_a`, `w_b`); `ε` is a totally positive unit (`pEps`); `g' = g π ε` (`pG2`).
* `lemma1_Z`: `ζ = N g + ξ'' ∈ Z_d`. `lemma1_v`: `va ζ = vb ζ = ν`. `lemma1_ev`: `ζ ∈ Z_d^ev` exactly where `ν = 0`.
  `lemma1_pi`: `N π ∈ Z_d ∖ Z_d^ev`.
* `thm3_even`: `ν = 0` gives `ζ ∈ {0, ev0}`. `thm3_odd`: `ν = 1` gives `ζ ∈ Z_d ∖ Z_d^ev`. `thm3_notadm`: with `vb ξ_E = 0`, `N g` is
  neither `ξ''` nor `ξ_E ξ''` when `ν = 1`. `thm3_g2`: `ν = 1` gives `N g' + ξ'' ∈ {0, ev0}`.
* `model` is the data of `d = 43` with the masks of the script over `(ℤ/2)⁵` (`Z_d = {0, 6, 24, 30}`, `Z_d^ev = {0, 24}`,
  `ξ_E = 24`) and one more bit for `vq`, with `ν = 1`, `ξ'' = 6`, `N g = 24`, `N π = 6`: `model_hyp`, `model_pi`, `model_values`.
  Mutants: parities that differ where the norm is a square (`mutant_par`), `g` not a unit at `d` (`mutant_unit`), `π` with even
  valuation (`mutant_pi`), `ε` of odd valuation (`mutant_eps`).

Not proved: the finite check (`pZ`, `pZev`, from PARI), the valuations of `g`, `ξ''`, `π`, and the parity statement.
-/

namespace ThetaLaws.Ternary.InertKappaZd

open ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertKappaFormula
open AGrp

set_option synthInstance.maxSize 1024

structure ZdDat (X A Qc : Type) [AGrp X] [AGrp A] [AGrp Qc] where
  nm : X → A
  g : X
  pi : X
  eps : X
  g2 : X
  xi2 : A
  xiE : A
  ev0 : A
  sgn : A → Bool
  va : A → Bool
  vb : A → Bool
  vq : A → Bool
  N : A → Qc
  Z : List A
  Zev : List A
  nu : Bool

namespace ZdDat
variable {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc]

abbrev pNm (K : ZdDat X A Qc) : Prop := ∀ a b, K.nm (add a b) = add (K.nm a) (K.nm b)
abbrev pDbl (_ : ZdDat X A Qc) : Prop := ∀ a : A, add a a = zero
abbrev pN (K : ZdDat X A Qc) : Prop := ∀ a b, K.N (add a b) = add (K.N a) (K.N b)
abbrev pChr (K : ZdDat X A Qc) : Prop := Chr K.sgn ∧ Chr K.va ∧ Chr K.vb ∧ Chr K.vq
abbrev pZ (K : ZdDat X A Qc) : Prop :=
  K.Z.Nodup ∧ K.Z.length = 4 ∧ ∀ a, (K.vq a = false ∧ K.sgn a = false ∧ K.N a = zero) ↔ a ∈ K.Z
abbrev pZev (K : ZdDat X A Qc) : Prop :=
  K.Zev.Nodup ∧ K.Zev.length = 2 ∧ (∀ a, a ∈ K.Z → ((K.va a = false ∧ K.vb a = false) ↔ a ∈ K.Zev)) ∧
    ∀ a, a ∈ K.Zev ↔ a = zero ∨ a = K.ev0
abbrev pPar (K : ZdDat X A Qc) : Prop := ∀ a, K.N a = zero → K.va a = K.vb a
abbrev pG (K : ZdDat X A Qc) : Prop :=
  K.sgn (K.nm K.g) = false ∧ K.N (K.nm K.g) = zero ∧ K.va (K.nm K.g) = false ∧ K.vb (K.nm K.g) = false
abbrev pXi (K : ZdDat X A Qc) : Prop := K.sgn K.xi2 = false ∧ K.N K.xi2 = zero ∧ K.vb K.xi2 = K.nu
abbrev pPi (K : ZdDat X A Qc) : Prop :=
  K.sgn (K.nm K.pi) = false ∧ K.N (K.nm K.pi) = zero ∧ K.va (K.nm K.pi) = true ∧ K.vb (K.nm K.pi) = true
abbrev pEps (K : ZdDat X A Qc) : Prop :=
  K.sgn (K.nm K.eps) = false ∧ K.N (K.nm K.eps) = zero ∧ K.va (K.nm K.eps) = false ∧ K.vb (K.nm K.eps) = false
abbrev pQ (K : ZdDat X A Qc) : Prop := K.vq (K.nm K.g) = true ∧ K.vq K.xi2 = true
abbrev pQpi (K : ZdDat X A Qc) : Prop := K.vq (K.nm K.pi) = false ∧ K.vq (K.nm K.eps) = false
abbrev pG2 (K : ZdDat X A Qc) : Prop := K.g2 = add (add K.g K.pi) K.eps

def zeta (K : ZdDat X A Qc) : A := add (K.nm K.g) K.xi2

end ZdDat

structure ZdHyp {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc] (K : ZdDat X A Qc) : Prop where
  nm : K.pNm
  dbl : K.pDbl
  N : K.pN
  chr : K.pChr
  Z : K.pZ
  Zev : K.pZev
  par : K.pPar
  G : K.pG
  xi : K.pXi
  q : K.pQ

/-- the extra hypotheses of `d = 43, 163`: `π`, the unit `ε` and `g' = g π ε` -/
structure ZdPi {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc] (K : ZdDat X A Qc) : Prop where
  pi : K.pPi
  eps : K.pEps
  q : K.pQpi
  g2 : K.pG2

section Lemma1
variable {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc] {K : ZdDat X A Qc}

theorem N_zero (H : ZdHyp K) : K.N zero = zero := by
  have e := H.N zero zero
  rw [AGrp.zero_add] at e
  exact (AGrp.add_left_cancel (a := K.N zero) (by rw [AGrp.add_zero]; exact e)).symm

theorem mem_Z (H : ZdHyp K) {a : A} (h0 : K.vq a = false) (h1 : K.sgn a = false) (h2 : K.N a = zero) :
    a ∈ K.Z :=
  (H.Z.2.2 a).mp ⟨h0, h1, h2⟩

/-- **Lemma 1**: `ζ = N_{F/L}(g) ξ'' ∈ Z_d` -/
theorem lemma1_Z (H : ZdHyp K) : K.zeta ∈ K.Z := by
  apply mem_Z H
  · unfold ZdDat.zeta; rw [H.chr.2.2.2, H.q.1, H.q.2]; rfl
  · unfold ZdDat.zeta; rw [H.chr.1, H.G.1, H.xi.1]; rfl
  · unfold ZdDat.zeta; rw [H.N, H.G.2.1, H.xi.2.1, AGrp.zero_add]

/-- `g` is a unit at `d`, so `ζ` has the parity of `ν(ξ'')` at `w_a` and `w_b` -/
theorem lemma1_v (H : ZdHyp K) : K.va K.zeta = K.nu ∧ K.vb K.zeta = K.nu := by
  have hv := H.par _ H.xi.2.1
  unfold ZdDat.zeta
  rw [H.chr.2.1, H.chr.2.2.1, H.G.2.2.1, H.G.2.2.2, hv, H.xi.2.2]
  exact ⟨Bool.false_xor _, Bool.false_xor _⟩

/-- `ζ ∈ Z_d^ev` exactly where `ν(ξ'') = 0` -/
theorem lemma1_ev (H : ZdHyp K) : K.zeta ∈ K.Zev ↔ K.nu = false := by
  obtain ⟨h1, h2⟩ := lemma1_v H
  rw [← (H.Zev.2.2.1 _ (lemma1_Z H))]
  rw [h1, h2]
  simp

/-- `N_{F/L}(π) ∈ Z_d ∖ Z_d^ev` -/
theorem lemma1_pi (H : ZdHyp K) (HP : ZdPi K) : K.nm K.pi ∈ K.Z ∧ K.nm K.pi ∉ K.Zev := by
  have hz := mem_Z H HP.q.1 HP.pi.1 HP.pi.2.1
  refine ⟨hz, fun h => ?_⟩
  have := ((H.Zev.2.2.1 _ hz).mpr h).1
  rw [HP.pi.2.2.1] at this
  exact Bool.noConfusion this

end Lemma1

section Theorem3
variable {X A Qc : Type} [AGrp X] [AGrp A] [AGrp Qc] {K : ZdDat X A Qc}

/-- Theorem 3, part 1, `ν = 0`: `ζ ∈ {1, ev0}` -/
theorem thm3_even (H : ZdHyp K) (hn : K.nu = false) : K.zeta = zero ∨ K.zeta = K.ev0 :=
  (H.Zev.2.2.2 _).mp ((lemma1_ev H).mpr hn)

/-- Theorem 3, part 1, `ν = 1`: `ζ ∈ Z_d ∖ Z_d^ev` -/
theorem thm3_odd (H : ZdHyp K) (hn : K.nu = true) : K.zeta ∈ K.Z ∧ K.zeta ∉ K.Zev := by
  refine ⟨lemma1_Z H, fun h => ?_⟩
  have := (lemma1_ev H).mp h
  rw [hn] at this
  exact Bool.noConfusion this

/-- `ν = 1`: `N g` is neither `ξ''` nor `ξ_E ξ''`, as `N g` is a unit at `w_b` and these have odd valuation there -/
theorem thm3_notadm (H : ZdHyp K) (hn : K.nu = true) (hE : K.vb K.xiE = false) :
    K.nm K.g ≠ K.xi2 ∧ K.nm K.g ≠ add K.xiE K.xi2 := by
  have h1 := H.G.2.2.2
  have h2 := H.xi.2.2
  rw [hn] at h2
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, h2] at h1; exact Bool.noConfusion h1
  · rw [e, H.chr.2.2.1, hE, h2] at h1; exact Bool.noConfusion h1

/-- Theorem 3, part 2: for `g' = g π ε`, `N g' ξ'' ∈ Z_d^ev` when `ν = 1` -/
theorem thm3_g2 (H : ZdHyp K) (HP : ZdPi K) (hn : K.nu = true) : add (K.nm K.g2) K.xi2 ∈ K.Zev := by
  have hz : add (K.nm K.g2) K.xi2 ∈ K.Z := by
    apply mem_Z H
    · rw [HP.g2, H.nm, H.nm, H.chr.2.2.2, H.chr.2.2.2, H.chr.2.2.2, H.q.1, HP.q.1, HP.q.2, H.q.2]; rfl
    · rw [HP.g2, H.nm, H.nm, H.chr.1, H.chr.1, H.chr.1, H.G.1, HP.pi.1, HP.eps.1, H.xi.1]; rfl
    · rw [HP.g2, H.nm, H.nm, H.N, H.N, H.N, H.G.2.1, HP.pi.2.1, HP.eps.2.1, H.xi.2.1]
      simp only [AGrp.zero_add]
  refine (H.Zev.2.2.1 _ hz).mp ⟨?_, ?_⟩
  · rw [HP.g2, H.nm, H.nm, H.chr.2.1, H.chr.2.1, H.chr.2.1, H.G.2.2.1, HP.pi.2.2.1, HP.eps.2.2.1,
      H.par _ H.xi.2.1, H.xi.2.2, hn]
    rfl
  · rw [HP.g2, H.nm, H.nm, H.chr.2.2.1, H.chr.2.2.1, H.chr.2.2.1, H.G.2.2.2, HP.pi.2.2.2, HP.eps.2.2.2, H.xi.2.2, hn]
    rfl

/-- Theorem 3, part 2: `N g' ξ'' ∈ {1, ev0}` -/
theorem thm3_g2_cases (H : ZdHyp K) (HP : ZdPi K) (hn : K.nu = true) :
    add (K.nm K.g2) K.xi2 = zero ∨ add (K.nm K.g2) K.xi2 = K.ev0 :=
  (H.Zev.2.2.2 _).mp (thm3_g2 H HP hn)

end Theorem3

/-! ## A model, and the mutants -/

section Model

/-- the five bits of a mask of the script, bit 0 first, and the parity of the valuation at `q₂` -/
abbrev B5 := Bool × Bool × Bool × Bool × Bool

abbrev A6 := B5 × Bool

def m6 : B5 := (false, true, true, false, false)
def m24 : B5 := (false, false, false, true, true)
def m30 : B5 := (false, true, true, true, true)

/-- `d = 43`: `N a = (a₀, a₁ + a₂, a₃ + a₄)` has kernel `{0, 6, 24, 30}` on the classes with `vq = 0`; `va = a₁`, `vb = a₀ + a₁`, so
`Z_d^ev = {0, 24}`; `ν = 1`, `ξ'' = 6` and `N g = 24` with odd valuation at `q₂`, `N π = 6`, `ε` with `N ε = 0`;
`ζ = 30`, and `g' = g π ε` has `ζ' = 24 = ξ_E` -/
def model : ZdDat A6 A6 (Bool × Bool × Bool) where
  nm := fun a => a
  g := (m24, true)
  pi := (m6, false)
  eps := zero
  g2 := add (add (m24, true) (m6, false)) zero
  xi2 := (m6, true)
  xiE := (m24, false)
  ev0 := (m24, false)
  sgn := fun a => a.1.1
  va := fun a => a.1.2.1
  vb := fun a => xor a.1.1 a.1.2.1
  vq := fun a => a.2
  N := fun a => (a.1.1, xor a.1.2.1 a.1.2.2.1, xor a.1.2.2.2.1 a.1.2.2.2.2)
  Z := [zero, (m6, false), (m24, false), (m30, false)]
  Zev := [zero, (m24, false)]
  nu := true

theorem model_hyp : ZdHyp model where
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

theorem model_pi : ZdPi model where
  pi := by decide
  eps := by decide
  q := by decide
  g2 := rfl

theorem model_values : model.zeta = (m30, false) ∧ model.zeta ∈ model.Z ∧ model.zeta ∉ model.Zev ∧
    add (model.nm model.g2) model.xi2 = model.xiE := by
  decide

theorem model_g2 : add (model.nm model.g2) model.xi2 ∈ model.Zev := thm3_g2 model_hyp model_pi rfl

/-- the parities differ where `N a = 0` (`vb` is 0 there): `va ζ ≠ ν` -/
def mutPar : ZdDat A6 A6 (Bool × Bool × Bool) :=
  { model with vb := fun a => xor a.1.2.2.2.1 a.1.2.2.2.2, nu := false }

theorem mutant_par : ¬ mutPar.pPar ∧ mutPar.pChr ∧ mutPar.pG ∧ mutPar.pXi ∧
    ¬ (mutPar.va mutPar.zeta = mutPar.nu) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [ZdDat.pPar, Prod.forall]; decide
  · simp only [ZdDat.pChr, Chr, Prod.forall]; decide
  · decide
  · decide
  · decide

/-- `g` not a unit at `w_a`: `vb ζ ≠ ν` -/
def mutUnit : ZdDat A6 A6 (Bool × Bool × Bool) := { model with g := (m6, true) }

theorem mutant_unit : ¬ mutUnit.pG ∧ mutUnit.pPar ∧ mutUnit.pXi ∧ ¬ (mutUnit.vb mutUnit.zeta = mutUnit.nu) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · simp only [ZdDat.pPar, Prod.forall]; decide
  · decide
  · decide

/-- `π` with even valuation: `N π ∈ Z_d^ev` -/
def mutPi : ZdDat A6 A6 (Bool × Bool × Bool) := { model with pi := (m24, false) }

theorem mutant_pi : ¬ mutPi.pPi ∧ mutPi.pZev ∧ mutPi.nm mutPi.pi ∈ mutPi.Zev := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · exact ⟨by decide, by decide, by simp only [Prod.forall]; decide, by simp only [Prod.forall]; decide⟩
  · decide

/-- `ε` of odd valuation: `N g' ξ'' ∉ Z_d^ev` -/
def mutEps : ZdDat A6 A6 (Bool × Bool × Bool) :=
  { model with eps := (m6, false), g2 := add (add (m24, true) (m6, false)) (m6, false) }

theorem mutant_eps : ¬ mutEps.pEps ∧ mutEps.pG2 ∧ mutEps.pPi ∧ mutEps.pG ∧
    add (mutEps.nm mutEps.g2) mutEps.xi2 ∉ mutEps.Zev := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · decide
  · decide
  · decide

end Model

end ThetaLaws.Ternary.InertKappaZd

#print axioms ThetaLaws.Ternary.InertKappaZd.ZdDat.zeta
#print axioms ThetaLaws.Ternary.InertKappaZd.N_zero
#print axioms ThetaLaws.Ternary.InertKappaZd.mem_Z
#print axioms ThetaLaws.Ternary.InertKappaZd.lemma1_Z
#print axioms ThetaLaws.Ternary.InertKappaZd.lemma1_v
#print axioms ThetaLaws.Ternary.InertKappaZd.lemma1_ev
#print axioms ThetaLaws.Ternary.InertKappaZd.lemma1_pi
#print axioms ThetaLaws.Ternary.InertKappaZd.thm3_even
#print axioms ThetaLaws.Ternary.InertKappaZd.thm3_odd
#print axioms ThetaLaws.Ternary.InertKappaZd.thm3_notadm
#print axioms ThetaLaws.Ternary.InertKappaZd.thm3_g2
#print axioms ThetaLaws.Ternary.InertKappaZd.thm3_g2_cases
#print axioms ThetaLaws.Ternary.InertKappaZd.m6
#print axioms ThetaLaws.Ternary.InertKappaZd.m24
#print axioms ThetaLaws.Ternary.InertKappaZd.m30
#print axioms ThetaLaws.Ternary.InertKappaZd.model
#print axioms ThetaLaws.Ternary.InertKappaZd.model_hyp
#print axioms ThetaLaws.Ternary.InertKappaZd.model_pi
#print axioms ThetaLaws.Ternary.InertKappaZd.model_values
#print axioms ThetaLaws.Ternary.InertKappaZd.model_g2
#print axioms ThetaLaws.Ternary.InertKappaZd.mutPar
#print axioms ThetaLaws.Ternary.InertKappaZd.mutant_par
#print axioms ThetaLaws.Ternary.InertKappaZd.mutUnit
#print axioms ThetaLaws.Ternary.InertKappaZd.mutant_unit
#print axioms ThetaLaws.Ternary.InertKappaZd.mutPi
#print axioms ThetaLaws.Ternary.InertKappaZd.mutant_pi
#print axioms ThetaLaws.Ternary.InertKappaZd.mutEps
#print axioms ThetaLaws.Ternary.InertKappaZd.mutant_eps
