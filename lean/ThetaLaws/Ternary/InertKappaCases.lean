import ThetaLaws.Ternary.InertKappaFormula
import ThetaLaws.Ternary.InertKappaPlane
import ThetaLaws.Ternary.InertKappaZd
import ThetaLaws.Ternary.InertKappa19

/-!
# Theorems 2, 3 (part 3) and 5: the fit at a normalized generator, by cases on `d`

`proofs/inert-kappa-2.md` (Theorem 2), `proofs/inert-kappa-3.md` (Theorem 3, part 3, and Theorem 5). `Fit5 K g` is the conclusion of
Theorem 5 at `g`: `N_{F/L} g` is `ξ''` or `ξ_E ξ''` (admissible), the fit `κ = P₂ + [q ≡ 3 mod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g)` holds,
and `R_s(g) = 0`.

* `two_fit` (Theorem 2, `d = 11, 67`): with the hypotheses of `InertKappaPlane.lean` (`ZHyp`), `ζ = 0` by `zeta_one`, so every
  generator `g` is admissible for `ξ''` and the fit holds (`theorem1_zero`); `R_s(g) = 0` for a totally positive `g`.
* `fit5_of_zeta`, `split_fit` (Theorem 3, part 3, `d = 43, 163`): if `ζ ∈ {0, ξ_E}` then `g` satisfies Proposition 2 (`prop2`); with
  the classes of `InertKappaZd.lean`, `g° = g` where `ν(ξ'') = 0` (`thm3_even`) and `g° = g'` where `ν(ξ'') = 1` (`thm3_g2_cases`).
* `nineteen_fit` (Theorem 4, `d = 19`): `g° = g η₀^{b(g)}` of `InertKappa19.lean`.
* `Row` is the five values of `d`, `Row.kind` the case (`two`, `nineteen`, `split`), and `Prem` the hypotheses of the case.
  `theorem5`: for every row, `Prem` gives a `g°` with `Fit5`; `theorem5_kinds`: the rows are `d = 11, 67` (Theorem 2), `19`
  (Theorem 4) and `43, 163` (Theorem 3).
* `modelTwo`, `modelNineteen`, `modelSplit` are models of `Prem` and `KHyp`, built on the models of `InertKappaPlane.lean`,
  `InertKappa19.lean` and `InertKappaZd.lean`, at which `Fit5` holds (`modelTwo_g`, `modelSplit_g2`). Mutants: without the factor
  `η₀` (`mutant_nineteen`) or `π` (`mutant_split`) the generator of the model is not admissible, so the factors are needed.

Not proved: the hypotheses (each case's finite checks, Corollary 4, the totally positive generators).
-/

namespace ThetaLaws.Ternary.InertKappaCases

open ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertKappaFormula ThetaLaws.Ternary.InertKappaPlane
  ThetaLaws.Ternary.InertKappaZd ThetaLaws.Ternary.InertKappa19
open AGrp

/-- the conclusion of Theorem 5 at `g` -/
def Fit5 {X A : Type} [AGrp X] [AGrp A] (K : KDat X A) (g : X) : Prop :=
  (K.nm g = K.xi2 ∨ K.nm g = add K.xiE K.xi2) ∧ K.fit g ∧ K.Rs g = false

section Cases
variable {X A : Type} [AGrp X] [AGrp A]

/-- **Theorem 2** (`d = 11, 67`): `ζ = 0` for every generator, so the fit holds -/
theorem two_fit {W V : Type} [AGrp V] {K : KDat X A} (HK : KHyp K) (zz : ZDat W X A V) (HZ : ZHyp zz)
    (hnmX : zz.nmX = K.nm) (hxi : zz.xi2 = K.xi2) (g : X) (hg : zz.nmg = K.nm g) (hu : K.unitQ g = true)
    (hs : K.supp g = true) (hok : K.ok K.xi2 = true) (hS : zz.inS (add zz.nmg zz.xi2) = true)
    (hn : ∃ u, K.nm u = add (K.nm g) K.xi2) (hR : K.Rs g = false) : Fit5 K g := by
  have hn' : ∃ u, zz.nmX u = add zz.nmg zz.xi2 := by
    obtain ⟨u, hu'⟩ := hn
    exact ⟨u, by rw [hnmX, hg, hxi, hu']⟩
  have hz := zeta_one HZ hS hn'
  have hz' : K.zeta g = zero := by
    unfold KDat.zeta; rw [← hg, ← hxi]; exact hz
  obtain ⟨h1, h2⟩ := theorem1_zero HK g hu hok hs hz'
  exact ⟨Or.inl h1, h2, hR⟩

/-- `ζ ∈ {0, ξ_E}` gives Proposition 2 at `g` -/
theorem fit5_of_zeta {K : KDat X A} (HK : KHyp K) (hxE : K.pXiE) (g : X) (hu : K.unitQ g = true)
    (hs : K.supp g = true) (hz : K.zeta g = zero ∨ K.zeta g = K.xiE) (hok1 : K.ok K.xi2 = true)
    (hok2 : K.ok (add K.xiE K.xi2) = true) (hR : K.Rs g = false) : Fit5 K g := by
  have hok : K.ok (add (K.zeta g) K.xi2) = true := by
    rcases hz with h | h <;> rw [h]
    · rw [AGrp.zero_add]; exact hok1
    · exact hok2
  obtain ⟨h1, h2⟩ := prop2 HK g hu hs hz hok hxE
  refine ⟨?_, h2, hR⟩
  rw [h1]
  rcases hz with h | h <;> rw [h]
  · exact Or.inl (AGrp.zero_add _)
  · exact Or.inr rfl

/-- **Theorem 3, part 3** (`d = 43, 163`): `g° = g` where `ν = 0` and `g° = g'` where `ν = 1` -/
theorem split_fit {Qc : Type} [AGrp Qc] {K : KDat X A} (HK : KHyp K) (hxE : K.pXiE) (zd : ZdDat X A Qc)
    (HZ : ZdHyp zd) (HP : ZdPi zd) (hnm : K.nm = zd.nm) (hxi : K.xi2 = zd.xi2) (hev : K.xiE = zd.ev0)
    (hok1 : K.ok K.xi2 = true) (hok2 : K.ok (add K.xiE K.xi2) = true)
    (hgu : K.unitQ zd.g = true) (hgs : K.supp zd.g = true) (hg2u : K.unitQ zd.g2 = true)
    (hg2s : K.supp zd.g2 = true) (hR : K.Rs zd.g = false) (hR2 : K.Rs zd.g2 = false) :
    Fit5 K (if zd.nu = true then zd.g2 else zd.g) := by
  by_cases hn : zd.nu = true
  · simp only [hn, ↓reduceIte]
    refine fit5_of_zeta HK hxE zd.g2 hg2u hg2s ?_ hok1 hok2 hR2
    unfold KDat.zeta
    rw [hnm, hxi, hev]
    exact thm3_g2_cases HZ HP hn
  · simp only [hn]
    refine fit5_of_zeta HK hxE zd.g hgu hgs ?_ hok1 hok2 hR
    unfold KDat.zeta
    rw [hnm, hxi, hev]
    exact thm3_even HZ (by simpa using hn)

/-- **Theorem 4** (`d = 19`) in the form of `Fit5` -/
theorem nineteen_fit {Qc : Type} [AGrp Qc] {D : D19Dat X A Qc} (H : D19Hyp D) (hok : D.kf.ok D.kf.xi2 = true)
    (hgen : D.gen D.zd.g = true) (hp1 : D.s1r D.zd.g = false) (hp2 : D.s2r D.zd.g = false) :
    Fit5 D.kf D.gOf := by
  obtain ⟨_, _, h3, h4, h5⟩ := thm4_3 H hok hgen hp1 hp2
  exact ⟨Or.inl h3, h4, h5⟩

end Cases

/-! ## Theorem 5: the case split -/

inductive Row
  | d11 | d19 | d43 | d67 | d163

inductive Kind
  | two | nineteen | split
  deriving DecidableEq

def Row.kind : Row → Kind
  | .d11 => .two
  | .d19 => .nineteen
  | .d43 => .split
  | .d67 => .two
  | .d163 => .split

section Theorem5
variable {X A : Type} [AGrp X] [AGrp A]

/-- the hypotheses of the cases, over the groups `X`, `A` and auxiliary `W, V, Qc` -/
def TwoPrem (W V : Type) [AGrp V] (K : KDat X A) : Prop :=
  ∃ (zz : ZDat W X A V) (g : X), ZHyp zz ∧ zz.nmX = K.nm ∧ zz.xi2 = K.xi2 ∧ zz.nmg = K.nm g ∧
    K.unitQ g = true ∧ K.supp g = true ∧ K.ok K.xi2 = true ∧ zz.inS (add zz.nmg zz.xi2) = true ∧
    (∃ u, K.nm u = add (K.nm g) K.xi2) ∧ K.Rs g = false

def NinePrem (Qc : Type) [AGrp Qc] (K : KDat X A) : Prop :=
  ∃ D : D19Dat X A Qc, D19Hyp D ∧ D.kf = K ∧ K.ok K.xi2 = true ∧ D.gen D.zd.g = true ∧
    D.s1r D.zd.g = false ∧ D.s2r D.zd.g = false

def SplitPrem (Qc : Type) [AGrp Qc] (K : KDat X A) : Prop :=
  ∃ zd : ZdDat X A Qc, ZdHyp zd ∧ ZdPi zd ∧ K.nm = zd.nm ∧ K.xi2 = zd.xi2 ∧ K.xiE = zd.ev0 ∧ K.pXiE ∧
    K.ok K.xi2 = true ∧ K.ok (add K.xiE K.xi2) = true ∧ K.unitQ zd.g = true ∧ K.supp zd.g = true ∧
    K.unitQ zd.g2 = true ∧ K.supp zd.g2 = true ∧ K.Rs zd.g = false ∧ K.Rs zd.g2 = false

def Prem (W V Qc : Type) [AGrp V] [AGrp Qc] (K : KDat X A) : Row → Prop
  | .d11 => TwoPrem W V K
  | .d19 => NinePrem Qc K
  | .d43 => SplitPrem Qc K
  | .d67 => TwoPrem W V K
  | .d163 => SplitPrem Qc K

/-- **Theorem 5**: at each of the five values of `d`, the hypotheses of the case give a generator at which the fit holds,
with `N_{F/L}` equal to `ξ''` or `ξ_E ξ''` and `R_s = 0` -/
theorem theorem5 {W V Qc : Type} [AGrp V] [AGrp Qc] (r : Row) {K : KDat X A} (HK : KHyp K)
    (h : Prem W V Qc K r) : ∃ g, Fit5 K g := by
  cases r
  · obtain ⟨zz, g, HZ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨g, two_fit HK zz HZ h1 h2 g h3 h4 h5 h6 h7 h8 h9⟩
  · obtain ⟨D, HD, rfl, h1, h2, h3, h4⟩ := h
    exact ⟨D.gOf, nineteen_fit HD h1 h2 h3 h4⟩
  · obtain ⟨zd, HZ, HP, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact ⟨_, split_fit HK h4 zd HZ HP h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h12⟩
  · obtain ⟨zz, g, HZ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨g, two_fit HK zz HZ h1 h2 g h3 h4 h5 h6 h7 h8 h9⟩
  · obtain ⟨zd, HZ, HP, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact ⟨_, split_fit HK h4 zd HZ HP h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h12⟩

end Theorem5

/-- the rows by case: `d = 11, 67` Theorem 2, `d = 19` Theorem 4, `d = 43, 163` Theorem 3 -/
theorem theorem5_kinds : ∀ r : Row, (r = .d11 ∨ r = .d67) ∧ r.kind = .two ∨ r = .d19 ∧ r.kind = .nineteen ∨
    (r = .d43 ∨ r = .d163) ∧ r.kind = .split := by
  intro r; cases r <;> simp [Row.kind]

/-! ## Models and mutants -/

section Models

set_option synthInstance.maxSize 1024

open ThetaLaws.Ternary.InertBaseSum

/-- `d = 11, 67`: `X = (ℤ/2)²`, `A` of `InertKappaPlane.model`, `N(x₁, x₂) = (x₁, 0, x₂)`: `ξ_E` is not a norm -/
def kfT : KDat (Bool × Bool) (Bool × Bool × Bool) where
  nm := fun x => (x.1, false, x.2)
  xi2 := (false, false, true)
  xiE := (false, true, false)
  chi := fun a => a.2.2
  R2 := fun x => x.2
  Rs := fun x => x.1
  s1 := fun x => x.1
  s2 := fun _ => false
  N30 := fun x => x.1
  N31 := fun x => xor x.1 x.2
  N32 := fun _ => false
  unitQ := fun _ => true
  supp := fun _ => true
  ok := fun a => decide (a = (false, false, true))
  P2 := true
  q1 := true
  q3 := false
  h := false
  κ := true
  dat := fun x => mdat x.2 x.1 x.1 false false

theorem kfT_hyp : KHyp kfT where
  nm := fun _ _ => rfl
  dbl := by simp only [KDat.pDbl, Prod.forall]; decide
  chi := fun _ _ => rfl
  R2 := fun _ _ => rfl
  Rs := fun _ _ => rfl
  s1 := fun _ _ => rfl
  s2 := fun _ _ => rfl
  q := by decide
  h := by decide
  xi2 := by decide
  sym := by simp only [KDat.pSym, Prod.forall]; decide
  leg := by simp only [KDat.pLeg, Prod.forall]; decide
  unit := fun _ _ _ _ => rfl
  supp := fun _ _ _ _ => rfl
  c4 := by
    intro ξ hξ α _ hn
    have hξ' : ξ = (false, false, true) := by simpa [kfT] using hξ
    obtain ⟨a, b⟩ := α
    have h : (a, false, b) = (false, false, true) := hn.trans hξ'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact mdat_c4 _ _ _ _ _

def zzT : ZDat Bool (Bool × Bool) (Bool × Bool × Bool) (Bool × Bool) where
  nmX := fun x => (x.1, false, x.2)
  nmg := (false, false, true)
  xi2 := (false, false, true)
  xiE := (false, true, false)
  loc := fun _ a => (xor a.2.1 a.2.2, false)
  P := fun _ => hyp
  lam := fun _ => (true, false)
  inS := fun a => !a.2.2
  sgn := fun a => a.1

theorem zzT_hyp : ZHyp zzT where
  loc := by simp only [ZDat.pLoc, Prod.forall]; decide
  sgn := by simp only [ZDat.pSgn, Chr, Prod.forall]; decide
  dbl := by simp only [ZDat.pDbl, Prod.forall]; decide
  xE := by decide
  orth := by decide
  lines := by decide
  pos := by decide
  fin := by simp only [ZDat.pFin, Prod.forall]; decide
  notNorm := by simp only [ZDat.pNotNorm, Prod.forall]; decide

theorem modelTwo_prem : TwoPrem Bool (Bool × Bool) kfT :=
  ⟨zzT, (false, true), zzT_hyp, rfl, rfl, by decide, rfl, rfl, by decide, by decide,
    ⟨(false, false), by decide⟩, rfl⟩

/-- `d = 11, 67` on the model: the generator `g = (0, 1)` is admissible and the fit holds, with `N g = ξ''` -/
theorem modelTwo : ∃ g, Fit5 kfT g := theorem5 (W := Bool) (V := Bool × Bool) (Qc := Unit) .d11 kfT_hyp modelTwo_prem

theorem modelTwo_g : Fit5 kfT (false, true) :=
  two_fit kfT_hyp zzT zzT_hyp rfl rfl (false, true) (by decide) rfl rfl (by decide) (by decide)
    ⟨(false, false), by decide⟩ rfl

/-- `d = 19` on the model of `InertKappa19.lean`: `g° = g η₀` is admissible -/
theorem modelNineteen_prem : NinePrem Unit kf19 :=
  ⟨InertKappa19.model, InertKappa19.model_hyp, rfl, by decide, by decide, rfl, rfl⟩

theorem modelNineteen : ∃ g, Fit5 kf19 g :=
  theorem5 (W := Bool) (V := Bool × Bool) .d19 kf19_hyp modelNineteen_prem

/-- without the factor `η₀`, `g` is not admissible on the model -/
theorem mutant_nineteen : ¬ (kf19.nm InertKappa19.model.zd.g = kf19.xi2 ∨
    kf19.nm InertKappa19.model.zd.g = add kf19.xiE kf19.xi2) := by decide

/-- `d = 43, 163` on the model of `InertKappaZd.lean`, `A = ℤ/2⁶`, with `ξ'' = (6, 1)`, `ν = 1`, `g' = (30, 1)` -/
def kfS : KDat A6 A6 where
  nm := fun a => a
  xi2 := (m6, true)
  xiE := (m24, false)
  chi := fun a => a.2
  R2 := fun a => a.2
  Rs := fun _ => false
  s1 := fun a => a.1.2.1
  s2 := fun a => a.1.2.1
  N30 := fun a => a.1.2.1
  N31 := fun a => xor a.1.2.1 a.2
  N32 := fun a => a.1.2.1
  unitQ := fun _ => true
  supp := fun _ => true
  ok := fun a => decide (a = (m6, true) ∨ a = (m30, true))
  P2 := true
  q1 := true
  q3 := false
  h := false
  κ := true
  dat := fun a => mdat a.2 false a.1.2.1 a.1.2.1 false

theorem kfS_hyp : KHyp kfS where
  nm := fun _ _ => rfl
  dbl := by simp only [KDat.pDbl, Prod.forall]; decide
  chi := fun _ _ => rfl
  R2 := fun _ _ => rfl
  Rs := fun _ _ => rfl
  s1 := fun _ _ => rfl
  s2 := fun _ _ => rfl
  q := by decide
  h := by decide
  xi2 := by decide
  sym := by simp only [KDat.pSym, Prod.forall]; decide
  leg := by simp only [KDat.pLeg, Prod.forall]; decide
  unit := fun _ _ _ _ => rfl
  supp := fun _ _ _ _ => rfl
  c4 := by
    intro ξ hξ α _ hn
    have hξ' : ξ = (m6, true) ∨ ξ = (m30, true) := by simpa [kfS] using hξ
    have hα : α = ξ := hn
    subst hα
    rcases hξ' with rfl | rfl <;> exact mdat_c4 _ _ _ _ _

theorem modelSplit_prem : SplitPrem (Bool × Bool × Bool) kfS :=
  ⟨InertKappaZd.model, InertKappaZd.model_hyp, InertKappaZd.model_pi, rfl, rfl, rfl, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem modelSplit : ∃ g, Fit5 kfS g :=
  theorem5 (W := Bool) (V := Bool × Bool) (Qc := Bool × Bool × Bool) .d43 kfS_hyp modelSplit_prem

/-- `ν = 1`: `g' = (30, 1)` is admissible for `ξ_E ξ''` and the fit holds -/
theorem modelSplit_g2 : Fit5 kfS InertKappaZd.model.g2 :=
  split_fit kfS_hyp (by decide) InertKappaZd.model InertKappaZd.model_hyp InertKappaZd.model_pi rfl rfl rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl

/-- without the factor `π`, `g = (24, 1)` is not admissible where `ν = 1` -/
theorem mutant_split : ¬ (kfS.nm InertKappaZd.model.g = kfS.xi2 ∨
    kfS.nm InertKappaZd.model.g = add kfS.xiE kfS.xi2) := by decide

end Models

end ThetaLaws.Ternary.InertKappaCases

#print axioms ThetaLaws.Ternary.InertKappaCases.Fit5
#print axioms ThetaLaws.Ternary.InertKappaCases.two_fit
#print axioms ThetaLaws.Ternary.InertKappaCases.fit5_of_zeta
#print axioms ThetaLaws.Ternary.InertKappaCases.split_fit
#print axioms ThetaLaws.Ternary.InertKappaCases.nineteen_fit
#print axioms ThetaLaws.Ternary.InertKappaCases.Row.kind
#print axioms ThetaLaws.Ternary.InertKappaCases.TwoPrem
#print axioms ThetaLaws.Ternary.InertKappaCases.NinePrem
#print axioms ThetaLaws.Ternary.InertKappaCases.SplitPrem
#print axioms ThetaLaws.Ternary.InertKappaCases.Prem
#print axioms ThetaLaws.Ternary.InertKappaCases.theorem5
#print axioms ThetaLaws.Ternary.InertKappaCases.theorem5_kinds
#print axioms ThetaLaws.Ternary.InertKappaCases.kfT
#print axioms ThetaLaws.Ternary.InertKappaCases.kfT_hyp
#print axioms ThetaLaws.Ternary.InertKappaCases.zzT
#print axioms ThetaLaws.Ternary.InertKappaCases.zzT_hyp
#print axioms ThetaLaws.Ternary.InertKappaCases.modelTwo_prem
#print axioms ThetaLaws.Ternary.InertKappaCases.modelTwo
#print axioms ThetaLaws.Ternary.InertKappaCases.modelTwo_g
#print axioms ThetaLaws.Ternary.InertKappaCases.modelNineteen_prem
#print axioms ThetaLaws.Ternary.InertKappaCases.modelNineteen
#print axioms ThetaLaws.Ternary.InertKappaCases.mutant_nineteen
#print axioms ThetaLaws.Ternary.InertKappaCases.kfS
#print axioms ThetaLaws.Ternary.InertKappaCases.kfS_hyp
#print axioms ThetaLaws.Ternary.InertKappaCases.modelSplit_prem
#print axioms ThetaLaws.Ternary.InertKappaCases.modelSplit
#print axioms ThetaLaws.Ternary.InertKappaCases.modelSplit_g2
#print axioms ThetaLaws.Ternary.InertKappaCases.mutant_split
