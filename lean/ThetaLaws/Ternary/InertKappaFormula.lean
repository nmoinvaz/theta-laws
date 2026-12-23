import ThetaLaws.Ternary.InertBaseSum
import ThetaLaws.Ternary.InertBaseHalves

/-!
# Theorem 1 and Proposition 2 of `inert-kappa-2.md`, `inert-kappa-3.md`: the fit at a generator

`proofs/inert-kappa-2.md` (Theorem 1), `proofs/inert-kappa-3.md` (Proposition 2). Everything is mod 2 (`Bool`, `xor` is the
sum). `X = F(S₀, 2)` and `A = L(S₀, 2)` are `AGrp`s of exponent 2 (`InertBaseHalves.lean`), `nm : X → A` is `N_{F/L}`, and
a local symbol is a map to `Bool` that is a character (`Chr`).

* `C4` holds the inputs of `InertBaseSum.corollary4` at one `α` (the hypotheses of Theorem 2 at the places of `U`, the terms
  of Theorem 3), and `C4.concl` applies it: `κ = ℓ₂ + a_∞ + s₁ + s₂ + h`.
* `KDat` is the data and `KHyp` the hypotheses of the page: `R2`, `Rs`, `s1`, `s2` are characters of `X` (the 2-adic symbol,
  the real sign, the two symbols of `-q` at `𝔔₁`, `𝔔₂`); at a unit `g` at the primes over `q`, `s1 + s2 = N_{3@0} + N_{3@2}`
  (the symbol of `-q` is the Legendre symbol) and `N_{3@0} + N_{3@1}` is the Legendre symbol `chi` of `N_{F/L} g` at `𝔮₁`
  (`σ` exchanges `𝔔₁`, `𝔔₁'`); `chi ξ'' = [q ≡ 1 mod 4]` (Lemma Q of `inert-base.md`); `[H ∉ 2E(𝔽_q)] = 1 + P₂`; and
  Corollary 4 holds at every `α` with `N_{F/L} α = ξ'` supported on `2, d, q`, for the classes `ξ'` with `ok ξ'`.
* `core`: for `α = g u` with `N_{F/L} α = ξ'`, `chi ξ' = [q ≡ 1 mod 4]`, `g` a unit at `q`:
  `κ = P₂ + [q ≡ 3 mod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g) + chi(N u) + Φ_q(u)`.
* `theorem1`: Theorem 1, part 2, with `ζ = N_{F/L}(g) ξ''`, `N u = ζ`: `Γ = chi ζ + Φ_q(u)`. `theorem1_adm`: part 1, `α = g u` is
  admissible. `theorem1_zero`, `theorem1_gu`: part 3, where `ζ = 0` and for `g' = g u`.
* `prop2`: Proposition 2, for `ζ ∈ {0, ξ_E}` with `chi ξ_E = 0`: `g` itself, with `u = 0`, gives the fit with `Γ = 0`; `prop2_adm`:
  `g` is admissible for `ξ''` (`ζ = 0`) or for `ξ_E ξ''` (`ζ = ξ_E`).
* `model`: every field of `KHyp` holds at `X = A = (ℤ/2)²`, with `Γ = 1` and `P₂, N_{3@1}(g), N_{3@2}(g), R_2(g)` equal to 1
  (`model_hyp`, `model_theorem1`, `model_gamma`, `model_terms`); `model2` is a second model where `ζ = ξ_E ≠ 0` and `prop2` applies
  (`model2_hyp`, `model2_prop2`). The `mutant_*` theorems change the data so that one hypothesis fails, and the conclusion
  fails with it: the Legendre relation, `chi ξ'' = [q ≡ 1 mod 4]`, `[H ∉ 2E] = 1 + P₂`, a symbol that is not a character, and
  Corollary 4.

Not proved: the hypotheses themselves (the inputs of Corollary 4 at `α`, the valuation step that puts `ζ` in
`L(S₀, 2)`, Lemma Q, the projection formula).
-/

namespace ThetaLaws.Ternary.InertKappaFormula

open ThetaLaws.Ternary.InertBaseSum ThetaLaws.Ternary.InertBaseHalves

theorem xor_cancel (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl

theorem not_eq_xor (a : Bool) : (!a) = xor true a := by cases a <;> rfl

theorem xor_solve {a b c : Bool} (h : xor a b = c) : a = xor b c := by
  revert h; cases a <;> cases b <;> cases c <;> decide

/-- cancels and sorts sums of bits -/
macro "f2" : tactic =>
  `(tactic| simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, xor_cancel, Bool.xor_self, Bool.xor_false, Bool.false_xor])

instance instAGrpBool : AGrp Bool where
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide

instance instAGrpProd {α β : Type} [AGrp α] [AGrp β] : AGrp (α × β) where
  zero := (AGrp.zero, AGrp.zero)
  add a b := (AGrp.add a.1 b.1, AGrp.add a.2 b.2)
  neg a := (AGrp.neg a.1, AGrp.neg a.2)
  add_assoc _ _ _ := Prod.ext (AGrp.add_assoc _ _ _) (AGrp.add_assoc _ _ _)
  add_comm _ _ := Prod.ext (AGrp.add_comm _ _) (AGrp.add_comm _ _)
  zero_add _ := Prod.ext (AGrp.zero_add _) (AGrp.zero_add _)
  neg_add_cancel _ := Prod.ext (AGrp.neg_add_cancel _) (AGrp.neg_add_cancel _)

open AGrp

/-- a character: a map to `Bool` that turns the group law into `xor` -/
def Chr {X : Type} [AGrp X] (f : X → Bool) : Prop := ∀ a b, f (add a b) = xor (f a) (f b)

theorem Chr.zero {X : Type} [AGrp X] {f : X → Bool} (h : Chr f) : f AGrp.zero = false := by
  have e := h AGrp.zero AGrp.zero
  rw [AGrp.zero_add] at e
  revert e; cases f AGrp.zero <;> decide

/-! ## Corollary 4 at one `α` -/

/-- the inputs of `corollary4` at one `α`: the data `D` at the places, the five terms with `λ_q(ξ') = 1` -/
structure C4 (D : Dat) (κ l2 ainf s1 s2 h : Bool) : Prop where
  hyp : Hyp D.U isP isB D.psi0 Pl.d D.T D.inv D.N D.t
  nodup : D.U.Nodup
  mem2 : Pl.two ∈ D.U
  meminf : Pl.inf ∈ D.U
  memq : Pl.q 0 ∈ D.U
  honly : ∀ v ∈ D.U, isQ v = true → v = Pl.q 0
  hn : ∀ v ∈ D.U, isP v = false
  hκ : κ = D.t
  t2 : Phi D.T D.inv Pl.two = l2
  tinf : Phi D.T D.inv Pl.inf = ainf
  tq : Phi D.T D.inv (Pl.q 0) = xor (xor s1 s2) (true && h)

theorem C4.concl {D : Dat} {κ l2 ainf s1 s2 h : Bool} (c : C4 D κ l2 ainf s1 s2 h) :
    κ = five l2 ainf s1 s2 h :=
  corollary4 c.nodup c.hyp c.mem2 c.meminf c.memq c.honly c.hn c.hκ c.t2 c.tinf c.tq rfl

/-! ## The data and the hypotheses -/

structure KDat (X A : Type) [AGrp X] [AGrp A] where
  nm : X → A
  xi2 : A
  xiE : A
  chi : A → Bool
  R2 : X → Bool
  Rs : X → Bool
  s1 : X → Bool
  s2 : X → Bool
  N30 : X → Bool
  N31 : X → Bool
  N32 : X → Bool
  unitQ : X → Bool
  supp : X → Bool
  ok : A → Bool
  P2 : Bool
  q1 : Bool
  q3 : Bool
  h : Bool
  κ : Bool
  dat : X → Dat

namespace KDat
variable {X A : Type} [AGrp X] [AGrp A]

abbrev pNm (K : KDat X A) : Prop := ∀ a b, K.nm (add a b) = add (K.nm a) (K.nm b)
abbrev pDbl (_ : KDat X A) : Prop := ∀ a : A, add a a = zero
abbrev pChi (K : KDat X A) : Prop := Chr K.chi
abbrev pR2 (K : KDat X A) : Prop := Chr K.R2
abbrev pRs (K : KDat X A) : Prop := Chr K.Rs
abbrev pS1 (K : KDat X A) : Prop := Chr K.s1
abbrev pS2 (K : KDat X A) : Prop := Chr K.s2
abbrev pQ (K : KDat X A) : Prop := K.q3 = !K.q1
abbrev pH (K : KDat X A) : Prop := K.h = !K.P2
abbrev pXi2 (K : KDat X A) : Prop := K.chi K.xi2 = K.q1
abbrev pXiE (K : KDat X A) : Prop := K.chi K.xiE = false
abbrev pSym (K : KDat X A) : Prop :=
  ∀ x, K.unitQ x = true → xor (K.s1 x) (K.s2 x) = xor (K.N30 x) (K.N32 x)
abbrev pLeg (K : KDat X A) : Prop :=
  ∀ x, K.unitQ x = true → xor (K.N30 x) (K.N31 x) = K.chi (K.nm x)
abbrev pUnit (K : KDat X A) : Prop := ∀ a b, K.unitQ a = true → K.unitQ b = true → K.unitQ (add a b) = true
abbrev pSupp (K : KDat X A) : Prop := ∀ a b, K.supp a = true → K.supp b = true → K.supp (add a b) = true

/-- Corollary 4 as an identity of bits, at every admissible `α` -/
abbrev pCor4 (K : KDat X A) : Prop :=
  ∀ ξ, K.ok ξ = true → ∀ α, K.supp α = true → K.nm α = ξ →
    K.κ = five (K.R2 α) (K.Rs α) (K.s1 α) (K.s2 α) K.h

def zeta (K : KDat X A) (g : X) : A := add (K.nm g) K.xi2

def Phi (K : KDat X A) (x : X) : Bool := xor (K.R2 x) (xor (K.Rs x) (xor (K.s1 x) (K.s2 x)))

/-- `Γ = [ζ nonsquare at 𝔮₁] + Φ_q(u)` -/
def Gamma (K : KDat X A) (g u : X) : Bool := xor (K.chi (K.zeta g)) (K.Phi u)

/-- the fit of `inert-kappa-2.md` at `g`, with `q ≡ 3 mod 4` as `q3` -/
def fitBits (K : KDat X A) (g : X) : Bool :=
  xor K.P2 (xor K.q3 (xor (K.N31 g) (xor (K.N32 g) (xor (K.Rs g) (K.R2 g)))))

def fit (K : KDat X A) (g : X) : Prop := K.κ = K.fitBits g

end KDat

structure KHyp {X A : Type} [AGrp X] [AGrp A] (K : KDat X A) : Prop where
  nm : K.pNm
  dbl : K.pDbl
  chi : K.pChi
  R2 : K.pR2
  Rs : K.pRs
  s1 : K.pS1
  s2 : K.pS2
  q : K.pQ
  h : K.pH
  xi2 : K.pXi2
  sym : K.pSym
  leg : K.pLeg
  unit : K.pUnit
  supp : K.pSupp
  c4 : ∀ ξ, K.ok ξ = true → ∀ α, K.supp α = true → K.nm α = ξ →
    C4 (K.dat α) K.κ (K.R2 α) (K.Rs α) (K.s1 α) (K.s2 α) K.h

section Core
variable {X A : Type} [AGrp X] [AGrp A] {K : KDat X A}

theorem KHyp.cor4 (H : KHyp K) : K.pCor4 :=
  fun ξ hξ α hα hn => (H.c4 ξ hξ α hα hn).concl

theorem KHyp.nm_zero (H : KHyp K) : K.nm zero = zero := by
  have e := H.nm zero zero
  rw [AGrp.zero_add] at e
  exact (AGrp.add_left_cancel (a := K.nm zero) (by rw [AGrp.add_zero]; exact e)).symm

theorem KHyp.phi_zero (H : KHyp K) : K.Phi zero = false := by
  simp only [KDat.Phi, H.R2.zero, H.Rs.zero, H.s1.zero, H.s2.zero]; rfl

/-- `α = g u` with `N α = ξ'`, `chi ξ' = [q ≡ 1 mod 4]`, `g` a unit at `q`:
`κ = P₂ + [q ≡ 3 mod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g) + chi(N u) + Φ_q(u)` -/
theorem core (H : KHyp K) (g u : X) {ξ : A} (hg : K.unitQ g = true) (hok : K.ok ξ = true)
    (hs : K.supp (add g u) = true) (hn : K.nm (add g u) = ξ) (hχ : K.chi ξ = K.q1) :
    K.κ = xor K.P2 (xor K.q3 (xor (K.N31 g) (xor (K.N32 g) (xor (K.Rs g) (xor (K.R2 g)
      (xor (K.chi (K.nm u)) (K.Phi u))))))) := by
  have e := H.cor4 ξ hok (add g u) hs hn
  have e1 := H.sym g hg
  have e2 := H.leg g hg
  have e3 : K.chi (K.nm g) = xor K.q1 (K.chi (K.nm u)) := by
    rw [← hχ, ← hn, H.nm, H.chi]
    cases K.chi (K.nm g) <;> cases K.chi (K.nm u) <;> rfl
  have hq := H.q
  have hh := H.h
  have e4 : K.N30 g = xor (K.N31 g) (K.chi (K.nm g)) := by
    revert e2; cases K.N30 g <;> cases K.N31 g <;> cases K.chi (K.nm g) <;> decide
  have e5 : K.s1 g = xor (K.s2 g) (xor (K.N30 g) (K.N32 g)) := by
    revert e1; cases K.s1 g <;> cases K.s2 g <;> cases K.N30 g <;> cases K.N32 g <;> decide
  unfold KDat.Phi
  rw [e, H.R2, H.Rs, H.s1, H.s2, e5, e4, e3, hq, hh]
  simp only [five, not_eq_xor]
  f2

end Core

section Theorems
variable {X A : Type} [AGrp X] [AGrp A] {K : KDat X A}

theorem add_cancel_left' (H : KHyp K) (a b : A) : add a (add a b) = b := by
  rw [← AGrp.add_assoc, H.dbl, AGrp.zero_add]

theorem KHyp.chi_zero (H : KHyp K) : K.chi (K.nm zero) = false := by
  rw [H.nm_zero]; exact H.chi.zero

/-- Theorem 1, part 1: `α = g u` is admissible for `ξ''` -/
theorem theorem1_adm (H : KHyp K) (g u : X) (hs : K.supp g = true) (hus : K.supp u = true)
    (hu : K.nm u = K.zeta g) : K.supp (add g u) = true ∧ K.nm (add g u) = K.xi2 := by
  refine ⟨H.supp g u hs hus, ?_⟩
  rw [H.nm, hu]
  exact add_cancel_left' H _ _

/-- **Theorem 1, part 2**: `κ = P₂ + [q ≡ 3 mod 4] + N_{3@1}(g) + N_{3@2}(g) + R_s(g) + R_2(g) + Γ`, with
`Γ = [ζ nonsquare at 𝔮₁] + Φ_q(u)` -/
theorem theorem1 (H : KHyp K) (g u : X) (hg : K.unitQ g = true) (hok : K.ok K.xi2 = true)
    (hs : K.supp g = true) (hus : K.supp u = true) (hu : K.nm u = K.zeta g) :
    K.κ = xor K.P2 (xor K.q3 (xor (K.N31 g) (xor (K.N32 g) (xor (K.Rs g) (xor (K.R2 g) (K.Gamma g u)))))) := by
  obtain ⟨h1, h2⟩ := theorem1_adm H g u hs hus hu
  have := core H g u hg hok h1 h2 H.xi2
  rw [this, hu]
  rfl

/-- `u = 0` in `core`: `κ` is the fit at `g` when `N g = ξ'` and `chi ξ' = [q ≡ 1 mod 4]` -/
theorem fit_of_adm (H : KHyp K) (g : X) {ξ : A} (hg : K.unitQ g = true) (hok : K.ok ξ = true)
    (hs : K.supp g = true) (hn : K.nm g = ξ) (hχ : K.chi ξ = K.q1) : K.fit g := by
  have e := core H g zero hg hok (by rw [AGrp.add_zero]; exact hs) (by rw [AGrp.add_zero]; exact hn) hχ
  rw [H.chi_zero, H.phi_zero] at e
  unfold KDat.fit KDat.fitBits
  rw [e]
  f2

theorem nm_eq_zeta_add (H : KHyp K) (g : X) : K.nm g = add (K.zeta g) K.xi2 := by
  unfold KDat.zeta
  rw [AGrp.add_assoc, H.dbl, AGrp.add_zero]

/-- **Theorem 1, part 3**: if `ζ = 0` then `g` is admissible, `u = 0` serves and the fit holds at `g` -/
theorem theorem1_zero (H : KHyp K) (g : X) (hg : K.unitQ g = true) (hok : K.ok K.xi2 = true)
    (hs : K.supp g = true) (hz : K.zeta g = zero) : K.nm g = K.xi2 ∧ K.fit g := by
  have hn : K.nm g = K.xi2 := by rw [nm_eq_zeta_add H, hz, AGrp.zero_add]
  exact ⟨hn, fit_of_adm H g hg hok hs hn H.xi2⟩

/-- part 3, for `g' = g u` in place of `g`: `ζ(g') = 0` -/
theorem theorem1_gu (H : KHyp K) (g u : X) (hg : K.unitQ g = true) (hu : K.unitQ u = true)
    (hok : K.ok K.xi2 = true) (hs : K.supp g = true) (hus : K.supp u = true) (hnu : K.nm u = K.zeta g) :
    K.nm (add g u) = K.xi2 ∧ K.fit (add g u) := by
  obtain ⟨h1, h2⟩ := theorem1_adm H g u hs hus hnu
  exact ⟨h2, fit_of_adm H (add g u) (H.unit g u hg hu) hok h1 h2 H.xi2⟩

/-- **Proposition 2**: `ζ ∈ {0, ξ_E}` with `chi ξ_E = 0`: `g` is admissible for `ξ'' + ζ` and the fit holds at `g` -/
theorem prop2 (H : KHyp K) (g : X) (hg : K.unitQ g = true) (hs : K.supp g = true)
    (hz : K.zeta g = zero ∨ K.zeta g = K.xiE) (hok : K.ok (add (K.zeta g) K.xi2) = true)
    (hxE : K.pXiE) : K.nm g = add (K.zeta g) K.xi2 ∧ K.fit g := by
  have hn := nm_eq_zeta_add H g
  refine ⟨hn, fit_of_adm H g hg hok hs hn ?_⟩
  rw [H.chi, H.xi2]
  rcases hz with hz | hz <;> rw [hz]
  · rw [H.chi.zero]; exact Bool.false_xor _
  · rw [hxE]; exact Bool.false_xor _

end Theorems

/-! ## A model, and the mutants -/

section Model

abbrev B2 := Bool × Bool

/-- the places at `α` with bits `r2 = R₂(α)`, `rs = R_s(α)`, `a, b` the two symbols and `h`: the invariants add to 0 at the
four places and `T_d = inv_d` -/
def invM (rs a b h : Bool) : Pl → Bool
  | .inf => rs
  | .q _ => xor (xor a b) h
  | .d => xor rs (xor (xor a b) h)
  | _ => false

def TM (r2 rs a b h : Bool) : Pl → Bool
  | .two => r2
  | .d => xor rs (xor (xor a b) h)
  | _ => false

def mdat (r2 rs a b h : Bool) : Dat :=
  ⟨U1, isP, isB, psi1, TM r2 rs a b h, invM rs a b h, fun _ => false, ssum U1 (TM r2 rs a b h)⟩

theorem mdat_c4 (r2 rs a b h : Bool) : C4 (mdat r2 rs a b h) (five r2 rs a b h) r2 rs a b h := by
  cases r2 <;> cases rs <;> cases a <;> cases b <;> cases h <;>
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `X = A = (ℤ/2)²`, `N(x, y) = (y, x)`, `ξ'' = (1, 0)`, `ξ_E = (0, 1)`, `chi = ` first coordinate, `q ≡ 1 mod 4`, `P₂ = 1`;
`g = (1, 0)`, `u = (1, 1)`, `α = g u = (0, 1)` is the one admissible class -/
def model : KDat B2 B2 where
  nm := fun p => (p.2, p.1)
  xi2 := (true, false)
  xiE := (false, true)
  chi := fun p => p.1
  R2 := fun p => p.1
  Rs := fun p => p.2
  s1 := fun p => p.1
  s2 := fun p => p.1
  N30 := fun p => p.1
  N31 := fun p => xor p.1 p.2
  N32 := fun p => p.1
  unitQ := fun _ => true
  supp := fun _ => true
  ok := fun a => decide (a = (true, false))
  P2 := true
  q1 := true
  q3 := false
  h := false
  κ := true
  dat := fun p => mdat p.1 p.2 p.1 p.1 false

theorem model_c4 : ∀ ξ, model.ok ξ = true → ∀ α, model.supp α = true → model.nm α = ξ →
    C4 (model.dat α) model.κ (model.R2 α) (model.Rs α) (model.s1 α) (model.s2 α) model.h := by
  intro ξ hξ α _ hn
  have hξ' : ξ = (true, false) := by simpa [model] using hξ
  subst hξ'
  obtain ⟨a, b⟩ := α
  have hb : b = true := by simpa [model] using congrArg Prod.fst hn
  have ha : a = false := by simpa [model] using congrArg Prod.snd hn
  subst hb ha
  exact mdat_c4 false true false false false

/-- **the hypotheses hold together** -/
theorem model_hyp : KHyp model where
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
  c4 := model_c4

/-- Theorem 1 on `model`, with `g = (1, 0)`, `u = (1, 1)`, `ζ = (1, 1) = N u`, and `Γ = 1` -/
theorem model_theorem1 :
    model.κ = xor model.P2 (xor model.q3 (xor (model.N31 (true, false)) (xor (model.N32 (true, false))
      (xor (model.Rs (true, false)) (xor (model.R2 (true, false)) (model.Gamma (true, false) (true, true))))))) :=
  theorem1 model_hyp (true, false) (true, true) rfl (by decide) rfl rfl (by decide)

theorem model_gamma : model.Gamma (true, false) (true, true) = true := by decide

/-- every term of the fit is 1 at `g` except `R_s`, and `κ = 1` -/
theorem model_terms : model.P2 = true ∧ model.N31 (true, false) = true ∧ model.N32 (true, false) = true ∧
    model.R2 (true, false) = true ∧ model.κ = true := by decide

/-- `model` with the classes `ξ''` and `ξ_E ξ''` both admissible, `s₂ = 0`: `ζ = ξ_E` at `g = (1, 1)` -/
def model2 : KDat B2 B2 :=
  { model with
    s2 := fun _ => false
    N32 := fun _ => false
    ok := fun a => decide (a = (true, false) ∨ a = (true, true))
    dat := fun p => mdat p.1 p.2 p.1 false false }

theorem model2_c4 : ∀ ξ, model2.ok ξ = true → ∀ α, model2.supp α = true → model2.nm α = ξ →
    C4 (model2.dat α) model2.κ (model2.R2 α) (model2.Rs α) (model2.s1 α) (model2.s2 α) model2.h := by
  intro ξ hξ α _ hn
  have hξ' : ξ = (true, false) ∨ ξ = (true, true) := by simpa [model2, model] using hξ
  obtain ⟨a, b⟩ := α
  have hb : b = true := by rcases hξ' with rfl | rfl <;> simpa [model2, model] using congrArg Prod.fst hn
  subst hb
  cases a
  · exact mdat_c4 false true false false false
  · exact mdat_c4 true true true false false

theorem model2_hyp : KHyp model2 where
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
  c4 := model2_c4

/-- Proposition 2 on `model2`: `g = (1, 1)`, `ζ = ξ_E`, admissible for `ξ_E ξ''` -/
theorem model2_prop2 : model2.nm (true, true) = add (model2.zeta (true, true)) model2.xi2 ∧ model2.fit (true, true) :=
  prop2 model2_hyp (true, true) rfl rfl (Or.inr (by decide)) (by decide) (by decide)

theorem model2_zeta : model2.zeta (true, true) = model2.xiE ∧ model2.xiE ≠ zero := by decide

/-- the Legendre relation `N_{3@0} + N_{3@1} = chi(N g)` fails -/
def mutLeg : KDat B2 B2 := { model with N31 := fun p => !(xor p.1 p.2) }

theorem mutant_leg : ¬ mutLeg.pLeg ∧ mutLeg.pXi2 ∧ mutLeg.pCor4 ∧
    ¬ (mutLeg.κ = xor mutLeg.P2 (xor mutLeg.q3 (xor (mutLeg.N31 (true, false)) (xor (mutLeg.N32 (true, false))
      (xor (mutLeg.Rs (true, false)) (xor (mutLeg.R2 (true, false)) (mutLeg.Gamma (true, false) (true, true)))))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [KDat.pLeg, Prod.forall]; decide
  · decide
  · simp only [KDat.pCor4, Prod.forall]; decide
  · decide

/-- `chi ξ'' ≠ [q ≡ 1 mod 4]` -/
def mutXi : KDat B2 B2 := { model with q1 := false, q3 := true }

theorem mutant_xi : ¬ mutXi.pXi2 ∧ mutXi.pQ ∧ mutXi.pLeg ∧ mutXi.pCor4 ∧
    ¬ (mutXi.κ = xor mutXi.P2 (xor mutXi.q3 (xor (mutXi.N31 (true, false)) (xor (mutXi.N32 (true, false))
      (xor (mutXi.Rs (true, false)) (xor (mutXi.R2 (true, false)) (mutXi.Gamma (true, false) (true, true)))))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · simp only [KDat.pLeg, Prod.forall]; decide
  · simp only [KDat.pCor4, Prod.forall]; decide
  · decide

/-- `[H ∉ 2E(𝔽_q)] = P₂` in place of `1 + P₂` -/
def mutH : KDat B2 B2 := { model with P2 := false }

theorem mutant_h : ¬ mutH.pH ∧ mutH.pXi2 ∧ mutH.pCor4 ∧
    ¬ (mutH.κ = xor mutH.P2 (xor mutH.q3 (xor (mutH.N31 (true, false)) (xor (mutH.N32 (true, false))
      (xor (mutH.Rs (true, false)) (xor (mutH.R2 (true, false)) (mutH.Gamma (true, false) (true, true)))))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · simp only [KDat.pCor4, Prod.forall]; decide
  · decide

/-- `R₂` is not a character -/
def mutChar : KDat B2 B2 := { model with R2 := fun p => xor p.1 (p.1 && p.2) }

theorem mutant_char : ¬ mutChar.pR2 ∧ mutChar.pLeg ∧ mutChar.pSym ∧ mutChar.pCor4 ∧
    ¬ (mutChar.κ = xor mutChar.P2 (xor mutChar.q3 (xor (mutChar.N31 (true, false)) (xor (mutChar.N32 (true, false))
      (xor (mutChar.Rs (true, false)) (xor (mutChar.R2 (true, false)) (mutChar.Gamma (true, false) (true, true)))))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [KDat.pR2, Chr, Prod.forall]; decide
  · simp only [KDat.pLeg, Prod.forall]; decide
  · simp only [KDat.pSym, Prod.forall]; decide
  · simp only [KDat.pCor4, Prod.forall]; decide
  · decide

/-- Corollary 4 fails: `κ = 0` -/
def mutCor : KDat B2 B2 := { model with κ := false }

theorem mutant_cor4 : ¬ mutCor.pCor4 ∧ mutCor.pLeg ∧ mutCor.pXi2 ∧
    ¬ (mutCor.κ = xor mutCor.P2 (xor mutCor.q3 (xor (mutCor.N31 (true, false)) (xor (mutCor.N32 (true, false))
      (xor (mutCor.Rs (true, false)) (xor (mutCor.R2 (true, false)) (mutCor.Gamma (true, false) (true, true)))))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [KDat.pCor4, Prod.forall]; decide
  · simp only [KDat.pLeg, Prod.forall]; decide
  · decide
  · decide

end Model

end ThetaLaws.Ternary.InertKappaFormula

#print axioms ThetaLaws.Ternary.InertKappaFormula.xor_cancel
#print axioms ThetaLaws.Ternary.InertKappaFormula.not_eq_xor
#print axioms ThetaLaws.Ternary.InertKappaFormula.xor_solve
#print axioms ThetaLaws.Ternary.InertKappaFormula.Chr
#print axioms ThetaLaws.Ternary.InertKappaFormula.Chr.zero
#print axioms ThetaLaws.Ternary.InertKappaFormula.C4.concl
#print axioms ThetaLaws.Ternary.InertKappaFormula.KDat.zeta
#print axioms ThetaLaws.Ternary.InertKappaFormula.KDat.Phi
#print axioms ThetaLaws.Ternary.InertKappaFormula.KDat.Gamma
#print axioms ThetaLaws.Ternary.InertKappaFormula.KDat.fitBits
#print axioms ThetaLaws.Ternary.InertKappaFormula.KDat.fit
#print axioms ThetaLaws.Ternary.InertKappaFormula.KHyp.cor4
#print axioms ThetaLaws.Ternary.InertKappaFormula.KHyp.nm_zero
#print axioms ThetaLaws.Ternary.InertKappaFormula.KHyp.phi_zero
#print axioms ThetaLaws.Ternary.InertKappaFormula.core
#print axioms ThetaLaws.Ternary.InertKappaFormula.add_cancel_left'
#print axioms ThetaLaws.Ternary.InertKappaFormula.KHyp.chi_zero
#print axioms ThetaLaws.Ternary.InertKappaFormula.theorem1_adm
#print axioms ThetaLaws.Ternary.InertKappaFormula.theorem1
#print axioms ThetaLaws.Ternary.InertKappaFormula.fit_of_adm
#print axioms ThetaLaws.Ternary.InertKappaFormula.nm_eq_zeta_add
#print axioms ThetaLaws.Ternary.InertKappaFormula.theorem1_zero
#print axioms ThetaLaws.Ternary.InertKappaFormula.theorem1_gu
#print axioms ThetaLaws.Ternary.InertKappaFormula.prop2
#print axioms ThetaLaws.Ternary.InertKappaFormula.invM
#print axioms ThetaLaws.Ternary.InertKappaFormula.TM
#print axioms ThetaLaws.Ternary.InertKappaFormula.mdat
#print axioms ThetaLaws.Ternary.InertKappaFormula.mdat_c4
#print axioms ThetaLaws.Ternary.InertKappaFormula.model
#print axioms ThetaLaws.Ternary.InertKappaFormula.model_c4
#print axioms ThetaLaws.Ternary.InertKappaFormula.model_hyp
#print axioms ThetaLaws.Ternary.InertKappaFormula.model_theorem1
#print axioms ThetaLaws.Ternary.InertKappaFormula.model_gamma
#print axioms ThetaLaws.Ternary.InertKappaFormula.model_terms
#print axioms ThetaLaws.Ternary.InertKappaFormula.model2
#print axioms ThetaLaws.Ternary.InertKappaFormula.model2_c4
#print axioms ThetaLaws.Ternary.InertKappaFormula.model2_hyp
#print axioms ThetaLaws.Ternary.InertKappaFormula.model2_prop2
#print axioms ThetaLaws.Ternary.InertKappaFormula.model2_zeta
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutLeg
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutant_leg
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutXi
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutant_xi
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutH
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutant_h
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutChar
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutant_char
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutCor
#print axioms ThetaLaws.Ternary.InertKappaFormula.mutant_cor4
