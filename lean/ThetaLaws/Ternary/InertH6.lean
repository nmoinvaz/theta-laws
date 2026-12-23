/-!
# H6: the Hilbert symbols of Selmer classes

`proofs/inert-h6.md`, Step 3, and part 2 of the Theorem. The local facts of Step 3 are hypotheses; this file derives from
them the symbols of two classes of `G_T` at every place.

A place `w` of `L` carries a `Loc`: the group `L_w^×/L_w^{×2}` written additively, the class `mone` of `-1`, and a
Hilbert symbol `h` with values in `𝔽₂` (`true` is `-1`) that is bimultiplicative with `h x x = h x mone`. A class `ξ` of
`G` has the component `comp w ξ`, which is `0` or `lam w` according to `ind v ξ`, `v = vof w`: the image of the local
points at `v` has order at most 2.

* `Data.sym_eq`: the symbol of `ξ, ξ'` at `w` is `ind v ξ ∧ ind v ξ' ∧ h (λ_w, λ_w)`.
* `Hyp`: the values of Step 3 by the kind of place. At `∞` the image is 0. At the places over `T`, `2` and the places over
  `d`: `(λ, -1)_w = 1` at both places over `q ∈ T`; `(λ_2, λ_2)_{w_2} = 1` and `(λ_d, λ_d)_{w_a} = -1`, named hypotheses
  that are script values; `(λ, -1)_{w_b} = -1`, so `(λ, λ)_{w_b} = -1` by `h x x = h x (-1)`.
* `part2`: **the symbol of `ξ, ξ'` at `w` is `-1` exactly where `w` is `w_a` or `w_b` and `ν ξ = ν ξ' = 1`**, with
  `ν ξ = ind d ξ`.
* `alpha_iff`: with part 1 as a hypothesis (`α` exists exactly where every symbol is 1), `α` exists exactly where
  `ν ξ ν ξ' = 0`.
* `comp_zero_iff`: at `w_a` and `w_b`, `ξ` is trivial exactly where `ν ξ = 0`, since `λ ≠ 0` there.
* `mdl`: a model of every hypothesis, with `Bool` classes.

Not proved: part 1 (Poitou–Tate and the class group), the values of the symbols themselves, and that `ν ξ` is the parity
of the valuation of `ξ` at `w_b`. The planes are in `InertH6Planes.lean`. The `mutant_*` theorems change one hypothesis of
`mdl` and the conclusion of `part2` fails: a symbol `-1` at 2, at `∞`, or a symbol 1 at `w_a` or at `w_b`.
-/

namespace ThetaLaws.Ternary.InertH6

/-- the classes of `L_w^×` mod squares with a Hilbert symbol -/
structure Loc where
  K : Type
  zero : K
  add : K → K → K
  mone : K
  h : K → K → Bool
  add_zero : ∀ a, add a zero = a
  h_add_left : ∀ a b c, h (add a b) c = xor (h a c) (h b c)
  h_add_right : ∀ a b c, h a (add b c) = xor (h a b) (h a c)
  h_self : ∀ x, h x x = h x mone

theorem Loc.h_zero_left (L : Loc) (c : L.K) : L.h L.zero c = false := by
  have := L.h_add_left L.zero L.zero c
  rw [L.add_zero] at this
  cases hh : L.h L.zero c <;> simp_all

theorem Loc.h_zero_right (L : Loc) (c : L.K) : L.h c L.zero = false := by
  have := L.h_add_right c L.zero L.zero
  rw [L.add_zero] at this
  cases hh : L.h c L.zero <;> simp_all

/-- the places of `L`, by what Step 3 says about them: over `∞`, over 2, `w_a` and `w_b` over `d`, and the places of
degree 1 and 2 over a prime of `T` -/
inductive Kind
  | inf | two | da | db | qa | qb
  deriving DecidableEq

structure Data (W V G : Type) where
  loc : W → Loc
  vof : W → V
  kind : W → Kind
  dv : V
  ind : V → G → Bool
  lam : (w : W) → (loc w).K

namespace Data

variable {W V G : Type} (D : Data W V G)

/-- the component of `ξ` at `w` -/
def comp (w : W) (ξ : G) : (D.loc w).K := if D.ind (D.vof w) ξ = true then D.lam w else (D.loc w).zero

/-- the Hilbert symbol of `ξ, ξ'` at `w`, `true` for `-1` -/
def sym (w : W) (ξ ξ' : G) : Bool := (D.loc w).h (D.comp w ξ) (D.comp w ξ')

/-- `ν ξ = 1` where `ξ` is nonzero at `d` -/
def nu (ξ : G) : Bool := D.ind D.dv ξ

theorem sym_eq (w : W) (ξ ξ' : G) :
    D.sym w ξ ξ' = (D.ind (D.vof w) ξ && D.ind (D.vof w) ξ' && (D.loc w).h (D.lam w) (D.lam w)) := by
  unfold sym comp
  cases a : D.ind (D.vof w) ξ <;> cases b : D.ind (D.vof w) ξ' <;>
    simp [Loc.h_zero_left, Loc.h_zero_right]

end Data

/-- the local facts of Step 3 -/
structure Hyp {W V G : Type} (D : Data W V G) : Prop where
  inf : ∀ w, D.kind w = .inf → ∀ ξ, D.ind (D.vof w) ξ = false
  two : ∀ w, D.kind w = .two → (D.loc w).h (D.lam w) (D.lam w) = false
  qa : ∀ w, D.kind w = .qa → (D.loc w).h (D.lam w) (D.loc w).mone = false
  qb : ∀ w, D.kind w = .qb → (D.loc w).h (D.lam w) (D.loc w).mone = false
  da : ∀ w, D.kind w = .da → D.vof w = D.dv ∧ (D.loc w).h (D.lam w) (D.lam w) = true
  db : ∀ w, D.kind w = .db → D.vof w = D.dv ∧ (D.loc w).h (D.lam w) (D.loc w).mone = true

variable {W V G : Type} {D : Data W V G}

/-- **part 2**: the symbol is `-1` exactly at `w_a`, `w_b` and when `ν ξ = ν ξ' = 1` -/
theorem part2 (H : Hyp D) (w : W) (ξ ξ' : G) :
    D.sym w ξ ξ' = true ↔ ((D.kind w = .da ∨ D.kind w = .db) ∧ D.nu ξ = true ∧ D.nu ξ' = true) := by
  rw [Data.sym_eq]
  cases hk : D.kind w with
  | inf => simp [H.inf w hk ξ]
  | two => simp [H.two w hk]
  | qa => simp [(D.loc w).h_self, H.qa w hk]
  | qb => simp [(D.loc w).h_self, H.qb w hk]
  | da => obtain ⟨hv, hs⟩ := H.da w hk; simp [hv, hs, Data.nu]
  | db => obtain ⟨hv, hs⟩ := H.db w hk; simp [hv, (D.loc w).h_self, hs, Data.nu]

/-- **`α` exists exactly where `ν ξ ν ξ' = 0`**, given part 1 and a place `w_b` -/
theorem alpha_iff (H : Hyp D) {Alpha : G → G → Prop} (part1 : ∀ ξ ξ', Alpha ξ ξ' ↔ ∀ w, D.sym w ξ ξ' = false)
    (hb : ∃ w, D.kind w = .db) (ξ ξ' : G) : Alpha ξ ξ' ↔ ¬ (D.nu ξ = true ∧ D.nu ξ' = true) := by
  rw [part1]
  constructor
  · rintro h ⟨n1, n2⟩
    obtain ⟨w, hw⟩ := hb
    have := (part2 H w ξ ξ').mpr ⟨Or.inr hw, n1, n2⟩
    rw [h w] at this
    exact absurd this (by decide)
  · intro hn w
    cases hs : D.sym w ξ ξ'
    · rfl
    · exact absurd (((part2 H w ξ ξ').mp hs).2) hn

/-- at `w_a` and `w_b` the component is trivial exactly where `ν ξ = 0` -/
theorem comp_zero_iff (H : Hyp D) {w : W} (hw : D.kind w = .da ∨ D.kind w = .db) (ξ : G) :
    D.comp w ξ = (D.loc w).zero ↔ D.nu ξ = false := by
  have hv : D.vof w = D.dv ∧ (D.lam w ≠ (D.loc w).zero) := by
    rcases hw with hk | hk
    · obtain ⟨hv, hs⟩ := H.da w hk
      refine ⟨hv, fun h0 => ?_⟩
      rw [h0, (D.loc w).h_zero_left] at hs
      exact absurd hs (by decide)
    · obtain ⟨hv, hs⟩ := H.db w hk
      refine ⟨hv, fun h0 => ?_⟩
      rw [h0, (D.loc w).h_zero_left] at hs
      exact absurd hs (by decide)
  unfold Data.comp Data.nu
  rw [hv.1]
  cases h : D.ind D.dv ξ
  · simp
  · simp [hv.2]

/-! ## A model of the hypotheses -/

/-- the classes `𝔽₂`, the symbol `c ∧ x ∧ y`, and `-1` the nonzero class -/
def locAnd (c : Bool) : Loc where
  K := Bool
  zero := false
  add := xor
  mone := true
  h := fun x y => c && x && y
  add_zero := by decide
  h_add_left := by decide +revert
  h_add_right := by decide +revert
  h_self := by decide +revert

/-- one place of each kind; `G = 𝔽₂²`; `ind d ξ = ξ₁`, `ind 2 ξ = ξ₂`, `ind ∞ ξ = ci ∧ ξ₂`, the symbol `c ∧ x ∧ y` at
2, `w_a`, `w_b` and `∞` with `c` the parameter of the place, and trivial at the places over `T` -/
def mdl (c2 ca cb ci : Bool) : Data Kind Kind (Bool × Bool) where
  loc := fun k => match k with
    | .inf => locAnd ci
    | .two => locAnd c2
    | .da => locAnd ca
    | .db => locAnd cb
    | .qa => locAnd false
    | .qb => locAnd false
  vof := fun k => match k with
    | .db => .da
    | k => k
  kind := fun k => k
  dv := .da
  ind := fun v ξ => match v with
    | .da => ξ.1
    | .two => ξ.2
    | .inf => ci && ξ.2
    | _ => false
  lam := fun k => match k with
    | .inf => true
    | .two => true
    | .da => true
    | .db => true
    | .qa => true
    | .qb => true

/-- **the hypotheses hold together** -/
theorem mdl_hyp : Hyp (mdl false true true false) where
  inf := by intro w hw ξ; subst hw; rfl
  two := by intro w hw; subst hw; rfl
  qa := by intro w hw; subst hw; rfl
  qb := by intro w hw; subst hw; rfl
  da := by intro w hw; subst hw; exact ⟨rfl, rfl⟩
  db := by intro w hw; subst hw; exact ⟨rfl, rfl⟩

/-- the conclusion of `part2` -/
def Concl (D : Data W V G) : Prop :=
  ∀ w ξ ξ', D.sym w ξ ξ' = true ↔ ((D.kind w = .da ∨ D.kind w = .db) ∧ D.nu ξ = true ∧ D.nu ξ' = true)

theorem mdl_concl : Concl (mdl false true true false) := part2 mdl_hyp

/-- `α` exists in the model exactly where `ν ξ ν ξ' = 0` -/
theorem mdl_alpha : ∀ ξ ξ' : Bool × Bool,
    (∀ w, (mdl false true true false).sym w ξ ξ' = false) ↔ ¬ ((mdl false true true false).nu ξ = true ∧
      (mdl false true true false).nu ξ' = true) :=
  alpha_iff mdl_hyp (fun _ _ => Iff.rfl) ⟨.db, rfl⟩

/-- a symbol `-1` at 2 for `λ_2`: the conclusion fails, so `(λ_2, λ_2)_{w_2} = 1` is needed -/
theorem mutant_two : ¬ Concl (mdl true true true false) := fun h =>
  absurd ((h .two (true, true) (true, true)).mp (by decide)) (by decide)

/-- a symbol 1 at `w_a` for `λ_d`: the conclusion fails -/
theorem mutant_wa : ¬ Concl (mdl false false true false) := fun h =>
  absurd ((h .da (true, true) (true, true)).mpr (by decide)) (by decide)

/-- a symbol 1 at `w_b` for `λ_d`: the conclusion fails -/
theorem mutant_wb : ¬ Concl (mdl false true false false) := fun h =>
  absurd ((h .db (true, true) (true, true)).mpr (by decide)) (by decide)

/-- a nonzero image at `∞` with symbol `-1`: the conclusion fails -/
theorem mutant_inf : ¬ Concl (mdl false true true true) := fun h =>
  absurd ((h .inf (true, true) (true, true)).mp (by decide)) (by decide)

end ThetaLaws.Ternary.InertH6

#print axioms ThetaLaws.Ternary.InertH6.part2
#print axioms ThetaLaws.Ternary.InertH6.alpha_iff
#print axioms ThetaLaws.Ternary.InertH6.comp_zero_iff
#print axioms ThetaLaws.Ternary.InertH6.mdl_hyp
#print axioms ThetaLaws.Ternary.InertH6.mdl_alpha
#print axioms ThetaLaws.Ternary.InertH6.mutant_two
#print axioms ThetaLaws.Ternary.InertH6.mutant_wa
#print axioms ThetaLaws.Ternary.InertH6.mutant_wb
#print axioms ThetaLaws.Ternary.InertH6.mutant_inf
