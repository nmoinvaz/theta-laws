import ThetaLaws.Ternary.InertBaseTerm

/-!
# The square-class groups of `L(√δ)` and `L`, and Hilbert 90 on them

`proofs/inert-base-3.md`, proof of Proposition 7. For a field `L` of core Lean and a nonsquare `δ ∈ L`, `ClF L δ hδ` is
`F^×/F^{×2}` for `F = L(√δ)` (pairs `a + b√δ`) and `ClL L` is `L^×/L^{×2}`, each the quotient of the nonzero elements by
`x ≈ y ⇔ ∃ a b ≠ 0, x a² = y b²`. Both are `AGrp` of `InertBaseHalves.lean` (the group law is the product, the inverse is
the identity as every class has order at most 2), `jC : ClL → ClF` is `l ↦ (l, 0)` and `nC : ClF → ClL` is
`N_{F/L}`.

`h90_cl`: if `nC x = 0` then `x = jC l` for some class `l`. It is `InertBaseTerm.h90_class` applied to the quotient maps
`cl : F^× → ClF` and `clL : L^× → ClL`: they are multiplicative and kill squares by the definition of `≈`, `cl (l, 0) =
jC (clL l)` and `nC ∘ cl = clL ∘ N` by the definition of `jC` and `nC`, and `clL l = 0` only at squares by `Quotient.exact`.
The input is `hilbert90` and `sq_class` of `InertBaseHilb.lean` (`h90_class`). This is the `h90` field of `PHyp` in
`InertBaseTerm.lean` at the full square-class groups, not those of `S`-units.

See `docs/lean-ternary-2.md`.
-/

namespace ThetaLaws.Ternary.InertBaseClass

open ThetaLaws.Ternary.InertBaseHilb ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertBaseTerm
open AGrp Lean.Grind

section Groups

variable {L : Type} [Field L] (δ : L) (hδ : ∀ t : L, t * t ≠ δ)

/-- nonzero elements of `L(√δ)` -/
abbrev FU (L : Type) [Field L] := {x : L × L // x ≠ (0, 0)}

/-- nonzero elements of `L` -/
abbrev LU (L : Type) [Field L] := {x : L // x ≠ 0}

theorem fm_comm (x y : L × L) : fm δ x y = fm δ y x := by simp only [fm]; ext <;> simp <;> grind

theorem fm_assoc (x y z : L × L) : fm δ (fm δ x y) z = fm δ x (fm δ y z) := by
  simp only [fm]; ext <;> simp <;> grind

theorem fm_one (x : L × L) : fm δ (1, 0) x = x := by simp only [fm]; ext <;> simp <;> grind

theorem one_ne : ((1 : L), (0 : L)) ≠ (0, 0) := fun h => Field.zero_ne_one (by simpa using (congrArg Prod.fst h).symm)

/-- `x ≈ y` iff `x a² = y b²` for some `a, b ≠ 0` -/
def relF (x y : FU L) : Prop :=
  ∃ a b : L × L, a ≠ (0, 0) ∧ b ≠ (0, 0) ∧ fm δ x.1 (fm δ a a) = fm δ y.1 (fm δ b b)

def relL (x y : LU L) : Prop := ∃ a b : L, a ≠ 0 ∧ b ≠ 0 ∧ x.1 * (a * a) = y.1 * (b * b)

def setoidF : Setoid (FU L) where
  r := relF δ
  iseqv := {
    refl := fun x => ⟨(1, 0), (1, 0), one_ne, one_ne, rfl⟩
    symm := fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h.symm⟩
    trans := fun {x y z} ⟨a, b, ha, hb, h1⟩ ⟨c, d, hc, hd, h2⟩ =>
      ⟨fm δ a c, fm δ d b, fm_ne_zero hδ ha hc, fm_ne_zero hδ hd hb, by
        have e1 : fm δ x.1 (fm δ (fm δ a c) (fm δ a c)) = fm δ (fm δ x.1 (fm δ a a)) (fm δ c c) := by
          simp only [fm]; ext <;> simp <;> grind
        have e2 : fm δ z.1 (fm δ (fm δ d b) (fm δ d b)) = fm δ (fm δ z.1 (fm δ d d)) (fm δ b b) := by
          simp only [fm]; ext <;> simp <;> grind
        have e3 : fm δ y.1 (fm δ c c) = fm δ z.1 (fm δ d d) := h2
        rw [e1, e2, h1, ← e3]
        simp only [fm]; ext <;> simp <;> grind⟩ }

def setoidL : Setoid (LU L) where
  r := relL
  iseqv := {
    refl := fun x => ⟨1, 1, (Ne.symm Field.zero_ne_one), (Ne.symm Field.zero_ne_one), rfl⟩
    symm := fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h.symm⟩
    trans := fun {x y z} ⟨a, b, ha, hb, h1⟩ ⟨c, d, hc, hd, h2⟩ =>
      ⟨a * c, d * b, mul_ne_zero' ha hc, mul_ne_zero' hd hb, by
        have : x.1 * (a * c * (a * c)) = z.1 * (d * b * (d * b)) := by
          calc x.1 * (a * c * (a * c)) = x.1 * (a * a) * (c * c) := by grind
            _ = y.1 * (b * b) * (c * c) := by rw [h1]
            _ = y.1 * (c * c) * (b * b) := by grind
            _ = z.1 * (d * d) * (b * b) := by rw [h2]
            _ = z.1 * (d * b * (d * b)) := by grind
        exact this⟩ }
where
  mul_ne_zero' {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
    have := Field.mul_inv_cancel ha
    have := Field.mul_inv_cancel hb
    grind

end Groups

section Classes

variable {L : Type} [Field L] (δ : L) (hδ : ∀ t : L, t * t ≠ δ)

/-- `F^×/F^{×2}` for `F = L(√δ)` -/
abbrev ClF (L : Type) [Field L] (δ : L) (hδ : ∀ t : L, t * t ≠ δ) : Type := Quotient (setoidF δ hδ)

/-- `L^×/L^{×2}` -/
abbrev ClL (L : Type) [Field L] : Type := Quotient (setoidL (L := L))

open Classical in
noncomputable def mkF (x : L × L) : ClF L δ hδ :=
  if h : x ≠ (0, 0) then Quotient.mk _ ⟨x, h⟩ else Quotient.mk _ ⟨(1, 0), one_ne⟩

open Classical in
noncomputable def mkL (l : L) : ClL L :=
  if h : l ≠ 0 then Quotient.mk _ ⟨l, h⟩ else Quotient.mk _ ⟨1, Ne.symm Field.zero_ne_one⟩

theorem mkF_eq {x : L × L} (hx : x ≠ (0, 0)) : mkF δ hδ x = Quotient.mk _ ⟨x, hx⟩ := by
  unfold mkF; rw [dite_eq_left hx]

theorem mkL_eq {l : L} (hl : l ≠ 0) : mkL l = Quotient.mk _ ⟨l, hl⟩ := by
  unfold mkL; rw [dite_eq_left hl]

theorem mul_ne_zero'' {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have := Field.mul_inv_cancel ha
  have := Field.mul_inv_cancel hb
  grind

def mulF (x y : FU L) : FU L := ⟨fm δ x.1 y.1, fm_ne_zero hδ x.2 y.2⟩

def mulL (x y : LU L) : LU L := ⟨x.1 * y.1, mul_ne_zero'' x.2 y.2⟩

instance : AGrp (ClF L δ hδ) where
  zero := Quotient.mk _ ⟨(1, 0), one_ne⟩
  add := Quotient.lift₂ (fun x y => Quotient.mk (setoidF δ hδ) (mulF δ hδ x y)) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ ⟨a, b, ha, hb, h1⟩ ⟨c, d, hc, hd, h2⟩
    apply Quotient.sound
    refine ⟨fm δ a c, fm δ b d, fm_ne_zero hδ ha hc, fm_ne_zero hδ hb hd, ?_⟩
    have e1 : fm δ (fm δ x y) (fm δ (fm δ a c) (fm δ a c)) =
        fm δ (fm δ x (fm δ a a)) (fm δ y (fm δ c c)) := by simp only [fm]; ext <;> simp <;> grind
    have e2 : fm δ (fm δ x' y') (fm δ (fm δ b d) (fm δ b d)) =
        fm δ (fm δ x' (fm δ b b)) (fm δ y' (fm δ d d)) := by simp only [fm]; ext <;> simp <;> grind
    have h1' : fm δ x (fm δ a a) = fm δ x' (fm δ b b) := h1
    have h2' : fm δ y (fm δ c c) = fm δ y' (fm δ d d) := h2
    show fm δ (fm δ x y) (fm δ (fm δ a c) (fm δ a c)) = fm δ (fm δ x' y') (fm δ (fm δ b d) (fm δ b d))
    rw [e1, e2, h1', h2'])
  neg x := x
  add_assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    induction c using Quotient.inductionOn with | _ z =>
    show Quotient.mk _ (mulF δ hδ (mulF δ hδ x y) z) = Quotient.mk _ (mulF δ hδ x (mulF δ hδ y z))
    exact congrArg (Quotient.mk _) (Subtype.ext (fm_assoc δ x.1 y.1 z.1))
  add_comm := by
    intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    show Quotient.mk _ (mulF δ hδ x y) = Quotient.mk _ (mulF δ hδ y x)
    exact congrArg (Quotient.mk _) (Subtype.ext (fm_comm δ x.1 y.1))
  zero_add := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    show Quotient.mk _ (mulF δ hδ ⟨(1, 0), one_ne⟩ x) = Quotient.mk _ x
    exact congrArg (Quotient.mk _) (Subtype.ext (fm_one δ x.1))
  neg_add_cancel := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    apply Quotient.sound
    refine ⟨(1, 0), x.1, one_ne, x.2, ?_⟩
    show fm δ (fm δ x.1 x.1) (fm δ (1, 0) (1, 0)) = fm δ (1, 0) (fm δ x.1 x.1)
    simp only [fm]; ext <;> simp <;> grind

instance : AGrp (ClL L) where
  zero := Quotient.mk _ ⟨1, Ne.symm Field.zero_ne_one⟩
  add := Quotient.lift₂ (fun x y => Quotient.mk (setoidL (L := L)) (mulL x y)) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ ⟨a, b, ha, hb, h1⟩ ⟨c, d, hc, hd, h2⟩
    apply Quotient.sound
    refine ⟨a * c, b * d, mul_ne_zero'' ha hc, mul_ne_zero'' hb hd, ?_⟩
    have h1' : x * (a * a) = x' * (b * b) := h1
    have h2' : y * (c * c) = y' * (d * d) := h2
    show x * y * (a * c * (a * c)) = x' * y' * (b * d * (b * d))
    calc x * y * (a * c * (a * c)) = x * (a * a) * (y * (c * c)) := by grind
      _ = x' * (b * b) * (y' * (d * d)) := by rw [h1', h2']
      _ = x' * y' * (b * d * (b * d)) := by grind)
  neg x := x
  add_assoc := by
    intro a b c
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    induction c using Quotient.inductionOn with | _ z =>
    show Quotient.mk _ (mulL (mulL x y) z) = Quotient.mk _ (mulL x (mulL y z))
    exact congrArg (Quotient.mk _) (Subtype.ext (by show x.1 * y.1 * z.1 = x.1 * (y.1 * z.1); grind))
  add_comm := by
    intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    show Quotient.mk _ (mulL x y) = Quotient.mk _ (mulL y x)
    exact congrArg (Quotient.mk _) (Subtype.ext (by show x.1 * y.1 = y.1 * x.1; grind))
  zero_add := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    show Quotient.mk _ (mulL ⟨1, Ne.symm Field.zero_ne_one⟩ x) = Quotient.mk _ x
    exact congrArg (Quotient.mk _) (Subtype.ext (by show 1 * x.1 = x.1; grind))
  neg_add_cancel := by
    intro a
    induction a using Quotient.inductionOn with | _ x =>
    apply Quotient.sound
    refine ⟨1, x.1, Ne.symm Field.zero_ne_one, x.2, ?_⟩
    show x.1 * x.1 * (1 * 1) = 1 * (x.1 * x.1)
    grind

theorem pair_ne {l : L} (h : l ≠ 0) : (l, (0 : L)) ≠ (0, 0) := fun e => h (congrArg Prod.fst e)

/-- `j : L^×/□ → F^×/□`, `l ↦ (l, 0)` -/
def jC : ClL L → ClF L δ hδ :=
  Quotient.lift (fun l => Quotient.mk (setoidF δ hδ) ⟨(l.1, 0), pair_ne l.2⟩) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, b, ha, hb, h1⟩
    apply Quotient.sound
    refine ⟨(a, 0), (b, 0), pair_ne ha, pair_ne hb, ?_⟩
    have h1' : x * (a * a) = y * (b * b) := h1
    show fm δ (x, 0) (fm δ (a, 0) (a, 0)) = fm δ (y, 0) (fm δ (b, 0) (b, 0))
    simp only [fm]; ext <;> simp <;> grind)

/-- `N_{F/L} : F^×/□ → L^×/□` -/
def nC : ClF L δ hδ → ClL L :=
  Quotient.lift (fun x => Quotient.mk (setoidL (L := L)) ⟨nm δ x.1, nm_ne_zero hδ x.2⟩) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, b, ha, hb, h1⟩
    apply Quotient.sound
    refine ⟨nm δ a, nm δ b, nm_ne_zero hδ ha, nm_ne_zero hδ hb, ?_⟩
    have h1' : fm δ x (fm δ a a) = fm δ y (fm δ b b) := h1
    have := congrArg (nm δ) h1'
    rw [nm_fm, nm_fm, nm_fm, nm_fm] at this
    show nm δ x * (nm δ a * nm δ a) = nm δ y * (nm δ b * nm δ b)
    exact this)

theorem jC_add (l m : ClL L) : jC δ hδ (AGrp.add l m) = AGrp.add (jC δ hδ l) (jC δ hδ m) := by
  induction l using Quotient.inductionOn with | _ x =>
  induction m using Quotient.inductionOn with | _ y =>
  exact congrArg (Quotient.mk _) (Subtype.ext (by
    show (x.1 * y.1, (0 : L)) = fm δ (x.1, 0) (y.1, 0)
    simp only [fm]; ext <;> simp <;> grind))

theorem nC_add (x y : ClF L δ hδ) : nC δ hδ (AGrp.add x y) = AGrp.add (nC δ hδ x) (nC δ hδ y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  exact congrArg (Quotient.mk _) (Subtype.ext (nm_fm δ x.1 y.1))

theorem nC_jC (l : ClL L) : nC δ hδ (jC δ hδ l) = AGrp.zero := by
  induction l using Quotient.inductionOn with | _ x =>
  apply Quotient.sound
  refine ⟨1, x.1, Ne.symm Field.zero_ne_one, x.2, ?_⟩
  show nm δ (x.1, 0) * (1 * 1) = 1 * (x.1 * x.1)
  simp only [nm]; grind

/-- **Hilbert 90 on the square-class groups**: a class of norm 0 is `j l` -/
theorem h90_cl (x : ClF L δ hδ) (h : nC δ hδ x = AGrp.zero) : ∃ l, x = jC δ hδ l := by
  induction x using Quotient.inductionOn with | _ x =>
  have hx := x.2
  have hcl : mkF δ hδ x.1 = Quotient.mk _ x := mkF_eq δ hδ hx
  have hnc : nC δ hδ (mkF δ hδ x.1) = AGrp.zero := by rw [hcl]; exact h
  have key := h90_class δ hδ (mkF δ hδ) (mkL (L := L)) (jC δ hδ) (nC δ hδ)
    (by
      intro x y hx hy
      rw [mkF_eq δ hδ hx, mkF_eq δ hδ hy, mkF_eq δ hδ (fm_ne_zero hδ hx hy)]
      rfl)
    (fun x => AGrp.neg_add_cancel x)
    (by
      intro l hl
      rw [mkL_eq hl, mkF_eq δ hδ (pair_ne hl)]
      rfl)
    (by
      intro x hx
      rw [mkF_eq δ hδ hx, mkL_eq (nm_ne_zero hδ hx)]
      rfl)
    (by
      intro l hl h0
      rw [mkL_eq hl] at h0
      obtain ⟨a, b, ha, hb, h1⟩ := Quotient.exact h0
      have h1' : l * (a * a) = 1 * (b * b) := h1
      have hi := Field.mul_inv_cancel ha
      refine ⟨b * a⁻¹, ?_⟩
      grind)
    x.1 hx hnc
  obtain ⟨l, hl⟩ := key
  exact ⟨l, by rw [← hcl]; exact hl⟩

end Classes

end ThetaLaws.Ternary.InertBaseClass

#print axioms ThetaLaws.Ternary.InertBaseClass.fm_comm
#print axioms ThetaLaws.Ternary.InertBaseClass.fm_assoc
#print axioms ThetaLaws.Ternary.InertBaseClass.fm_one
#print axioms ThetaLaws.Ternary.InertBaseClass.one_ne
#print axioms ThetaLaws.Ternary.InertBaseClass.mkF_eq
#print axioms ThetaLaws.Ternary.InertBaseClass.mkL_eq
#print axioms ThetaLaws.Ternary.InertBaseClass.mul_ne_zero''
#print axioms ThetaLaws.Ternary.InertBaseClass.pair_ne
#print axioms ThetaLaws.Ternary.InertBaseClass.jC_add
#print axioms ThetaLaws.Ternary.InertBaseClass.nC_add
#print axioms ThetaLaws.Ternary.InertBaseClass.nC_jC
#print axioms ThetaLaws.Ternary.InertBaseClass.h90_cl
