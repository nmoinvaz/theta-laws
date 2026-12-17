import ThetaLaws.TwoAdic.Laws15
import ThetaLaws.TwoAdic.Lemma7
import ThetaLaws.TwoAdic.Lemma14
import ThetaLaws.TwoAdic.Zeta8
import ThetaLaws.TwoAdic.Model11

/-!
# The hypotheses of Lemmas 7, 14, 15 and of (81) can hold

Each setting fixes its fields by the cited facts: `loc` is the field's tables, `selDim` is `Ψ₀`, `Ψ` or `dimSel`,
and each named `Prop` is the condition its rule names. So a setting exists at every class where those values
satisfy the other hypotheses of the law: `Ψ₀` and `Ψ` even for `lemma3` (`dim Sel₂ = 2ρ`), the line's domain for a
law of Lemma 15, and `dimSel` odd for `cassels` in (81). `decide` finds them:

* `law72_consistent`: Lemma 7 at every field, unit, `v`, `σ` and `τ`; `Ψ₀` is even at all of them.
* `law74_consistent_43`, `law74_consistent_163`: Lemma 14 at every class, `Ψ` even by `lemma14_43`.
* `lemma15_laws_consistent`: each law of `Laws15.lean`, at each field it is stated for, has a setting in its domain.
* `law81_consistent`: (81) has settings in class A with `dim Sel₂ = 5` and 3, and in class B; `law81_module_consistent`
  gives `Module81` with `L ≠ 0` and with `L = 0`.

With `twistAt` of `Model11.lean`, `Cited` holds at every floor, so none of these laws is vacuous.
-/

namespace ThetaLaws.TwoAdic

theorem mem01 {v : Nat} (h : v < 2) : v ∈ [0, 1] := by
  match v, h with
  | 0, _ => simp
  | 1, _ => simp

theorem lt2_of_mem {v : Nat} (h : v ∈ [0, 1]) : v < 2 := by simp at h; omega

/-! ## Lemma 7 -/

/-- the setting of Lemma 7 at a class: the field's tables and `dim Sel₂ = Ψ₀` -/
def lemma7At (T : InertTables) (u v sg tau : Nat) (hu : u < 8) (hv : v < 2) (hsg : sg < 2) (htau : tau < 2) :
    Lemma7Setting T :=
  { u := u, v := v, sg := sg, tau := tau, hu := hu, hv := hv, hsg := hsg, htau := htau,
    selDim := psi0 T u v sg tau, loc := T, pari := rfl, schaefer := rfl }

theorem psi0_even : inertFields.all (fun T => (List.range 8).all fun u => [0, 1].all fun v => [0, 1].all fun sg =>
    [0, 1].all fun tau => psi0 T u v sg tau % 2 == 0) = true := by decide +kernel

/-- **Lemma 7 and (72) at `n = 0` are not vacuous**: a setting, `lemma3` and `Cited` at every class and floor -/
theorem law72_consistent {T : InertTables} (hT : T ∈ inertFields) {u v sg tau : Nat} (hu : u < 8) (hv : v < 2)
    (hsg : sg < 2) (htau : tau < 2) (f : Int) :
    ∃ (x : Lemma7Setting T) (t : Twist), x.u = u ∧ x.v = v ∧ x.sg = sg ∧ x.tau = tau ∧
      x.selDim = 2 * t.rho ∧ Cited t f := by
  have h := List.all_eq_true.mp psi0_even T hT
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have he := h u hu v (mem01 hv) sg (mem01 hsg) tau (mem01 htau)
  exact ⟨lemma7At T u v sg tau hu hv hsg htau, twistAt (psi0 T u v sg tau / 2) f, rfl, rfl, rfl, rfl,
    by simp only [lemma7At, twistAt]; omega, cited_twistAt _ f⟩

/-! ## Lemma 14 -/

/-- the setting of Lemma 14 at a class: the field's tables, `dim Sel₂ = Ψ`, and the conditions as their rules -/
def lemma14At (T : InertTables) (c b s X w tau : Nat) (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2)
    (hX : X < 2) (hw : w < 4) (htau : tau < 2) : Lemma14Setting T :=
  { c := c, b := b, s := s, X := X, w := w, tau := tau, hc := hc, hb := hb, hs := hs, hX := hX, hw := hw,
    htau := htau, selDim := psi T c b s X w tau, gNoRoot := frob T c ≠ 0, k3odd := 2 ≤ w, loc := T, pari := rfl,
    schaefer := rfl, reciprocity := Iff.rfl, wParity := Iff.rfl }

/-- **Lemma 14 and (74) at `d = 43` are not vacuous**: a setting, `lemma3` and `Cited` at every class and floor -/
theorem law74_consistent_43 {c b s X w tau : Nat} (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2)
    (hX : X < 2) (hw : w < 4) (htau : tau < 2) (f : Int) :
    ∃ (x : Lemma14Setting tables43) (t : Twist), x.c = c ∧ x.b = b ∧ x.s = s ∧ x.X = X ∧ x.w = w ∧ x.tau = tau ∧
      x.selDim = 2 * t.rho ∧ Cited t f := by
  let x := lemma14At tables43 c b s X w tau hc hb hs hX hw htau
  have he := (lemma14_43 x).2
  exact ⟨x, twistAt (x.selDim / 2) f, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [twistAt]; omega,
    cited_twistAt _ f⟩

/-- **Lemma 14 and (74) at `d = 163` are not vacuous**, as `law74_consistent_43` -/
theorem law74_consistent_163 {c b s X w tau : Nat} (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2)
    (hX : X < 2) (hw : w < 4) (htau : tau < 2) (f : Int) :
    ∃ (x : Lemma14Setting tables163) (t : Twist), x.c = c ∧ x.b = b ∧ x.s = s ∧ x.X = X ∧ x.w = w ∧ x.tau = tau ∧
      x.selDim = 2 * t.rho ∧ Cited t f := by
  let x := lemma14At tables163 c b s X w tau hc hb hs hX hw htau
  have he := (lemma14_163 x).2
  exact ⟨x, twistAt (x.selDim / 2) f, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [twistAt]; omega,
    cited_twistAt _ f⟩

/-! ## Lemma 15 -/

/-- the setting of Lemma 15 at a class: the field's tables, `dim Sel₂ = Ψ`, the conditions as their rules, and no
claim of one prime -/
def lemma15At (T : InertTables) (c b s X w tau : Nat) (hc : c ∈ unitClasses) (hb : b ∈ bClasses) (hs : s < 2)
    (hX : X < 2) (hw : w < 4) (htau : tau < 2) : Lemma15Setting T :=
  { c := c, b := b, s := s, X := X, w := w, tau := tau, hc := hc, hb := hb, hs := hs, hX := hX, hw := hw,
    htau := htau, selDim := psi T c b s X w tau, loc := T, pari := rfl, schaefer := rfl,
    fourRoots := T.four c b = true, rootRule := Iff.rfl, gNoRoot := T.noRoot c = true, gRule := Iff.rfl,
    lamCase := T.caseOf c, caseRule := rfl, lawX := X ^^^ T.twistX c w tau, twistRule := rfl,
    onePrime := False, oneRule := False.elim }

/-- a class in the domain `dom` with `Ψ` even at `s = 0` -/
def domWitness (T : InertTables) (dom : Dom) : Bool :=
  unitClasses.any fun c => bClasses.any fun b => [0, 1].any fun X => (List.range 4).any fun w => [0, 1].any fun tau =>
    dom T c b (X ^^^ T.twistX c w tau) w tau && psi T c b 0 X w tau % 2 == 0

theorem lemma15_consistent {T : InertTables} {dom : Dom} (h : domWitness T dom = true) (f : Int) :
    ∃ (x : Lemma15Setting T) (t : Twist), x.selDim = 2 * t.rho ∧ Cited t f ∧
      dom T x.c x.b x.lawX x.w x.tau = true := by
  simp only [domWitness, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨c, hc, b, hb, X, hX, w, hw, tau, htau, hd, he⟩ := h
  exact ⟨lemma15At T c b 0 X w tau hc hb (by decide) (lt2_of_mem hX) hw (lt2_of_mem htau),
    twistAt (psi T c b 0 X w tau / 2) f, by simp only [lemma15At, twistAt]; omega, cited_twistAt _ f, hd⟩

/-- the laws of `Laws15.lean` with the fields they are stated for: the sign laws by their domain, (88) by `dom88`
and (90) by `dom90` -/
def laws15Doms : List (InertTables × Dom) :=
  ([tables11, tables19, tables67].flatMap fun T =>
    [law69.dom, law89b.dom, law89c.dom, law75a.dom, law75b.dom, law91.dom, dom88].map (T, ·)) ++
  ([tables43, tables163].flatMap fun T => [law71a.dom, law76a.dom, law76b.dom, law92.dom, dom90].map (T, ·))

theorem laws15_witness : laws15Doms.all (fun p => domWitness p.1 p.2) = true := by decide +kernel

/-- **The laws of Lemma 15 are not vacuous**: at each law and field, a setting in the law's domain, `lemma3` and
`Cited` at every floor -/
theorem lemma15_laws_consistent {T : InertTables} {dom : Dom} (hp : (T, dom) ∈ laws15Doms) (f : Int) :
    ∃ (x : Lemma15Setting T) (t : Twist), x.selDim = 2 * t.rho ∧ Cited t f ∧
      dom T x.c x.b x.lawX x.w x.tau = true :=
  lemma15_consistent (List.all_eq_true.mp laws15_witness _ hp) f

/-! ## (81) -/

/-- the setting of (81) at a case `c` and spin `s` with `dimSel` odd -/
def zeta8At (c s j : Nat) (hc : c < 64) (hs : s < 2) (hj : j < 4) (hcase : zeta8Tables.isCase c = true)
    (hodd : zeta8Tables.dimSel c s (zeta8Tables.xOf c) % 2 = 1) : Zeta8Setting :=
  { c := c, s := s, hc := hc, hs := hs, selDim := zeta8Tables.dimSel c s (zeta8Tables.xOf c), loc := zeta8Tables,
    pari := rfl, reciprocity := hcase, schaefer := rfl, cassels := hodd, classA := zeta8Tables.classA c = true,
    classRule := Iff.rfl, j := j, hj := hj, symMinus := (zeta8Tables.syms c).getD j 0 = 1, symRule := Iff.rfl }

/-- **(81) is not vacuous**: settings in class A with `dim Sel₂ = 5` (`c = 0`) and 3 (`c = 4`), and in class B
(`c = 24`) -/
theorem law81_consistent :
    (∃ x : Zeta8Setting, x.classA ∧ x.selDim = 5) ∧ (∃ x : Zeta8Setting, x.classA ∧ x.selDim = 3) ∧
      ∃ x : Zeta8Setting, ¬ x.classA :=
  ⟨⟨zeta8At 0 0 0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
      show zeta8Tables.classA 0 = true by decide +kernel, show zeta8Tables.dimSel 0 0 (zeta8Tables.xOf 0) = 5 by
        decide +kernel⟩,
    ⟨zeta8At 4 0 0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
      show zeta8Tables.classA 4 = true by decide +kernel, show zeta8Tables.dimSel 4 0 (zeta8Tables.xOf 4) = 3 by
        decide +kernel⟩,
    ⟨zeta8At 24 0 0 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
      show ¬ zeta8Tables.classA 24 = true by decide +kernel⟩⟩

/-- a twist with `L ≠ 0`, `v₂|Ш| = 2`, `v₂(V₁) = 3` -/
def twist81 : Twist := { Lzero := False, v2V := 3, v2Sha := 2, rho := 0 }

/-- a twist with `L = 0` -/
def twist81z : Twist := { Lzero := True, v2V := 0, v2Sha := 0, rho := 1 }

/-- corank 0 and two finite factors of length 1: `dim Sel₂ = 3` -/
def module81 : Module81 twist81 where
  r := 0
  as := [1, 1]
  pos := by decide
  selDim := 3
  lemma13 := rfl
  selDim_eq := rfl
  corank := by simp [twist81]
  sha := fun _ => rfl
  bsd := fun _ => rfl

/-- corank 1 and one finite factor: `L = 0` -/
def module81z : Module81 twist81z where
  r := 1
  as := [1]
  pos := by decide
  selDim := 4
  lemma13 := rfl
  selDim_eq := rfl
  corank := by simp [twist81z]
  sha := fun h => absurd h (by decide)
  bsd := fun h => absurd trivial h

/-- **The module step of (81) is not vacuous**: `Module81` with `L ≠ 0` (`r = 0`, two finite factors) and with
`L = 0` (`r = 1`, one) -/
theorem law81_module_consistent :
    (∃ (t : Twist) (M : Module81 t), ¬ t.Lzero ∧ M.selDim = 3) ∧ ∃ t : Twist, t.Lzero ∧ Nonempty (Module81 t) :=
  ⟨⟨twist81, module81, not_false, rfl⟩, ⟨twist81z, trivial, ⟨module81z⟩⟩⟩

end ThetaLaws.TwoAdic
