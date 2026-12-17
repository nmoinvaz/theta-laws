import ThetaLaws.TwoAdic.Lemma13
import ThetaLaws.TwoAdic.Model11

/-!
# Models of Lemma 13 and (77)–(80)

One prime `p ≡ 1 (mod 8)` whose `λ` is `η^a` at `√−2` (the cells `(5, 0)` and `(1, 0)`, so `α = a`), with `β = b`.
`Symbols13` holds, `Lemma13Setting` holds with `dim Sel_√−2 = 1 + corank`, and each law has a model with each
answer, (80) at both `z`. The control: in (77), `R_{α+β}` in place of `R_β` gives the other answer at both `b`.
-/

namespace ThetaLaws.TwoAdic

open Q2

theorem cell50 : ((5, 0) : Int × Int) ∈ cells ∧ normK (5, 0) % 8 = 1 ∧ hilK (classOf (5, 0)) rtK = 1 := by
  decide +kernel

theorem cell10 : ((1, 0) : Int × Int) ∈ cells ∧ normK (1, 0) % 8 = 1 ∧ hilK (classOf (1, 0)) rtK = 0 := by
  decide +kernel

/-- one prime `p ≡ 1 (mod 8)` with `λ ≡ η^a` at `√−2`, so `α = a`, and `β = b`, with the line's `t` and class of
`D` -/
def data13One (a b t : Bool) (d : Nat) : Data13 where
  k3 := 0
  k1 := 1
  c := fun _ _ => false
  α := fun _ => a
  β := fun _ => b
  e := fun _ => false
  sq := fun _ => a
  γ := fun _ => a ^^ b
  ua := false
  t := t
  cell := fun _ => if a then (5, 0) else (1, 0)
  dcls := d

theorem symbols13One (a b t : Bool) (d : Nat) : Symbols13 (data13One a b t d) where
  quartic := fun _ _ _ => rfl
  octic := fun _ _ _ => rfl
  cells1 := fun _ _ _ => by cases a <;> exact ⟨by first | exact cell50.1 | exact cell10.1, by first | exact cell50.2.1 | exact cell10.2.1⟩
  recip := fun _ _ _ => by cases a <;> first | exact cell50.2.2 | exact cell10.2.2

theorem rt_not_unit : rtK ∉ [0, negK, etaK, negK ^^^ etaK] := by decide

/-- the setting of `data13One` with `dim Sel_√−2 = sel` -/
def setting13One (a b t : Bool) (d sel : Nat)
    (h : 2 ^ sel = matKer ((data13One a b t d).k + 2) ((data13One a b t d).k + 2) (data13One a b t d).selM) :
    Lemma13Setting :=
  ⟨data13One a b t d, symbols13One a b t d, sel, h⟩

/-- the class of `D` in (80) at `z`, with `c = α = !z` -/
def d80 (z : Bool) : Nat := (if z then negK else 0) ^^^ (if !z then etaK else 0)

theorem sel13_eta (b t : Bool) :
    2 ^ (if (b == t) then 1 else 2) =
      matKer ((data13One true b t rtK).k + 2) ((data13One true b t rtK).k + 2) (data13One true b t rtK).selM := by
  rw [Data13.lemma13_eta (symbols13One true b t rtK) rt_not_unit]
  cases b <;> cases t <;> decide

theorem sel13_border (b z : Bool) :
    2 ^ (if b then 1 else 2) =
      matKer ((data13One (!z) b false (d80 z)).k + 2) ((data13One (!z) b false (d80 z)).k + 2)
        (data13One (!z) b false (d80 z)).selM := by
  cases z
  · rw [Data13.lemma13_border (symbols13One _ b false _) false rfl rfl]
    cases b <;> decide
  · rw [Data13.lemma13_border (symbols13One _ b false _) true rfl rfl]
    cases b <;> decide

theorem descent_twistAt (b : Bool) (f : Int) :
    ((if b then 1 else 2) = 1 ↔ (twistAt (if b then 0 else 1) f).rho = 0) := by
  cases b <;> simp [twistAt]

theorem rank77 (b : Bool) : decide (rank (bitRows 1 1 ((data13One true b true rtK).R fun _ => b)) = 1) = b := by
  cases b <;> decide

theorem rank79 (b : Bool) :
    decide (rank (bitRows 1 1 ((data13One true b false rtK).R fun _ => true ^^ b)) = 1) = !b := by
  cases b <;> decide

theorem rank80 (b z : Bool) : decide (rank (bitRows 2 2 ((data13One (!z) b false (d80 z)).Rhat z)) = 2) = b := by
  cases b <;> cases z <;> decide

/-- **(77) and (78) have a model with each answer** -/
theorem law77_78_consistent (f : Int) (b : Bool) : ∃ (s : Lemma13Setting) (t : Twist),
    s.x.dcls ∉ [0, negK, etaK, negK ^^^ etaK] ∧ s.x.t = true ∧ (s.sel = 1 ↔ t.rho = 0) ∧ Cited t f ∧
      decide (rank (bitRows s.x.k1 s.x.k1 (s.x.R s.x.β)) = s.x.k1) = b := by
  have e := sel13_eta b true
  have hb : (b == true) = b := by cases b <;> rfl
  rw [hb] at e
  exact ⟨setting13One true b true rtK _ e, twistAt (if b then 0 else 1) f, rt_not_unit, rfl,
    descent_twistAt b f, cited_twistAt _ f, rank77 b⟩

/-- **(79) has a model with each answer** -/
theorem law79_consistent (f : Int) (b : Bool) : ∃ (s : Lemma13Setting) (t : Twist),
    s.x.dcls ∉ [0, negK, etaK, negK ^^^ etaK] ∧ s.x.t = false ∧ (s.sel = 1 ↔ t.rho = 0) ∧ Cited t f ∧
      decide (rank (bitRows s.x.k1 s.x.k1 (s.x.R fun l => s.x.α l ^^ s.x.β l)) = s.x.k1) = !b := by
  have e := sel13_eta b false
  have hb : (b == false) = !b := by cases b <;> rfl
  rw [hb] at e
  exact ⟨setting13One true b false rtK _ e, twistAt (if !b then 0 else 1) f, rt_not_unit, rfl,
    descent_twistAt (!b) f, cited_twistAt _ f, rank79 b⟩

/-- **(80) has a model at each `z` with each answer** -/
theorem law80_consistent (f : Int) (z b : Bool) : ∃ (s : Lemma13Setting) (t : Twist),
    s.x.dcls = (if z then negK else 0) ^^^ (if s.x.cE then etaK else 0) ∧ s.x.t = false ∧
      (s.sel = 1 ↔ t.rho = 0) ∧ Cited t f ∧
      decide (rank (bitRows (s.x.k1 + 1) (s.x.k1 + 1) (s.x.Rhat z)) = s.x.k1 + 1) = b := by
  have hD : (data13One (!z) b false (d80 z)).dcls =
      (if z then negK else 0) ^^^ (if (data13One (!z) b false (d80 z)).cE then etaK else 0) := by
    cases z <;> rfl
  exact ⟨setting13One (!z) b false (d80 z) _ (sel13_border b z), twistAt (if b then 0 else 1) f, hD, rfl,
    descent_twistAt b f, cited_twistAt _ f, rank80 b z⟩

/-- the Selmer matrix counted directly agrees with `1 + corank` -/
theorem selM_direct : matKer 3 3 (data13One true true true rtK).selM = 2 ∧
    matKer 3 3 (data13One true false true rtK).selM = 4 ∧ matKer 3 3 (data13One false true false (d80 true)).selM = 2 ∧
    matKer 3 3 (data13One false false false (d80 true)).selM = 4 := by
  decide +kernel

/-- control: `R_{α+β}` in place of `R_β` in (77) gives the other answer -/
theorem law77_control (b : Bool) :
    decide (rank (bitRows 1 1 ((data13One true b true rtK).R fun _ => true ^^ b)) = 1) ≠
      decide (rank (bitRows 1 1 ((data13One true b true rtK).R fun _ => b)) = 1) := by
  cases b <;> decide

end ThetaLaws.TwoAdic
