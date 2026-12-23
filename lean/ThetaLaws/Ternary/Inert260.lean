/-!
# Law (260): the Selmer group from the counts of Step 3

`proofs/inert-260.md`, Step 3. `W = H^1(G_{{2,d}}, V)` has 3 nonzero classes, so it is `𝔽₂²` (`W := Bool × Bool`). Each local
condition cuts a line in `W`: `Line P` says that `P` holds at 0 and is closed under sums. The script's counts of the nonzero
classes of `W` in each line enter as hypotheses at each `d`, from the table of Step 3 (`table d = (λ_d(E), λ_2(E^{(-2n)}),
both)`). `Sel₂` is the set of classes of `W` in both lines, `fun w => ld w && l2 r w`, with `r` the class of `n` mod 8.

* `cnt_cases`: a line holds 0, 1 or 3 nonzero classes, since two nonzero classes of a line sum to the third.
* `card_eq`: the line has `1 + cnt` elements, so `HasDim P e` (`card P = 2^e`) is `cnt = 0, 1, 3` at `e = 0, 1, 2`.
* `cnt_inter_*`: the count in both lines is at most each count; a line with 3 nonzero classes is `W`, so then the count in
  both lines is the other count; a line with no nonzero class gives 0.
* `d19_from_counts`: **with 3 nonzero classes in each of the two lines, `Sel₂` has dimension 2**, with no count for both lines
  (`cnt_b_19` gives that count: 3).
* `one_one`: with one nonzero class in a line, the count in both lines is 0 or 1, so at `d = 11, 43, 67, 163` the counts 1 and
  1 leave two cases; the script's count 0 for both lines, entered as `cnt_b`, picks `Sel₂ = 0`.
* `sel2_dim`: **`dim Sel₂ = 2` at `d = 19` and `0` at `d = 11, 43, 67, 163`**, for each class `r` of `n` mod 8, from the
  hypotheses `Hyp260 d`; `sel2_same`: `Sel₂` is the same set for all four classes, since a line with 0 or 3 nonzero classes
  is `0` or `W`. `models_19`, `models_11`, … give lines that meet the hypotheses at each `d`.

The `mutant_*` theorems show that the counts 1 and 1 alone do not fix the dimension (two lines with the same counts have
dimension 0 and 1), that a set of two nonzero classes is not a line, and that one count of 1 at `d = 19` gives dimension at
most 1.

Not proved: the counts themselves, that the local images at 2 and `d` are the lines `λ_d(E)` and `λ_2(E^{(-2n)})`, and that
`Sel₂(E^{(D)})` is the set of classes of `W` in them (Step 1).
-/

namespace ThetaLaws.Ternary.Inert260

abbrev W := Bool × Bool

def wadd (x y : W) : W := (xor x.1 y.1, xor x.2 y.2)

/-- the four classes of `W` -/
def elems : List W := [(false, false), (true, false), (false, true), (true, true)]

/-- the three nonzero classes -/
def nonzero : List W := [(true, false), (false, true), (true, true)]

/-- a line of `W`: a subgroup, given by its indicator -/
def Line (P : W → Bool) : Prop := P (false, false) = true ∧ ∀ x y, P x = true → P y = true → P (wadd x y) = true

/-- the number of classes of `W` in `P` -/
def card (P : W → Bool) : Nat := (elems.filter P).length

/-- the number of nonzero classes of `W` in `P` -/
def cnt (P : W → Bool) : Nat := (nonzero.filter P).length

/-- `P` has `2^e` elements -/
def HasDim (P : W → Bool) (e : Nat) : Prop := card P = 2 ^ e

theorem card_eq {P : W → Bool} (h : P (false, false) = true) : card P = cnt P + 1 := by
  cases h1 : P (true, false) <;> cases h2 : P (false, true) <;> cases h3 : P (true, true) <;>
    simp [card, cnt, elems, nonzero, List.filter, h, h1, h2, h3]

theorem closed12 {P : W → Bool} (hP : Line P) (h1 : P (true, false) = true) (h2 : P (false, true) = true) :
    P (true, true) = true := hP.2 _ _ h1 h2

theorem closed13 {P : W → Bool} (hP : Line P) (h1 : P (true, false) = true) (h3 : P (true, true) = true) :
    P (false, true) = true := hP.2 _ _ h1 h3

theorem closed23 {P : W → Bool} (hP : Line P) (h2 : P (false, true) = true) (h3 : P (true, true) = true) :
    P (true, false) = true := hP.2 _ _ h2 h3

/-- **a line holds 0, 1 or 3 nonzero classes** -/
theorem cnt_cases {P : W → Bool} (hP : Line P) : cnt P = 0 ∨ cnt P = 1 ∨ cnt P = 3 := by
  have c12 := closed12 hP
  have c13 := closed13 hP
  have c23 := closed23 hP
  cases h1 : P (true, false) <;> cases h2 : P (false, true) <;> cases h3 : P (true, true) <;>
    simp_all [cnt, nonzero, List.filter]

theorem line_and {P Q : W → Bool} (hP : Line P) (hQ : Line Q) : Line (fun w => P w && Q w) :=
  ⟨by simp [hP.1, hQ.1], fun x y hx hy => by
    simp only [Bool.and_eq_true] at hx hy ⊢
    exact ⟨hP.2 x y hx.1 hy.1, hQ.2 x y hx.2 hy.2⟩⟩

/-- the three nonzero classes lie in `P` when `cnt P = 3` -/
theorem all_of_cnt3 {P : W → Bool} (h : cnt P = 3) : P (true, false) = true ∧ P (false, true) = true ∧ P (true, true) = true := by
  cases h1 : P (true, false) <;> cases h2 : P (false, true) <;> cases h3 : P (true, true) <;>
    simp_all [cnt, nonzero, List.filter]

theorem none_of_cnt0 {P : W → Bool} (h : cnt P = 0) : P (true, false) = false ∧ P (false, true) = false ∧ P (true, true) = false := by
  cases h1 : P (true, false) <;> cases h2 : P (false, true) <;> cases h3 : P (true, true) <;>
    simp_all [cnt, nonzero, List.filter]

/-- the counts for both lines: at most each -/
theorem cnt_inter_le {P Q : W → Bool} : cnt (fun w => P w && Q w) ≤ cnt P := by
  cases h1 : P (true, false) <;> cases h2 : P (false, true) <;> cases h3 : P (true, true) <;>
    cases g1 : Q (true, false) <;> cases g2 : Q (false, true) <;> cases g3 : Q (true, true) <;>
    simp [cnt, nonzero, List.filter, h1, h2, h3, g1, g2, g3]

theorem cnt_inter_comm {P Q : W → Bool} : cnt (fun w => P w && Q w) = cnt (fun w => Q w && P w) := by
  unfold cnt
  congr 1
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

/-- a line with 3 nonzero classes gives the other count -/
theorem cnt_inter_of3 {P Q : W → Bool} (h : cnt P = 3) : cnt (fun w => P w && Q w) = cnt Q := by
  obtain ⟨h1, h2, h3⟩ := all_of_cnt3 h
  simp [cnt, nonzero, List.filter, h1, h2, h3]

theorem cnt_inter_of0 {P Q : W → Bool} (h : cnt P = 0) : cnt (fun w => P w && Q w) = 0 := by
  obtain ⟨h1, h2, h3⟩ := none_of_cnt0 h
  simp [cnt, nonzero, List.filter, h1, h2, h3]

/-- with one nonzero class in a line, the count in both is 0 or 1 -/
theorem one_one {P Q : W → Bool} (hP : cnt P = 1) :
    cnt (fun w => P w && Q w) = 0 ∨ cnt (fun w => P w && Q w) = 1 := by
  have := @cnt_inter_le P Q
  omega

theorem hasDim_of_cnt {P : W → Bool} (hP : Line P) : (cnt P = 0 → HasDim P 0) ∧ (cnt P = 1 → HasDim P 1) ∧ (cnt P = 3 → HasDim P 2) := by
  have := card_eq hP.1
  unfold HasDim
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h] at this <;> simp [this]

/-- **`d = 19`: 3 nonzero classes in each of the two lines give `dim Sel₂ = 2`** -/
theorem d19_from_counts {ld l2 : W → Bool} (hd : Line ld) (h2 : Line l2) (cd : cnt ld = 3) (c2 : cnt l2 = 3) :
    HasDim (fun w => ld w && l2 w) 2 :=
  (hasDim_of_cnt (line_and hd h2)).2.2 (by rw [cnt_inter_of3 cd, c2])

/-- the counts of Step 3 at `d`: `λ_d(E)`, `λ_2(E^{(-2n)})` at each class of `n` mod 8, and both -/
def table : Nat → Nat × Nat × Nat
  | 19 => (3, 3, 3)
  | 11 => (1, 1, 0)
  | 43 => (1, 1, 0)
  | 67 => (1, 1, 0)
  | 163 => (1, 1, 0)
  | _ => (0, 0, 0)

/-- the hypotheses at `d`: `ld` is the line `λ_d(E)` and `l2 r` the line `λ_2(E^{(-2n)})` for `n ≡ r`, in `W`, with the
counts of the table -/
structure Hyp260 (d : Nat) (ld : W → Bool) (l2 : Nat → W → Bool) : Prop where
  line_d : Line ld
  line_2 : ∀ r, Line (l2 r)
  cnt_d : cnt ld = (table d).1
  cnt_2 : ∀ r, cnt (l2 r) = (table d).2.1
  cnt_b : ∀ r, cnt (fun w => ld w && l2 r w) = (table d).2.2

/-- the classes of `W` in both lines -/
def Sel (ld : W → Bool) (l2 : W → Bool) : W → Bool := fun w => ld w && l2 w

/-- **`dim Sel₂ = 2` at `d = 19`, and 0 at `d = 11, 43, 67, 163`**, for every class `r` of `n` mod 8 -/
theorem sel2_dim {d : Nat} (hd : d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163) {ld : W → Bool} {l2 : Nat → W → Bool}
    (H : Hyp260 d ld l2) (r : Nat) : HasDim (Sel ld (l2 r)) (if d = 19 then 2 else 0) := by
  have hl := line_and H.line_d (H.line_2 r)
  have hb := H.cnt_b r
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact (hasDim_of_cnt hl).1 (by simpa [table] using hb)
  · exact (hasDim_of_cnt hl).2.2 (by simpa [table] using hb)
  · exact (hasDim_of_cnt hl).1 (by simpa [table] using hb)
  · exact (hasDim_of_cnt hl).1 (by simpa [table] using hb)
  · exact (hasDim_of_cnt hl).1 (by simpa [table] using hb)

/-- at `d = 19` the count for both lines follows from the other two -/
theorem cnt_b_19 {ld : W → Bool} {l2 : Nat → W → Bool} (cd : cnt ld = 3) (c2 : ∀ r, cnt (l2 r) = 3) (r : Nat) :
    cnt (fun w => ld w && l2 r w) = 3 := by
  rw [cnt_inter_of3 cd, c2]

/-- two lines with 0 or with 3 nonzero classes, both alike, are the same set -/
theorem line_ext {A B : W → Bool} (hA : Line A) (hB : Line B)
    (h : (cnt A = 0 ∧ cnt B = 0) ∨ (cnt A = 3 ∧ cnt B = 3)) (w : W) : A w = B w := by
  obtain ⟨x, y⟩ := w
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨a1, a2, a3⟩ := none_of_cnt0 a
    obtain ⟨b1, b2, b3⟩ := none_of_cnt0 b
    cases x <;> cases y
    · rw [hA.1, hB.1]
    · rw [a2, b2]
    · rw [a1, b1]
    · rw [a3, b3]
  · obtain ⟨a1, a2, a3⟩ := all_of_cnt3 a
    obtain ⟨b1, b2, b3⟩ := all_of_cnt3 b
    cases x <;> cases y
    · rw [hA.1, hB.1]
    · rw [a2, b2]
    · rw [a1, b1]
    · rw [a3, b3]

/-- `Sel₂` is `0` or `W`, and the same set at every class `r` -/
theorem sel2_same {d : Nat} (hd : d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163) {ld : W → Bool} {l2 : Nat → W → Bool}
    (H : Hyp260 d ld l2) (r r' : Nat) (w : W) : Sel ld (l2 r) w = Sel ld (l2 r') w := by
  have hr := line_and H.line_d (H.line_2 r)
  have hr' := line_and H.line_d (H.line_2 r')
  have h1 := H.cnt_b r
  have h2 := H.cnt_b r'
  refine line_ext hr hr' ?_ w
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp_all [table]

/-! ## Models and mutants -/

instance (p : W → Prop) [∀ x, Decidable (p x)] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p (a, b)) ⟨fun h ⟨a, b⟩ => h a b, fun h a b => h (a, b)⟩

instance (P : W → Bool) : Decidable (Line P) := by unfold Line; infer_instance

instance (P : W → Bool) (e : Nat) : Decidable (HasDim P e) := by unfold HasDim; infer_instance

def lineAll : W → Bool := fun _ => true
def lineNone : W → Bool := fun w => w == (false, false)
def lineA : W → Bool := fun w => w == (false, false) || w == (true, false)
def lineB : W → Bool := fun w => w == (false, false) || w == (false, true)

theorem lineAll_line : Line lineAll := by decide
theorem lineNone_line : Line lineNone := by decide
theorem lineA_line : Line lineA := by decide
theorem lineB_line : Line lineB := by decide

/-- lines that meet the counts at each `d`: `W` and `W` at 19; `A` and `B` at the others -/
theorem models_19 : Hyp260 19 lineAll (fun _ => lineAll) :=
  ⟨lineAll_line, fun _ => lineAll_line, by decide, fun _ => by decide, fun _ => by decide⟩

theorem models_11 : Hyp260 11 lineA (fun _ => lineB) :=
  ⟨lineA_line, fun _ => lineB_line, by decide, fun _ => by decide, fun _ => by decide⟩

theorem models_43 : Hyp260 43 lineA (fun _ => lineB) :=
  ⟨lineA_line, fun _ => lineB_line, by decide, fun _ => by decide, fun _ => by decide⟩

theorem models_67 : Hyp260 67 lineA (fun _ => lineB) :=
  ⟨lineA_line, fun _ => lineB_line, by decide, fun _ => by decide, fun _ => by decide⟩

theorem models_163 : Hyp260 163 lineA (fun _ => lineB) :=
  ⟨lineA_line, fun _ => lineB_line, by decide, fun _ => by decide, fun _ => by decide⟩

/-- the counts 1 and 1 alone do not fix the dimension: the same line twice gives dimension 1, two lines give 0 -/
theorem mutant_counts_only : cnt lineA = 1 ∧ cnt lineB = 1 ∧ HasDim (Sel lineA lineA) 1 ∧ HasDim (Sel lineA lineB) 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- a set of two nonzero classes is not a line, so counts of 2 are excluded -/
theorem mutant_two_classes : ¬ Line (fun w : W => w == (false, false) || w == (true, false) || w == (false, true)) := by
  intro h
  have := h.2 (true, false) (false, true) (by decide) (by decide)
  exact absurd this (by decide)

/-- at `d = 19` one count of 1 gives dimension at most 1: `W` and a line of 1 nonzero class give 1 -/
theorem mutant_d19 : cnt lineAll = 3 ∧ cnt lineA = 1 ∧ ¬ HasDim (Sel lineAll lineA) 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- the dimension is determined: `2^e = 2^e'` gives `e = e'` -/
theorem hasDim_unique {P : W → Bool} {e e' : Nat} (h : HasDim P e) (h' : HasDim P e') : e = e' :=
  (Nat.pow_right_inj (by decide : 1 < 2)).mp (h.symm.trans h')

end ThetaLaws.Ternary.Inert260

#print axioms ThetaLaws.Ternary.Inert260.cnt_cases
#print axioms ThetaLaws.Ternary.Inert260.d19_from_counts
#print axioms ThetaLaws.Ternary.Inert260.sel2_dim
#print axioms ThetaLaws.Ternary.Inert260.cnt_b_19
#print axioms ThetaLaws.Ternary.Inert260.sel2_same
#print axioms ThetaLaws.Ternary.Inert260.models_19
#print axioms ThetaLaws.Ternary.Inert260.models_11
#print axioms ThetaLaws.Ternary.Inert260.mutant_counts_only
#print axioms ThetaLaws.Ternary.Inert260.mutant_two_classes
#print axioms ThetaLaws.Ternary.Inert260.mutant_d19
#print axioms ThetaLaws.Ternary.Inert260.hasDim_unique
