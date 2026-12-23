import ThetaLaws.Ternary.Inert262Lemma2Gen
import ThetaLaws.Ternary.Inert261Gen

/-!
# Law (262): Lemma 2 as a basis

`inert-262.md`, Lemma 2, part 2. `Inert262Lemma2Gen.lean` gives, for `φ ≠ 0` in `𝔽₂^{m+1}` of weight at most 2, a `Family`:
`m` nonzero vectors of `φ^⊥` with pairwise disjoint supports. This file proves that such a family is a basis of `φ^⊥`.

* `independent`: nonzero vectors of `𝔽₂ⁿ` with pairwise disjoint supports are linearly independent (`lincomb s y` is the
  combination `Σ sᵢ yᵢ`).
* `perp_card`: for `φ ≠ 0` in `𝔽₂^{m+1}`, `φ^⊥` has `2^m` elements. The translation by a unit vector `e_c` with
  `φ_c = 1` swaps the elements of `φ^⊥` with those outside it.
* `family_basis`: for a `Family φ y`, `lincomb` is a bijection of `𝔽₂^m` onto `φ^⊥`: it maps into `φ^⊥`, is injective
  by `independent`, and `φ^⊥` has `2^m` elements, so it is onto (a list without repeats inside a list of the same length).
* `lemma2_basis`: for `φ ≠ 0` there is a basis of `φ^⊥` of vectors with pairwise disjoint supports exactly when
  `wt φ ≤ 2`, by `lemma2_general`.

The `mutant_*` theorems show that independence fails when the supports overlap and when a vector is zero, that
`φ = 0` has `2^{m+1}` elements in `φ^⊥`, and that a family of `m - 1` vectors does not span.
-/

namespace ThetaLaws.Ternary.Inert262Lemma2Basis

open ThetaLaws.Ternary.F2Sum
open ThetaLaws.Ternary

/-- `Σ sᵢ yᵢ` -/
def lincomb {m n : Nat} (s : Vec m) (y : Fin m → Vec n) : Vec n := fun c => xsum m fun i => s i && y i c

theorem dot_eq {n : Nat} (x y : Vec n) : Inert262Lemma2Gen.dot x y = Inert261Gen.dot x y := rfl

/-! ## Independence -/

/-- nonzero vectors with pairwise disjoint supports are linearly independent -/
theorem independent {m n : Nat} {y : Fin m → Vec n} (hne : ∀ i, y i ≠ zero n)
    (hd : ∀ i j, i ≠ j → ∀ c, ¬ (y i c = true ∧ y j c = true)) (s : Vec m) (h : lincomb s y = zero n) :
    s = zero m := by
  funext i
  obtain ⟨c, hc⟩ := Inert262Lemma2Gen.exists_true_of_ne_zero (hne i)
  have h1 := congrFun h c
  simp only [lincomb, zero] at h1
  rw [xsum_single m _ i] at h1
  · simpa [hc, zero] using h1
  · intro j hj
    have : y j c = false := by
      cases hh : y j c
      · rfl
      · exact absurd ⟨hc, hh⟩ (hd i j (fun e => hj e.symm) c)
    simp [this]

theorem lincomb_add {m n : Nat} (s s' : Vec m) (y : Fin m → Vec n) :
    lincomb (Inert261Gen.vadd s s') y = Inert261Gen.vadd (lincomb s y) (lincomb s' y) := by
  funext c
  simp only [lincomb, Inert261Gen.vadd]
  rw [← xsum_xor]
  refine xsum_congr fun i => ?_
  cases s i <;> cases s' i <;> cases y i c <;> rfl

theorem lincomb_inj {m n : Nat} {y : Fin m → Vec n} (hne : ∀ i, y i ≠ zero n)
    (hd : ∀ i j, i ≠ j → ∀ c, ¬ (y i c = true ∧ y j c = true)) {s s' : Vec m} (h : lincomb s y = lincomb s' y) :
    s = s' := by
  have h0 : lincomb (Inert261Gen.vadd s s') y = zero n := by
    rw [lincomb_add, h]
    exact Inert261Gen.vadd_self _
  have := independent hne hd _ h0
  have h2 := congrArg (Inert261Gen.vadd s') this
  rw [Inert261Gen.vadd_comm s s', Inert261Gen.vadd_cancel_left, Inert261Gen.vadd_zero] at h2
  exact h2

theorem dot_lincomb {m n : Nat} (φ : Vec n) (s : Vec m) (y : Fin m → Vec n) (h : ∀ i, Inert261Gen.dot φ (y i) = false) :
    Inert261Gen.dot φ (lincomb s y) = false := by
  unfold Inert261Gen.dot lincomb
  have e : ∀ c, (φ c && xsum m fun i => s i && y i c) = xsum m fun i => φ c && (s i && y i c) := fun c =>
    (xsum_and_left m (φ c) _).symm
  rw [xsum_congr e, xsum_swap n m]
  rw [← xsum_false m]
  refine xsum_congr fun i => ?_
  have := h i
  unfold Inert261Gen.dot at this
  have e2 : ∀ c, (φ c && (s i && y i c)) = (s i && (φ c && y i c)) := fun c => by
    cases φ c <;> cases s i <;> cases y i c <;> rfl
  rw [xsum_congr e2, xsum_and_left, this]
  simp

/-! ## `|φ^⊥| = 2^{k-1}` -/

theorem csum_one : ∀ n : Nat, Inert261Gen.csum n (fun _ => 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [Inert261Gen.csum]
    rw [csum_one n, Nat.pow_succ]
    omega

theorem cnt_compl (n : Nat) (p : Vec n → Bool) :
    Inert261Gen.cnt n p + Inert261Gen.cnt n (fun x => !p x) = 2 ^ n := by
  unfold Inert261Gen.cnt
  rw [← Inert261Gen.csum_add, ← csum_one n]
  refine Inert261Gen.csum_congr n fun x => ?_
  cases h : p x <;> simp [Inert261Gen.b2n, h]

/-- for `φ ≠ 0` in `𝔽₂^{m+1}`, `φ^⊥` has `2^m` elements -/
theorem perp_card (m : Nat) (φ : Vec (m + 1)) (hφ : φ ≠ zero (m + 1)) :
    Inert261Gen.cnt (m + 1) (fun x => !Inert261Gen.dot φ x) = 2 ^ m := by
  obtain ⟨c, hc⟩ := Inert262Lemma2Gen.exists_true_of_ne_zero hφ
  have hshift : ∀ x, Inert261Gen.dot φ (Inert261Gen.vadd x (Inert261Gen.unitv c)) = !Inert261Gen.dot φ x := by
    intro x
    rw [Inert261Gen.dot_vadd_right, Inert261Gen.dot_unit, hc]
    cases Inert261Gen.dot φ x <;> rfl
  have h1 : Inert261Gen.cnt (m + 1) (fun x => Inert261Gen.dot φ x) =
      Inert261Gen.cnt (m + 1) (fun x => !Inert261Gen.dot φ x) := by
    unfold Inert261Gen.cnt
    rw [← Inert261Gen.csum_shift (m + 1) (Inert261Gen.unitv c)]
    refine Inert261Gen.csum_congr _ fun x => ?_
    show Inert261Gen.b2n (Inert261Gen.dot φ (Inert261Gen.vadd x (Inert261Gen.unitv c))) =
      Inert261Gen.b2n (!Inert261Gen.dot φ x)
    rw [hshift]
  have h2 := cnt_compl (m + 1) (fun x => Inert261Gen.dot φ x)
  rw [h1, Nat.pow_succ] at h2
  omega

/-! ## The basis -/

/-- a `Family` is a basis of `φ^⊥`: `lincomb` maps `𝔽₂^m` into `φ^⊥`, injectively, and onto it -/
theorem family_basis {m : Nat} {φ : Vec (m + 1)} (hφ : φ ≠ zero (m + 1)) {y : Fin m → Vec (m + 1)}
    (hF : Inert262Lemma2Gen.Family φ y) :
    (∀ s, Inert261Gen.dot φ (lincomb s y) = false) ∧ (∀ s, lincomb s y = zero (m + 1) → s = zero m) ∧
      (∀ x, Inert261Gen.dot φ x = false → ∃ s, lincomb s y = x) ∧
      Inert261Gen.cnt (m + 1) (fun x => !Inert261Gen.dot φ x) = 2 ^ m := by
  obtain ⟨hy, hd⟩ := hF
  have hne : ∀ i, y i ≠ zero (m + 1) := fun i => (hy i).2
  have hin : ∀ s, Inert261Gen.dot φ (lincomb s y) = false := fun s =>
    dot_lincomb φ s y fun i => (hy i).1
  refine ⟨hin, independent hne hd, ?_, perp_card m φ hφ⟩
  intro x hx
  refine Classical.byContradiction fun hno => ?_
  have hnot : ∀ s, lincomb s y ≠ x := fun s hs => hno ⟨s, hs⟩
  let L : List (Vec (m + 1)) := (Inert261Gen.allVec m).map fun s => lincomb s y
  have hL : L.Nodup :=
    List.Pairwise.map (fun s => lincomb s y) (fun s s' h hh => h (lincomb_inj hne hd hh)) (Inert261Gen.nodup_allVec m)
  have hxL : x ∉ L := by
    intro hm
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hm
    exact hnot s hs
  have hP : ((Inert261Gen.allVec (m + 1)).filter fun x => !Inert261Gen.dot φ x).Nodup :=
    List.Pairwise.filter _ (Inert261Gen.nodup_allVec (m + 1))
  have hsub : (x :: L) ⊆ (Inert261Gen.allVec (m + 1)).filter fun x => !Inert261Gen.dot φ x := by
    intro z hz
    rw [List.mem_filter]
    refine ⟨Inert261Gen.mem_allVec _ z, ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [hx]
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hz
      simp [hin s]
  have hlen := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨hxL, hL⟩) hsub
  have hc := Inert261Gen.cnt_eq_length (m + 1) (fun x => !Inert261Gen.dot φ x)
  rw [perp_card m φ hφ] at hc
  simp only [List.length_cons, L, List.length_map, Inert261Gen.length_allVec] at hlen
  omega

/-- Lemma 2, part 2, as a basis: for `φ ≠ 0` in `𝔽₂^{m+1}`, `φ^⊥` has a basis of `m` nonzero vectors with pairwise
disjoint supports exactly when `wt φ ≤ 2` -/
theorem lemma2_basis (m : Nat) (φ : Vec (m + 1)) (hφ : φ ≠ zero (m + 1)) :
    (∃ y : Fin m → Vec (m + 1), (∀ i, Inert261Gen.dot φ (y i) = false ∧ y i ≠ zero (m + 1)) ∧
        (∀ i j, i ≠ j → ∀ c, ¬ (y i c = true ∧ y j c = true)) ∧
        (∀ s, lincomb s y = zero (m + 1) → s = zero m) ∧
        (∀ x, Inert261Gen.dot φ x = false → ∃ s, lincomb s y = x)) ↔ Inert262Lemma2Gen.wt φ ≤ 2 := by
  constructor
  · rintro ⟨y, hy, hd, -, -⟩
    exact (Inert262Lemma2Gen.lemma2_general m φ hφ).mp ⟨y, hy, hd⟩
  · intro hw
    obtain ⟨y, hF⟩ := (Inert262Lemma2Gen.lemma2_general m φ hφ).mpr hw
    obtain ⟨-, hi, hs, -⟩ := family_basis hφ hF
    exact ⟨y, hF.1, hF.2, hi, hs⟩

/-! ## Mutants, at `m = 2` -/

def yOverlap : Fin 3 → Vec 3 := fun i c => decide (c.val ≠ i.val)

/-- `011, 101, 110` have overlapping supports and sum to zero: independence needs disjoint supports -/
theorem mutant_overlap : (∀ i, yOverlap i ≠ zero 3) ∧ ∃ s : Vec 3, s ≠ zero 3 ∧ lincomb s yOverlap = zero 3 := by
  refine ⟨fun i h => ?_, fun _ => true, fun h => ?_, ?_⟩
  · have := (Inert261Gen.isZ_iff 3 _).mpr h
    clear h
    revert this
    revert i
    decide
  · have := (Inert261Gen.isZ_iff 3 _).mpr h
    revert this
    decide
  · exact (Inert261Gen.isZ_iff 3 _).mp (by decide)

def yZero : Fin 2 → Vec 3 := fun i c => decide (i.val = 1 ∧ c.val = 0)

/-- the first vector of the family is zero: its supports are disjoint, and `s = (1, 0)` is a relation -/
theorem mutant_zero_vector : (∀ i j, i ≠ j → ∀ c, ¬ (yZero i c = true ∧ yZero j c = true)) ∧
    ∃ s : Vec 2, s ≠ zero 2 ∧ lincomb s yZero = zero 3 := by
  refine ⟨?_, fun i => decide (i.val = 0), fun h => ?_, ?_⟩
  · intro i j hij c
    revert i j c
    decide
  · have := (Inert261Gen.isZ_iff 2 _).mpr h
    revert this
    decide
  · exact (Inert261Gen.isZ_iff 3 _).mp (by decide)

/-- `φ = 0`: `φ^⊥` is everything, `2^{m+1}` and not `2^m` elements -/
theorem mutant_phi_zero : Inert261Gen.cnt 3 (fun x => !Inert261Gen.dot (zero 3) x) = 8 := by decide

/-- a family of `m - 1 = 1` vector does not span `φ^⊥` for `φ = 110`: `φ^⊥` has 4 elements, the span 2 -/
theorem mutant_short :
    let φ : Vec 3 := fun c => decide (c.val ≠ 2)
    let y : Fin 1 → Vec 3 := fun _ c => decide (c.val = 2)
    ∃ x : Vec 3, Inert261Gen.dot φ x = false ∧ ∀ s ∈ Inert261Gen.allVec 1, ∃ c, lincomb s y c ≠ x c := by
  intro φ y
  exact ⟨fun _ => true, by decide, by decide⟩

end ThetaLaws.Ternary.Inert262Lemma2Basis

#print axioms ThetaLaws.Ternary.Inert262Lemma2Basis.independent
#print axioms ThetaLaws.Ternary.Inert262Lemma2Basis.perp_card
#print axioms ThetaLaws.Ternary.Inert262Lemma2Basis.family_basis
#print axioms ThetaLaws.Ternary.Inert262Lemma2Basis.lemma2_basis
