/-!
# The two halves of `P_E` mod `q`, for `q ≡ 3 (mod 4)`

`proofs/inert-base.md`, Remark (1) after Step 4 and the last paragraph of Corollary 4: when `4 ∣ q + 1` the two halves
`H, H + e₁` of `P_E` in `E(𝔽_q)` give the same bit `[H ∉ 2E(𝔽_q)]`, which is `[P_E ∉ 4E(𝔽_q)]`.

`A = E(𝔽_q)` is a finite abelian group (`AGrp`, with a nodup list `L` of all its elements) of order `#A = q + 1`
divisible by 4, whose only element of order 2 is `e = e₁` (`E[2]` has one rational point at inert `q`: the Frobenius is a
transposition).

* `four_dvd`: for two commuting involutions `τ, ν` of a type, with `x, τ x, ν x, τ ν x` pairwise distinct for each `x` of a
  nodup list `F` closed under both, `4 ∣ #F`; by removing one orbit of four at a time.
* `e_mem_two`: `A` finite abelian, `e ≠ 0`, `2e = 0`, every `x` with `2x = 0` is `0` or `e`, and `4 ∣ #A` give `e ∈ 2A`.
  With `τ x = x + e` and `ν x = -x`, if `e ∉ 2A` the elements other than `0, e` fall into orbits of four, so `#A ≡ 2 (mod 4)`.
* `half_same`: once `e ∈ 2A`, `H ∈ 2A` exactly when `H + e ∈ 2A`; `half_iff_four`: for `2H = P`, `H ∈ 2A` exactly when
  `P ∈ 4A`; `halves` joins the three with `e_mem_two`, so both halves give `[P ∈ 4A]`.

The `mutant_*` theorems drop one hypothesis on a model and the conclusion fails: `A = ℤ/2` (order not divisible by 4),
`A = (ℤ/2)²` (three elements of order 2), `ℤ/6` with `e = 3` (`#A ≡ 2` mod 4), and the halves of `ℤ/2` without
`e ∈ 2A`. `ℤ/4` and `ℤ/12` are models in which all hypotheses hold, so `e ∈ 2A`. Not proved: that `E(𝔽_q)` has these
properties.
-/

namespace ThetaLaws.Ternary.InertBaseHalves

/-! ## Orbits of four -/

theorem four_dvd {α : Type} [DecidableEq α] (τ ν : α → α) (hτ : ∀ x, τ (τ x) = x) (hν : ∀ x, ν (ν x) = x)
    (hc : ∀ x, ν (τ x) = τ (ν x)) :
    ∀ (n : Nat) (F : List α), F.length ≤ n → F.Nodup → (∀ x ∈ F, τ x ∈ F ∧ ν x ∈ F) →
      (∀ x ∈ F, x ≠ τ x ∧ x ≠ ν x ∧ x ≠ τ (ν x)) → 4 ∣ F.length := by
  intro n
  induction n with
  | zero =>
    intro F hlen _ _ _
    have : F = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst this; exact ⟨0, rfl⟩
  | succ n ih =>
    intro F hlen hnd hcl hfree
    by_cases hemp : F = []
    · subst hemp; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil F hemp
      obtain ⟨f1, f2, f3⟩ := hfree x hx
      let O : List α := [x, τ x, ν x, τ (ν x)]
      have hτx : τ x ≠ ν x := fun h => f3 (by rw [← h, hτ])
      have hτν : τ x ≠ τ (ν x) := fun h => f2 (by have := congrArg τ h; rwa [hτ, hτ] at this)
      have hνν : ν x ≠ τ (ν x) := by
        intro h
        have h1 := (hfree (ν x) (hcl x hx).2).1
        exact h1 h
      have hOnd : O.Nodup := by
        simp only [O, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨⟨f1, f2, f3⟩, ⟨hτx, hτν⟩, hνν, by simp⟩
      -- the closure of `O` under `τ` and `ν`
      have hOτ : ∀ y ∈ O, τ y ∈ O := by
        intro y hy
        simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · rw [hτ]; exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hτ]; exact Or.inr (Or.inr (Or.inl rfl))
      have hOν : ∀ y ∈ O, ν y ∈ O := by
        intro y hy
        simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hc]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hν]; exact Or.inl rfl
        · rw [← hc, hν]; exact Or.inr (Or.inl rfl)
      have hOF : ∀ y ∈ O, y ∈ F := by
        intro y hy
        simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hx
        · exact (hcl _ hx).1
        · exact (hcl _ hx).2
        · exact (hcl _ (hcl _ hx).2).1
      let R : List α := F.filter fun y => !decide (y ∈ O)
      let S : List α := F.filter fun y => decide (y ∈ O)
      have hSO : S.Perm O := by
        rw [List.perm_ext_iff_of_nodup (List.Nodup.sublist (List.filter_sublist) hnd) hOnd]
        intro y
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hOF y h, h⟩⟩
      have hperm : (S ++ R).Perm F := List.filter_append_perm (fun y => decide (y ∈ O)) F
      have hlen4 : F.length = 4 + R.length := by
        rw [← hperm.length_eq, List.length_append, hSO.length_eq]
        rfl
      have hRlt : R.length ≤ n := by omega
      have hRnd : R.Nodup := List.Nodup.sublist (List.filter_sublist) hnd
      have hRmem : ∀ y, y ∈ R ↔ y ∈ F ∧ y ∉ O := by
        intro y
        simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      have hRcl : ∀ y ∈ R, τ y ∈ R ∧ ν y ∈ R := by
        intro y hy
        obtain ⟨hyF, hyO⟩ := (hRmem y).mp hy
        refine ⟨(hRmem _).mpr ⟨(hcl y hyF).1, fun h => hyO ?_⟩, (hRmem _).mpr ⟨(hcl y hyF).2, fun h => hyO ?_⟩⟩
        · have := hOτ _ h; rwa [hτ] at this
        · have := hOν _ h; rwa [hν] at this
      have hRfree : ∀ y ∈ R, y ≠ τ y ∧ y ≠ ν y ∧ y ≠ τ (ν y) := fun y hy => hfree y ((hRmem y).mp hy).1
      have := ih R hRlt hRnd hRcl hRfree
      rw [hlen4]
      exact Nat.dvd_add (Nat.dvd_refl 4) this

/-! ## A finite abelian group -/

class AGrp (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  neg_add_cancel : ∀ a : A, add (neg a) a = zero

namespace AGrp
variable {A : Type} [AGrp A]

theorem add_zero (a : A) : add a zero = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : A) : add a (neg a) = zero := by rw [add_comm, neg_add_cancel]

theorem add_left_cancel {a b c : A} (h : add a b = add a c) : b = c := by
  have := congrArg (add (neg a)) h
  rwa [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at this

theorem neg_neg (a : A) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_eq_of_add {a b : A} (h : add a b = zero) : b = neg a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg_cancel]

theorem add_swap (a b c d : A) : add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem neg_add (a b : A) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_eq_of_add
  calc add (add a b) (add (neg a) (neg b)) = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (add b (neg a)) (neg b)) := by rw [← add_assoc b (neg a) (neg b)]
    _ = add a (add (add (neg a) b) (neg b)) := by rw [add_comm b (neg a)]
    _ = add a (add (neg a) (add b (neg b))) := by rw [add_assoc (neg a) b (neg b)]
    _ = add (add a (neg a)) (add b (neg b)) := by rw [← add_assoc]
    _ = zero := by rw [add_neg_cancel, add_neg_cancel, zero_add]

end AGrp

open AGrp

variable {A : Type} [AGrp A] [DecidableEq A]

/-- `e ∈ 2A`: `A` finite (the nodup list `L` of all its elements) with `4 ∣ #A`, `e ≠ 0` the only element of order 2 -/
theorem e_mem_two (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (h4 : 4 ∣ L.length) (e : A)
    (he0 : e ≠ zero) (hee : add e e = zero) (h2 : ∀ x, add x x = zero → x = zero ∨ x = e) :
    ∃ g, add g g = e := by
  by_cases hex : ∃ g ∈ L, add g g = e
  · obtain ⟨g, _, hg⟩ := hex
    exact ⟨g, hg⟩
  have hno' : ∀ g, add g g ≠ e := fun g h => hex ⟨g, hall g, h⟩
  exfalso
  have hnege : neg e = e := (neg_eq_of_add hee).symm
  let p : A → Bool := fun y => decide (y = zero ∨ y = e)
  let S := L.filter p
  let R := L.filter fun y => !p y
  have hperm : (S ++ R).Perm L := List.filter_append_perm p L
  have hSnd : S.Nodup := List.Nodup.sublist (List.filter_sublist) hnd
  have hSO : S.Perm [zero, e] := by
    rw [List.perm_ext_iff_of_nodup hSnd (by simp [he0.symm])]
    intro y
    simp only [S, p, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.2, fun h => ⟨hall y, h⟩⟩
  have hlen : L.length = 2 + R.length := by
    rw [← hperm.length_eq, List.length_append, hSO.length_eq]; rfl
  have hRmem : ∀ y, y ∈ R ↔ y ≠ zero ∧ y ≠ e := by
    intro y
    simp only [R, p, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_or]
    exact ⟨fun h => h.2, fun h => ⟨hall y, h⟩⟩
  have hRnd : R.Nodup := List.Nodup.sublist (List.filter_sublist) hnd
  have hτ : ∀ x : A, add (add x e) e = x := fun x => by rw [add_assoc, hee, add_zero]
  have hc : ∀ x : A, neg (add x e) = add (neg x) e := fun x => by rw [neg_add, hnege]
  have hcl : ∀ x ∈ R, add x e ∈ R ∧ neg x ∈ R := by
    intro x hx
    obtain ⟨h0, h1⟩ := (hRmem x).mp hx
    refine ⟨(hRmem _).mpr ⟨?_, ?_⟩, (hRmem _).mpr ⟨?_, ?_⟩⟩
    · intro h
      have h' : e = neg x := neg_eq_of_add h
      apply h1
      rw [← neg_neg x, ← h', hnege]
    · intro h
      apply h0
      have h' : add e x = add e zero := by rw [add_comm e x, h, add_zero]
      exact add_left_cancel h'
    · intro h
      apply h0
      rw [← neg_neg x, h]
      exact (neg_eq_of_add (a := zero) (b := zero) (add_zero zero)).symm
    · intro h
      apply h1
      rw [← neg_neg x, h, hnege]
  have hfree : ∀ x ∈ R, x ≠ add x e ∧ x ≠ neg x ∧ x ≠ add (neg x) e := by
    intro x hx
    obtain ⟨h0, h1⟩ := (hRmem x).mp hx
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply he0
      exact add_left_cancel (a := x) (by rw [add_zero]; exact h.symm)
    · intro h
      have hx2 : add x x = zero := (congrArg (add x) h).trans (add_neg_cancel x)
      rcases h2 x hx2 with h' | h'
      · exact h0 h'
      · exact h1 h'
    · intro h
      apply hno' x
      have h' := congrArg (fun y => add y x) h
      rw [h']
      rw [add_assoc, add_comm e x, ← add_assoc, neg_add_cancel, zero_add]
  have h44 := four_dvd (fun x => add x e) neg hτ neg_neg (fun x => hc x) R.length R (Nat.le_refl _) hRnd hcl hfree
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb⟩ := h44
  omega

/-! ## The two halves -/

omit [DecidableEq A] in
/-- `x ∈ 2A` -/
def Twice (x : A) : Prop := ∃ g, add g g = x

omit [DecidableEq A] in
/-- `x ∈ 4A` -/
def Fourfold (x : A) : Prop := ∃ g, add (add g g) (add g g) = x

omit [DecidableEq A] in
/-- the halves `H` and `H + e` of a point are both in `2A` or both not, once `e ∈ 2A` -/
theorem half_same (e : A) (hee : add e e = zero) (he : Twice e) (H : A) : Twice H ↔ Twice (add H e) := by
  obtain ⟨ge, hge⟩ := he
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨add g ge, ?_⟩
    rw [add_swap, hg, hge]
  · rintro ⟨g, hg⟩
    refine ⟨add g ge, ?_⟩
    have h1 : H = add (add H e) e := by rw [add_assoc, hee, add_zero]
    rw [add_swap, hg, hge]
    exact h1.symm

omit [DecidableEq A] in
/-- for a half `H` of `P` (`2H = P`), `H ∈ 2A` exactly when `P ∈ 4A`, once `e ∈ 2A` -/
theorem half_iff_four (e : A) (h2 : ∀ x, add x x = zero → x = zero ∨ x = e)
    (he : Twice e) (H P : A) (hP : add H H = P) : Twice H ↔ Fourfold P := by
  obtain ⟨ge, hge⟩ := he
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [hg, hP]⟩
  · rintro ⟨g, hg⟩
    obtain ⟨y, hyd⟩ : ∃ y, y = add H (neg (add g g)) := ⟨_, rfl⟩
    have hy : add y y = zero := by
      rw [hyd, add_swap, hP, ← hg, ← neg_add, add_neg_cancel]
    have hH : H = add y (add g g) := by
      rw [hyd, add_assoc, neg_add_cancel, add_zero]
    rcases h2 y hy with h | h
    · refine ⟨g, ?_⟩
      rw [h, zero_add] at hH
      exact hH.symm
    · refine ⟨add g ge, ?_⟩
      rw [h] at hH
      rw [add_swap, hge, hH, add_comm]

/-- with `2H = P`: the bit `[H ∈ 2A]` is the same for both halves `H`, `H + e`, and is `[P ∈ 4A]` -/
theorem halves (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (h4 : 4 ∣ L.length) (e : A)
    (he0 : e ≠ zero) (hee : add e e = zero) (h2 : ∀ x, add x x = zero → x = zero ∨ x = e) (H P : A)
    (hP : add H H = P) :
    (Twice H ↔ Twice (add H e)) ∧ (Twice H ↔ Fourfold P) ∧ (Twice (add H e) ↔ Fourfold P) := by
  have he : Twice e := e_mem_two L hnd hall h4 e he0 hee h2
  have hP' : add (add H e) (add H e) = P := by rw [add_swap, hP, hee, add_zero]
  have h1 := half_same e hee he H
  have h3 := half_iff_four e h2 he H P hP
  exact ⟨h1, h3, h1.symm.trans h3⟩

/-! ## Models and mutants -/

instance : AGrp (Fin 4) := ⟨0, (· + ·), (- ·), by decide, by decide, by decide, by decide⟩
instance : AGrp (Fin 12) := ⟨0, (· + ·), (- ·), by decide +kernel, by decide +kernel, by decide, by decide⟩
instance : AGrp (Fin 2) := ⟨0, (· + ·), (- ·), by decide, by decide, by decide, by decide⟩
instance : AGrp (Fin 6) := ⟨0, (· + ·), (- ·), by decide, by decide, by decide, by decide⟩
theorem f2assoc : ∀ x y z : Fin 2, x + y + z = x + (y + z) := by decide
theorem f2comm : ∀ x y : Fin 2, x + y = y + x := by decide

instance : AGrp (Fin 2 × Fin 2) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  add_assoc a b c := Prod.ext (f2assoc _ _ _) (f2assoc _ _ _)
  add_comm a b := Prod.ext (f2comm _ _) (f2comm _ _)
  zero_add a := Prod.ext (Fin.zero_add _) (Fin.zero_add _)
  neg_add_cancel a := Prod.ext ((by decide : ∀ x : Fin 2, -x + x = 0) a.1) ((by decide : ∀ x : Fin 2, -x + x = 0) a.2)

/-- `ℤ/4`, `e = 2`: every hypothesis holds, and `e = 1 + 1` -/
theorem model_Z4 : ∃ g : Fin 4, g + g = 2 :=
  e_mem_two (List.finRange 4) (List.nodup_finRange 4) (fun x => List.mem_finRange x) (by decide) 2 (by decide)
    (by decide) (by decide)

/-- `ℤ/12`, `e = 6`: the group of order `q + 1` at `q = 11`, with one element of order 2 -/
theorem model_Z12 : ∃ g : Fin 12, g + g = 6 :=
  e_mem_two (List.finRange 12) (List.nodup_finRange 12) (fun x => List.mem_finRange x) (by decide) 6 (by decide)
    (by decide) (by decide)

/-- `ℤ/2` with `e = 1` (order not divisible by 4): `e ∉ 2A` -/
theorem mutant_Z2 : ¬ ∃ g : Fin 2, g + g = 1 := by decide

/-- `ℤ/6` with `e = 3` (`#A ≡ 2` mod 4): `e ∉ 2A`, and every other hypothesis holds -/
theorem mutant_Z6 : (3 : Fin 6) ≠ 0 ∧ (3 : Fin 6) + 3 = 0 ∧ (∀ x : Fin 6, x + x = 0 → x = 0 ∨ x = 3) ∧
    ¬ ∃ g : Fin 6, g + g = 3 := by decide

/-- `(ℤ/2)²` with `e = (1, 0)` (three elements of order 2, order 4): `e ∉ 2A`; the hypothesis that `e` is the only
element of order 2 fails -/
theorem mutant_klein : ¬ (∀ a b : Fin 2, (a + a, b + b) = (0, 0) → (a, b) = (0, 0) ∨ (a, b) = (1, 0)) ∧
    ¬ ∃ a b : Fin 2, (a + a, b + b) = (1, 0) := by decide

/-- without `e ∈ 2A` the halves differ: in `ℤ/2`, `H = 0` and `H + e = 1` have `0 ∈ 2A` and `1 ∉ 2A` -/
theorem mutant_halves : (∃ g : Fin 2, g + g = 0) ∧ ¬ ∃ g : Fin 2, g + g = 0 + 1 := by decide

end ThetaLaws.Ternary.InertBaseHalves

#print axioms ThetaLaws.Ternary.InertBaseHalves.four_dvd
#print axioms ThetaLaws.Ternary.InertBaseHalves.e_mem_two
#print axioms ThetaLaws.Ternary.InertBaseHalves.half_same
#print axioms ThetaLaws.Ternary.InertBaseHalves.half_iff_four
#print axioms ThetaLaws.Ternary.InertBaseHalves.halves
#print axioms ThetaLaws.Ternary.InertBaseHalves.model_Z4
#print axioms ThetaLaws.Ternary.InertBaseHalves.model_Z12
#print axioms ThetaLaws.Ternary.InertBaseHalves.mutant_Z2
#print axioms ThetaLaws.Ternary.InertBaseHalves.mutant_Z6
#print axioms ThetaLaws.Ternary.InertBaseHalves.mutant_klein
