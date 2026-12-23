import ThetaLaws.Ternary.InertLocal2Words

/-!
# The local term at `d`, at every `d ≡ 3 (mod 8)`

`inert-local2.md`, Step 6. `InertLocal2Words.lean` checks the word `φ̂ t̂ φ̂⁻¹ t̂^{-d}` at `d = 11, 19, 43, 67, 163`. Here the
word and the list `pairs d` of the pairs `(γ_φ, γ_t)` depend on `d` only through `γ_t^d` and `t̂^d`, with `γ_t` over a
transposition of `GL₂(𝔽₂)`. Each such `γ_t` has `γ_t^8 = 1` and each lift `t̂ = (γ_t, 0)` in the extension by the
cocycle `R_Γ` has `t̂^8 = 1`, for both `Ω` (`period_check`, an order bound for `t̂`). So `γ_t^d = γ_t^{d mod 8}` and
`t̂^d = t̂^{d mod 8}` (`pw_mod`, `lpow_mod`, from the associativity of `Γ` and of the extension), and for `d ≡ 3 (mod 8)`
both are the values at `d = 3`: `pairs_mod` and `word_mod`. Then `words_all` gives, for every `d ≡ 3 (mod 8)`, the 24 + 24
pairs, the word trivial at the 24 pairs with `γ_t` of order 4, for both `Ω`, and nontrivial at 12 of the 24 pairs of
order 2 per `Ω`. `d = 3` is checked in `base3`, with `d = 11, 19, 43, 67, 163` the five values of `InertLocal2Words`.

The `mutant_*` theorems show that the modulus 8 is needed: `period_sharp` has lifts `t̂` with `t̂⁴ ≠ 1`, and at
`d = 7 ≡ 3 (mod 4)` and `d = 5` the word is nontrivial at all 24 pairs with `γ_t` of order 4, for both `Ω`, though the 48 pairs
are those of `d = 3`.
-/

namespace ThetaLaws.Ternary.InertLocal2Mod8

open ThetaLaws.Ternary.InertLocal2S4 ThetaLaws.Ternary.InertLocal2Words

/-- the elements over a transposition of `GL₂(𝔽₂)` -/
def T : List G := elems.filter fun g => taus.contains (mat g)

/-! ## The period -/

theorem period_check : omegas.all (fun om => T.all fun g => lpow (R om) (g, false) 8 == lone) = true := by
  decide +kernel

theorem pw_period_check : T.all (fun g => pw g 8 == one) = true := by decide +kernel

theorem mem_of_T {g : G} (h : g ∈ T) : g ∈ elems := by
  simp only [T, List.mem_filter] at h
  exact h.1

theorem mulG_mem {g h : G} (hg : g ∈ elems) (hh : h ∈ elems) : mulG g h ∈ elems := by
  have := mul_closed
  simp only [List.all_eq_true, List.contains_iff_mem] at this
  exact this g hg h hh

theorem one_in : one ∈ elems := by
  have := one_mem
  simpa using this

theorem pw_mem {g : G} (hg : g ∈ elems) : ∀ n, pw g n ∈ elems
  | 0 => one_in
  | n + 1 => mulG_mem (pw_mem hg n) hg

theorem pw_add {g : G} (hg : g ∈ elems) (a : Nat) : ∀ b, pw g (a + b) = mulG (pw g a) (pw g b)
  | 0 => by
    have := one_mul_elems
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    exact (((this _ (pw_mem hg a)).2)).symm
  | b + 1 => by
    show mulG (pw g (a + b)) g = mulG (pw g a) (mulG (pw g b) g)
    rw [pw_add hg a b, mulG_assoc (pw_mem hg a) (pw_mem hg b) hg]

theorem pw_mod {g : G} (hg : g ∈ elems) (h8 : pw g 8 = one) (d : Nat) : pw g d = pw g (d % 8) := by
  have key : ∀ n, pw g (n + 8) = pw g n := fun n => by
    rw [Nat.add_comm, pw_add hg 8 n, h8]
    have := one_mul_elems
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    exact (this _ (pw_mem hg n)).1
  induction d using Nat.strongRecOn with
  | _ d ih =>
    by_cases hd : d < 8
    · rw [Nat.mod_eq_of_lt hd]
    · have e : d = (d - 8) + 8 := by omega
      rw [e, key, ih (d - 8) (by omega), Nat.add_mod_right]

theorem lmul_mem {r : G → G → Bool} {x y : E} (hx : x.1 ∈ elems) (hy : y.1 ∈ elems) : (lmul r x y).1 ∈ elems :=
  mulG_mem hx hy

theorem lone_mem : lone.1 ∈ elems := one_in

theorem lpow_mem {r : G → G → Bool} {x : E} (hx : x.1 ∈ elems) : ∀ n, (lpow r x n).1 ∈ elems
  | 0 => lone_mem
  | n + 1 => lmul_mem (lpow_mem hx n) hx

theorem lmul_lone {r : G → G → Bool} (hg : groupBool r = true) {y : E} (hy : y.1 ∈ elems) : lmul r y lone = y := by
  simp only [groupBool, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
  exact (hg y.1 hy y.2 (by cases y.2 <;> simp)).1.1.2

theorem lone_lmul {r : G → G → Bool} (hg : groupBool r = true) {y : E} (hy : y.1 ∈ elems) : lmul r lone y = y := by
  simp only [groupBool, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
  exact (hg y.1 hy y.2 (by cases y.2 <;> simp)).1.1.1

theorem lpow_add {r : G → G → Bool} (hr : IsCocycle r) (hg : groupBool r = true) {x : E} (hx : x.1 ∈ elems) (a : Nat) :
    ∀ b, lpow r x (a + b) = lmul r (lpow r x a) (lpow r x b)
  | 0 => (lmul_lone hg (lpow_mem hx a)).symm
  | b + 1 => by
    show lmul r (lpow r x (a + b)) x = lmul r (lpow r x a) (lmul r (lpow r x b) x)
    rw [lpow_add hr hg hx a b, lmul_assoc hr (lpow_mem hx a) (lpow_mem hx b) hx]

theorem lpow_mod {r : G → G → Bool} (hr : IsCocycle r) (hg : groupBool r = true) {x : E} (hx : x.1 ∈ elems)
    (h8 : lpow r x 8 = lone) (d : Nat) : lpow r x d = lpow r x (d % 8) := by
  have key : ∀ n, lpow r x (n + 8) = lpow r x n := fun n => by
    rw [Nat.add_comm, lpow_add hr hg hx 8 n, h8, lone_lmul hg (lpow_mem hx n)]
  induction d using Nat.strongRecOn with
  | _ d ih =>
    by_cases hd : d < 8
    · rw [Nat.mod_eq_of_lt hd]
    · have e : d = (d - 8) + 8 := by omega
      rw [e, key, ih (d - 8) (by omega), Nat.add_mod_right]

theorem group_of_omega : ∀ om ∈ omegas, groupBool (R om) = true := by
  rw [omegas_eq]
  intro om hom
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hom
  rcases hom with rfl | rfl
  · exact group_om2
  · exact group_om1

theorem period_lpow : ∀ om ∈ omegas, ∀ g ∈ T, lpow (R om) (g, false) 8 = lone := by
  have := period_check
  simp only [List.all_eq_true, beq_iff_eq] at this
  exact this

theorem period_pw : ∀ g ∈ T, pw g 8 = one := by
  have := pw_period_check
  simp only [List.all_eq_true, beq_iff_eq] at this
  exact this

/-! ## `pairs` and `word` modulo 8 -/

theorem mem_pairs {d : Nat} {gp gt : G} : (gp, gt) ∈ pairs d ↔ gt ∈ T ∧ gp ∈ elems ∧
    (mat gp = mat one ∨ mat gp = mat gt) ∧ mulG (mulG gp gt) (ginv gp) = pw gt d := by
  simp only [pairs, T, List.mem_flatMap, List.mem_filter, List.mem_filterMap, beq_iff_eq, Bool.or_eq_true,
    List.contains_iff_mem, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨tau, htau, gt', ⟨hgt', hmat⟩, gp', ⟨hgp', hor⟩, hw, rfl, rfl⟩
    refine ⟨⟨hgt', ?_⟩, hgp', ?_, hw⟩
    · rw [hmat]; exact htau
    · rcases hor with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, hmat])
  · rintro ⟨⟨hgt, htau⟩, hgp, hor, hw⟩
    refine ⟨mat gt, htau, gt, ⟨hgt, rfl⟩, gp, ⟨hgp, ?_⟩, hw, rfl, rfl⟩
    rcases hor with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem filterMap_congr' {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem pairs_mod {d : Nat} (hd : d % 8 = 3) : pairs d = pairs 3 := by
  unfold pairs
  refine flatMap_congr' fun tau htau => flatMap_congr' fun gt hgt => filterMap_congr' fun gp _ => ?_
  have hT : gt ∈ T := by
    simp only [List.mem_filter, beq_iff_eq] at hgt
    simp only [T, List.mem_filter, List.contains_iff_mem]
    exact ⟨hgt.1, by rw [hgt.2]; exact htau⟩
  rw [pw_mod (mem_of_T hT) (period_pw gt hT) d, hd]

theorem word_mod {om : G} (hom : om ∈ omegas) {gp gt : G} (hT : gt ∈ T) {d : Nat} (hd : d % 8 = 3) :
    word (R om) gp gt d = word (R om) gp gt 3 := by
  have hr := R_cocycle om hom
  have hg := group_of_omega om hom
  unfold word
  rw [lpow_mod hr hg (x := (gt, false)) (mem_of_T hT) (period_lpow om hom gt hT) d, hd]

theorem base3_om : omegas.all (fun om => order4Ok (R om) 3 && firstOk (R om) 3 && bad2 (R om) 3 == 12) = true := by
  decide +kernel

theorem base3_cnt : (count4 3 == 24 && count2 3 == 24 && (pairs 3).length == 48) = true := by decide +kernel

theorem mem_pairs_T {d : Nat} {p : G × G} (hp : p ∈ pairs d) : p.2 ∈ T := by
  obtain ⟨gp, gt⟩ := p
  exact ((mem_pairs.mp hp).1)

theorem bad2_mod {om : G} (hom : om ∈ omegas) {d : Nat} (hd : d % 8 = 3) : bad2 (R om) d = bad2 (R om) 3 := by
  unfold bad2
  rw [pairs_mod hd]
  congr 1
  refine List.filter_congr fun p hp => ?_
  rw [word_mod hom (mem_pairs_T hp) hd]

/-- **the word at every `d ≡ 3 (mod 8)`**: the 48 pairs are 24 with `γ_t` of order 4 and 24 of order 2; the word is trivial
at the first, for both `Ω`; and at the 24 of order 2 it is nontrivial at 12 per `Ω` -/
theorem words_all {d : Nat} (hd : d % 8 = 3) :
    (count4 d = 24 ∧ count2 d = 24 ∧ (pairs d).length = 48) ∧
    (∀ om ∈ omegas, ∀ p ∈ pairs d, ord p.2 = 4 → word (R om) p.1 p.2 d = lone) ∧
    (∀ om ∈ omegas, bad2 (R om) d = 12) := by
  have hb := base3_om
  have hc := base3_cnt
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hc4, hc2⟩, hlen⟩ := hc
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  have hP := pairs_mod hd
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold count4; rw [hP]; exact hc4
  · unfold count2; rw [hP]; exact hc2
  · rw [hP]; exact hlen
  · intro om hom' p hp h4
    rw [hP] at hp
    rw [word_mod hom' (mem_pairs_T hp) hd]
    have h4ok := (hb om hom').1.1
    simp only [order4Ok, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h4ok
    rcases h4ok p hp with h | h
    · exact absurd h4 (by omega)
    · exact h
  · intro om hom'
    rw [bad2_mod hom' hd]
    exact (hb om hom').2

/-! ## Mutants -/

/-- the exponent 8 is sharp: some lift `t̂` over a transposition has `t̂⁴ ≠ 1` -/
theorem period_sharp : T.any (fun g => ord g == 4 && lpow (R om1) (g, false) 4 != lone) = true := by decide +kernel

/-- modulus 4 is not enough: `d = 7 ≡ 3 (mod 4)` has the same 48 pairs as `d = 3`, but the word is nontrivial at all 24
pairs of order 4, for both `Ω` -/
theorem mutant_mod4 : 7 % 4 = 3 % 4 ∧ (pairs 7).length = 48 ∧ bad4 (R om1) 7 = 24 ∧ bad4 (R om2) 7 = 24 := by
  decide +kernel

/-- at `d = 5 ≡ 5 (mod 8)` the word is nontrivial at all 24 pairs of order 4 as well -/
theorem mutant_d5 : bad4 (R om1) 5 = 24 ∧ bad4 (R om2) 5 = 24 := by decide +kernel

end ThetaLaws.Ternary.InertLocal2Mod8

#print axioms ThetaLaws.Ternary.InertLocal2Mod8.pairs_mod
#print axioms ThetaLaws.Ternary.InertLocal2Mod8.word_mod
#print axioms ThetaLaws.Ternary.InertLocal2Mod8.words_all
#print axioms ThetaLaws.Ternary.InertLocal2Mod8.period_sharp
#print axioms ThetaLaws.Ternary.InertLocal2Mod8.mutant_mod4
#print axioms ThetaLaws.Ternary.InertLocal2Mod8.mutant_d5
