import ThetaLaws.Ternary.InertLocal2S4

/-!
# The local terms of the cocycle `R_Γ` on `S₄`, at `d` and at the real place

`inert-local2.md`, Steps 5(e) and 6, with the group and cocycle of `InertLocal2S4.lean`. `Γ̂` is the central extension of
`Γ` by `𝔽₂` with cocycle `R_Γ`: `(g, a)(h, b) = (gh, a + b + R_Γ(g, h))` (`lmul`, associative for every cocycle by `lmul_assoc`,
with identity `lone` and inverse `linv`, checked at both `Ω` by `group_om1`, `group_om2`).

At `d`: `pairs d` lists the `(γ_φ, γ_t)` with `γ_t` over a transposition `τ` of `GL₂(𝔽₂)`, `γ_φ` over `1` or `τ`, and
`γ_φ γ_t γ_φ⁻¹ = γ_t^d`. The relation word is `φ̂ t̂ φ̂⁻¹ t̂^{-d}` for the lifts `(γ, 0)`. For `d` in
`{11, 19, 43, 67, 163}` and both `Ω` of order 3, `word_order4` proves that it is trivial at every pair with `γ_t` of
order 4 (24 pairs per `Ω`, `count_order4`), and `control_order2` that at the 24 pairs with `γ_t` of order 2 it is
nontrivial at 12 per `Ω`. At the real place, `inf_zero` proves `R_Γ(γ, γ) = 0` at the 6 elements `γ` of order 2 over a
transposition, and `control_inf` that it is 1 at the 3 elements of order 2 over the identity. The mutants: with the class
`R_Γ + sgn ∪ sgn` the word is nontrivial at all pairs of order 4 (`mutant_class`), and with `sgn ∪ q∘ξ` alone at some
(`mutant_rpsi`).
-/

namespace ThetaLaws.Ternary.InertLocal2Words

open ThetaLaws.Ternary.InertLocal2S4

abbrev E := G × Bool

def lmul (r : G → G → Bool) (x y : E) : E := (mulG x.1 y.1, x.2 ^^ y.2 ^^ r x.1 y.1)

def lone : E := (one, false)

def ginv (g : G) : G := (elems.find? fun h => mulG g h == one).getD one

def linv (r : G → G → Bool) (x : E) : E := (ginv x.1, x.2 ^^ r x.1 (ginv x.1))

def lpow (r : G → G → Bool) (x : E) : Nat → E
  | 0 => lone
  | n + 1 => lmul r (lpow r x n) x

/-- `φ̂ t̂ φ̂⁻¹ t̂^{-d}` for the lifts `(γ_φ, 0)` and `(γ_t, 0)` -/
def word (r : G → G → Bool) (gp gt : G) (d : Nat) : E :=
  lmul r (lmul r (lmul r (gp, false) (gt, false)) (linv r (gp, false))) (linv r (lpow r (gt, false) d))

def ord (g : G) : Nat := (((List.range 24).map (· + 1)).find? fun n => pw g n == one).getD 0

/-- the transpositions of `GL₂(𝔽₂)`, as elements with `v = 0` -/
def taus : List G := elems.filter fun g => !g.v0 && !g.v1 && sgn g

/-- the pairs `(γ_φ, γ_t)` over `(φ̄, τ)` with `φ̄ ∈ ⟨τ⟩` and `γ_φ γ_t γ_φ⁻¹ = γ_t^d` -/
def pairs (d : Nat) : List (G × G) :=
  taus.flatMap fun tau =>
    (elems.filter fun gt => mat gt == tau).flatMap fun gt =>
      (elems.filter fun gp => mat gp == mat one || mat gp == tau).filterMap fun gp =>
        if mulG (mulG gp gt) (ginv gp) == pw gt d then some (gp, gt) else none

/-- the elements of order 2 over a transposition -/
def gammas : List G := elems.filter fun g => ord g == 2 && taus.contains (mat g)

def ds : List Nat := [11, 19, 43, 67, 163]

/-! ## The extension is a group -/

theorem mulG_assoc {g h k : G} (hg : g ∈ elems) (hh : h ∈ elems) (hk : k ∈ elems) :
    mulG (mulG g h) k = mulG g (mulG h k) := by
  have := mul_assoc_elems
  simp only [List.all_eq_true, beq_iff_eq] at this
  exact this g hg h hh k hk

theorem lmul_assoc {r : G → G → Bool} (hr : IsCocycle r) {x y z : E} (hx : x.1 ∈ elems) (hy : y.1 ∈ elems)
    (hz : z.1 ∈ elems) : lmul r (lmul r x y) z = lmul r x (lmul r y z) := by
  have hc := hr x.1 hx y.1 hy z.1 hz
  refine Prod.ext (mulG_assoc hx hy hz) ?_
  simp only [lmul]
  revert hc
  generalize r y.1 z.1 = a
  generalize r (mulG x.1 y.1) z.1 = b
  generalize r x.1 (mulG y.1 z.1) = c
  generalize r x.1 y.1 = d
  cases x.2 <;> cases y.2 <;> cases z.2 <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

def groupBool (r : G → G → Bool) : Bool :=
  elems.all fun g => [false, true].all fun a =>
    lmul r lone (g, a) == (g, a) && lmul r (g, a) lone == (g, a) &&
    lmul r (g, a) (linv r (g, a)) == lone && lmul r (linv r (g, a)) (g, a) == lone

theorem group_om1 : groupBool (R om1) = true := by decide +kernel
theorem group_om2 : groupBool (R om2) = true := by decide +kernel

/-! ## The local term at `d` -/

def order4Ok (r : G → G → Bool) (d : Nat) : Bool :=
  (pairs d).all fun p => ord p.2 != 4 || word r p.1 p.2 d == lone

def firstOk (r : G → G → Bool) (d : Nat) : Bool := (pairs d).all fun p => (word r p.1 p.2 d).1 == one

def count4 (d : Nat) : Nat := ((pairs d).filter fun p => ord p.2 == 4).length

def count2 (d : Nat) : Nat := ((pairs d).filter fun p => ord p.2 == 2).length

def bad2 (r : G → G → Bool) (d : Nat) : Nat :=
  ((pairs d).filter fun p => ord p.2 == 2 && word r p.1 p.2 d != lone).length

def bad4 (r : G → G → Bool) (d : Nat) : Nat :=
  ((pairs d).filter fun p => ord p.2 == 4 && word r p.1 p.2 d != lone).length

theorem count_check : ds.all (fun d => count4 d == 24 && count2 d == 24 && (pairs d).length == 48) = true := by
  decide +kernel

theorem order4_check : ds.all (fun d => order4Ok (R om1) d && order4Ok (R om2) d && firstOk (R om1) d && firstOk (R om2) d) = true := by
  decide +kernel

theorem control2_check : ds.all (fun d => bad2 (R om1) d == 12 && bad2 (R om2) d == 12) = true := by decide +kernel

/-- the number of pairs with `γ_t` of order 4 -/
theorem count_order4 : ∀ d ∈ ds, count4 d = 24 := by
  have := count_check
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  intro d hd
  exact (this d hd).1.1

/-- `φ̂ t̂ φ̂⁻¹ t̂^{-d}` is trivial at every pair with `γ_t` of order 4, for both `Ω` of order 3 -/
theorem word_order4 : ∀ om ∈ omegas, ∀ d ∈ ds, ∀ p ∈ pairs d, ord p.2 = 4 → word (R om) p.1 p.2 d = lone := by
  have := order4_check
  simp only [List.all_eq_true, Bool.and_eq_true] at this
  rw [omegas_eq]
  intro om hom d hd p hp h4
  have key : ∀ om', (om' = om1 ∨ om' = om2) → order4Ok (R om') d = true := by
    rintro om' (rfl | rfl)
    · exact (this d hd).1.1.1
    · exact (this d hd).1.1.2
  have hom' : om = om1 ∨ om = om2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hom
    rcases hom with h | h
    · exact Or.inr h
    · exact Or.inl h
  have := key om hom'
  simp only [order4Ok, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this p hp with h | h
  · exact absurd h4 (by omega)
  · exact h

/-- control: at the 24 pairs with `γ_t` of order 2 the word is nontrivial at 12 per `Ω` -/
theorem control_order2 : ∀ d ∈ ds, count2 d = 24 ∧ bad2 (R om1) d = 12 ∧ bad2 (R om2) d = 12 := by
  have h1 := count_check
  have h2 := control2_check
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  intro d hd
  exact ⟨(h1 d hd).1.2, (h2 d hd).1, (h2 d hd).2⟩

/-- the word is `(1, z)` at every pair: the obstruction is the central bit `z` -/
theorem word_first : ∀ d ∈ ds, firstOk (R om1) d = true ∧ firstOk (R om2) d = true := by
  have := order4_check
  simp only [List.all_eq_true, Bool.and_eq_true] at this
  intro d hd
  exact ⟨(this d hd).1.2, (this d hd).2⟩

/-- mutant: with the class `R_Γ + sgn ∪ sgn` the word is nontrivial at all 24 pairs with `γ_t` of order 4, for each `Ω` -/
theorem mutant_class : ∀ d ∈ ds, bad4 (fun g h => R om1 g h ^^ sgnCup g h) d = 24 ∧
    bad4 (fun g h => R om2 g h ^^ sgnCup g h) d = 24 := by
  have : ds.all (fun d => bad4 (fun g h => R om1 g h ^^ sgnCup g h) d == 24 &&
      bad4 (fun g h => R om2 g h ^^ sgnCup g h) d == 24) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-- mutant: with `sgn ∪ q∘ξ` alone (not a cocycle) the word is nontrivial at 6 of the 24 pairs of order 4 -/
theorem mutant_rpsi : bad4 rpsi 11 = 6 := by decide +kernel

/-! ## The local term at the real place -/

theorem gammas_length : gammas.length = 6 := by decide +kernel

/-- `R_Γ(γ, γ) = 0` at the elements of order 2 over a transposition, for both `Ω` -/
theorem inf_zero : ∀ om ∈ omegas, ∀ g ∈ gammas, R om g g = false := by
  have h : omegas.all (fun om => gammas.all fun g => !R om g g) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.not_eq_true'] at h
  exact h

/-- control: over the identity, the elements of order 2 (the 3 translations) have `R_Γ(γ, γ) = 1` -/
theorem control_inf : omegas.all (fun om => (elems.filter fun g => ord g == 2 && mat g == mat one).all
    (fun g => R om g g) && (elems.filter fun g => ord g == 2 && mat g == mat one).length == 3) = true := by
  decide +kernel

end ThetaLaws.Ternary.InertLocal2Words

#print axioms ThetaLaws.Ternary.InertLocal2Words.lmul_assoc
#print axioms ThetaLaws.Ternary.InertLocal2Words.word_order4
#print axioms ThetaLaws.Ternary.InertLocal2Words.control_order2
#print axioms ThetaLaws.Ternary.InertLocal2Words.inf_zero
