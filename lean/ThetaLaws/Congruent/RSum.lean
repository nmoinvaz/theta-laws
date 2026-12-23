import Init.Grind.Ring.Basic

/-!
# Finite sums in a commutative ring

`rsum f n = f 0 + ... + f (n-1)` in any `Lean.Grind.CommRing`, with the rules the Gauss-sum files use: linearity,
the swap of a double sum, the collapse of a sum with one nonzero term, and invariance under a permutation of
`[0, n)` (`rsum_perm`, by the injectivity argument of `ThetaLaws.Congruences.fermat_nat`).
-/

namespace ThetaLaws.Congruent.RSum

open Lean.Grind

section

variable {R : Type} [CommRing R]

local instance instNatCastRS : NatCast R := Semiring.natCast
local instance instIntCastRS : IntCast R := Ring.intCast

/-- `f 0 + ... + f (n-1)` -/
def rsum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => rsum f n + f n

theorem rsum_zero (f : Nat → R) : rsum f 0 = 0 := rfl

theorem rsum_succ (f : Nat → R) (n : Nat) : rsum f (n + 1) = rsum f n + f n := rfl

theorem rsum_congr {f g : Nat → R} {n : Nat} (h : ∀ x, x < n → f x = g x) : rsum f n = rsum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, rsum_succ, ih (fun x hx => h x (by omega)), h n (by omega)]

theorem rsum_add (f g : Nat → R) (n : Nat) : rsum (fun x => f x + g x) n = rsum f n + rsum g n := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

theorem rsum_sub (f g : Nat → R) (n : Nat) : rsum (fun x => f x - g x) n = rsum f n - rsum g n := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

theorem rsum_neg (f : Nat → R) (n : Nat) : rsum (fun x => -f x) n = -rsum f n := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_left (c : R) (f : Nat → R) (n : Nat) : rsum (fun x => c * f x) n = c * rsum f n := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_right (c : R) (f : Nat → R) (n : Nat) : rsum (fun x => f x * c) n = rsum f n * c := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_const_zero (n : Nat) : rsum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih]; grind

theorem rsum_swap (f : Nat → Nat → R) (m n : Nat) :
    rsum (fun x => rsum (fun y => f x y) n) m = rsum (fun y => rsum (fun x => f x y) m) n := by
  induction m with
  | zero => simp only [rsum_zero]; exact (rsum_const_zero n).symm.trans (rsum_congr (fun _ _ => rfl))
  | succ m ih => rw [rsum_succ, ih, ← rsum_add]; exact rsum_congr (fun y _ => by rw [rsum_succ])

/-- a sum with one nonzero term -/
theorem rsum_single (c : R) {k n : Nat} (hk : k < n) : rsum (fun x => if x = k then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rsum_succ]
    by_cases h : k = n
    · subst h
      have : rsum (fun x => if x = k then c else 0) k = 0 := by
        rw [rsum_congr (g := fun _ => (0 : R)) (fun x hx => by simp [show x ≠ k by omega])]
        exact rsum_const_zero k
      rw [this]; simp; grind
    · have h' : ¬ n = k := fun e => h e.symm
      rw [ih (by omega)]; simp [h']; grind

/-- `Σ_x [x = k] F x = F k` -/
theorem rsum_ite_eq (F : Nat → R) {k n : Nat} (hk : k < n) :
    rsum (fun x => if x = k then F x else 0) n = F k := by
  have : rsum (fun x => if x = k then F x else 0) n = rsum (fun x => if x = k then F k else 0) n :=
    rsum_congr (fun x _ => by by_cases h : x = k <;> simp [h])
  rw [this]; exact rsum_single (F k) hk

theorem rsum_eq_foldr (f : Nat → R) (n : Nat) : rsum f n = ((List.range n).map f).foldr (· + ·) 0 := by
  have key : ∀ (l : List R) (c : R), l.foldr (· + ·) c = l.foldr (· + ·) 0 + c := by
    intro l c
    induction l with
    | nil => simp; grind
    | cons a l ih => simp only [List.foldr_cons, ih]; grind
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rsum_succ, ih, List.range_succ, List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [key]; grind

theorem rsum_perm (f : Nat → R) (g : Nat → Nat) (n : Nat) (hlt : ∀ x, x < n → g x < n)
    (hinj : ∀ x, x < n → ∀ y, y < n → g x = g y → x = y) : rsum (fun x => f (g x)) n = rsum f n := by
  rw [rsum_eq_foldr, rsum_eq_foldr]
  have hnd : ((List.range n).map g).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp_of_mem (fun hx hy hne he =>
      hne (hinj _ (List.mem_range.1 hx) _ (List.mem_range.1 hy) he))
  have hsub : ((List.range n).map g) ⊆ List.range n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact List.mem_range.2 (hlt x (List.mem_range.1 hx))
  have hsup : ∀ y ∈ List.range n, y ∈ (List.range n).map g := by
    intro y hy
    refine Classical.byContradiction fun hn => ?_
    have hsub' : (List.range n).map g ⊆ (List.range n).erase y := fun z hz =>
      (List.mem_erase_of_ne (fun h => hn (by rw [← h]; exact hz))).2 (hsub hz)
    have h1 := hnd.length_le_of_subset hsub'
    rw [List.length_erase_of_mem hy] at h1
    have h2 : ((List.range n).map g).length = (List.range n).length := List.length_map ..
    have h3 := List.length_pos_of_mem hy
    omega
  have hperm : ((List.range n).map g).Perm (List.range n) :=
    (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 (fun y => ⟨fun h => hsub h, hsup y⟩)
  have h2 := hperm.map f
  have h3 : (List.range n).map (fun x => f (g x)) = ((List.range n).map g).map f := by rw [List.map_map]; rfl
  rw [h3]
  exact (h2.foldr_eq' (fun x _ y _ z => by grind) 0)

end

end ThetaLaws.Congruent.RSum

#print axioms ThetaLaws.Congruent.RSum.rsum
#print axioms ThetaLaws.Congruent.RSum.rsum_zero
#print axioms ThetaLaws.Congruent.RSum.rsum_succ
#print axioms ThetaLaws.Congruent.RSum.rsum_congr
#print axioms ThetaLaws.Congruent.RSum.rsum_add
#print axioms ThetaLaws.Congruent.RSum.rsum_sub
#print axioms ThetaLaws.Congruent.RSum.rsum_neg
#print axioms ThetaLaws.Congruent.RSum.rsum_mul_left
#print axioms ThetaLaws.Congruent.RSum.rsum_mul_right
#print axioms ThetaLaws.Congruent.RSum.rsum_const_zero
#print axioms ThetaLaws.Congruent.RSum.rsum_swap
#print axioms ThetaLaws.Congruent.RSum.rsum_single
#print axioms ThetaLaws.Congruent.RSum.rsum_ite_eq
#print axioms ThetaLaws.Congruent.RSum.rsum_eq_foldr
#print axioms ThetaLaws.Congruent.RSum.rsum_perm
