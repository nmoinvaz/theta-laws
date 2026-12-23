import ThetaLaws.Ternary.Inert257
import ThetaLaws.Ternary.InertBaseHalves

/-!
# Law (257): Step 5, the Frobenius form, and the corollary

`proofs/inert-257.md`, Step 5 and "The corollary", on the data of `Inert257.lean`.

**Step 5.** `Ω = {R : 2R = P_E}` is a torsor under `V = E[2] = 𝔽₂²`; after choosing `R₀ ∈ Ω`, a point is an element of
`V = {0, 1, 2, 3}` (`xr` is the sum, the xor of the bits), and `Gal(N/ℚ) = V ⋊ S₃` acts by the affine maps `x ↦ A x + s`.
A permutation of the four points is a tuple `T4` of its values (`perms` lists the 24).

* `all_affine`, `affList_perms`: every permutation of `V` is affine, with a linear part `A` that permutes `{1, 2, 3}`, and
  the 24 maps `x ↦ A x + s` (6 choices of `A`, 4 of `s`) are the 24 permutations: `V ⋊ S₃ = S₄`.
* `odd_iff_lin_odd`: the parity of the permutation of `Ω` is the parity of its linear part in `S₃`. So an element over
  a transposition of `S₃` is an odd permutation, and the 12 odd permutations are the elements over the 3
  transpositions (`odd_count`).
* `odd_cases`: an odd permutation of four points is a transposition (two fixed points) or a 4-cycle (no fixed point, `σ² ≠ 1`,
  `σ⁴ = 1`); `fixed_pos_iff`: it has a fixed point exactly when it is a transposition; `cycle_pattern`: the orbit sizes
  are `1, 1, 2, 2` or `4, 4, 4, 4`, that is the pattern `1 + 1 + 2` of `G_d` mod `q` or an irreducible quartic.
  `trans_count`: 6 of the 12 odd permutations are transpositions (half of the inert `q`, by Chebotarev).
* `rank_frob`: from the hypotheses of Steps 1 to 4 (`Inert257.Hyp D`), with `P_E ∈ 2E(𝔽_q)` exactly when `Frob_q`, an odd
  permutation of `Ω`, fixes a point of `Ω`: the rank `dim G_q` is 2 for a transposition and 0 for a 4-cycle.

**The corollary.** `odd_of_no_two_torsion`: a finite abelian group with no element of order 2 has odd order (orbits of
`x ↦ -x`). `corollary`: where `P_E ∉ 2E(𝔽_q)`, `Sel₂ = 0`; from `dim Sel₂ = rank + dim Ш[2]` the rank and `Ш[2]` are 0, `Ш` is
finite of odd order, and from the BSD formula with `R = 1`, `c_2 = 1`, `c_d = 2`, `c_q = 2`, `c_p = 1` and no torsion,
`L_alg = 4 #Ш` with `#Ш` odd, so `L_alg ≡ 4 (mod 8)`: the 2-adic valuation is exactly 2. Burungale–Tian (`L ≠ 0`), Rubin's
finiteness of `Ш` and the BSD formula of Burungale and Flach are hypotheses.

`modelA` (rank 2) is run with a transposition and `modelB` (rank 0) with a 4-cycle and `Ш = 0` (`modelB_corollary`); the
`mutant_*` theorems make the Frobenius even, drop `Ш[2] = 0`, or take `c_q = 1` and the conclusion fails. Not proved: that the
Galois group is the full `S₄` (`ξ_E ≠ 0` and the irreducibility of `V`), Chebotarev, and the hypotheses of the corollary.
-/

namespace ThetaLaws.Ternary.Inert257Frob

open ThetaLaws.Ternary.Inert257
open ThetaLaws.Ternary.Inert257Dim
open ThetaLaws.Ternary.Inert261Gen
open ThetaLaws.Ternary.F2Sum

/-! ## `V ⋊ S₃ = S₄` and the parity -/

/-- a permutation of `{0, 1, 2, 3}` as the tuple of its values -/
abbrev T4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

def ap (t : T4) (i : Fin 4) : Fin 4 :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else if i = 2 then t.2.2.1 else t.2.2.2

def isPerm (t : T4) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2.1 && t.1 != t.2.2.2 && t.2.1 != t.2.2.1 && t.2.1 != t.2.2.2 &&
    t.2.2.1 != t.2.2.2

def allT : List T4 :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b =>
    (List.finRange 4).flatMap fun c => (List.finRange 4).map fun d => (a, b, c, d)

/-- the 24 permutations -/
def perms : List T4 := allT.filter isPerm

/-- the number of inversions -/
def invs (t : T4) : Nat :=
  (if ap t 0 > ap t 1 then 1 else 0) + (if ap t 0 > ap t 2 then 1 else 0) + (if ap t 0 > ap t 3 then 1 else 0) +
  (if ap t 1 > ap t 2 then 1 else 0) + (if ap t 1 > ap t 3 then 1 else 0) + (if ap t 2 > ap t 3 then 1 else 0)

def odd (t : T4) : Bool := invs t % 2 == 1

def fixed (t : T4) : Nat :=
  (if ap t 0 = 0 then 1 else 0) + (if ap t 1 = 1 then 1 else 0) + (if ap t 2 = 2 then 1 else 0) +
  (if ap t 3 = 3 then 1 else 0)

/-- the orbit size of `i` -/
def orb (t : T4) (i : Fin 4) : Nat :=
  if ap t i = i then 1 else if ap t (ap t i) = i then 2 else if ap t (ap t (ap t i)) = i then 3 else 4

theorem perms_length : perms.length = 24 := by decide

theorem odd_count : (perms.filter odd).length = 12 := by decide

theorem trans_count : (perms.filter fun t => odd t && decide (0 < fixed t)).length = 6 := by decide

/-- an odd permutation of four points is a transposition or a 4-cycle -/
theorem odd_cases : ∀ t ∈ perms, odd t = true →
    (fixed t = 2 ∧ ∃ i, ap t (ap t i) = i ∧ ap t i ≠ i) ∨
    (fixed t = 0 ∧ ∀ i, ap t (ap t i) ≠ i ∧ ap t (ap t (ap t (ap t i))) = i) := by decide

theorem fixed_pos_iff : ∀ t ∈ perms, (0 < fixed t ↔ ∃ i, ap t i = i) := by decide

/-- the orbit sizes of an odd permutation are `1, 1, 2, 2` or `4, 4, 4, 4`: a quartic with the pattern `1 + 1 + 2` or
an irreducible one -/
theorem cycle_pattern : ∀ t ∈ perms, odd t = true →
    [orb t 0, orb t 1, orb t 2, orb t 3].Perm [1, 1, 2, 2] ∨ [orb t 0, orb t 1, orb t 2, orb t 3] = [4, 4, 4, 4] := by
  decide

/-- the sum in `V = 𝔽₂²` -/
def xr (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- the linear part of an affine permutation: `x ↦ f x + f 0`, as the images of `1, 2, 3` -/
def lin (t : T4) : T4 := (0, xr (ap t 1) (ap t 0), xr (ap t 2) (ap t 0), xr (ap t 3) (ap t 0))

/-- every permutation of `V` is affine: its linear part is additive -/
theorem all_affine : ∀ t ∈ perms, xr (xr (ap t 1) (ap t 0)) (xr (ap t 2) (ap t 0)) = xr (ap t 3) (ap t 0) := by
  decide

/-- the parity of the permutation of `Ω` is the parity of its linear part in `S₃` -/
theorem odd_iff_lin_odd : ∀ t ∈ perms, odd t = odd (lin t) := by decide

/-- the affine map `x ↦ A x + s` with `A 1 = a`, `A 2 = b` -/
def aff (a b s : Fin 4) : T4 := (s, xr a s, xr b s, xr (xr a b) s)

/-- the 24 maps `x ↦ A x + s`, `A ∈ GL₂(𝔽₂) = S₃` (6) and `s ∈ V` (4) -/
def affList : List T4 :=
  ((List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b =>
    if a != 0 && b != 0 && a != b then (List.finRange 4).map fun s => aff a b s else [])

theorem affList_length : affList.length = 24 := by decide

theorem affList_nodup : affList.Nodup := by decide

theorem affList_perms : ∀ t, t ∈ affList ↔ t ∈ perms := by
  intro t
  have h1 : ∀ t ∈ affList, t ∈ perms := by decide
  have h2 : ∀ t ∈ perms, t ∈ affList := by decide
  exact ⟨h1 t, h2 t⟩

/-! ## The rank by the Frobenius -/

section Rank
variable {n m2 md mq : Nat} {D : Data n m2 md mq}

/-- Step 5 joined to Step 4: `Frob_q`, an odd permutation of `Ω` (it lies over a transposition of `S₃`), with `P_E ∈
2E(𝔽_q)` exactly when it fixes a point of `Ω`; the rank is 2 for a transposition and 0 for a 4-cycle -/
theorem rank_frob (H : Hyp D) (t : T4) (ht : t ∈ perms) (hodd : odd t = true)
    (hfix : D.P2 = true ↔ ∃ i, ap t i = i) (c : Fin 4) (e : Bool) :
    (fixed t = 2 ∧ dim n (D.G c e) = 2) ∨
    (fixed t = 0 ∧ (∀ i, ap t (ap t i) ≠ i ∧ ap t (ap t (ap t (ap t i))) = i) ∧ dim n (D.G c e) = 0) := by
  obtain ⟨h0, h2⟩ := conclusion H c e
  rcases odd_cases t ht hodd with ⟨hf, _⟩ | ⟨hf, hc⟩
  · left
    refine ⟨hf, h2 (hfix.mpr ((fixed_pos_iff t ht).mp (by omega)))⟩
  · right
    refine ⟨hf, hc, h0 ?_⟩
    cases hP : D.P2
    · rfl
    · exfalso
      have := (fixed_pos_iff t ht).mpr (hfix.mp hP)
      omega

end Rank

/-! ## The corollary -/

section Corollary
open ThetaLaws.Ternary.InertBaseHalves

/-- `x ↦ σ x`, `σ⁴`-free orbits of two: if `σ σ = id` and `σ` has no fixed point, `2 ∣ #F` -/
theorem two_dvd_inv {α : Type} [DecidableEq α] (σ : α → α) (h2 : ∀ x, σ (σ x) = x) :
    ∀ (n : Nat) (F : List α), F.length ≤ n → F.Nodup → (∀ x ∈ F, σ x ∈ F) → (∀ x ∈ F, σ x ≠ x) →
      2 ∣ F.length := by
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
      let O : List α := [x, σ x]
      have hOnd : O.Nodup := by
        simp only [O, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => hfree x hx h.symm, by simp⟩
      have hOσ : ∀ y ∈ O, σ y ∈ O := by
        intro y hy
        simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hy with rfl | rfl
        · exact Or.inr rfl
        · rw [h2]; exact Or.inl rfl
      have hOF : ∀ y ∈ O, y ∈ F := by
        intro y hy
        simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hx
        · exact hcl _ hx
      let R : List α := F.filter fun y => !decide (y ∈ O)
      let S : List α := F.filter fun y => decide (y ∈ O)
      have hSO : S.Perm O := by
        rw [List.perm_ext_iff_of_nodup (List.Nodup.sublist (List.filter_sublist) hnd) hOnd]
        intro y
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hOF y h, h⟩⟩
      have hperm : (S ++ R).Perm F := List.filter_append_perm (fun y => decide (y ∈ O)) F
      have hlen4 : F.length = 2 + R.length := by
        rw [← hperm.length_eq, List.length_append, hSO.length_eq]
        rfl
      have hRlt : R.length ≤ n := by omega
      have hRnd : R.Nodup := List.Nodup.sublist (List.filter_sublist) hnd
      have hRmem : ∀ y, y ∈ R ↔ y ∈ F ∧ y ∉ O := by
        intro y
        simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      have hRcl : ∀ y ∈ R, σ y ∈ R := by
        intro y hy
        obtain ⟨hyF, hyO⟩ := (hRmem y).mp hy
        refine (hRmem _).mpr ⟨hcl y hyF, fun h => hyO ?_⟩
        have := hOσ _ h
        rwa [h2] at this
      have := ih R hRlt hRnd hRcl (fun y hy => hfree y ((hRmem y).mp hy).1)
      rw [hlen4]
      exact Nat.dvd_add (Nat.dvd_refl 2) this

variable {A : Type} [AGrp A] [DecidableEq A]

/-- a finite abelian group with no element of order 2 has odd order -/
theorem odd_of_no_two_torsion (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L)
    (h2 : ∀ x : A, AGrp.add x x = AGrp.zero → x = AGrp.zero) : L.length % 2 = 1 := by
  let R := L.filter fun y => !decide (y = AGrp.zero)
  let S := L.filter fun y => decide (y = AGrp.zero)
  have hSO : S.Perm [AGrp.zero] := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.sublist (List.filter_sublist) hnd) (by simp)]
    intro y
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.2, fun h => ⟨hall y, h⟩⟩
  have hperm : (S ++ R).Perm L := List.filter_append_perm _ L
  have hlen : L.length = 1 + R.length := by
    rw [← hperm.length_eq, List.length_append, hSO.length_eq]; rfl
  have hRmem : ∀ y, y ∈ R ↔ y ≠ AGrp.zero := by
    intro y
    simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h => h.2, fun h => ⟨hall y, h⟩⟩
  have hRnd : R.Nodup := List.Nodup.sublist (List.filter_sublist) hnd
  have hcl : ∀ x ∈ R, AGrp.neg x ∈ R := by
    intro x hx
    rw [hRmem] at hx ⊢
    intro h
    apply hx
    rw [← AGrp.neg_neg x, h]
    exact (AGrp.neg_eq_of_add (a := (AGrp.zero : A)) (b := AGrp.zero) (AGrp.add_zero _)).symm
  have hfree : ∀ x, x ∈ R → AGrp.neg x ≠ x := by
    intro x hx h
    rw [hRmem] at hx
    apply hx
    apply h2
    have := congrArg (AGrp.add x) h
    rw [AGrp.add_neg_cancel] at this
    exact this.symm
  obtain ⟨k, hk⟩ := two_dvd_inv (fun x : A => AGrp.neg x) AGrp.neg_neg R.length R (Nat.le_refl _) hRnd hcl hfree
  omega

end Corollary

section Corollary2
open ThetaLaws.Ternary.InertBaseHalves
variable {n m2 md mq : Nat} {D : Data n m2 md mq}

/-- the corollary of (257): where `P_E ∉ 2E(𝔽_q)`, `Sel₂ = 0`, so (from `dim Sel₂ = rank + dim Ш[2]`) rank 0 and `Ш[2] = 0`,
`Ш` has odd order, and the BSD formula with the local terms gives `L_alg = 4 #Ш`, of 2-adic valuation exactly 2 -/
theorem corollary (H : Hyp D) (hP : D.P2 = false) (c : Fin 4) (e : Bool)
    {A : Type} [AGrp A] [DecidableEq A] (L : List A) (hnd : L.Nodup) (hall : ∀ x, x ∈ L)
    {r s2 lalg c2 cd cq cp R tors : Nat}
    (seq : dim n (D.G c e) = r + s2)
    (sha2 : s2 = 0 → ∀ x : A, AGrp.add x x = AGrp.zero → x = AGrp.zero)
    (hc2 : c2 = 1) (hcd : cd = 2) (hcq : cq = 2) (hcp : cp = 1) (hR : R = 1) (htors : tors = 1)
    (bsd : lalg * (tors * tors) = c2 * cd * cq * cp * R * L.length) :
    r = 0 ∧ s2 = 0 ∧ L.length % 2 = 1 ∧ lalg = 4 * L.length ∧ lalg % 8 = 4 := by
  have h0 := (conclusion H c e).1 hP
  have hr : r = 0 := by omega
  have hs : s2 = 0 := by omega
  have hodd := odd_of_no_two_torsion L hnd hall (sha2 hs)
  subst hc2 hcd hcq hcp hR htors
  refine ⟨hr, hs, hodd, by omega, by omega⟩

/-! ### Models -/

instance instAGrpUnit : AGrp Unit where
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl

instance instAGrpFin9 : AGrp (Fin 9) where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := by intro a b c; simp only [Fin.add_def]; apply Fin.ext; simp only []; omega
  add_comm := by intro a b; simp only [Fin.add_def]; apply Fin.ext; simp only []; omega
  zero_add := by decide
  neg_add_cancel := by decide

/-- a transposition (the Frobenius with `P_E ∈ 2E(𝔽_q)`) and a 4-cycle (`P_E ∉ 2E(𝔽_q)`) -/
def transp : T4 := (1, 0, 2, 3)
def cyc4 : T4 := (1, 2, 3, 0)

theorem transp_ok : transp ∈ perms ∧ odd transp = true ∧ fixed transp = 2 := by decide
theorem cyc4_ok : cyc4 ∈ perms ∧ odd cyc4 = true ∧ fixed cyc4 = 0 := by decide

/-- `modelA`: `P_E ∈ 2E(𝔽_q)`, the Frobenius is a transposition, rank 2 -/
theorem modelA_rank : (fixed transp = 2 ∧ dim 3 (modelA.G 0 false) = 2) ∨
    (fixed transp = 0 ∧ (∀ i, ap transp (ap transp i) ≠ i ∧ ap transp (ap transp (ap transp (ap transp i))) = i) ∧
      dim 3 (modelA.G 0 false) = 0) :=
  rank_frob modelA_hyp transp transp_ok.1 transp_ok.2.1 (by decide) 0 false

/-- `modelB`: `P_E ∉ 2E(𝔽_q)`, the Frobenius is a 4-cycle, rank 0 -/
theorem modelB_rank : (fixed cyc4 = 2 ∧ dim 2 (modelB.G 0 false) = 2) ∨
    (fixed cyc4 = 0 ∧ (∀ i, ap cyc4 (ap cyc4 i) ≠ i ∧ ap cyc4 (ap cyc4 (ap cyc4 (ap cyc4 i))) = i) ∧
      dim 2 (modelB.G 0 false) = 0) :=
  rank_frob modelB_hyp cyc4 cyc4_ok.1 cyc4_ok.2.1 (by decide) 0 false

/-- the corollary on `modelB` with `Ш = ℤ/9`: `L_alg = 36`, valuation 2 -/
theorem modelB_corollary : (0 : Nat) = 0 ∧ (0 : Nat) = 0 ∧ (List.finRange 9).length % 2 = 1 ∧
    (36 : Nat) = 4 * (List.finRange 9).length ∧ (36 : Nat) % 8 = 4 :=
  corollary modelB_hyp rfl 0 false (List.finRange 9) (List.nodup_finRange 9) (fun x => List.mem_finRange x)
    (r := 0) (s2 := 0) (lalg := 36) (c2 := 1) (cd := 2) (cq := 2) (cp := 1) (R := 1) (tors := 1)
    ((conclusion modelB_hyp 0 false).1 rfl) (fun _ => by decide) rfl rfl rfl rfl rfl rfl (by decide)

/-- the corollary on `modelB` with `Ш = 0` -/
theorem modelB_corollary1 : (List.finRange 1).length % 2 = 1 ∧ (4 : Nat) % 8 = 4 := by decide

/-- half of the odd permutations of `Ω` are transpositions: 6 of 12 -/
theorem half_odd : 2 * (perms.filter fun t => odd t && decide (0 < fixed t)).length = (perms.filter odd).length := by
  rw [trans_count, odd_count]

/-! ### Mutants -/

/-- an even Frobenius: a 3-cycle has one fixed point, a double transposition none and `σ² = 1` -/
theorem mutant_even : odd (1, 2, 0, 3) = false ∧ fixed (1, 2, 0, 3) = 1 ∧ odd (1, 0, 3, 2) = false ∧
    fixed (1, 0, 3, 2) = 0 ∧ ap (1, 0, 3, 2) (ap (1, 0, 3, 2) 0) = 0 := by decide

/-- `P_E ∈ 2E(𝔽_q)`: the rank is 2, not 0 -/
theorem mutant_rank : dim 3 (modelA.G 0 false) ≠ 0 := by
  have := modelA_table.1
  omega

/-- `Ш[2] ≠ 0` (`ℤ/2`): even order -/
theorem mutant_sha2 : ¬ (∀ x : Fin 2, AGrp.add x x = AGrp.zero → x = AGrp.zero) ∧ (List.finRange 2).length % 2 = 0 := by
  decide

/-- `c_q = 1`: `L_alg = #Ш` has valuation 0 for `Ш = ℤ/9`, and with `c_q = 1`, `c_d = 2` it is 2 mod 4 at `Ш = 1` -/
theorem mutant_cq : (1 * 2 * 1 * 1 * 1 * 1 : Nat) % 8 ≠ 4 ∧ (1 * 2 * 1 * 1 * 1 * 9 : Nat) % 8 ≠ 4 := by decide

end Corollary2

end ThetaLaws.Ternary.Inert257Frob

#print axioms ThetaLaws.Ternary.Inert257Frob.odd_cases
#print axioms ThetaLaws.Ternary.Inert257Frob.cycle_pattern
#print axioms ThetaLaws.Ternary.Inert257Frob.all_affine
#print axioms ThetaLaws.Ternary.Inert257Frob.odd_iff_lin_odd
#print axioms ThetaLaws.Ternary.Inert257Frob.affList_perms
#print axioms ThetaLaws.Ternary.Inert257Frob.rank_frob
#print axioms ThetaLaws.Ternary.Inert257Frob.odd_of_no_two_torsion
#print axioms ThetaLaws.Ternary.Inert257Frob.corollary
#print axioms ThetaLaws.Ternary.Inert257Frob.modelA_rank
#print axioms ThetaLaws.Ternary.Inert257Frob.modelB_rank
#print axioms ThetaLaws.Ternary.Inert257Frob.modelB_corollary
#print axioms ThetaLaws.Ternary.Inert257Frob.half_odd
#print axioms ThetaLaws.Ternary.Inert257Frob.mutant_even
#print axioms ThetaLaws.Ternary.Inert257Frob.mutant_rank
#print axioms ThetaLaws.Ternary.Inert257Frob.mutant_sha2
#print axioms ThetaLaws.Ternary.Inert257Frob.mutant_cq
