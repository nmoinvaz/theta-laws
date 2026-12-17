import ThetaLaws.TwoAdic.Lemma11DualA
import ThetaLaws.TwoAdic.Lemma11DualB
import ThetaLaws.TwoAdic.Lemma11
import ThetaLaws.TwoAdic.Transpose

/-!
# Lemma 11, `dim Sel_(z₇) = dim Sel_(z̄₇)`, at every `k`

The transpose of the `z̄₇` matrix with `t = a'` has the core of the `z₇` matrix with `t = a` (`Bits7.off_swap`, from
`c_ij + c_ji = a_ia_j + a'_ia'_j`), and its row sums are the `z̄₇` matrix's column sums. With the 320 checked cases
and `kerN_transpose`, `lemma11_dual` gives equal kernels for the `iso` matrix with `t = a` and the `1 − iso` matrix
with `t = a'`, at every `k`.
-/

namespace ThetaLaws.TwoAdic

theorem all_step {α : Type} (l : List α) (p : α → Bool) (n m : Nat) (h1 : ((l.drop n).take m).all p = true)
    (h2 : (l.drop (n + m)).all p = true) : (l.drop n).all p = true := by
  rw [← List.take_append_drop m (l.drop n), List.all_append, h1, Bool.true_and, List.drop_drop]
  exact h2

/-- **All 320 cases of the dual pass** -/
theorem lemma11_dual_cases : ∀ d ∈ duals7, d.check = true := by
  have h : (duals7.drop 0).all (·.check) = true :=
    all_step _ _ 0 40 lemma11_dual_0 <| all_step _ _ 40 40 lemma11_dual_1 <| all_step _ _ 80 40 lemma11_dual_2 <|
    all_step _ _ 120 40 lemma11_dual_3 <| all_step _ _ 160 40 lemma11_dual_4 <|
    all_step _ _ 200 40 lemma11_dual_5 <| all_step _ _ 240 40 lemma11_dual_6 lemma11_dual_7
  rw [List.drop_zero] at h
  exact fun d hd => List.all_eq_true.mp h d hd

namespace Bits7

theorem ev_m (β : Bits7) (i : Nat) : β.ev (vec7 "m") i = (β.e 0 i ^^ β.e 2 i) := by
  simp only [vec7, ev_four, bool_add, bool_mul, bool_zero]; cases β.e 0 i <;> cases β.e 2 i <;> rfl

theorem ev_a0 (β : Bits7) (i : Nat) : β.ev (vec7 "a0") i = β.e 0 i := by
  simp only [vec7, ev_four, bool_add, bool_mul, bool_zero]; cases β.e 0 i <;> rfl

theorem ev_a1 (β : Bits7) (i : Nat) : β.ev (vec7 "a1") i = β.e 2 i := by
  simp only [vec7, ev_four, bool_add, bool_mul, bool_zero]; cases β.e 2 i <;> rfl

/-- `c_ij + m_i a_j = c_ji + m_j a'_i`, by reciprocity -/
theorem off_swap (β : Bits7) {i j : Nat} (hi : i < β.k) (hj : j < β.k) (h : i ≠ j) :
    β.off (vec7 "a0") i j = β.off (vec7 "a1") j i := by
  have r := β.recip i j hi hj h
  simp only [off, ev_m, ev_a0, ev_a1, bool_add, bool_mul]
  revert r
  generalize β.c i j = x
  generalize β.c j i = y
  generalize β.e 0 i = a
  generalize β.e 0 j = b
  generalize β.e 2 i = c
  generalize β.e 2 j = d
  revert x y a b c d
  decide

end Bits7

/-- **Lemma 11, the dual**: at every `k`, all bits with the case's sums and all symbols with reciprocity, the `iso`
Selmer matrix with `t = a` and the `1 − iso` Selmer matrix with `t = a'`, each realized with its own row sums, have
kernels of one size -/
theorem lemma11_dual (d : Dual7) (hd : d ∈ duals7) (β : Bits7) (hS : β.sums = d.S) :
    kerN d.left (β.real (vec7 "a0") d.left.s) = kerN d.right (β.real (vec7 "a1") d.right.s) := by
  have h := lemma11_dual_cases d hd
  simp only [Dual7.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hs, hsq⟩, hc⟩ := h
  have hvT : Valid (transpose7 d.right (vec7 "a0")) (β.real (vec7 "a0") (transpose7 d.right (vec7 "a0")).s) := by
    have := β.valid d.right.sigma (vec7 "a0") d.right.Psi d.right.Phi
      (tab d.right.p fun c => tab d.right.q fun r => d.right.ent r c)
    rw [hS] at this
    exact this
  have hvR : Valid d.right (β.real (vec7 "a1") d.right.s) := by
    have := β.valid d.right.s (vec7 "a1") d.right.Phi d.right.Psi d.right.C
    rw [hS] at this
    exact this
  have e1 := checkCase_sound hc rfl rfl _ hvT
  rw [Nat.pow_zero, Nat.mul_one] at e1
  rw [hs, e1]
  refine kerN_transpose (F := d.right) (G := transpose7 d.right (vec7 "a0"))
    (ρ := β.real (vec7 "a1") d.right.s) (ρ' := β.real (vec7 "a0") (transpose7 d.right (vec7 "a0")).s)
    rfl rfl rfl rfl rfl ?_ ?_ hsq (by decide)
  · intro r c hr hc
    show getM (tab d.right.p fun c => tab d.right.q fun r => d.right.ent r c) r c = _
    simp only [getM, getD_tab, hr, ↓reduceIte, getK_tab, hc]
  · intro i j hi hj
    exact coreA_transpose (β.off (vec7 "a1")) (β.off (vec7 "a0")) (β.ev d.right.s)
      (β.ev (transpose7 d.right (vec7 "a0")).s) (fun i j hi hj hij => β.off_swap hi hj hij)
      (fun l hl => (hvR.cols l hl).symm) hi hj

end ThetaLaws.TwoAdic
