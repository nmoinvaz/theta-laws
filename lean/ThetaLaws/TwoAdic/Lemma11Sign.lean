import ThetaLaws.TwoAdic.Shear
import ThetaLaws.TwoAdic.Lemma11

/-!
# Lemma 11: the Selmer kernel does not depend on `t`

`t` picks the signs `μ_j = (−1)^(t_j) λ_j` of the generators. Moving from `t` to `t'` adds `m_i δ_j` to the core,
`δ = t + t'` on the primes, moves the row sums by `(T + T') m`, and moves each border row by its symbol of `−1` times
`t + t'`; the column of `−1` is `m`. `shearOK` checks this on the forms, and `kerN_shear7` turns it, with
reciprocity's row sums, into equal kernels at every `k` by `kerN_shear`. `lemma11_sign`: at each of the 160 cases and
both `iso`, the kernel at the line's `t` and at `t = a'` equals the kernel at `t = a`.
-/

namespace ThetaLaws.TwoAdic

/-- `G` at `t'` is `F` at `t` sheared: four coordinates, the same columns, corner and sums, the first column `m`,
row sums moved by `(T + T') m`, and each border row by its corner entry in the first column times `t + t'` -/
def shearOK (F G : Form Bool) (t t' : List Bool) : Bool :=
  F.d == 4 && G.d == 4 && G.Phi == F.Phi && G.C == F.C && G.Psi.length == F.Psi.length && G.S == F.S &&
    decide (0 < F.p) &&
    (List.range 4).all (fun j => getK (F.phi 0) j == getK (vec7 "m") j) &&
    (List.range 4).all (fun j =>
      getK G.s j == (getK F.s j ^^ ((dotK 4 t F.S ^^ dotK 4 t' F.S) && getK (vec7 "m") j))) &&
    (List.range F.q).all fun r => (List.range 4).all fun j =>
      getK (G.psi r) j == (getK (F.psi r) j ^^ (F.ent r 0 && getK (addV t t') j))

namespace Bits7

/-- `ev` is linear in the coefficients -/
theorem ev_lin (β : Bits7) {f g u : List Bool} {a : Bool} (h : ∀ j, j < 4 → getK f j = (getK g j ^^ (a && getK u j)))
    (i : Nat) : β.ev f i = β.ev g i + a * β.ev u i := by
  unfold ev
  rw [mul_sumN, ← sumN_add]
  apply sumN_congr
  intro j hj
  rw [h j hj]
  simp only [bool_add, bool_mul]
  cases getK g j <;> cases a <;> cases getK u j <;> cases β.e j i <;> rfl

theorem ev_addV (β : Bits7) (t t' : List Bool) (i : Nat) : β.ev (addV t t') i = β.ev t i + β.ev t' i := by
  unfold ev
  rw [← sumN_add]
  exact sumN_congr fun j _ => by rw [getK_addV, add_mul']

end Bits7

/-- a rank-one change of the off-diagonal entries and the matching change of the row sums move the whole core by
`mm δᵀ`, the diagonal included -/
theorem coreA_shear {k : Nat} (off : Nat → Nat → Bool) (sv mm δ : Nat → Bool) {i l : Nat} (hi : i < k) :
    coreA k (fun i j => off i j + mm i * δ j) (fun i => sv i + sumN k δ * mm i) i l =
      coreA k off sv i l + mm i * δ l := by
  unfold coreA
  by_cases h : i = l
  · subst h
    simp only [↓reduceIte, Fld2.zero_add]
    have e : sumN k (fun l => if i = l then 0 else off i l + mm i * δ l) =
        sumN k (fun l => if i = l then 0 else off i l) + mm i * (sumN k δ + δ i) := by
      rw [← sum_offdiag hi δ, mul_sumN, ← sumN_add]
      apply sumN_congr
      intro l _
      by_cases h' : i = l
      · subst h'; simp [mul_zero', add_zero']
      · simp [h', Ne.symm h']
    rw [e]
    generalize sumN k (fun l => if i = l then 0 else off i l) = A
    generalize sumN k δ = D
    simp only [bool_add, bool_mul]
    cases A <;> cases D <;> cases mm i <;> cases δ i <;> cases sv i <;> rfl
  · simp only [h, ↓reduceIte, add_zero']

/-- **The shear at every `k`**: forms that pass `shearOK`, realized with their own `t` and row sums, have kernels
of one size -/
theorem kerN_shear7 (β : Bits7) {F G : Form Bool} {t t' : List Bool} (h : shearOK F G t t' = true)
    (hS : β.sums = F.S) : kerN G (β.real t' G.s) = kerN F (β.real t F.s) := by
  simp only [shearOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, hPhi⟩, hC⟩, hlen⟩, _⟩, hp0⟩, hm⟩, hs⟩, hrows⟩ := h
  have hevm : ∀ i, β.ev (F.phi 0) i = β.ev (vec7 "m") i := fun i =>
    sumN_congr fun j hj => by rw [hm j hj]
  have hevs : ∀ i, β.ev G.s i = β.ev F.s i + (dotK 4 t F.S + dotK 4 t' F.S) * β.ev (vec7 "m") i :=
    β.ev_lin (fun j hj => hs j hj)
  have hT : sumN β.k (fun l => β.ev (addV t t') l) = dotK 4 t F.S + dotK 4 t' F.S := by
    rw [sumN_congr fun l _ => β.ev_addV t t' l, sumN_add, β.sum_ev, β.sum_ev, hS]
  refine kerN_shear (fun l => β.ev (addV t t') l) rfl (by simp [Form.p, hPhi]) (by simp [Form.q, hlen]) hp0
    ?_ ?_ ?_ ?_
  · intro i l hi _
    have hoff : β.off t' = fun i j => β.off t i j + β.ev (vec7 "m") i * β.ev (addV t t') j := by
      funext i j
      simp only [Bits7.off, β.ev_addV, bool_add, bool_mul]
      cases β.c i j <;> cases β.ev (vec7 "m") i <;> cases β.ev t j <;> cases β.ev t' j <;> rfl
    have hsv : β.ev G.s = fun i => β.ev F.s i + sumN β.k (fun l => β.ev (addV t t') l) * β.ev (vec7 "m") i := by
      funext i; rw [hevs, hT]
    show coreA β.k (β.off t') (β.ev G.s) i l = coreA β.k (β.off t) (β.ev F.s) i l + vecOf F.d _ (F.phi 0) i * _
    rw [hoff, hsv, coreA_shear (k := β.k) _ _ _ _ (show i < β.k from hi), hd]
    show _ = _ + β.ev (F.phi 0) i * _
    rw [hevm]
  · intro c i _ _
    simp only [Form.phi, hPhi, hd, hd']
    rfl
  · intro r l hr _
    simp only [hd, hd']
    exact β.ev_lin (fun j hj => hrows r hr j hj) l
  · intro r c _ _
    simp only [Form.ent, hC]

/-- the line's `t` and `a'` against `a`, at both `iso` -/
def Case7.signOK (c : Case7) : Bool :=
  [0, 1].all fun iso => [c.t, "a1"].all fun t =>
    shearOK (selmer7 c.u c.k3odd "a0" c.S iso) (selmer7 c.u c.k3odd t c.S iso) (vec7 "a0") (vec7 t)

theorem cases7_signOK : cases7.all Case7.signOK = true := by decide +kernel

/-- **Lemma 11's kernel does not depend on `t`**: at every case, every `k`, all bits and symbols, and both `iso`, the
Selmer matrix at the line's `t`, at `a` and at `a'` has one kernel size -/
theorem lemma11_sign (c : Case7) (hc : c ∈ cases7) (β : Bits7) (hS : β.sums = c.S) {t : String}
    (ht : t ∈ [c.t, "a0", "a1"]) {iso : Nat} (hi : iso < 2) :
    kerN (selmer7 c.u c.k3odd t c.S iso) (β.real (vec7 t) (selmer7 c.u c.k3odd t c.S iso).s) =
      kerN (selmer7 c.u c.k3odd "a0" c.S iso) (β.real (vec7 "a0") (selmer7 c.u c.k3odd "a0" c.S iso).s) := by
  have h := List.all_eq_true.mp cases7_signOK c hc
  simp only [Case7.signOK, List.all_eq_true] at h
  have hm : iso ∈ [0, 1] := by
    match iso, hi with
    | 0, _ => simp
    | 1, _ => simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht
  · subst ht; exact kerN_shear7 β (h iso hm _ (by simp)) hS
  · subst ht; rfl
  · subst ht; exact kerN_shear7 β (h iso hm _ (by simp)) hS

end ThetaLaws.TwoAdic
