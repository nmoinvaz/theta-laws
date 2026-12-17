import ThetaLaws.TwoAdic.Lemma12Cases
import ThetaLaws.TwoAdic.Core

/-!
# Lemma 12 at every `k`

`Bits3` is what the matrices of Lemma 12 depend on at `𝔫 = 𝔭₁ ⋯ 𝔭_k`: the bits `m, ℓ, ℓ'` of each prime and the
symbols `c_ij`, with `c_ij + c_ji = m_jℓ_i + m_iℓ_j + m_im_j` by reciprocity. Its realization of a form over `𝔽₄` has
the core `A_ij = c_ij` with row sums `s`. `Bits3.valid` proves `1·A = s + (Σℓ + Σm + 1) m + (Σm) ℓ` from reciprocity,
so every form of `redei3.py` is realized. With the 56 checked cases and `frob_kerN`, `lemma12_count` gives
`|ker S| = 4 |ker M|` for the Selmer matrix `S` and the page's `M` or `M̂`, at every `k`.
-/

namespace ThetaLaws.TwoAdic

theorem b4_xor (x y : Bool) : b4 (x ^^ y) = b4 x + b4 y := by cases x <;> cases y <;> rfl
theorem b4_and (x y : Bool) : b4 (x && y) = b4 x * b4 y := by cases x <;> cases y <;> rfl
theorem frob_b4 (x : Bool) : Fld2.frob (b4 x) = b4 x := by cases x <;> rfl

/-- the bits `e 0 = m, e 1 = ℓ, e 2 = ℓ'` of `k` primes and their symbols -/
structure Bits3 where
  k : Nat
  e : Nat → Nat → Bool
  c : Nat → Nat → Bool
  recip : ∀ i j, i < k → j < k → i ≠ j →
    (c i j ^^ c j i) = ((e 0 j && e 1 i) ^^ (e 0 i && e 1 j) ^^ (e 0 i && e 0 j))

namespace Bits3

/-- `(Σm, Σℓ, Σℓ')` in `𝔽₄` -/
def sums (β : Bits3) : List F4 := tab 3 fun j => sumN β.k fun i => b4 (β.e j i)

/-- the vector on the primes with coefficients `f` in `m, ℓ, ℓ'` -/
def ev (β : Bits3) (f : List F4) (i : Nat) : F4 := sumN 3 fun j => getK f j * b4 (β.e j i)

/-- the realization with row sums `s`: the bits, and the core `c_ij` -/
def real (β : Bits3) (s : List F4) : Real F4 :=
  { k := β.k, e := fun j i => b4 (β.e j i), A := coreA β.k (fun i j => b4 (β.c i j)) (β.ev s) }

theorem sums_get (β : Bits3) {j : Nat} (hj : j < 3) : getK β.sums j = sumN β.k fun i => b4 (β.e j i) := by
  simp only [sums, getK_tab, hj, ↓reduceIte]

theorem sum_three (n : Nat) (x y : Nat → F4) (a b c : F4) :
    sumN n (fun i => a * y i + x i * b + x i * c) = a * sumN n y + sumN n x * b + sumN n x * c := by
  rw [sumN_add, sumN_add, sumN_mul, sumN_mul, mul_sumN]

/-- **Every form of `redei3.py` is realized**: `A·1 = s` by construction, `1·A = σ` by reciprocity -/
theorem valid (β : Bits3) (s : List F4) (Phi Psi C : List (List F4)) :
    Valid (mk3 s β.sums Phi Psi C) (β.real s) := by
  refine ⟨fun i hi => coreA_rows (k := β.k) hi (fun i j => b4 (β.c i j)) (β.ev s), fun l hl => ?_,
    fun j hj => (sums_get β hj).symm⟩
  replace hl : l < β.k := hl
  show sumN β.k (fun i => coreA β.k (fun i j => b4 (β.c i j)) (β.ev s) i l) =
    vecOf 3 (β.real s) (mk3 s β.sums Phi Psi C).sigma l
  rw [coreA_cols hl]
  have hg : ∀ i, i < β.k → (if i = l then 0 else b4 (β.c i l) + b4 (β.c l i)) =
      (if i = l then 0 else b4 (β.e 0 l) * b4 (β.e 1 i) + b4 (β.e 0 i) * b4 (β.e 1 l) +
        b4 (β.e 0 i) * b4 (β.e 0 l)) := by
    intro i hi
    by_cases h : i = l
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [← b4_xor, β.recip i l hi hl h, b4_xor, b4_xor, b4_and, b4_and, b4_and]
  rw [sumN_congr hg, sum_offdiag hl, sum_three]
  simp only [mk3, vecOf_addV]
  have es : vecOf 3 (β.real s) s l = β.ev s l := rfl
  have et : vecOf 3 (β.real s) [getK β.sums 1 + getK β.sums 0 + 1, getK β.sums 0, 0] l =
      0 + (getK β.sums 1 + getK β.sums 0 + 1) * b4 (β.e 0 l) + getK β.sums 0 * b4 (β.e 1 l) +
        0 * b4 (β.e 2 l) := rfl
  rw [es, et, sums_get β (by decide), sums_get β (by decide)]
  generalize sumN β.k (fun i => b4 (β.e 0 i)) = M
  generalize sumN β.k (fun i => b4 (β.e 1 i)) = L
  generalize β.ev s l = sl
  generalize β.e 0 l = x
  generalize β.e 1 l = y
  generalize b4 (β.e 2 l) = z
  cases M <;> cases L <;> cases sl <;> cases x <;> cases y <;> cases z <;> rfl

theorem ev_frob (β : Bits3) (s : List F4) (i : Nat) : Fld2.frob (β.ev s i) = β.ev (frobV s) i := by
  simp only [ev, frob_sumN, Fld2.frob_mul, getK_frobV, frob_b4]

/-- squaring the realization squares the row sums: the bits are fixed -/
theorem frobR_real (β : Bits3) (s : List F4) : frobR (β.real s) = β.real (frobV s) := by
  simp only [frobR, real]
  congr 1
  · funext j i; exact frob_b4 _
  · funext i l
    unfold coreA
    dsimp only
    by_cases h : i = l
    · subst h
      simp only [↓reduceIte]
      rw [Fld2.frob_add, Fld2.frob_zero, Fld2.frob_add, frob_sumN, ev_frob]
      congr 2
      exact sumN_congr fun j _ => by split <;> first | exact Fld2.frob_zero | exact frob_b4 _
    · simp only [h, ↓reduceIte]
      rw [Fld2.frob_add, Fld2.frob_zero, frob_b4]

end Bits3

theorem Case3.page_eq (c : Case3) : c.page = mk3 c.page.s c.S c.page.Phi c.page.Psi c.page.C := by
  unfold Case3.page page3
  split <;> rfl

/-- **Lemma 12, the count**: for every case of the 56, every `k`, all bits with the case's sums and all symbols
with reciprocity, the Selmer matrix, realized with its own row sums, has 4 times the kernel of the page's `M` or
`M̂` -/
theorem lemma12_count (c : Case3) (hc : c ∈ cases3) (β : Bits3) (hS : β.sums = c.S) :
    kerN c.selmer (β.real c.selmer.s) = kerN c.page (β.real c.page.s) * 4 := by
  have h := lemma12_cases c hc
  simp only [Case3.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hs, hc⟩ := h
  have hv : Valid c.page (β.real c.page.s) := by
    have := β.valid c.page.s c.page.Phi c.page.Psi c.page.C
    rw [hS, ← Case3.page_eq] at this
    exact this
  have key := checkCase_sound hc (by unfold Case3.selmerF; split <;> rfl) (by rw [Case3.page_eq]; rfl) (β.real c.page.s) hv
  unfold Case3.selmerF at hs key
  by_cases hf : c.frob = true
  · simp only [hf, ↓reduceIte] at hs key
    rw [← frob_kerN c.selmer (β.real c.selmer.s), Bits3.frobR_real]
    have : frobV c.selmer.s = c.page.s := hs
    rw [this]
    exact key
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs key
    rw [hs]
    exact key

end ThetaLaws.TwoAdic
