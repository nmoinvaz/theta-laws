import ThetaLaws.TwoAdic.Lemma11Cases
import ThetaLaws.TwoAdic.Core

/-!
# Lemma 11 at every `k`

`Bits7` is what the matrices of Lemma 11 depend on at `𝔫 = 𝔭₁ ⋯ 𝔭_k`: the bits `a, b, a', b'` of each prime and the
symbols `c_ij = [(λ_j/𝔭_i) = −1]`, with `c_ij + c_ji = a_ia_j + a'_ia'_j` by reciprocity. Its realization of a form
has the core `A_ij = c_ij + m_it_j` with row sums `s`. `Bits7.valid` proves `1·A = σ` from reciprocity, so every
form of `redei7.py` is realized (`Valid`), and `lemma11_count` follows from the 160 checked cases: at every `k`, every
bits and every symbols, `|ker S| = 2^(1 − δ) |ker R|` for the Selmer matrix `S` and the page's `R`.
-/

namespace ThetaLaws.TwoAdic

/-- the bits `e 0 = a, e 1 = b, e 2 = a', e 3 = b'` of `k` primes and their symbols -/
structure Bits7 where
  k : Nat
  e : Nat → Nat → Bool
  c : Nat → Nat → Bool
  recip : ∀ i j, i < k → j < k → i ≠ j → (c i j ^^ c j i) = ((e 0 i && e 0 j) ^^ (e 2 i && e 2 j))

namespace Bits7

/-- `(Σa, Σb, Σa', Σb') mod 2` -/
def sums (β : Bits7) : List Bool := tab 4 fun j => sumN β.k (β.e j)

/-- the vector on the primes with coefficients `f` in `a, b, a', b'` -/
def ev (β : Bits7) (f : List Bool) (i : Nat) : Bool := sumN 4 fun j => getK f j * β.e j i

/-- `A_ij = c_ij + m_i t_j` -/
def off (β : Bits7) (t : List Bool) (i j : Nat) : Bool := β.c i j + β.ev (vec7 "m") i * β.ev t j

/-- the realization of a form with `t` and `s`: the bits, and the core with row sums `s` -/
def real (β : Bits7) (t s : List Bool) : Real Bool := { k := β.k, e := β.e, A := coreA β.k (β.off t) (β.ev s) }

theorem ev_four (β : Bits7) (x0 x1 x2 x3 : Bool) (i : Nat) :
    β.ev [x0, x1, x2, x3] i = 0 + x0 * β.e 0 i + x1 * β.e 1 i + x2 * β.e 2 i + x3 * β.e 3 i := rfl

/-- `T = Σ t_i` is `t·S` -/
theorem sum_ev (β : Bits7) (t : List Bool) : sumN β.k (β.ev t) = dotK 4 t β.sums := by
  show sumN β.k (fun i => sumN 4 fun j => getK t j * β.e j i) = _
  simp only [dotK]
  rw [sumN_comm]
  apply sumN_congr
  intro j hj
  rw [← mul_sumN]
  simp only [sums, getK_tab, hj, ↓reduceIte]

theorem sums_get (β : Bits7) {j : Nat} (hj : j < 4) : getK β.sums j = sumN β.k (β.e j) := by
  simp only [sums, getK_tab, hj, ↓reduceIte]

theorem sum_four (n : Nat) (x y z w : Nat → Bool) (a b c d : Bool) :
    sumN n (fun i => x i * a + y i * b + (z i * c + d * w i)) =
      sumN n x * a + sumN n y * b + (sumN n z * c + d * sumN n w) := by
  rw [sumN_add, sumN_add, sumN_add, sumN_mul, sumN_mul, sumN_mul, mul_sumN]

/-- **Every form of `redei7.py` is realized**: `A·1 = s` by construction, `1·A = σ` by reciprocity -/
theorem valid (β : Bits7) (s t : List Bool) (Phi Psi C : List (List Bool)) :
    Valid (mk7 s t β.sums Phi Psi C) (β.real t s) := by
  refine ⟨fun i hi => coreA_rows hi _ _, fun l hl => ?_, fun j hj => (sums_get β hj).symm⟩
  show sumN β.k (fun i => coreA β.k (β.off t) (β.ev s) i l) =
    vecOf 4 (β.real t s) (mk7 s t β.sums Phi Psi C).sigma l
  replace hl : l < β.k := hl
  rw [coreA_cols hl]
  have hg : ∀ i, i < β.k → (if i = l then 0 else β.off t i l + β.off t l i) =
      (if i = l then 0 else β.e 0 i * β.e 0 l + β.e 2 i * β.e 2 l +
        (β.ev (vec7 "m") i * β.ev t l + β.ev (vec7 "m") l * β.ev t i)) := by
    intro i hi
    by_cases h : i = l
    · simp [h]
    · simp only [h, ↓reduceIte, off]
      have r : β.c i l + β.c l i = β.e 0 i * β.e 0 l + β.e 2 i * β.e 2 l := β.recip i l hi hl h
      rw [← r]
      ac_rfl
  have hm : ∀ i, β.ev (vec7 "m") i = β.e 0 i + β.e 2 i := by
    intro i; simp only [vec7, ev_four, bool_add, bool_mul, bool_zero]; cases β.e 0 i <;> cases β.e 2 i <;> rfl
  have hsm : sumN β.k (β.ev (vec7 "m")) = sumN β.k (β.e 0) + sumN β.k (β.e 2) := by
    rw [← sumN_add]; exact sumN_congr fun i _ => hm i
  have e0 : vecOf 4 (β.real t s) (vec7 "a0") l = β.e 0 l := by
    show β.ev [true, false, false, false] l = _
    rw [ev_four]; simp only [bool_add, bool_mul, bool_zero]; cases β.e 0 l <;> rfl
  have e2 : vecOf 4 (β.real t s) (vec7 "a1") l = β.e 2 l := by
    show β.ev [false, false, true, false] l = _
    rw [ev_four]; simp only [bool_add, bool_mul, bool_zero]; cases β.e 2 l <;> rfl
  have em : vecOf 4 (β.real t s) (vec7 "m") l = β.e 0 l + β.e 2 l := hm l
  have et : vecOf 4 (β.real t s) t l = β.ev t l := rfl
  have es : vecOf 4 (β.real t s) s l = β.ev s l := rfl
  rw [sumN_congr hg, sum_offdiag hl, sum_four, hsm, sum_ev]
  simp only [mk7, vecOf_addV, vecOf_smulV, e0, e2, em, et, es]
  rw [hm l, sums_get β (by decide), sums_get β (by decide)]
  generalize sumN β.k (β.e 0) = A
  generalize sumN β.k (β.e 2) = A1
  generalize β.e 0 l = x
  generalize β.e 2 l = y
  generalize β.ev t l = tl
  generalize dotK 4 t β.sums = T
  generalize β.ev s l = sl
  simp only [bool_add, bool_mul]
  cases A <;> cases A1 <;> cases x <;> cases y <;> cases tl <;> cases T <;> cases sl <;> rfl

end Bits7

/-- the realization of a case: the core with the line's `t` and the page's row sums -/
def Case7.real (c : Case7) (β : Bits7) : Real Bool := β.real (vec7 c.t) c.page.s

theorem Case7.page_eq (c : Case7) : c.page = mk7 c.page.s (vec7 c.t) c.S c.page.Phi c.page.Psi c.page.C := rfl

/-- **Lemma 11, the count**: for every case of the 160, every `k`, all bits with the case's sums and all symbols
with reciprocity, the Selmer matrix of `part3`'s side has `2^(1 − δ)` times the kernel of the page's `R` -/
theorem lemma11_count (c : Case7) (hc : c ∈ cases7) (β : Bits7) (hS : β.sums = c.S) :
    kerN (c.selmer c.iso) (c.real β) = kerN c.page (c.real β) * 2 ^ (1 - c.dl) := by
  have h := lemma11_cases c hc
  simp only [Case7.check, Bool.and_eq_true] at h
  have hv : Valid c.page (c.real β) := by
    have := β.valid c.page.s (vec7 c.t) c.page.Phi c.page.Psi c.page.C
    rw [hS, ← Case7.page_eq] at this
    exact this
  exact checkCase_sound h.2 rfl rfl _ hv


end ThetaLaws.TwoAdic
