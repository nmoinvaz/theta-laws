import ThetaLaws.Weights.Dv

/-!
# The finite algebra of `proofs/weights-2-adic.md`

The measure of Hida–Tilouine at `p = 2` enters as hypotheses: `HidaTilouineIE` packages Theorem A, Lemma 1 and
the characters `η_t` of Lemma 2 as the inclusion–exclusion they give, and `HidaTilouineTwistIE` does the same for
the twist by `ψ^n`. Valuations are `Dv 2 m` in any commutative ring, standing for `𝔇`.
-/

namespace ThetaLaws.Weights.TwoAdic

open Lean.Grind ThetaLaws.Weights

variable {α : Type} [CommRing α]

/-! ## Lemma 2 (a): the floors -/

/-- **Hypothesis**, standing for Hida–Tilouine, *Anti-cyclotomic Katz p-adic L-functions and congruence modules*,
Ann. Sci. ÉNS 26 (1993), Theorem 5.1 and (5.6a) at `p = 2`
([numdam](https://www.numdam.org/article/ASENS_1993_4_26_2_189_0.pdf)), with Lemma 1 of
`proofs/weights-2-adic.md`. For a character `λ` with `|S|` odd primes in its conductor, `Y λ` is its integral
against `μ_{𝔠_S}`. The integral of `λ_∅ ∏_t (1 - η̂_t)`, which lies in `2^{|S|} 𝔇`, is
`Y λ + Σ_{T ⊊ S} coef_T ⋅ Y λ_T`, where `λ_T` has `|T|` primes and `coef_T = ± ∏_{t ∉ T} (1 - λ_T(t))` has
`v ≥ |S ∖ T|`. `terms λ` lists the pairs `(coef_T, λ_T)`. -/
structure HidaTilouineIE (α Λ : Type) [CommRing α] where
  size : Λ → Nat
  Y : Λ → α
  terms : Λ → List (α × Λ)
  term_size : ∀ l, ∀ t ∈ terms l, size t.2 < size l
  term_coef : ∀ l, ∀ t ∈ terms l, Dv (2 : α) (size l - size t.2) t.1
  sum : ∀ l, Dv (2 : α) (size l) (Y l + ((terms l).map (fun t => t.1 * Y t.2)).sum)

/-- **Lemma 2 (a)**: `v(Y(λ)) ≥ |S|`, by induction on `|S|` -/
theorem HidaTilouineIE.floor {Λ : Type} (H : HidaTilouineIE α Λ) : ∀ l, Dv (2 : α) (H.size l) (H.Y l) := by
  intro l
  induction hs : H.size l using Nat.strongRecOn generalizing l with
  | ind s ih =>
    have hsum := H.sum l
    have hterms : Dv (2 : α) (H.size l) (((H.terms l).map (fun t => t.1 * H.Y t.2)).sum) := by
      apply Dv.list_sum
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have h1 := H.term_size l t ht
      have := Dv.mul (H.term_coef l t ht) (ih (H.size t.2) (hs ▸ h1) t.2 rfl)
      rwa [show H.size l - H.size t.2 + H.size t.2 = H.size l by omega] at this
    have := Dv.sub hsum hterms
    rw [show H.Y l + ((H.terms l).map (fun t => t.1 * H.Y t.2)).sum -
      ((H.terms l).map (fun t => t.1 * H.Y t.2)).sum = H.Y l by grind] at this
    exact hs ▸ this

/-! ## Lemma 2 (b): the congruences -/

/-- **Hypothesis**, standing for the same theorem of Hida–Tilouine applied to `λ ψ^n`: `Yt λ = Y(λψ^n)`, and the
integral of `λ_∅ (ψ̂^n - 1) ∏_t (1 - η̂_t)`, in `2^{|S| + c} 𝔇` with `c = v₂(n) + 1` (Lemma 0 gives
`v(ψ̂^n - 1) ≥ v₂(n) + 2`), is `Yt λ - Y λ + Σ_{T ⊊ S} (a'_T Yt λ_T - a_T Y λ_T)`. Here `a_T`, `a'_T` are the
Euler products of `λ_T` and `λ_T ψ^n` outside `T`; `Dv.prod_sub_prod` gives their bound
`v(a'_T - a_T) ≥ |S ∖ T| - 1 + (v₂(n) + 2)` from the factors. -/
structure HidaTilouineTwistIE (α Λ : Type) [CommRing α] extends HidaTilouineIE α Λ where
  c : Nat
  Yt : Λ → α
  tterms : Λ → List (α × α × Λ)
  tterm_size : ∀ l, ∀ t ∈ tterms l, size t.2.2 < size l
  tterm_a : ∀ l, ∀ t ∈ tterms l, Dv (2 : α) (size l - size t.2.2) t.1
  tterm_a' : ∀ l, ∀ t ∈ tterms l, Dv (2 : α) (size l - size t.2.2) t.2.1
  tterm_diff : ∀ l, ∀ t ∈ tterms l, Dv (2 : α) (size l - size t.2.2 + c) (t.2.1 - t.1)
  tsum : ∀ l, Dv (2 : α) (size l + c)
    (Yt l - Y l + ((tterms l).map (fun t => t.2.1 * Yt t.2.2 - t.1 * Y t.2.2)).sum)

/-- **Lemma 2 (b)**: `v(Y(λψ^n) - Y(λ)) ≥ |S| + v₂(n) + 1` -/
theorem HidaTilouineTwistIE.congr {Λ : Type} (H : HidaTilouineTwistIE α Λ) :
    ∀ l, Dv (2 : α) (H.size l + H.c) (H.Yt l - H.Y l) := by
  intro l
  induction hs : H.size l using Nat.strongRecOn generalizing l with
  | ind s ih =>
    have hsum := H.tsum l
    have hterms : Dv (2 : α) (H.size l + H.c)
        (((H.tterms l).map (fun t => t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2)).sum) := by
      apply Dv.list_sum
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have h1 := H.tterm_size l t ht
      have e : H.size l - H.size t.2.2 + (H.size t.2.2 + H.c) = H.size l + H.c := by omega
      have e' : H.size l - H.size t.2.2 + H.c + H.size t.2.2 = H.size l + H.c := by omega
      rw [show t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2 =
        t.2.1 * (H.Yt t.2.2 - H.Y t.2.2) + (t.2.1 - t.1) * H.Y t.2.2 by grind]
      refine Dv.add ?_ ?_
      · have := Dv.mul (H.tterm_a' l t ht) (ih (H.size t.2.2) (hs ▸ h1) t.2.2 rfl)
        rwa [e] at this
      · have := Dv.mul (H.tterm_diff l t ht) (H.floor t.2.2)
        rwa [e'] at this
    have := Dv.sub hsum hterms
    rw [show H.Yt l - H.Y l + ((H.tterms l).map (fun t => t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2)).sum -
      ((H.tterms l).map (fun t => t.2.1 * H.Yt t.2.2 - t.1 * H.Y t.2.2)).sum = H.Yt l - H.Y l by grind] at this
    exact hs ▸ this

/-! ## Theorem 1, (134), (135) -/

/-- **Theorem 1** at the level of the measure: with `|S| = k + e` and `c = b = v₂(j' - j) + 1`, the twisted value
`Y_{j'}(u') = Y(λ_{u,j} ψ^{j'-j})` and `Y_j(u)` satisfy the floor `v ≥ k + e`, and their valuations agree below
`k + e + b`: `min(v(Y_{j'}(u')), k + e + b) = min(v(Y_j(u)), k + e + b)` -/
theorem theorem1 {Λ : Type} (H : HidaTilouineTwistIE α Λ) (l : Λ) :
    Dv (2 : α) (H.size l) (H.Y l) ∧ ∀ m, m ≤ H.size l + H.c → (Dv (2 : α) m (H.Yt l) ↔ Dv (2 : α) m (H.Y l)) :=
  ⟨H.floor l, fun _ hm => Dv.agree (H.congr l) hm⟩

/-- **(134)** and **(135)**: at `j' - j = 1`, `b = v₂(1) + 1 = 1`, so `δ_{j'}(-u) ≥ 1 ⟺ δ_j(u) ≥ 1`, that is
`δ_{j'}(-u) = 0 ⟺ δ_j(u) = 0`, read at `m = k + e + 1` -/
theorem delta_one {Λ : Type} (H : HidaTilouineTwistIE α Λ) (hc : H.c = 1) (l : Λ) :
    Dv (2 : α) (H.size l + 1) (H.Yt l) ↔ Dv (2 : α) (H.size l + 1) (H.Y l) :=
  (theorem1 H l).2 _ (by rw [hc]; omega)

/-- the bookkeeping of Theorem 1: with Lemma 3 (`v(X_j) = v(Y_j) + j + 1 - v(E_j)`, `v(E_0) = g + m`,
`v(E_j) = 0` at `j ≥ 1`) and Lemma E (`f_u = 1 + e - g`), `δ_j(u) + [j = 0] m = v(Y_j) - (k + e)` -/
theorem delta_eq (vX vY vE F f k e g m j : Int)
    (hX : vX = vY + j + 1 - vE) (hE : vE = if j = 0 then g + m else 0)
    (hF : F = if j = 0 then k + f else k + j + 1 + e) (hf : f = 1 + e - g) :
    vX - F + (if j = 0 then m else 0) = vY - (k + e) := by
  by_cases h : j = 0
  · simp only [h, ite_true] at hE hF ⊢; omega
  · simp only [h, ite_false] at hE hF ⊢; omega

end ThetaLaws.Weights.TwoAdic
