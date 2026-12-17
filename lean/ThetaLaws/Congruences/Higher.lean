import ThetaLaws.Congruences.PropT

/-!
# (127) and (130): the reductions of Propositions Q and S

`proofs/root-numbers-higher.md`. Two steps are algebra and are formalized here.

* `pairs_symbol`, for Propositions Q and S: over the primes with odd exponent, the product of the symbols
  `(π_l/π_j)₂`, `l ≠ j`, is the product over pairs `j < l` of `(π_l/π_j)₂ (π_j/π_l)₂`. By the product formula and
  the tame formula each pair is a Hilbert symbol at the primes over 2 and 3 (the hypothesis of the page, not
  restated here).
* `propS_induction`, for Proposition S: the finite check of `sextic_root.py`, `A(u, 1) = 1` and the transitions
  `A(u, X x^e) λ(x) H(X, x) = A(u, X)` at odd `e` and `A(u, X x^e) = A(u, X)` at even `e`, implies
  `A(u, X) Λ = 1` at every `D`, by induction on the number of primes.

The 2,048 triples of `quartic_root.py` are checked in `Quartic.lean`, and Lemmas J and P and the first claim of
Proposition Q are in `PropQ.lean`. The 414,305,280 cases of `sextic_root.py` are not formalized: their inputs are
Gauss sums in `ℚ(ζ₄₈₆)` and Tamagawa numbers from Tate's algorithm in PARI. `propS_induction` takes them as the hypotheses `sexticRoot_one`, `sexticRoot_odd`
and `sexticRoot_even`.
-/

namespace ThetaLaws.Congruences.Higher

open Lean.Grind ThetaLaws.Congruences.PropT

variable {R : Type} [CommRing R]

/-- `[j odd] x`: the factor `x` where `odd j`, else 1 -/
def onOdd (odd : Nat → Bool) (j : Nat) (x : R) : R := if odd j then x else 1

/-- **The pairs.** For `j, l < k` with odd exponents, `Π_j Π_{l ≠ j} s l j = Π_j Π_{l < j} (s l j · s j l)`:
each unordered pair of primes with odd exponents contributes `(π_l/π_j)₂ (π_j/π_l)₂`. -/
theorem pairs_symbol (k : Nat) (odd : Nat → Bool) (s : Nat → Nat → R) :
    prod k (fun j => onOdd odd j (prod k (fun l => if l = j then 1 else onOdd odd l (s l j))))
      = prod k (fun j => onOdd odd j (prod j (fun l => onOdd odd l (s l j * s j l)))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    -- split the new row and the new column
    have hrow : ∀ j, j < k → prod (k + 1) (fun l => if l = j then 1 else onOdd odd l (s l j))
        = prod k (fun l => if l = j then 1 else onOdd odd l (s l j)) * onOdd odd k (s k j) := by
      intro j hj
      rw [prod_succ]
      simp only [Nat.ne_of_gt hj, ↓reduceIte]
    have hlast : prod (k + 1) (fun l => if l = k then 1 else onOdd odd l (s l k))
        = prod k (fun l => onOdd odd l (s l k)) := by
      rw [prod_succ]
      simp only [↓reduceIte]
      rw [prod_congr (g := fun l => onOdd odd l (s l k)) (fun l hl => by simp only [Nat.ne_of_lt hl, ↓reduceIte])]
      grind
    rw [prod_succ k (fun j => onOdd odd j (prod (k + 1) (fun l => if l = j then 1 else onOdd odd l (s l j)))),
      prod_succ k (fun j => onOdd odd j (prod j (fun l => onOdd odd l (s l j * s j l)))), hlast]
    rw [prod_congr (g := fun j => onOdd odd j (prod k (fun l => if l = j then 1 else onOdd odd l (s l j)))
      * onOdd odd j (onOdd odd k (s k j))) (fun j hj => by
        rw [hrow j hj]
        unfold onOdd
        split <;> grind)]
    rw [prod_mul, ih]
    -- the new column, over odd j < k, is the s k j of the new pairs
    have hcol : prod k (fun j => onOdd odd j (onOdd odd k (s k j)))
        = onOdd odd k (prod k (fun j => onOdd odd j (s k j))) := by
      unfold onOdd
      by_cases hk : odd k = true
      · simp only [hk, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rw [prod_congr (g := fun _ => (1 : R)) (fun j _ => by split <;> rfl)]
        exact prod_one k
    rw [hcol]
    have hpairs : prod k (fun l => onOdd odd l (s l k * s k l))
        = prod k (fun l => onOdd odd l (s l k)) * prod k (fun l => onOdd odd l (s k l)) := by
      rw [← prod_mul]
      apply prod_congr
      intro l _
      unfold onOdd
      split <;> grind
    rw [hpairs]
    unfold onOdd
    split <;> grind

/-! ## Proposition S: the induction -/

variable {G : Type} (mulG : G → G → G) (one : G)

/-- `x^e` in the group of classes mod 72 -/
def powG (x : G) : Nat → G
  | 0 => one
  | e + 1 => mulG x (powG x e)

/-- `X = Π xⱼ^{eⱼ}` for `D = u Π πⱼ^{eⱼ}` given as the list of `(xⱼ, eⱼ)`, the newest prime first -/
def Xof : List (G × Nat) → G
  | [] => one
  | p :: D => mulG (powG mulG one p.1 p.2) (Xof D)

/-- the classes of the primes with odd exponent -/
def oddPart : List (G × Nat) → List G
  | [] => []
  | p :: D => if p.2 % 2 = 1 then p.1 :: oddPart D else oddPart D

/-- `Π_{j < l} H(πⱼ, π_l)` over a list of classes, the newest first -/
def pairProd (H : G → G → R) : List G → R
  | [] => 1
  | x :: L => (L.map fun y => H y x).foldr (· * ·) 1 * pairProd H L

/-- `Λ = Π_{eⱼ odd} λ(xⱼ) Π_{j < l, eⱼ, e_l odd} H(πⱼ, π_l)` -/
def Lam (lam : G → R) (H : G → G → R) (D : List (G × Nat)) : R :=
  ((oddPart D).map lam).foldr (· * ·) 1 * pairProd H (oddPart D)

variable {mulG one}

/-- `H(X, x) = Π_{eⱼ odd} H(xⱼ, x)` when `H(·, x)` is multiplicative and trivial on squares -/
theorem H_Xof (H : G → G → R) (H_mul : ∀ a b x, H (mulG a b) x = H a x * H b x)
    (H_one : ∀ x, H one x = 1) (H_sq : ∀ a x, H a x * H a x = 1) (x : G) :
    ∀ D : List (G × Nat), H (Xof mulG one D) x = ((oddPart D).map fun y => H y x).foldr (· * ·) 1 := by
  have hpow : ∀ y e, H (powG mulG one y e) x = if e % 2 = 1 then H y x else 1 := by
    intro y e
    induction e with
    | zero => simp only [powG, H_one]; rfl
    | succ e ih =>
      simp only [powG, H_mul, ih]
      by_cases h : e % 2 = 1
      · have h' : ¬ (e + 1) % 2 = 1 := by omega
        simp only [h, h', ↓reduceIte]
        exact H_sq y x
      · have h' : (e + 1) % 2 = 1 := by omega
        simp only [h, h', ↓reduceIte]
        grind
  intro D
  induction D with
  | nil => simp only [Xof, oddPart, List.map_nil, List.foldr_nil, H_one]
  | cons p D ih =>
    simp only [Xof, H_mul, hpow, ih, oddPart]
    by_cases h : p.2 % 2 = 1
    · simp only [h, ↓reduceIte, List.map_cons, List.foldr_cons]
    · simp only [h, ↓reduceIte]
      grind

/-- **Proposition S, the induction.** Let `A = A(u, ·)` for a fixed unit `u`, `lam = λ` and `H` the quadratic
symbol at 2 on classes, multiplicative and trivial on squares in its first argument. If `A(u, 1) = 1` and the
transitions hold for every class `X`, every class `x ∈ P` of a primary prime and every exponent `e`, then
`A(u, X) Λ = 1` for every `D = u Π πⱼ^{eⱼ}` with `πⱼ` primary.

The hypotheses `sexticRoot_one`, `sexticRoot_odd` and `sexticRoot_even` are the finite check of
`sextic_root.py` (all 216 units, 864 classes `X` mod 72, 444 classes `x` and `1 ≤ e ≤ 5`: 414,305,280 cases),
which is not formalized. Weaker than the page: `D` is given by its list of classes and exponents, and the step
from `A(u, X) Λ = 1` to (130), Proposition S's first claim with Lemmas E and S and Tate's algorithm, is not
formalized. -/
theorem propS_induction (A lam : G → R) (H : G → G → R) (P : G → Prop)
    (H_mul : ∀ a b x, H (mulG a b) x = H a x * H b x) (H_one : ∀ x, H one x = 1)
    (H_sq : ∀ a x, H a x * H a x = 1)
    (sexticRoot_one : A one = 1)
    (sexticRoot_odd : ∀ X x e, P x → e % 2 = 1 → A (mulG (powG mulG one x e) X) * lam x * H X x = A X)
    (sexticRoot_even : ∀ X x e, P x → e % 2 = 0 → A (mulG (powG mulG one x e) X) = A X) :
    ∀ D : List (G × Nat), (∀ p ∈ D, P p.1) → A (Xof mulG one D) * Lam lam H D = 1 := by
  intro D
  induction D with
  | nil =>
    intro _
    simp only [Xof, Lam, oddPart, List.map_nil, List.foldr_nil, pairProd, sexticRoot_one]
    grind
  | cons p D ih =>
    intro hD
    have hp : P p.1 := hD p (by simp)
    have ihD := ih (fun q hq => hD q (by simp [hq]))
    have hH := H_Xof H H_mul H_one H_sq p.1 D
    by_cases h : p.2 % 2 = 1
    · have ht := sexticRoot_odd (Xof mulG one D) p.1 p.2 hp h
      simp only [Lam, Xof, oddPart, h, ↓reduceIte, List.map_cons, List.foldr_cons, pairProd] at ihD ⊢
      rw [← hH]
      rw [← ht] at ihD
      grind
    · have ht := sexticRoot_even (Xof mulG one D) p.1 p.2 hp (by omega)
      simp only [Lam, Xof, oddPart, h, ↓reduceIte] at ihD ⊢
      rw [ht]
      exact ihD

end ThetaLaws.Congruences.Higher
