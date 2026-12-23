import ThetaLaws.Ternary.InertBaseLines
import ThetaLaws.Ternary.InertBaseHilb

/-!
# Proposition 7 of `inert-base-3.md`: `Φ_d` as a function of `α`

`proofs/inert-base-3.md`, Proposition 7. `X = F(S, 2)` and `A = L(S, 2)` are finite abelian groups of exponent 2 (`AGrp`
of `InertBaseHalves.lean`), `j : A → X` the map `l ↦ l`, `nF : X → A` the norm `N_{F/L}`. The four primes of `F` over `d` are
`𝔓₁, 𝔓₁'` over `w_b` and `𝔓₂, 𝔓₂'` over `w_a`; `v1, v1', v2, v2' : X → Bool` are the parities of the valuations at them
and `vb, va : A → Bool` those of `L` at `w_b`, `w_a`.

* `h90_class` (Part 1): Hilbert 90 in the form the page uses. For `F = L(√δ)` over a field `L`, with `cl : F^× → X`
  multiplicative, killing squares, `cl(l) = j(clL l)` on `L^×`, `nmc ∘ cl = clL ∘ N`, and `clL l = 0` only at squares: if
  `nmc(cl x) = 0` then `cl x = j a`. It follows from `InertBaseHilb.sq_class`, which proves `x = l w²` from `N x = l₀²`
  with Hilbert 90 for `F/L` (`hilbert90`), at every field `L` and every nonsquare `δ`.
* `PHyp` (Part 2) holds the data of the page: `h90` in the form `nF x = 0 → x ∈ j(A)`; `F/L` splits at `w_b` and `w_a`
  (`split`: `v_{𝔓}(l) = v_w(l)`); the valuation of the norm at `w` is the sum at the two primes over `w` (`nF_v`);
  `Φ_d(α) = [v_{𝔓₁}(α) + v_{𝔓₂}(α) odd] + flag` with `flag = λ_d(ξ')[H ∉ 2E(ℚ_d)]` independent of `α`; the admissible `α` are
  those with `N_{F/L} α = c`; and `d ∈ L(S, 2)` with `v_{w_b}(d) = 1`, `v_{w_a}(d) = 2` (`v_d(N_{L/ℚ} d) = v_d(d³) = 3`).
  - `shift`: `Φ_d(α + j l) = Φ_d(α) + v_d(N l)`, with `v_d(N l) = v_{w_b}(l) + v_{w_a}(l)`;
  - `prop7`: for admissible `α, α'` there is `l ∈ A` with `α' = α + j l` and `Φ_d(α') = Φ_d(α) + v_d(N l)`;
  - `half`: `Φ_d = 0` at exactly half of the `α + j l`, `l ∈ A` (`2 · #{l : Φ_d(α + j l) = 0} = #A`), by `l ↦ l + d`;
  - `prop7_pairs`: with Lemma 8 (`InertBaseLines.lean`): where `λ_d(ξ') = 0` the four pairs `(𝔓, 𝔓')` of primes over
    `w_b`, `w_a` give the same bit `[v_𝔓(α) + v_𝔓'(α) odd]`, where `λ_d(ξ') = 1` the pair `(𝔓₁, 𝔓₂')` gives the other value.
* `modelP c flag` (Part 3): `A = (ℤ/2)²` (`v_{w_b}`, `v_{w_a}`), `X = (ℤ/2)⁴` (the four valuations), at each of the four
  classes `c` and both values of `flag`; `half_model` counts the half at `c = 0`. Mutants: `mutant_h90` (`j` zero: an element of
  norm 0 outside `j(A)`), `mutant_split` (`F/L` not split at `w_a`: the shift misses `v_{w_a}`), `mutant_half` (no `l` with
  `v_d(N l) = 1`: `Φ_d` constant on the coset).

Not proved: that `F(S, 2)`, `L(S, 2)` and the valuations are as `PHyp` says, and that `l ∈ L(S, 2)` (it needs `F/L`
unramified outside `S`); `InertBaseClass.lean` runs `h90_class` on the square-class groups of `ℚ(i)/ℚ`, and `InertBaseClassModel.lean` builds a `PHyp` with `h90` proved there.
-/

namespace ThetaLaws.Ternary.InertBaseTerm

open ThetaLaws.Ternary.InertBaseHalves ThetaLaws.Ternary.InertBaseHilb ThetaLaws.Ternary.InertBaseLines
open AGrp

/-! ## Part 1: Hilbert 90 on square classes -/

section Classes

variable {L X A : Type} [Lean.Grind.Field L] [AGrp X] [AGrp A]

theorem fm_ne_zero {δ : L} (hδ : ∀ t : L, t * t ≠ δ) {x y : L × L} (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) :
    fm δ x y ≠ (0, 0) := by
  intro h
  have h1 := nm_ne_zero hδ hx
  have h2 := nm_ne_zero hδ hy
  have h3 := nm_fm δ x y
  rw [h] at h3
  have h4 : nm δ ((0, 0) : L × L) = 0 := by simp only [nm]; grind
  rw [h4] at h3
  have h5 := Lean.Grind.Field.mul_inv_cancel h1
  have h6 := Lean.Grind.Field.mul_inv_cancel h2
  grind

/-- **Hilbert 90 on square classes** -/
theorem h90_class (δ : L) (hδ : ∀ t : L, t * t ≠ δ) (cl : L × L → X) (clL : L → A) (j : A → X) (nmc : X → A)
    (hmul : ∀ x y, x ≠ (0, 0) → y ≠ (0, 0) → cl (fm δ x y) = add (cl x) (cl y))
    (hdbl : ∀ x : X, add x x = zero) (hj : ∀ l : L, l ≠ 0 → j (clL l) = cl (l, 0))
    (hnm : ∀ x, x ≠ (0, 0) → nmc (cl x) = clL (nm δ x))
    (hker : ∀ l : L, l ≠ 0 → clL l = zero → ∃ l0, l = l0 * l0)
    (x : L × L) (hx : x ≠ (0, 0)) (h : nmc (cl x) = zero) : ∃ a, cl x = j a := by
  have hN := nm_ne_zero hδ hx
  obtain ⟨l0, hl0⟩ := hker _ hN (by rw [← hnm x hx]; exact h)
  obtain ⟨l, w, hl, hw, hxw⟩ := sq_class δ hδ hx hl0
  have hl' : ((l, 0) : L × L) ≠ (0, 0) := fun h' => hl (congrArg Prod.fst h')
  have hww := fm_ne_zero hδ hw hw
  refine ⟨clL l, ?_⟩
  rw [hj l hl, hxw, hmul _ _ hl' hww, hmul _ _ hw hw, hdbl, add_zero]

end Classes

/-! ## Part 2: `Φ_d` along the coset -/

structure PHyp (X A : Type) [AGrp X] [AGrp A] where
  X_dbl : ∀ x : X, add x x = zero
  A_dbl : ∀ l : A, add l l = zero
  j : A → X
  j_add : ∀ l m, j (add l m) = add (j l) (j m)
  nF : X → A
  nF_add : ∀ x y, nF (add x y) = add (nF x) (nF y)
  nF_j : ∀ l, nF (j l) = zero
  h90 : ∀ x, nF x = zero → ∃ l, x = j l
  v1 : X → Bool
  v1' : X → Bool
  v2 : X → Bool
  v2' : X → Bool
  v1_add : ∀ x y, v1 (add x y) = xor (v1 x) (v1 y)
  v1'_add : ∀ x y, v1' (add x y) = xor (v1' x) (v1' y)
  v2_add : ∀ x y, v2 (add x y) = xor (v2 x) (v2 y)
  v2'_add : ∀ x y, v2' (add x y) = xor (v2' x) (v2' y)
  vb : A → Bool
  va : A → Bool
  vb_add : ∀ l m, vb (add l m) = xor (vb l) (vb m)
  va_add : ∀ l m, va (add l m) = xor (va l) (va m)
  split : ∀ l, v1 (j l) = vb l ∧ v1' (j l) = vb l ∧ v2 (j l) = va l ∧ v2' (j l) = va l
  nF_v : ∀ x, xor (v1 x) (v1' x) = vb (nF x) ∧ xor (v2 x) (v2' x) = va (nF x)
  flag : Bool
  c : A
  d0 : A
  vb_d0 : vb d0 = true
  va_d0 : va d0 = false

namespace PHyp
variable {X A : Type} [AGrp X] [AGrp A]

/-- `Φ_d(α) = [v_{𝔓₁}(α) + v_{𝔓₂}(α) odd] + flag` -/
def Phi (P : PHyp X A) (α : X) : Bool := xor (xor (P.v1 α) (P.v2 α)) P.flag

/-- `v_d(N_{L/ℚ} l) = v_{w_b}(l) + v_{w_a}(l) (mod 2)` -/
def vN (P : PHyp X A) (l : A) : Bool := xor (P.vb l) (P.va l)

theorem vN_d0 (P : PHyp X A) : P.vN P.d0 = true := by
  unfold vN; rw [P.vb_d0, P.va_d0]; rfl

theorem vN_add (P : PHyp X A) (l m : A) : P.vN (add l m) = xor (P.vN l) (P.vN m) := by
  unfold vN; rw [P.vb_add, P.va_add]
  cases P.vb l <;> cases P.vb m <;> cases P.va l <;> cases P.va m <;> rfl

/-- `Φ_d(α l) = Φ_d(α) + v_d(N l)` -/
theorem shift (P : PHyp X A) (α : X) (l : A) : P.Phi (add α (P.j l)) = xor (P.Phi α) (P.vN l) := by
  obtain ⟨h1, _, h2, _⟩ := P.split l
  unfold Phi vN
  rw [P.v1_add, P.v2_add, h1, h2]
  cases P.v1 α <;> cases P.v2 α <;> cases P.vb l <;> cases P.va l <;> cases P.flag <;> rfl

/-- **Proposition 7**: admissible `α, α'` differ by `j l`, and `Φ_d(α') = Φ_d(α) + v_d(N l)` -/
theorem prop7 (P : PHyp X A) {α α' : X} (hα : P.nF α = P.c) (hα' : P.nF α' = P.c) :
    ∃ l, α' = add α (P.j l) ∧ P.Phi α' = xor (P.Phi α) (P.vN l) := by
  have h0 : P.nF (add α' α) = zero := by rw [P.nF_add, hα, hα']; exact P.A_dbl _
  obtain ⟨l, hl⟩ := P.h90 _ h0
  have hα'eq : α' = add α (P.j l) := by
    rw [← hl, ← add_assoc, add_comm α α', add_assoc, P.X_dbl, add_zero]
  exact ⟨l, hα'eq, by rw [hα'eq]; exact P.shift α l⟩

/-- the admissible `α` form the coset `α + j(A)` -/
theorem coset_admissible (P : PHyp X A) {α : X} (hα : P.nF α = P.c) (l : A) : P.nF (add α (P.j l)) = P.c := by
  rw [P.nF_add, hα, P.nF_j, add_zero]

/-- a flip of a predicate by `l ↦ l + d₀` halves any nodup list of all elements -/
theorem half_count {A : Type} [AGrp A] [DecidableEq A] (LA : List A) (hnd : LA.Nodup) (hall : ∀ x, x ∈ LA) (d0 : A)
    (hdd : add d0 d0 = zero) (p : A → Bool) (hflip : ∀ l, p (add l d0) = !p l) :
    (LA.filter p).length = (LA.filter (fun l => !p l)).length := by
  have hinj : ∀ a b : A, add a d0 = add b d0 → a = b := fun a b h => by
    have := congrArg (fun x => add x d0) h
    simpa only [add_assoc, hdd, add_zero] using this
  have hnd1 : (LA.filter p).Nodup := List.Nodup.sublist List.filter_sublist hnd
  have hnd2 : ((LA.filter p).map (fun l => add l d0)).Nodup := by
    exact List.Pairwise.map _ (fun a b h hab => h (hinj a b hab)) hnd1
  have hnd3 : (LA.filter (fun l => !p l)).Nodup := List.Nodup.sublist List.filter_sublist hnd
  have hperm : ((LA.filter p).map (fun l => add l d0)).Perm (LA.filter (fun l => !p l)) := by
    rw [List.perm_ext_iff_of_nodup hnd2 hnd3]
    intro y
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact ⟨hall _, by rw [hflip, hx]; rfl⟩
    · rintro ⟨_, hy⟩
      refine ⟨add y d0, ⟨hall _, ?_⟩, by rw [add_assoc, hdd, add_zero]⟩
      have := hflip y
      rw [hy] at this
      cases h : p (add y d0)
      · rw [h] at this; exact absurd this (by decide)
      · rfl
  rw [← hperm.length_eq, List.length_map]

/-- **`Φ_d = 0` on exactly half of the coset**: `2 · #{l ∈ A : Φ_d(α + j l) = 0} = #A` -/
theorem half [DecidableEq A] (P : PHyp X A) (LA : List A) (hnd : LA.Nodup) (hall : ∀ x, x ∈ LA) (α : X) :
    2 * (LA.filter (fun l => P.Phi (add α (P.j l)) = false)).length = LA.length := by
  have hflip : ∀ l, (fun l => decide (P.Phi (add α (P.j l)) = true)) (add l P.d0) =
      !(fun l => decide (P.Phi (add α (P.j l)) = true)) l := by
    intro l
    show decide (P.Phi (add α (P.j (add l P.d0))) = true) = !decide (P.Phi (add α (P.j l)) = true)
    rw [P.j_add, ← add_assoc, P.shift, P.vN_d0]
    cases P.Phi (add α (P.j l)) <;> rfl
  have h := half_count LA hnd hall P.d0 (P.A_dbl _) (fun l => decide (P.Phi (add α (P.j l)) = true)) hflip
  have hperm := List.filter_append_perm (fun l => decide (P.Phi (add α (P.j l)) = true)) LA
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  have e : (LA.filter (fun l => P.Phi (add α (P.j l)) = false)) =
      (LA.filter (fun l => !decide (P.Phi (add α (P.j l)) = true))) := by
    apply List.filter_congr
    intro l _
    cases P.Phi (add α (P.j l)) <;> rfl
  rw [e]
  omega

/-- with Lemma 8: where `λ_d(ξ') = 0` the two primes over `w_b` (and over `w_a`) give the same parity of `v(α)`, where
`λ_d(ξ') = 1` they give opposite parities -/
theorem prop7_pairs (P : PHyp X A) {Q K : Type} [AGrp Q] [AGrp K] (H : LHyp Q K)
    (hξ : P.vb P.c = H.vQ H.ξ1 ∧ P.va P.c = H.vK H.ξ2) {α : X} (hα : P.nF α = P.c) :
    (H.lam = false → P.v1 α = P.v1' α ∧ P.v2 α = P.v2' α) ∧
      (H.lam = true → P.v1' α = !P.v1 α ∧ P.v2' α = !P.v2 α) := by
  obtain ⟨hb, ha⟩ := P.nF_v α
  rw [hα, hξ.1] at hb
  rw [hα, hξ.2] at ha
  obtain ⟨l1, l2, l3⟩ := H.lemma8_lam
  constructor
  · intro hl
    have h1 : H.vQ H.ξ1 = false := by
      cases h : H.vQ H.ξ1
      · rfl
      · exact absurd (l1.mpr h) (by rw [hl]; decide)
    have h2 : H.vK H.ξ2 = false := by rw [← l3]; exact h1
    rw [h1] at hb; rw [h2] at ha
    cases a : P.v1 α <;> cases b : P.v1' α <;> cases c : P.v2 α <;> cases d : P.v2' α <;>
      simp_all
  · intro hl
    have h1 : H.vQ H.ξ1 = true := l1.mp hl
    have h2 : H.vK H.ξ2 = true := by rw [← l3]; exact h1
    rw [h1] at hb; rw [h2] at ha
    cases a : P.v1 α <;> cases b : P.v1' α <;> cases c : P.v2 α <;> cases d : P.v2' α <;>
      simp_all

end PHyp

/-! ## Part 3: a model and mutants -/

section Models

/-- `(ℤ/2)⁴`: the parities of the valuations at `𝔓₁, 𝔓₁', 𝔓₂, 𝔓₂'` -/
structure V4 where
  a : Fin 2
  b : Fin 2
  c : Fin 2
  e : Fin 2
  deriving DecidableEq

instance : AGrp V4 where
  zero := ⟨0, 0, 0, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.e + y.e⟩
  neg x := ⟨-x.a, -x.b, -x.c, -x.e⟩
  add_assoc := by rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩ ⟨a'', b'', c'', e''⟩; revert a b c e a' b' c' e' a'' b'' c'' e''; decide
  add_comm := by rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩; revert a b c e a' b' c' e'; decide
  zero_add := by rintro ⟨a, b, c, e⟩; revert a b c e; decide
  neg_add_cancel := by rintro ⟨a, b, c, e⟩; revert a b c e; decide

def bit (x : Fin 2) : Bool := decide (x = 1)

/-- `X = (ℤ/2)⁴`, `A = (ℤ/2)²` (`v_{w_b}`, `v_{w_a}`), `j l = (l₁, l₁, l₂, l₂)`, `N_{F/L}(x) = (x₁ + x₁', x₂ + x₂')`; `c` is the class
of the norm, `flag` the bit independent of `α`, and `d = (1, 0)` -/
def modelP (c : Fin 2 × Fin 2) (flag : Bool) : PHyp V4 (Fin 2 × Fin 2) where
  X_dbl := by rintro ⟨a, b, c, e⟩; revert a b c e; decide
  A_dbl := by rintro ⟨a, b⟩; revert a b; decide
  j l := ⟨l.1, l.1, l.2, l.2⟩
  j_add := by rintro ⟨a, b⟩ ⟨a', b'⟩; revert a b a' b'; decide
  nF x := (x.a + x.b, x.c + x.e)
  nF_add := by rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩; revert a b c e a' b' c' e'; decide
  nF_j := by rintro ⟨a, b⟩; revert a b; decide
  h90 := by rintro ⟨a, b, c, e⟩ h; refine ⟨(a, c), ?_⟩; revert h; revert a b c e; decide
  v1 x := bit x.a
  v1' x := bit x.b
  v2 x := bit x.c
  v2' x := bit x.e
  v1_add := by rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩; revert a b c e a' b' c' e'; decide
  v1'_add := by rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩; revert a b c e a' b' c' e'; decide
  v2_add := by rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩; revert a b c e a' b' c' e'; decide
  v2'_add := by rintro ⟨a, b, c, e⟩ ⟨a', b', c', e'⟩; revert a b c e a' b' c' e'; decide
  vb l := bit l.1
  va l := bit l.2
  vb_add := by rintro ⟨a, b⟩ ⟨a', b'⟩; revert a b a' b'; decide
  va_add := by rintro ⟨a, b⟩ ⟨a', b'⟩; revert a b a' b'; decide
  split := by rintro ⟨a, b⟩; revert a b; decide
  nF_v := by rintro ⟨a, b, c, e⟩; revert a b c e; decide
  flag := flag
  c := c
  d0 := (1, 0)
  vb_d0 := by decide
  va_d0 := by decide

def LA4 : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]

theorem LA4_nodup : LA4.Nodup := by decide

theorem LA4_all : ∀ x, x ∈ LA4 := by rintro ⟨a, b⟩; revert a b; decide

/-- `Φ_d` is 0 at two of the four `α + j l` -/
theorem half_model (flag : Bool) (α : V4) :
    2 * (LA4.filter (fun l => (modelP (0, 0) flag).Phi (AGrp.add α ((modelP (0, 0) flag).j l)) = false)).length = LA4.length :=
  (modelP (0, 0) flag).half LA4 LA4_nodup LA4_all α

/-- Proposition 7 at the model, for `α = 0` and `α' = j (0, 1) + j (1, 0)`: the shift is `v_d(N l) = 1` -/
theorem prop7_model (flag : Bool) :
    (modelP (0, 0) flag).Phi ⟨1, 1, 0, 0⟩ = !(modelP (0, 0) flag).Phi ⟨0, 0, 0, 0⟩ := by
  cases flag <;> decide

/-- without Hilbert 90, `j` zero: `(1, 1, 0, 0)` has norm 0 and is not `α + j l` -/
theorem mutant_h90 : (fun (x : V4) => ((x.a + x.b, x.c + x.e) : Fin 2 × Fin 2)) ⟨1, 1, 0, 0⟩ = (0, 0) ∧
    ∀ _ : Fin 2 × Fin 2, (⟨1, 1, 0, 0⟩ : V4) ≠ ⟨0, 0, 0, 0⟩ := by
  refine ⟨by decide, fun _ => by decide⟩

/-- `F/L` not split at `w_a`: `v2 (j l) = 0`, and the shift by `l = (0, 1)` misses `v_{w_a}(l) = 1` -/
theorem mutant_split : ∃ l : Fin 2 × Fin 2, bit (((⟨l.1, l.1, 0, 0⟩ : V4)).c) ≠ bit l.2 := ⟨(0, 1), by decide⟩

/-- no element of `A` with `v_d(N l) = 1` (`A = {0, (1, 1)}`): `Φ_d` is constant on the coset -/
theorem mutant_half : ((([(0, 0), (1, 1)] : List (Fin 2 × Fin 2)).filter
    (fun l => (modelP (0, 0) false).Phi ((modelP (0, 0) false).j l) = false)).length = 2) ∧
    ((([(0, 0), (1, 1)] : List (Fin 2 × Fin 2)).filter
    (fun l => (modelP (0, 0) false).Phi ((modelP (0, 0) false).j l) = true)).length = 0) := by decide

end Models

end ThetaLaws.Ternary.InertBaseTerm

#print axioms ThetaLaws.Ternary.InertBaseTerm.fm_ne_zero
#print axioms ThetaLaws.Ternary.InertBaseTerm.h90_class
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.vN_d0
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.vN_add
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.shift
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.prop7
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.coset_admissible
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.half_count
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.half
#print axioms ThetaLaws.Ternary.InertBaseTerm.PHyp.prop7_pairs
#print axioms ThetaLaws.Ternary.InertBaseTerm.modelP
#print axioms ThetaLaws.Ternary.InertBaseTerm.LA4_nodup
#print axioms ThetaLaws.Ternary.InertBaseTerm.LA4_all
#print axioms ThetaLaws.Ternary.InertBaseTerm.half_model
#print axioms ThetaLaws.Ternary.InertBaseTerm.prop7_model
#print axioms ThetaLaws.Ternary.InertBaseTerm.mutant_h90
#print axioms ThetaLaws.Ternary.InertBaseTerm.mutant_split
#print axioms ThetaLaws.Ternary.InertBaseTerm.mutant_half
