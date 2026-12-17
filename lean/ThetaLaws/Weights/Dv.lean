/-!
# Divisibility by powers of a fixed element

`Dv b m x` says `x ∈ b^m R` in a commutative ring `R`. With `R` the integers `𝔇` of the completed maximal unramified
extension of `ℚ_p` and `b = p`, it says `v(x) ≥ m`, as every ideal of `𝔇` is a power of `p𝔇`. The weights modules
state their valuation bounds this way, in any commutative ring, so they need no `p`-adic numbers.
-/

namespace ThetaLaws.Weights

open Lean.Grind

variable {α : Type} [CommRing α]

/-- `x ∈ b^m R`, that is `v(x) ≥ m` in `𝔇` with `b = p` -/
def Dv (b : α) (m : Nat) (x : α) : Prop := ∃ y, x = b ^ m * y

namespace Dv

variable {b : α}

theorem zero_exp (x : α) : Dv b 0 x := ⟨x, by rw [Semiring.pow_zero]; grind⟩

theorem zero (m : Nat) : Dv b m (0 : α) := ⟨0, by grind⟩

theorem add {m : Nat} {x y : α} (hx : Dv b m x) (hy : Dv b m y) : Dv b m (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy; exact ⟨a + c, by grind⟩

theorem neg {m : Nat} {x : α} (hx : Dv b m x) : Dv b m (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by grind⟩

theorem sub {m : Nat} {x y : α} (hx : Dv b m x) (hy : Dv b m y) : Dv b m (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy; exact ⟨a - c, by grind⟩

theorem mul {m n : Nat} {x y : α} (hx : Dv b m x) (hy : Dv b n y) : Dv b (m + n) (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨c, rfl⟩ := hy
  exact ⟨a * c, by rw [Semiring.pow_add]; grind⟩

theorem mul_left {m : Nat} (c : α) {x : α} (hx : Dv b m x) : Dv b m (c * x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨c * a, by grind⟩

theorem mul_right {m : Nat} (c : α) {x : α} (hx : Dv b m x) : Dv b m (x * c) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a * c, by grind⟩

theorem mono {m n : Nat} (h : n ≤ m) {x : α} (hx : Dv b m x) : Dv b n x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨b ^ k * a, by rw [Semiring.pow_add]; grind⟩

theorem pow_self (m : Nat) : Dv b m (b ^ m) := ⟨1, by grind⟩

theorem self_mul (m : Nat) (x : α) : Dv b m (b ^ m * x) := ⟨x, rfl⟩

theorem list_sum {m : Nat} : ∀ l : List α, (∀ x ∈ l, Dv b m x) → Dv b m l.sum
  | [], _ => by simpa using (zero m : Dv b m (0 : α))
  | x :: l, h => by
    rw [List.sum_cons]
    exact add (h x (by simp)) (list_sum l (fun y hy => h y (by simp [hy])))

theorem list_prod : ∀ l : List α, (∀ x ∈ l, Dv b 1 x) → Dv b l.length l.prod
  | [], _ => by simpa using zero_exp (b := b) (1 : α)
  | x :: l, h => by
    rw [List.prod_cons, List.length_cons, Nat.add_comm]
    exact mul (h x (by simp)) (list_prod l (fun y hy => h y (by simp [hy])))

/-- valuations agree below `N`: if `v(x - y) ≥ N`, then `v(x) ≥ m ⟺ v(y) ≥ m` for `m ≤ N`, that is
`min(v(x), N) = min(v(y), N)` -/
theorem agree {N m : Nat} {x y : α} (h : Dv b N (x - y)) (hm : m ≤ N) : Dv b m x ↔ Dv b m y := by
  have h' := mono hm h
  constructor
  · intro hx; have := sub hx h'; rwa [show x - (x - y) = y by grind] at this
  · intro hy; have := add hy h'; rwa [show y + (x - y) = x by grind] at this

/-- a product of differences: if each `x_i`, `y_i` has `v ≥ 1` and `v(y_i - x_i) ≥ c`, then
`v(∏ y_i - ∏ x_i) ≥ (length - 1) + c` -/
theorem prod_sub_prod {c : Nat} : ∀ l : List (α × α), l ≠ [] →
    (∀ t ∈ l, Dv b 1 t.1 ∧ Dv b 1 t.2 ∧ Dv b c (t.2 - t.1)) →
    Dv b (l.length - 1 + c) ((l.map Prod.snd).prod - (l.map Prod.fst).prod)
  | [], h, _ => absurd rfl h
  | [t], _, h => by
    simpa [List.prod_cons] using (show Dv b c (t.2 * 1 - t.1 * 1) by
      rw [show t.2 * 1 - t.1 * 1 = t.2 - t.1 by grind]; exact (h t (by simp)).2.2)
  | t :: s :: l, _, h => by
    have ht := h t (by simp)
    have ih := prod_sub_prod (s :: l) (by simp) (fun u hu => h u (by simp [hu]))
    have hx := list_prod ((s :: l).map Prod.fst) (fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx; exact (h u (by simp [hu])).1)
    simp only [List.length_map, List.length_cons] at hx ih ⊢
    simp only [List.map_cons, List.prod_cons] at hx ih ⊢
    generalize ((l.map Prod.snd).prod) = Ps at ih ⊢
    generalize ((l.map Prod.fst).prod) = Px at ih hx ⊢
    rw [show t.2 * (s.2 * Ps) - t.1 * (s.1 * Px) = (t.2 - t.1) * (s.1 * Px) + t.2 * (s.2 * Ps - s.1 * Px) by
      grind]
    refine add ?_ ?_
    · have := mul ht.2.2 hx
      exact mono (by omega) this
    · have := mul ht.2.1 ih
      exact mono (by omega) this

end Dv

end ThetaLaws.Weights
