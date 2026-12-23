import ThetaLaws.Congruences.Prime
import ThetaLaws.Congruent.ListSum

/-!
# Eisenstein's lattice count

For distinct odd primes `p` and `q`, with `A = (p-1)/2` and `B = (q-1)/2`,

`∑_{x=1}^{A} ⌊q x/p⌋ + ∑_{y=1}^{B} ⌊p y/q⌋ = A B`  (`lattice_count`).

Each lattice point `(x, y)` of `[1, A] × [1, B]` has `p y ≠ q x`, so it lies under the line `p y = q x` or
above it. The first sum counts the points under it column by column and the second the points above it row
by row. The count is the step from Gauss's lemma (`ThetaLaws.Congruent.Gauss`) to quadratic reciprocity
(`ThetaLaws.Congruent.Reciprocity`). See the section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences

/-- the points of one column under the line: `#{y ∈ [1, B] : p y < q x} = ⌊q x/p⌋` -/
theorem count_lt (p q x B : Nat) (hp : 0 < p) (hne : ∀ y ∈ List.range' 1 B, p * y ≠ q * x)
    (hc : q * x / p ≤ B) :
    lsum ((List.range' 1 B).map (fun y => if p * y < q * x then 1 else 0)) = q * x / p := by
  have h : ∀ y ∈ List.range' 1 B, (if p * y < q * x then 1 else 0) = (if y ≤ q * x / p then 1 else 0) := by
    intro y hy
    have := hne y hy
    have e : y ≤ q * x / p ↔ p * y < q * x := by
      rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm y p]
      omega
    by_cases h1 : p * y < q * x
    · simp [h1, e.2 h1]
    · simp [h1, show ¬ y ≤ q * x / p from fun h2 => h1 (e.1 h2)]
  rw [lsum_map_congr h, lsum_le_count]
  omega

theorem lattice_bound {A B x : Nat} (hx : x ≤ A) : (2 * B + 1) * x / (2 * A + 1) ≤ B := by
  have h1 : (2 * B + 1) * x ≤ (2 * B + 1) * A := Nat.mul_le_mul_left _ hx
  have h2 : (2 * B + 1) * A < (B + 1) * (2 * A + 1) := by grind
  have : (2 * B + 1) * x / (2 * A + 1) < B + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  omega

theorem lattice_ne {p q x y : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) (hx1 : 1 ≤ x)
    (hx2 : x ≤ (p - 1) / 2) : p * y ≠ q * x := by
  intro h
  have := hp.two_le
  rcases hp.dvd_mul (show p ∣ q * x from ⟨y, h.symm⟩) with h1 | h1
  · rcases hq.2 p h1 with h2 | h2
    · omega
    · exact hpq h2
  · have := Nat.le_of_dvd (by omega) h1; omega

/-- **Eisenstein's lattice count** -/
theorem lattice_count {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpo : p % 2 = 1) (hqo : q % 2 = 1)
    (hpq : p ≠ q) :
    lsum ((List.range' 1 ((p - 1) / 2)).map (fun x => q * x / p)) +
      lsum ((List.range' 1 ((q - 1) / 2)).map (fun y => p * y / q)) = (p - 1) / 2 * ((q - 1) / 2) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  obtain ⟨A, hA⟩ : ∃ A, (p - 1) / 2 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, (q - 1) / 2 = B := ⟨_, rfl⟩
  have hpA : p = 2 * A + 1 := by omega
  have hqB : q = 2 * B + 1 := by omega
  have e1 : ∀ x ∈ List.range' 1 A, lsum ((List.range' 1 B).map (fun y => if p * y < q * x then 1 else 0)) =
      q * x / p := by
    intro x hx
    rw [List.mem_range'_1] at hx
    apply count_lt p q x B (by omega)
    · intro y _; exact lattice_ne hp hq hpq (by omega) (by omega)
    · rw [hpA, hqB]; exact lattice_bound (by omega)
  have e2 : ∀ y ∈ List.range' 1 B, lsum ((List.range' 1 A).map (fun x => if q * x < p * y then 1 else 0)) =
      p * y / q := by
    intro y hy
    rw [List.mem_range'_1] at hy
    apply count_lt q p y A (by omega)
    · intro x _; exact lattice_ne hq hp (Ne.symm hpq) (by omega) (by omega)
    · rw [hpA, hqB]; exact lattice_bound (by omega)
  rw [hA, hB]
  rw [← lsum_map_congr e1, ← lsum_map_congr e2, ← lsum_swap (fun x y => if q * x < p * y then 1 else 0)]
  rw [← lsum_map_add]
  have e3 : ∀ x ∈ List.range' 1 A,
      lsum ((List.range' 1 B).map (fun y => if p * y < q * x then 1 else 0)) +
        lsum ((List.range' 1 B).map (fun y => if q * x < p * y then 1 else 0)) = B := by
    intro x hx
    rw [List.mem_range'_1] at hx
    rw [← lsum_map_add, lsum_map_congr (g := fun _ => 1), lsum_map_const, List.length_range']
    · omega
    · intro y hy
      have := lattice_ne hp hq hpq (x := x) (y := y) (by omega) (by omega)
      by_cases h1 : p * y < q * x
      · simp [h1, Nat.not_lt.2 (Nat.le_of_lt h1)]
      · have h2 : q * x < p * y := by omega
        simp [h1, h2]
  rw [lsum_map_congr e3, lsum_map_const, List.length_range', Nat.mul_comm]

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.count_lt
#print axioms ThetaLaws.Congruent.lattice_bound
#print axioms ThetaLaws.Congruent.lattice_ne
#print axioms ThetaLaws.Congruent.lattice_count
