import ThetaLaws.Ternary.Prime
import ThetaLaws.Congruent.EulerConverse

/-!
# Law (256): the Euler symbol 1 is a square

`Inert256.lean` reads "`nn₀` is a square mod `q`" of `inert-256.md`, Step 7, as `euler q (nn₀) = 1`, with
`euler q a = a^((q-1)/2) % q`. This file proves that this reading is a square, by the converse of Euler's
criterion of `Congruent/EulerConverse.lean`, and that a square prime to `q` has symbol 1.

* `euler_one_sq`: for an odd prime `q`, `a^((q-1)/2) % q = 1` gives `x` with `x * x % q = a % q`.
* `sq_euler_one`: a square `x * x % q = a % q` with `q ∤ a` has `a^((q-1)/2) % q = 1`.
* `euler_one_iff_sq`: the two together, for `q ∤ a`.

The statements use `a ^ ((q - 1) / 2) % q`, which is `euler q a` by definition; this file does not import
`Inert256.lean`, so that it builds with the converse of Euler's criterion alone. `Inert256Square.lean` joins it to
`twist_q`. See `docs/lean-2.md` and the (256) row of `docs/lean-ternary.md`.
-/

namespace ThetaLaws.Ternary.Inert256Sq

open ThetaLaws.Congruent (leg leg_one_iff_sq)

theorem toCong {q : Nat} (hq : IsPrime q) : ThetaLaws.Congruences.IsPrime q := ⟨hq.1, hq.2⟩

theorem euler_one_sq {q a : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (h : a ^ ((q - 1) / 2) % q = 1) :
    ∃ x : Nat, x * x % q = a % q :=
  ThetaLaws.Congruent.euler_one_sq (toCong hq) hodd h

theorem sq_euler_one {q a : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (ha : ¬ q ∣ a)
    (h : ∃ x : Nat, x * x % q = a % q) : a ^ ((q - 1) / 2) % q = 1 := by
  obtain ⟨x, hx⟩ := h
  have hl : leg (a : Int) q = 1 := by
    refine (leg_one_iff_sq (toCong hq) hodd a).2 ⟨fun hd => ha (Int.ofNat_dvd.1 hd), x, ?_⟩
    have h2 : ((x * x : Nat) : Int) % q = (a : Int) % q := by exact_mod_cast hx
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h2
    have h4 : (q : Int) ∣ ((x * x : Nat) : Int) - a := Int.dvd_of_emod_eq_zero this
    exact_mod_cast h4
  have hna : (a : Int) % q ≠ 0 := fun h0 => ha (Int.ofNat_dvd.1 (Int.dvd_of_emod_eq_zero h0))
  unfold leg at hl
  simp only [hna, ↓reduceIte] at hl
  split at hl
  · rename_i h1
    exact_mod_cast h1
  · simp at hl

theorem euler_one_iff_sq {q a : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (ha : ¬ q ∣ a) :
    a ^ ((q - 1) / 2) % q = 1 ↔ ∃ x : Nat, x * x % q = a % q :=
  ⟨euler_one_sq hq hodd, sq_euler_one hq hodd ha⟩

end ThetaLaws.Ternary.Inert256Sq

#print axioms ThetaLaws.Ternary.Inert256Sq.toCong
#print axioms ThetaLaws.Ternary.Inert256Sq.euler_one_sq
#print axioms ThetaLaws.Ternary.Inert256Sq.sq_euler_one
#print axioms ThetaLaws.Ternary.Inert256Sq.euler_one_iff_sq
