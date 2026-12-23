import ThetaLaws.Ternary.Inert256
import ThetaLaws.Ternary.Inert256Sq

/-!
# Law (256), Step 7: `nn₀` is a square mod `q`

`inert-256.md`, Step 7. `Inert256.twist_q` ends in `euler q (npart q m * npart q m₀) = 1`, the symbol of `nn₀`
by Euler's criterion. `Inert256Sq.euler_one_sq`, the converse of Euler's criterion, turns it into a square.

* `twist_q_sq`: for two members of the family in one class `cls8` with `q ∤ n`, `q ∤ n₀`, there is `x` with
  `x² ≡ nn₀ (mod q)`, and `q ∤ x`.

The hypotheses are those of `twist_q`. See the (256) row of `docs/lean-ternary.md` and `docs/lean-ternary-2.md`.
-/

namespace ThetaLaws.Ternary.Inert256Square

open ThetaLaws.Ternary (IsPrime)
open ThetaLaws.Ternary.Inert256 (npart cls8 twist_q)

theorem twist_q_sq {q m m₀ : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (h1 : ¬ q ∣ npart q m)
    (h2 : ¬ q ∣ npart q m₀) (hc : cls8 q m = cls8 q m₀) :
    ∃ x : Nat, x * x % q = npart q m * npart q m₀ % q ∧ ¬ q ∣ x := by
  obtain ⟨x, hx⟩ := Inert256Sq.euler_one_sq hq hodd (twist_q hq hodd h1 h2 hc)
  refine ⟨x, hx, fun hd => ?_⟩
  have h0 : q ∣ x * x := Nat.dvd_trans hd (Nat.dvd_mul_right x x)
  have h3 : q ∣ npart q m * npart q m₀ := by
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [← hx]
    exact Nat.mod_eq_zero_of_dvd h0
  rcases hq.dvd_mul h3 with h | h
  · exact h1 h
  · exact h2 h

end ThetaLaws.Ternary.Inert256Square

#print axioms ThetaLaws.Ternary.Inert256Square.twist_q_sq
