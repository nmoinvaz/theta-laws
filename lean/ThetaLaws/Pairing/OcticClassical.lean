import ThetaLaws.Pairing.Octic
import ThetaLaws.Congruent.Legendre

/-!
# The reciprocity step of (82): Euler's criterion and `(2/p)₈` modeled

`SymbolsAtP p` of `Octic.lean` holds `(σ/𝔓)` and `(2/p)₈` with Euler's criterion and the definition of `(2/p)₈` as
fields. For a prime `p ≡ 9 (mod 16)` and `r⁴ ≡ -2 (mod p)` this file builds it: `(σ/𝔓)` is the Legendre symbol
`leg r p` of `Legendre.lean`, so Euler's criterion is `leg_euler`; and `2^{(p-1)/8}` is `±1` mod `p`, since
`(2^{(p-1)/8})² ≡ r^{p-1} ≡ 1` by Fermat, so `(2/p)₈` is that sign.

* `SymbolsAtP.model`: the structure, for any such `p` and `r`;
* `sigma_symbol_model`: `(σ/𝔓) = -(2/p)₈`, as `Octic.sigma_symbol` at the model.

See the section `Classical inputs` of `docs/lean.md`.
-/

namespace ThetaLaws.Pairing

open ThetaLaws.Congruences ThetaLaws.Congruent

theorem not_dvd_r {p : Nat} (hp5 : 5 ≤ p) {r : Int} (hr : (p : Int) ∣ r ^ 4 + 2) : ¬ (p : Int) ∣ r := by
  intro h
  have h4 : (p : Int) ∣ r ^ 4 := Int.dvd_trans h ⟨r ^ 3, by rw [show (4 : Nat) = 3 + 1 from rfl, Int.pow_succ']⟩
  have h2 := Int.dvd_sub hr h4
  rw [show r ^ 4 + 2 - r ^ 4 = 2 by omega] at h2
  have := Int.le_of_dvd (by omega) h2
  omega

theorem sign_of_sq {p : Nat} (hp : IsPrime p) {z : Int} (h : (p : Int) ∣ z * z - 1) :
    (p : Int) ∣ z - 1 ∨ (p : Int) ∣ z + 1 := by
  have e : z * z - 1 = (z - 1) * (z + 1) := by grind
  rw [e] at h
  exact hp.int_dvd_mul h

/-- **`SymbolsAtP` for any prime `p ≡ 9 (mod 16)`** and root `r⁴ ≡ -2` -/
def SymbolsAtP.model {p : Nat} (hp : IsPrime p) (h16 : p % 16 = 9) (r : Int) (hr : (p : Int) ∣ r ^ 4 + 2) :
    SymbolsAtP p :=
  have hodd : p % 2 = 1 := by omega
  have hp5 : 5 ≤ p := by omega
  have hnd : ¬ (p : Int) ∣ r := not_dvd_r hp5 hr
  have hz : (p : Int) ∣ (2 ^ ((p - 1) / 8)) * (2 ^ ((p - 1) / 8)) - 1 := by
    have hf := fermat_int_unit hp hnd
    have h4 : (p : Int) ∣ (r ^ 4) ^ ((p - 1) / 4) - (-2) ^ ((p - 1) / 4) :=
      ThetaLaws.Pairing.dvd_pow_sub (by rw [Int.sub_neg]; exact hr) _
    have e1 : (r ^ 4) ^ ((p - 1) / 4) = r ^ (p - 1) := by
      rw [← Int.pow_mul]; congr 1; omega
    have e2 : (-2 : Int) ^ ((p - 1) / 4) = 2 ^ ((p - 1) / 4) := by
      obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 4 = 2 * k := ⟨(p - 1) / 8, by omega⟩
      rw [hk, Int.pow_mul, Int.pow_mul]; congr 1
    have e3 : (2 : Int) ^ ((p - 1) / 8) * 2 ^ ((p - 1) / 8) = 2 ^ ((p - 1) / 4) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [e1, e2] at h4
    rw [e3]
    have := Int.dvd_sub hf h4
    rwa [show r ^ (p - 1) - 1 - (r ^ (p - 1) - 2 ^ ((p - 1) / 4)) = 2 ^ ((p - 1) / 4) - 1 by omega] at this
  have hE := leg_euler hp hodd r
  have hlr := leg_sq_cases (a := r) (p := p) hnd
  { r := r
    hr := hr
    sigma := leg r p
    sigma_pm := by rcases hlr with h | h <;> simp [h]
    euler := by
      have := Int.dvd_neg.2 hE
      rwa [show -(r ^ ((p - 1) / 2) - leg r p) = leg r p - r ^ ((p - 1) / 2) by omega] at this
    oct := if (p : Int) ∣ 2 ^ ((p - 1) / 8) - 1 then 1 else -1
    oct_pm := by split <;> simp
    oct_def := by
      split
      · rename_i h
        obtain ⟨c, hc⟩ := h
        exact ⟨-c, by grind⟩
      · rename_i h
        rcases sign_of_sq hp hz with h' | h'
        · exact absurd h' h
        · obtain ⟨c, hc⟩ := h'
          exact ⟨-c, by grind⟩ }

/-- **`(σ/𝔓) = -(2/p)₈`** at any prime `p ≡ 9 (mod 16)` with a root `r⁴ ≡ -2` -/
theorem sigma_symbol_model {p : Nat} (hp : IsPrime p) (h16 : p % 16 = 9) (r : Int) (hr : (p : Int) ∣ r ^ 4 + 2) :
    leg r p = -(SymbolsAtP.model hp h16 r hr).oct :=
  sigma_symbol h16 (SymbolsAtP.model hp h16 r hr)

end ThetaLaws.Pairing

#print axioms ThetaLaws.Pairing.not_dvd_r
#print axioms ThetaLaws.Pairing.sign_of_sq
#print axioms ThetaLaws.Pairing.SymbolsAtP.model
#print axioms ThetaLaws.Pairing.sigma_symbol_model
