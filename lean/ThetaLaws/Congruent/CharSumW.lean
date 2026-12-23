import ThetaLaws.Congruent.CharSum
import ThetaLaws.Congruent.GroupAlg
import ThetaLaws.Congruent.GWRing
import ThetaLaws.Congruent.PowerSums
import ThetaLaws.Congruences.Wilson

/-!
# Characters mod `p` with values in `ℤ[ω]` and their sums

The counterpart of `CharSum.lean` for `GW`. A character `ψ` mod a prime `p` (`ChW p`) is a multiplicative,
`p`-periodic map `ℤ → ℤ[ω]` that is `0` exactly on multiples of `p` and a unit of norm 1 elsewhere. This file proves
`Σ ψ = 0` for a character with `ψ(a) ≠ 1` for some `a`, and `Σ_t ψ(t) conj ψ(1 - t) = -ψ(-1)`, by the permutations
of `[0, p)` of `CharSum.lean`. See `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent.CharSumW

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent
  ThetaLaws.Congruent.CharSum GW

/-- a character mod `p` with values in `ℤ[ω]` -/
structure ChW (p : Nat) where
  f : Int → GW
  mul : ∀ a b, f (a * b) = f a * f b
  per : ∀ a b, (p : Int) ∣ a - b → f a = f b
  zero_iff : ∀ a, f a = 0 ↔ (p : Int) ∣ a
  unit : ∀ a, ¬ (p : Int) ∣ a → f a * conj (f a) = 1

namespace ChW

variable {p : Nat}

/-- the conjugate character -/
def bar (ψ : ChW p) : ChW p where
  f a := conj (ψ.f a)
  mul a b := by rw [ψ.mul, conj_mul']
  per a b h := by rw [ψ.per a b h]
  zero_iff a := by
    rw [← ψ.zero_iff]
    constructor
    · intro h; have := congrArg conj h; rwa [conj_conj] at this
    · intro h; rw [h]; rfl
  unit a h := by
    have := ψ.unit a h
    rw [conj_conj]; exact (CommSemiring.mul_comm _ _).trans this

end ChW



namespace ChW

variable {p : Nat}

theorem one (hp : IsPrime p) (ψ : ChW p) : ψ.f 1 = 1 := by
  have hp2 := hp.two_le
  have h1 : ¬ (p : Int) ∣ 1 := fun h => by have := Int.le_of_dvd (by omega) h; omega
  have h2 := ψ.unit 1 h1
  have h3 : ψ.f 1 = ψ.f 1 * ψ.f 1 := by rw [← ψ.mul]; simp
  have h4 : ψ.f 1 ≠ 0 := fun h => h1 ((ψ.zero_iff 1).1 h)
  have h5 : ψ.f 1 * (ψ.f 1 - 1) = 0 := by grind
  rcases GW.eq_zero_of_mul h5 with h | h
  · exact absurd h h4
  · grind

theorem sum_zero (hp : IsPrime p) (ψ : ChW p) {a : Nat} (ha : ¬ p ∣ a) (h1 : ψ.f a ≠ 1) :
    rsum (fun x => ψ.f (x : Nat)) p = 0 := by
  have h := rsum_mul_perm hp ha (fun y => ψ.f (y : Nat))
  have h2 : rsum (fun x => ψ.f (((a * x) % p : Nat) : Int)) p = ψ.f a * rsum (fun x => ψ.f (x : Nat)) p := by
    rw [← rsum_mul_left]
    apply rsum_congr; intro x _
    rw [← ψ.mul]
    apply ψ.per
    have := Ch.nat_cong (p := p) (a * x)
    simpa using this
  rw [h2] at h
  have h3 : (ψ.f a - 1) * rsum (fun x => ψ.f (x : Nat)) p = 0 := by
    generalize rsum (fun x => ψ.f (x : Nat)) p = S at *
    grind
  rcases GW.eq_zero_of_mul h3 with h4 | h4
  · exact absurd (by grind) h1
  · exact h4

theorem jac_term (hp : IsPrime p) (h3 : 3 ≤ p) (ψ : ChW p) (t : Nat) (ht : t < p) :
    ψ.f (t : Nat) * conj (ψ.f ((1 : Int) - (t : Nat))) =
      ψ.f (((((p + 1 - t) % p) ^ (p - 2) % p : Nat) : Int) - 1) - (if t = 1 then ψ.f (-1) else 0) := by
  have hp2 := hp.two_le
  by_cases h1 : t = 1
  · subst h1
    have e0 : (p + 1 - 1) % p = 0 := by simp
    have e1 : (0 : Nat) ^ (p - 2) % p = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, p - 2 = k + 1 := ⟨p - 3, by omega⟩
      rw [hk]; simp
    rw [e0, e1]
    simp only [ite_true]
    have hz : ψ.f ((1 : Int) - ((1 : Nat) : Int)) = 0 := (ψ.zero_iff _).2 ⟨0, by simp⟩
    rw [hz]
    have : conj (0 : GW) = 0 := rfl
    rw [this]
    have h2 : ψ.f (((0 : Nat) : Int) - 1) = ψ.f (-1) := by congr 1
    rw [h2]
    grind
  · simp only [h1, ite_false]
    have hup0 : (p + 1 - t) % p < p := Nat.mod_lt _ (by omega)
    have hcong := Ch.nat_cong (p := p) (p + 1 - t)
    have hmod0 : (p + 1 - t) % p = 0 → False := by
      intro h0
      have hd : p ∣ p + 1 - t := Nat.dvd_of_mod_eq_zero h0
      have hle := Nat.le_of_dvd (by omega) hd
      have hm : p + 1 - t = p + 1 := by omega
      rw [hm] at hd
      have : p ∣ 1 := (Nat.dvd_add_right (Nat.dvd_refl p)).1 hd
      have := Nat.le_of_dvd (by omega) this
      omega
    generalize hu : (p + 1 - t) % p = u at *
    have hu0 : u ≠ 0 := hmod0
    have hup : u < p := hup0
    generalize hw : u ^ (p - 2) % p = w at *
    have e : u * w % p = 1 := by rw [← hw]; exact mul_pow_inv hp (x := u) (by omega) hup
    have hwu := Ch.dvd_of_mod_one e hp2
    have hu1 : (p : Int) ∣ ((u : Nat) : Int) - ((1 : Int) - (t : Nat)) := by
      have := hcong
      have h' : ((p + 1 - t : Nat) : Int) = (p : Int) + 1 - (t : Int) := by omega
      rw [h'] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k + 1, by grind⟩
    have hnd : ¬ (p : Int) ∣ (u : Nat) := fun hd => by
      have := Int.le_of_dvd (by omega) hd; omega
    have hψu := ψ.unit _ hnd
    have hψw : ψ.f (w : Nat) * ψ.f (u : Nat) = 1 := by
      rw [← ψ.mul, ← ψ.one hp]; apply ψ.per; simpa using hwu
    have hψ1 : ψ.f ((1 : Int) - (t : Nat)) = ψ.f (u : Nat) := (ψ.per _ _ hu1).symm
    have hconj : conj (ψ.f ((1 : Int) - (t : Nat))) = ψ.f (w : Nat) := by
      rw [hψ1]
      generalize ψ.f (u : Nat) = A at *
      generalize ψ.f (w : Nat) = B at *
      generalize conj A = Ac at *
      grind
    rw [hconj, ← ψ.mul, show ∀ x : GW, x - 0 = x from fun x => by grind]
    apply ψ.per
    obtain ⟨k, hk⟩ := hu1
    obtain ⟨b, hb⟩ := hwu
    exact ⟨(w : Int) * k - b, by grind⟩

/-- `Σ_t ψ(t) conj ψ(1 - t) = -ψ(-1)`, when `Σ ψ = 0` -/
theorem jac_sum (hp : IsPrime p) (h3 : 3 ≤ p) (ψ : ChW p) (hS : rsum (fun x => ψ.f (x : Nat)) p = 0) :
    rsum (fun t => ψ.f (t : Nat) * conj (ψ.f ((1 : Int) - (t : Nat)))) p = -ψ.f (-1) := by
  have hp0 : 0 < p := by omega
  rw [rsum_congr (g := fun t => ψ.f ((((((p + 1 - t) % p) ^ (p - 2) % p : Nat) : Int)) - 1) -
    (if t = 1 then ψ.f (-1) else 0)) (fun t ht => jac_term hp h3 ψ t ht), rsum_sub]
  have hB : rsum (fun t => if t = 1 then ψ.f (-1) else 0) p = ψ.f (-1) := rsum_single _ (by omega)
  have hG : ∀ y : Nat, ψ.f (((y : Nat) : Int) - 1) = ψ.f (((y + (p - 1)) % p : Nat) : Int) := by
    intro y
    apply ψ.per
    have := Ch.nat_cong (p := p) (y + (p - 1))
    obtain ⟨k, hk⟩ := this
    have e : ((y + (p - 1) : Nat) : Int) = (y : Int) + (p : Int) - 1 := by omega
    rw [e] at hk
    exact ⟨-(k + 1), by grind⟩
  have hA : rsum (fun t => ψ.f ((((((p + 1 - t) % p) ^ (p - 2) % p : Nat) : Int)) - 1)) p = 0 := by
    have h1 := rsum_refl_perm hp0 (fun x => ψ.f (((x ^ (p - 2) % p : Nat) : Int) - 1))
    have h2 := rsum_inv_perm hp h3 (fun y => ψ.f (((y : Nat) : Int) - 1))
    have h4 := rsum_shift_perm hp0 (fun z => ψ.f (z : Nat)) (p - 1)
    rw [h1, h2]
    rw [rsum_congr (g := fun y => ψ.f (((y + (p - 1)) % p : Nat) : Int)) (fun y _ => hG y), h4, hS]
  rw [hA, hB]
  grind

end ChW

end ThetaLaws.Congruent.CharSumW

#print axioms ThetaLaws.Congruent.CharSumW.ChW
#print axioms ThetaLaws.Congruent.CharSumW.ChW.bar
#print axioms ThetaLaws.Congruent.CharSumW.ChW.one
#print axioms ThetaLaws.Congruent.CharSumW.ChW.sum_zero
#print axioms ThetaLaws.Congruent.CharSumW.ChW.jac_term
#print axioms ThetaLaws.Congruent.CharSumW.ChW.jac_sum
