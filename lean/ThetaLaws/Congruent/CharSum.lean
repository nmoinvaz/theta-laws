import ThetaLaws.Congruent.GroupAlg
import ThetaLaws.Congruent.GIRing
import ThetaLaws.Congruent.PowerSums
import ThetaLaws.Congruences.Wilson

/-!
# Characters mod `p` with values in `ℤ[i]` and their sums

A character `ψ` mod a prime `p` (`Ch p`) is a multiplicative, `p`-periodic map `ℤ → ℤ[i]` that is `0` exactly on
multiples of `p` and a unit of norm 1 elsewhere. This file proves the sums over `[0, p)` that Gauss and Jacobi sums
need, by permutations of `[0, p)` (`RSum.rsum_perm`): `Σ ψ = 0` for a character with `ψ(a) ≠ 1` for some `a`, and
`Σ_t ψ(t) conj ψ(1 - t) = -ψ(-1)`; and in `GroupAlg.GA p ℤ[i]` the products of Gauss sums `g_ψ g_{ψ̄}` and `g_ψ²`.
-/

namespace ThetaLaws.Congruent.CharSum

open Lean.Grind ThetaLaws.Congruences ThetaLaws.Congruent.RSum ThetaLaws.Congruent.GroupAlg ThetaLaws.Congruent GI

/-- a character mod `p` with values in `ℤ[i]` -/
structure Ch (p : Nat) where
  f : Int → GI
  mul : ∀ a b, f (a * b) = f a * f b
  per : ∀ a b, (p : Int) ∣ a - b → f a = f b
  zero_iff : ∀ a, f a = 0 ↔ (p : Int) ∣ a
  unit : ∀ a, ¬ (p : Int) ∣ a → f a * conj (f a) = 1

namespace Ch

variable {p : Nat}

/-- the conjugate character -/
def bar (ψ : Ch p) : Ch p where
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

end Ch

/-! ## Permutations of `[0, p)` -/

section perms

variable {R : Type} [CommRing R] {p : Nat}

theorem mod_inj_add {x y b : Nat} (hx : x < p) (hy : y < p) (h : (x + b) % p = (y + b) % p) : x = y := by
  rcases Nat.le_total x y with hxy | hxy
  · have h1 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [show y + b - (x + b) = y - x by omega] at h1
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) (by omega)
    omega
  · have h1 := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show x + b - (y + b) = x - y by omega] at h1
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) (by omega)
    omega

theorem rsum_shift_perm (hp : 0 < p) (F : Nat → R) (b : Nat) :
    rsum (fun x => F ((x + b) % p)) p = rsum F p :=
  rsum_perm F (fun x => (x + b) % p) p (fun _ _ => Nat.mod_lt _ hp) (fun _ hx _ hy h => mod_inj_add hx hy h)

theorem rsum_mul_perm (hp : IsPrime p) {a : Nat} (ha : ¬ p ∣ a) (F : Nat → R) :
    rsum (fun x => F ((a * x) % p)) p = rsum F p := by
  have hp2 := hp.two_le
  refine rsum_perm F (fun x => (a * x) % p) p (fun x _ => Nat.mod_lt _ (by omega)) ?_
  intro x hx y hy h
  have key : ∀ x y, x < p → y < p → x ≤ y → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hxy h
    have h1 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [← Nat.mul_sub] at h1
    rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h1) with h2 | h2
    · exact absurd h2 ha
    · have := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
      omega
  rcases Nat.le_total x y with hxy | hxy
  · exact key x y hx hy hxy h
  · exact (key y x hy hx hxy h.symm).symm

theorem mul_pow_inv (hp : IsPrime p) {x : Nat} (h1 : 1 ≤ x) (h2 : x < p) : x * (x ^ (p - 2) % p) % p = 1 := by
  have hp2 := hp.two_le
  have hnd : ¬ p ∣ x := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hf := fermat_nat hp hnd
  have hone : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have e : x * x ^ (p - 2) = x ^ (p - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, e, hf, hone]

theorem rsum_inv_perm (hp : IsPrime p) (h3 : 3 ≤ p) (F : Nat → R) :
    rsum (fun x => F (x ^ (p - 2) % p)) p = rsum F p := by
  have hp2 := hp.two_le
  have hz : ∀ x, 0 < x → x < p → x ^ (p - 2) % p ≠ 0 := by
    intro x h1 h2 h0
    have := mul_pow_inv hp h1 h2
    rw [h0, Nat.mul_zero, Nat.zero_mod] at this
    omega
  have h0 : (0 : Nat) ^ (p - 2) % p = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, p - 2 = k + 1 := ⟨p - 3, by omega⟩
    rw [hk]; simp
  refine rsum_perm F (fun x => x ^ (p - 2) % p) p (fun x _ => Nat.mod_lt _ (by omega)) ?_
  intro x hx y hy h
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · exact hy0.symm
    · exact absurd (by rw [← h]; exact h0) (hz y (by omega) hy)
  · by_cases hy0 : y = 0
    · subst hy0
      exact absurd (by rw [h]; exact h0) (hz x (by omega) hx)
    · have e1 := mul_pow_inv hp (x := x) (by omega) hx
      have e2 := mul_pow_inv hp (x := y) (by omega) hy
      rw [← h] at e2
      exact cancel_mod hx hy e1 e2

theorem rsum_refl_perm (hp : 0 < p) (F : Nat → R) : rsum (fun x => F ((p + 1 - x) % p)) p = rsum F p := by
  refine rsum_perm F (fun x => (p + 1 - x) % p) p (fun x _ => Nat.mod_lt _ hp) ?_
  have key : ∀ x y, x < p → y < p → x ≤ y → (p + 1 - x) % p = (p + 1 - y) % p → x = y := by
    intro x y hx hy hxy h
    have h1 := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show p + 1 - x - (p + 1 - y) = y - x by omega] at h1
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) (by omega)
    omega
  intro x hx y hy h
  rcases Nat.le_total x y with hxy | hxy
  · exact key x y hx hy hxy h
  · exact (key y x hy hx hxy h.symm).symm

end perms

namespace Ch

variable {p : Nat}

theorem nat_cong (n : Nat) : (p : Int) ∣ ((n % p : Nat) : Int) - (n : Int) := by
  have := Nat.mod_add_div n p
  exact ⟨-((n / p : Nat) : Int), by
    have h2 : ((n % p : Nat) : Int) + (p : Int) * ((n / p : Nat) : Int) = (n : Int) := by exact_mod_cast this
    grind⟩

theorem one (hp : IsPrime p) (ψ : Ch p) : ψ.f 1 = 1 := by
  have hp2 := hp.two_le
  have h1 : ¬ (p : Int) ∣ 1 := fun h => by have := Int.le_of_dvd (by omega) h; omega
  have h2 := ψ.unit 1 h1
  have h3 : ψ.f 1 = ψ.f 1 * ψ.f 1 := by rw [← ψ.mul]; simp
  have h4 : ψ.f 1 ≠ 0 := fun h => h1 ((ψ.zero_iff 1).1 h)
  have h5 : ψ.f 1 * (ψ.f 1 - 1) = 0 := by grind
  rcases GI.eq_zero_of_mul h5 with h | h
  · exact absurd h h4
  · grind

theorem sum_zero (hp : IsPrime p) (ψ : Ch p) {a : Nat} (ha : ¬ p ∣ a) (h1 : ψ.f a ≠ 1) :
    rsum (fun x => ψ.f (x : Nat)) p = 0 := by
  have h := rsum_mul_perm hp ha (fun y => ψ.f (y : Nat))
  have h2 : rsum (fun x => ψ.f (((a * x) % p : Nat) : Int)) p = ψ.f a * rsum (fun x => ψ.f (x : Nat)) p := by
    rw [← rsum_mul_left]
    apply rsum_congr; intro x _
    rw [← ψ.mul]
    apply ψ.per
    have := nat_cong (p := p) (a * x)
    simpa using this
  rw [h2] at h
  have h3 : (ψ.f a - 1) * rsum (fun x => ψ.f (x : Nat)) p = 0 := by
    generalize rsum (fun x => ψ.f (x : Nat)) p = S at *
    grind
  rcases GI.eq_zero_of_mul h3 with h4 | h4
  · exact absurd (by grind) h1
  · exact h4

theorem dvd_of_mod_one {p a w : Nat} (h : a * w % p = 1) (_hp : 2 ≤ p) : (p : Int) ∣ ((w : Nat) : Int) * (a : Nat) - 1 := by
  have h1 := Nat.mod_add_div (a * w) p
  rw [h] at h1
  refine ⟨((a * w / p : Nat) : Int), ?_⟩
  have h2 : (1 : Int) + (p : Int) * ((a * w / p : Nat) : Int) = ((a * w : Nat) : Int) := by exact_mod_cast h1
  push_cast at h2
  grind

theorem jac_term (hp : IsPrime p) (h3 : 3 ≤ p) (ψ : Ch p) (t : Nat) (ht : t < p) :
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
    have : conj (0 : GI) = 0 := rfl
    rw [this]
    have h2 : ψ.f (((0 : Nat) : Int) - 1) = ψ.f (-1) := by congr 1
    rw [h2]
    grind
  · simp only [h1, ite_false]
    have hup0 : (p + 1 - t) % p < p := Nat.mod_lt _ (by omega)
    have hcong := nat_cong (p := p) (p + 1 - t)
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
    have hwu := dvd_of_mod_one e hp2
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
    rw [hconj, ← ψ.mul, show ∀ x : GI, x - 0 = x from fun x => by grind]
    apply ψ.per
    obtain ⟨k, hk⟩ := hu1
    obtain ⟨b, hb⟩ := hwu
    exact ⟨(w : Int) * k - b, by grind⟩

/-- `Σ_t ψ(t) conj ψ(1 - t) = -ψ(-1)`, when `Σ ψ = 0` -/
theorem jac_sum (hp : IsPrime p) (h3 : 3 ≤ p) (ψ : Ch p) (hS : rsum (fun x => ψ.f (x : Nat)) p = 0) :
    rsum (fun t => ψ.f (t : Nat) * conj (ψ.f ((1 : Int) - (t : Nat)))) p = -ψ.f (-1) := by
  have hp0 : 0 < p := by omega
  rw [rsum_congr (g := fun t => ψ.f ((((((p + 1 - t) % p) ^ (p - 2) % p : Nat) : Int)) - 1) -
    (if t = 1 then ψ.f (-1) else 0)) (fun t ht => jac_term hp h3 ψ t ht), rsum_sub]
  have hB : rsum (fun t => if t = 1 then ψ.f (-1) else 0) p = ψ.f (-1) := rsum_single _ (by omega)
  have hG : ∀ y : Nat, ψ.f (((y : Nat) : Int) - 1) = ψ.f (((y + (p - 1)) % p : Nat) : Int) := by
    intro y
    apply ψ.per
    have := nat_cong (p := p) (y + (p - 1))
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

end Ch

end ThetaLaws.Congruent.CharSum

#print axioms ThetaLaws.Congruent.CharSum.Ch.bar
#print axioms ThetaLaws.Congruent.CharSum.mod_inj_add
#print axioms ThetaLaws.Congruent.CharSum.rsum_shift_perm
#print axioms ThetaLaws.Congruent.CharSum.rsum_mul_perm
#print axioms ThetaLaws.Congruent.CharSum.mul_pow_inv
#print axioms ThetaLaws.Congruent.CharSum.rsum_inv_perm
#print axioms ThetaLaws.Congruent.CharSum.rsum_refl_perm
#print axioms ThetaLaws.Congruent.CharSum.Ch.nat_cong
#print axioms ThetaLaws.Congruent.CharSum.Ch.one
#print axioms ThetaLaws.Congruent.CharSum.Ch.sum_zero
#print axioms ThetaLaws.Congruent.CharSum.Ch.dvd_of_mod_one
#print axioms ThetaLaws.Congruent.CharSum.Ch.jac_term
#print axioms ThetaLaws.Congruent.CharSum.Ch.jac_sum
