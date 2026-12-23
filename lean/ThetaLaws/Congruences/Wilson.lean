import ThetaLaws.Congruences.TheoremC

/-!
# Wilson's theorem

`(p-1)! ≡ -1 (mod p)` for a prime `p`, in the form `wilson` takes in `TheoremC.reflection`, `half_sq` and
`orbit_factorials`. The proof pairs each `x` in `[2, p-2]` with its inverse mod `p`, which is a different element
of the range (`x² ≡ 1` forces `x = 1` or `p - 1` by Euclid's lemma): the product of a list closed under such a
pairing is `1`, by induction on its length. The inverse is `x^(p-2)`, by Fermat's little theorem
(`ThetaLaws.Congruences.fermat_nat`). `wilson_half` gives `((p-1)/2)!² + (-1)^((p-1)/2) ≡ 0` for odd `p`, as
`half_sq` states it, with no hypothesis.
-/

namespace ThetaLaws.Congruences

open TheoremC

theorem prodL_append (l₁ l₂ : List Nat) : prodL (l₁ ++ l₂) = prodL l₁ * prodL l₂ := by
  induction l₁ with
  | nil => simp [prodL]
  | cons x xs ih => simp only [List.cons_append, prodL, ih, Nat.mul_assoc]

theorem prodL_cons_erase {y : Nat} {l : List Nat} (h : y ∈ l) : prodL l = y * prodL (l.erase y) := by
  have := prodL_perm (List.perm_cons_erase h)
  rw [this]; rfl

theorem mul_mod_one {p a b c : Nat} (ha : a < p) (h : b * c % p = 1) : a * (b * c) % p = a := by
  rw [Nat.mul_mod, h, Nat.mod_eq_of_lt ha]
  have : a * 1 % p = a := by rw [Nat.mul_one, Nat.mod_eq_of_lt ha]
  exact this

theorem cancel_mod {p a b c : Nat} (ha : a < p) (hb : b < p) (h1 : a * c % p = 1) (h2 : b * c % p = 1) :
    a = b := by
  have e1 := mul_mod_one ha h2
  have e2 := mul_mod_one hb h1
  calc a = a * (b * c) % p := e1.symm
    _ = b * (a * c) % p := by rw [Nat.mul_left_comm]
    _ = b := e2

/-- a list of residues closed under inversion with no fixed point has product `1` -/
theorem prodL_pairs {p : Nat} (hp : IsPrime p) :
    ∀ (n : Nat) (S : List Nat), S.length = n → S.Nodup → (∀ x ∈ S, x < p) →
      (∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ x * y % p = 1) → prodL S % p = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro S hlen hnd hlt hpair
    have hp2 := hp.two_le
    cases S with
    | nil => show 1 % p = 1; exact Nat.mod_eq_of_lt (by omega)
    | cons x rest =>
      have hxr : x ∉ rest := (List.nodup_cons.1 hnd).1
      have hrnd : rest.Nodup := (List.nodup_cons.1 hnd).2
      obtain ⟨y, hyS, hyx, hxy⟩ := hpair x (List.mem_cons_self ..)
      have hyr : y ∈ rest := by
        rcases List.mem_cons.1 hyS with h | h
        · exact absurd h hyx
        · exact h
      have hlt' : ∀ z ∈ rest, z < p := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
      have hlen' : (rest.erase y).length < n := by
        rw [List.length_erase_of_mem hyr]
        have := List.length_pos_of_mem hyr
        simp only [List.length_cons] at hlen
        omega
      have key := ih _ hlen' (rest.erase y) rfl (hrnd.erase y)
        (fun z hz => hlt' z (List.mem_of_mem_erase hz)) (by
          intro z hz
          have hzr : z ∈ rest := List.mem_of_mem_erase hz
          have hzy : z ≠ y := ((hrnd.mem_erase_iff).1 hz).1
          obtain ⟨w, hwS, hwz, hzw⟩ := hpair z (List.mem_cons_of_mem _ hzr)
          have hzp := hlt' z hzr
          refine ⟨w, ?_, hwz, hzw⟩
          have hwr : w ∈ rest := by
            rcases List.mem_cons.1 hwS with h | h
            · exfalso
              subst h
              have h1 : z * w % p = 1 := hzw
              have h2 : y * w % p = 1 := by rw [Nat.mul_comm]; exact hxy
              exact hzy (cancel_mod hzp (hlt' y hyr) h1 h2)
            · exact h
          refine (hrnd.mem_erase_iff).2 ⟨?_, hwr⟩
          intro hwy
          subst hwy
          have h1 : z * w % p = 1 := hzw
          have h2 : x * w % p = 1 := hxy
          exact hxr (by rw [cancel_mod hzp (hlt x (List.mem_cons_self ..)) h1 h2] at hzr; exact hzr))
      rw [prodL, prodL_cons_erase hyr, ← Nat.mul_assoc, Nat.mul_mod, hxy]
      have : prodL (rest.erase y) % p = 1 := key
      rw [Nat.mul_mod (1) _ p, this]
      simp only [Nat.one_mod_eq_one.2 (by omega : p ≠ 1), Nat.one_mul]

theorem mul_pow_pred {p : Nat} (hp2 : 2 ≤ p) (x : Nat) : x * x ^ (p - 2) = x ^ (p - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

/-- `x^(p-2)` is an inverse of `x` mod `p` -/
theorem inv_exists {p : Nat} (hp : IsPrime p) {x : Nat} (h1 : 1 ≤ x) (h2 : x < p) :
    ∃ y, 1 ≤ y ∧ y < p ∧ x * y % p = 1 := by
  have hp2 := hp.two_le
  have hnd : ¬ p ∣ x := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hf := fermat_nat hp hnd
  have hone : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨x ^ (p - 2) % p, ?_, Nat.mod_lt _ (by omega), ?_⟩
  · apply Nat.pos_of_ne_zero
    intro h0
    have : x * x ^ (p - 2) % p = 1 := by
      rw [mul_pow_pred hp2, hf, hone]
    rw [Nat.mul_mod, h0, Nat.mul_zero] at this
    simp at this
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_pow_pred hp2, hf, hone]

theorem sq_one_mod {p x : Nat} (hp : IsPrime p) (h1 : 1 ≤ x) (h2 : x < p) (h : x * x % p = 1) :
    x = 1 ∨ x = p - 1 := by
  have hp2 := hp.two_le
  have hone : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : (x * x - 1) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq (by rw [h, hone])
  have e : x * x - 1 = (x - 1) * (x + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by grind)
  rw [e] at h3
  rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h3) with h | h
  · left
    have := Nat.eq_zero_of_dvd_of_lt h (by omega)
    omega
  · right
    have := Nat.le_of_dvd (by omega) h
    omega

theorem fac_eq_prodL (n : Nat) : fac n = prodL (List.range' 1 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, prodL_append, ← ih]
    simp only [prodL, Nat.mul_one, Nat.one_mul, fac]
    rw [Nat.mul_comm]; congr 1; omega

theorem range_split (k : Nat) : List.range' 1 (k + 2) = 1 :: (List.range' 2 k ++ [k + 2]) := by
  rw [List.range'_succ, List.range'_concat]
  simp only [Nat.one_mul, Nat.add_comm 2 k]

/-- **Wilson's theorem** -/
theorem wilson_nat {p : Nat} (hp : IsPrime p) : (fac (p - 1) + 1) % p = 0 := by
  have hp2 := hp.two_le
  by_cases h2 : p = 2
  · subst h2; decide
  have hp3 : 3 ≤ p := by omega
  let S := List.range' 2 (p - 3)
  have hS : prodL S % p = 1 := by
    apply prodL_pairs hp _ S rfl List.nodup_range'
    · intro x hx
      simp only [S, List.mem_range'_1] at hx; omega
    · intro x hx
      simp only [S, List.mem_range'_1] at hx
      obtain ⟨y, hy1, hy2, hxy⟩ := inv_exists hp (x := x) (by omega) (by omega)
      refine ⟨y, ?_, ?_, hxy⟩
      · simp only [S, List.mem_range'_1]
        by_cases hy : y = 1
        · subst hy
          have : x % p = 1 := by simpa using hxy
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        by_cases hy' : y = p - 1
        · subst hy'
          have h3 : x * (p - 1) % p = 1 := hxy
          have h4 : x * (p - 1) + x = p * x := by
            obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
            subst hk; simp only [Nat.add_sub_cancel]; grind
          have h5 : (x * (p - 1) + x) % p = 0 := by rw [h4]; exact Nat.mul_mod_right p x
          rw [Nat.add_mod, h3, Nat.mod_eq_of_lt (a := x) (by omega)] at h5
          have : (1 + x) % p = 0 := h5
          have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero this)
          omega
        omega
      · intro hyx
        subst hyx
        rcases sq_one_mod hp (by omega) (by omega) hxy with h | h <;> omega
  have hrange : List.range' 1 (p - 1) = 1 :: (S ++ [p - 1]) := by
    have e := range_split (p - 3)
    rw [show p - 3 + 2 = p - 1 by omega] at e
    rw [e]
  rw [fac_eq_prodL, hrange]
  simp only [prodL, prodL_append, Nat.mul_one, Nat.one_mul]
  have : prodL S * (p - 1) + 1 = (prodL S - 1) * (p - 1) + p := by
    have hpos : 1 ≤ prodL S := by
      by_cases h0 : prodL S = 0
      · rw [h0] at hS; simp at hS
      · omega
    obtain ⟨k, hk⟩ : ∃ k, prodL S = k + 1 := ⟨prodL S - 1, by omega⟩
    rw [hk]; simp only [Nat.add_sub_cancel]
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    subst hm; simp only [Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [this]
  have h6 : (prodL S - 1) % p = 0 := by
    have hone : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hS, hone])
  rw [Nat.add_mod, Nat.mul_mod, h6]
  simp

/-- Wilson's theorem in the form of `TheoremC.reflection` -/
theorem wilson {p : Nat} (hp : IsPrime p) : (p : Int) ∣ (fac (p - 1) : Int) + 1 := by
  have := wilson_nat hp
  have h : (p : Int) ∣ ((fac (p - 1) + 1 : Nat) : Int) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero this)
  simpa using h

/-- `((p-1)/2)!² + (-1)^((p-1)/2) ≡ 0 (mod p)` for odd `p` -/
theorem wilson_half {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (p : Int) ∣ (fac ((p - 1) / 2) * fac ((p - 1) / 2) : Nat) + (-1 : Int) ^ ((p - 1) / 2) :=
  half_sq hp hodd (wilson hp)

end ThetaLaws.Congruences

#print axioms ThetaLaws.Congruences.prodL_append
#print axioms ThetaLaws.Congruences.prodL_cons_erase
#print axioms ThetaLaws.Congruences.mul_mod_one
#print axioms ThetaLaws.Congruences.cancel_mod
#print axioms ThetaLaws.Congruences.prodL_pairs
#print axioms ThetaLaws.Congruences.mul_pow_pred
#print axioms ThetaLaws.Congruences.inv_exists
#print axioms ThetaLaws.Congruences.sq_one_mod
#print axioms ThetaLaws.Congruences.fac_eq_prodL
#print axioms ThetaLaws.Congruences.range_split
#print axioms ThetaLaws.Congruences.wilson_nat
#print axioms ThetaLaws.Congruences.wilson
#print axioms ThetaLaws.Congruences.wilson_half
