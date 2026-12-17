/-!
# Primes, Euclid's lemma and Fermat's little theorem

Core Lean has no primes. This file defines them and proves the two facts the congruences use: Euclid's lemma
and Fermat's little theorem, `a^p ≡ a (mod p)`. Fermat's proof is Ivory's: multiplication by `a` permutes the
nonzero residues, so it multiplies their product by `a^(p-1)` and leaves it unchanged.
-/

namespace ThetaLaws.Congruences

/-- `p` is prime -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.coprime {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (by rw [← h1]; exact Nat.gcd_dvd_right p a) h

/-- Euclid's lemma -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime ha).dvd_of_dvd_mul_left h)

/-- Euclid's lemma over the integers -/
theorem IsPrime.int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrime p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases hp.dvd_mul h with h | h
  · exact Or.inl (Int.ofNat_dvd_left.2 h)
  · exact Or.inr (Int.ofNat_dvd_left.2 h)

theorem IsPrime.not_dvd_mul {p : Nat} {a b : Int} (hp : IsPrime p) (ha : ¬ (p : Int) ∣ a)
    (hb : ¬ (p : Int) ∣ b) : ¬ (p : Int) ∣ a * b := fun h => (hp.int_dvd_mul h).elim ha hb

theorem IsPrime.not_dvd_pow {p : Nat} {a : Int} (hp : IsPrime p) (ha : ¬ (p : Int) ∣ a) :
    ∀ n : Nat, ¬ (p : Int) ∣ a ^ n
  | 0 => by
    rw [Int.pow_zero, Int.ofNat_dvd_left]
    simp only [Int.natAbs_one, Nat.dvd_one]
    have := hp.two_le
    omega
  | n + 1 => by
    rw [Int.pow_succ]
    exact hp.not_dvd_mul (hp.not_dvd_pow ha n) ha

/-- a prime `p ≥ 5` divides none of `1, 2, 3, 4` -/
theorem not_dvd_small {p : Nat} (hp5 : 5 ≤ p) {n : Int} (h0 : 0 < n) (h4 : n ≤ 4) : ¬ (p : Int) ∣ n := by
  intro h
  have := Int.le_of_dvd h0 h
  omega

/-! ## Fermat's little theorem -/

/-- the product of a list -/
def prodL : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodL xs

theorem prodL_eq_foldr (l : List Nat) : prodL l = l.foldr (· * ·) 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [prodL, List.foldr_cons, ih]

theorem prodL_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : prodL l₁ = prodL l₂ := by
  rw [prodL_eq_foldr, prodL_eq_foldr]
  exact h.foldr_eq' (fun x _ y _ z => Nat.mul_left_comm y x z) 1

/-- multiplying each entry by `a` mod `p` multiplies the product by `a^length` mod `p` -/
theorem prodL_map_mod (a p : Nat) (l : List Nat) :
    prodL (l.map (fun x => a * x % p)) % p = a ^ l.length * prodL l % p := by
  induction l with
  | nil => simp [prodL]
  | cons x xs ih =>
    simp only [List.map_cons, prodL, List.length_cons]
    rw [Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    congr 1
    rw [Nat.mul_assoc, Nat.mul_left_comm x, ← Nat.mul_assoc, Nat.mul_comm a]

theorem prodL_not_dvd {p : Nat} (hp : IsPrime p) :
    ∀ l : List Nat, (∀ x ∈ l, ¬ p ∣ x) → ¬ p ∣ prodL l
  | [], _ => by
    simp only [prodL, Nat.dvd_one]
    have := hp.two_le
    omega
  | x :: xs, h => fun hd => by
    rcases hp.dvd_mul hd with h1 | h1
    · exact h x (List.mem_cons_self ..) h1
    · exact prodL_not_dvd hp xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) h1

/-- Fermat's little theorem: `a^(p-1) ≡ 1 (mod p)` for `p ∤ a` -/
theorem fermat_nat {p : Nat} (hp : IsPrime p) {a : Nat} (ha : ¬ p ∣ a) : a ^ (p - 1) % p = 1 % p := by
  have hp2 := hp.two_le
  -- the nonzero residues `1, …, p - 1`
  let L := List.range' 1 (p - 1)
  have memL : ∀ x, x ∈ L ↔ 1 ≤ x ∧ x < p := by
    intro x; simp only [L, List.mem_range'_1]; omega
  have nodupL : L.Nodup := List.nodup_range'
  let f := fun x => a * x % p
  let M := L.map f
  have hnd : ∀ x ∈ L, ¬ p ∣ x := by
    intro x hx hd
    have := (memL x).1 hx
    have := Nat.le_of_dvd (by omega) hd
    omega
  have subM : ∀ y ∈ M, y ∈ L := by
    intro y hy
    simp only [M, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [memL]
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    apply Nat.pos_of_ne_zero
    intro h0
    rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact ha h
    · exact hnd x hx h
  have inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
    have key : ∀ x ∈ L, ∀ y ∈ L, x ≤ y → f x = f y → x = y := by
      intro x hx y hy hxy hf
      have h1 : (a * y - a * x) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq hf.symm
      rw [← Nat.mul_sub] at h1
      rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h1) with h | h
      · exact absurd h ha
      · have := (memL y).1 hy
        have := Nat.eq_zero_of_dvd_of_lt h (by omega)
        omega
    intro x hx y hy hf
    rcases Nat.le_total x y with h | h
    · exact key x hx y hy h hf
    · exact (key y hy x hx h hf.symm).symm
  have nodupM : M.Nodup := by
    simp only [M, List.Nodup, List.pairwise_map]
    exact nodupL.imp_of_mem (fun hx hy hne he => hne (inj _ hx _ hy he))
  have supM : ∀ y ∈ L, y ∈ M := by
    intro y hy
    false_or_by_contra
    rename_i hn
    have hsub : M ⊆ L.erase y := fun z hz =>
      (List.mem_erase_of_ne (fun h => hn (by rw [← h]; exact hz))).2 (subM z hz)
    have h1 := nodupM.length_le_of_subset hsub
    rw [List.length_erase_of_mem hy] at h1
    have h2 : M.length = L.length := List.length_map ..
    have h3 := List.length_pos_of_mem hy
    omega
  have perm : M.Perm L := (List.perm_ext_iff_of_nodup nodupM nodupL).2 (fun y => ⟨subM y, supM y⟩)
  have h1 : prodL M % p = a ^ L.length * prodL L % p := prodL_map_mod a p L
  rw [prodL_perm perm] at h1
  have lenL : L.length = p - 1 := List.length_range'
  rw [lenL] at h1
  have hP : ¬ p ∣ prodL L := prodL_not_dvd hp L hnd
  have hA : 1 ≤ a ^ (p - 1) :=
    Nat.pow_pos_iff.2 (Or.inl (Nat.pos_of_ne_zero (fun h => ha (by rw [h]; exact Nat.dvd_zero p))))
  have h2 : (a ^ (p - 1) * prodL L - prodL L) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq h1.symm
  rw [← Nat.sub_one_mul] at h2
  rcases hp.dvd_mul (Nat.dvd_of_mod_eq_zero h2) with h | h
  · obtain ⟨c, hc⟩ := h
    have : a ^ (p - 1) = p * c + 1 := by omega
    rw [this, Nat.mul_add_mod]
  · exact absurd h hP

theorem int_pow_emod (a m : Int) : ∀ n : Nat, a ^ n % m = (a % m) ^ n % m
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, int_pow_emod a m n]
    rw [Int.mul_emod ((a % m) ^ n) (a % m), Int.emod_emod]

/-- Fermat's little theorem over the integers: `p ∣ a^p - a` -/
theorem fermat_int {p : Nat} (hp : IsPrime p) (a : Int) : (p : Int) ∣ a ^ p - a := by
  have hp2 := hp.two_le
  have hpos : (0 : Int) < p := by omega
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, int_pow_emod]
  -- reduce to `0 ≤ r < p`
  have hr0 : 0 ≤ a % p := Int.emod_nonneg _ (by omega)
  have hrp : a % p < p := Int.emod_lt_of_pos _ hpos
  obtain ⟨r, hr⟩ : ∃ r : Nat, (r : Int) = a % p := ⟨(a % p).toNat, by omega⟩
  rw [← hr]
  have hrlt : r < p := by omega
  by_cases h0 : r = 0
  · subst h0
    have : p = (p - 1) + 1 := by omega
    rw [this, Int.pow_succ]
    simp
  · have hnd : ¬ p ∣ r := fun h => h0 (Nat.eq_zero_of_dvd_of_lt h hrlt)
    have hf := fermat_nat hp hnd
    have e : r ^ p = r * r ^ (p - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have : r ^ p % p = r % p := by
      rw [e, Nat.mul_mod, hf, ← Nat.mul_mod, Nat.mul_one]
    have := congrArg (fun n : Nat => (n : Int)) this
    simp only [Int.natCast_emod, Int.natCast_pow] at this
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]

/-- `p ∣ b^(p-1) - 1` for `p ∤ b` -/
theorem fermat_int_unit {p : Nat} (hp : IsPrime p) {b : Int} (hb : ¬ (p : Int) ∣ b) :
    (p : Int) ∣ b ^ (p - 1) - 1 := by
  have hp2 := hp.two_le
  have h := fermat_int hp b
  have e : b ^ p - b = b * (b ^ (p - 1) - 1) := by
    rw [Int.mul_sub, Int.mul_one, ← Int.pow_succ']
    congr 2; omega
  rw [e] at h
  exact (hp.int_dvd_mul h).resolve_left hb

end ThetaLaws.Congruences
