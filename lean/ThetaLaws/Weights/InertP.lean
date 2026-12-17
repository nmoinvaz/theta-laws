import ThetaLaws.Weights.Basic

/-!
# The arithmetic of `proofs/inert-p.md`

Everything `proofs/inert-p/rubin.py` checks case by case, proved here for every prime `p ≥ 5` and every `n`:
`n ∣ p² - 1` with `M = (p² - 1)/n` odd and `M > 1`. The units mod `n` are the `e < n` with `gcd(e, n) = 1`,
`f = φ(n)`, `k_e = eM + 1`, and `e' = p(n - e) mod n` is the `e' ≡ -pe` of Proposition P′.
-/

namespace ThetaLaws.Weights.InertP

open ThetaLaws.Weights

/-- the setting of `proofs/inert-p.md`: a prime `p ≥ 5` and `nM = p² - 1` with `M` odd and `M > 1`,
so `n ∣ p² - 1`, `(p² - 1)/n` is odd and `n < p² - 1` -/
structure Setting where
  p : Nat
  n : Nat
  M : Nat
  prime : IsPrime p
  five_le : 5 ≤ p
  nM : n * M = p ^ 2 - 1
  M_odd : M % 2 = 1
  one_lt_M : 1 < M

namespace Setting

variable (S : Setting)

/-- the weight `k_e = eM + 1` of the laws -/
def k (e : Nat) : Nat := e * S.M + 1

/-- `e' = p(n - e) mod n`, the residue `e' ≡ -pe (mod n)` -/
def sig (e : Nat) : Nat := S.p * (S.n - e) % S.n

/-- Rubin's weight `r_e`: the residue of `1 - peM` in `[0, p² - 1)` -/
def r (e : Nat) : Int := (1 - (S.p : Int) * e * S.M) % ((S.p : Int) ^ 2 - 1)

/-! ### `n`, `p` and `M` -/

theorem p_odd : S.p % 2 = 1 := by
  have h5 := S.five_le
  by_cases h : S.p % 2 = 0
  · rcases S.prime.2 2 (Nat.dvd_of_mod_eq_zero h) with h2 | h2 <;> omega
  · omega

theorem p_sq : S.p ^ 2 = S.p * S.p := Nat.pow_two S.p

/-- `8 ∣ p² - 1` for odd `p` -/
theorem eight_dvd_sq_sub_one {p : Nat} (h : p % 2 = 1) : 8 ∣ p ^ 2 - 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, p = 2 * c + 1 := ⟨p / 2, by omega⟩
  have : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases this with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d := ⟨c / 2, by omega⟩
    exact ⟨d * (2 * d + 1), by grind⟩
  · obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d + 1 := ⟨c / 2, by omega⟩
    exact ⟨(2 * d + 1) * (d + 1), by grind⟩

theorem eight_dvd_q1 : 8 ∣ S.p ^ 2 - 1 := eight_dvd_sq_sub_one S.p_odd

/-- `v₂(n) ≥ 3`: `8 ∣ n`, as `M` is odd -/
theorem eight_dvd_n : 8 ∣ S.n := by
  have h : 8 ∣ S.n * S.M := S.nM ▸ S.eight_dvd_q1
  have hc : Nat.Coprime 8 S.M := by
    have h2 : Nat.Coprime 2 S.M := ((coprime_two_iff S.M).2 S.M_odd).symm
    exact Nat.Coprime.pow_left 3 h2
  exact hc.dvd_of_dvd_mul_right h

/-- `4 ∣ f = φ(n)` -/
theorem four_dvd_f : 4 ∣ phi S.n := four_dvd_phi S.eight_dvd_n

theorem q1_ge : 24 ≤ S.p ^ 2 - 1 := by
  rw [S.p_sq]; have := S.five_le; have := Nat.mul_le_mul this this; omega

theorem n_pos : 0 < S.n := by
  rcases Nat.eq_zero_or_pos S.n with h | h
  · have h1 := S.nM; have h2 := S.q1_ge; rw [h, Nat.zero_mul] at h1; omega
  · exact h

theorem eight_le_n : 8 ≤ S.n := Nat.le_of_dvd S.n_pos S.eight_dvd_n

/-- `p` is prime to `p² - 1`, so to `n` and to `M` -/
theorem coprime_p_q1 : Nat.Coprime S.p (S.p ^ 2 - 1) := by
  have h5 := S.five_le
  have h : S.p ^ 2 - 1 = (S.p - 1) + (S.p - 1) * S.p := by
    rcases Nat.exists_eq_add_of_le (show 1 ≤ S.p by omega) with ⟨c, hc⟩
    rw [S.p_sq, hc, Nat.add_sub_cancel_left]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  unfold Nat.Coprime
  rw [h, Nat.gcd_add_mul_right_right, Nat.gcd_self_sub_right (by omega)]
  simp

theorem coprime_p_n : Nat.Coprime S.p S.n :=
  Nat.Coprime.coprime_dvd_right ⟨S.M, S.nM.symm⟩ S.coprime_p_q1

theorem coprime_p_M : Nat.Coprime S.p S.M :=
  Nat.Coprime.coprime_dvd_right ⟨S.n, by rw [← S.nM, Nat.mul_comm]⟩ S.coprime_p_q1

/-- `nM ≡ -1 (mod p)`, as an identity: `nM + 1 = p²` -/
theorem nM_succ : (S.n : Int) * S.M + 1 = (S.p : Int) * S.p := by
  have h := S.nM
  have h2 := S.q1_ge
  rw [S.p_sq] at h h2
  have : S.n * S.M + 1 = S.p * S.p := by omega
  exact_mod_cast this

/-! ### Units mod `n` -/

theorem unit_pos {e : Nat} (hu : unit S.n e = true) : 0 < e := by
  rcases Nat.eq_zero_or_pos e with h | h
  · rw [h] at hu; simp [unit] at hu; have := S.eight_le_n; omega
  · exact h

theorem unit_odd {e : Nat} (hu : unit S.n e = true) : e % 2 = 1 := by
  have hc : Nat.Coprime e S.n := unit_iff.1 hu
  obtain ⟨c, hc8⟩ := S.eight_dvd_n
  have h2 : Nat.Coprime e 2 := Nat.Coprime.coprime_dvd_right ⟨4 * c, by omega⟩ hc
  exact (coprime_two_iff e).1 h2

/-- `n ∣ X - e` in `ℤ` gives `X mod n = e` -/
theorem mod_eq_of_dvd {X e n : Nat} (he : e < n) (h : (n : Int) ∣ (X : Int) - e) : X % n = e := by
  obtain ⟨c, hc⟩ := h
  have h1 : (X : Int) % n = e := by
    rw [show (X : Int) = e + n * c by omega, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : ((X % n : Nat) : Int) = e := by rw [Int.natCast_emod]; exact h1
  exact_mod_cast h2

theorem cast_mul_sub (p a b : Nat) (h : b ≤ a) : ((p * (a - b) : Nat) : Int) = p * a - p * b := by
  have h2 : p * b ≤ p * a := Nat.mul_le_mul_left p h
  rw [Nat.mul_sub]
  have : ((p * a - p * b : Nat) : Int) = ((p * a : Nat) : Int) - ((p * b : Nat) : Int) := by omega
  rw [this]; push_cast; rfl

theorem sig_lt (e : Nat) : S.sig e < S.n := Nat.mod_lt _ S.n_pos

/-- `e' ≡ -pe (mod n)`: `n ∣ e' + pe` -/
theorem sig_add {e : Nat} (he : e ≤ S.n) : (S.n : Int) ∣ S.sig e + S.p * e := by
  unfold sig
  have hX2 : ((S.p * (S.n - e) : Nat) : Int) + S.p * e = S.p * S.n := by
    rw [cast_mul_sub _ _ _ he]; omega
  generalize S.p * (S.n - e) = X at hX2 ⊢
  have h := Nat.mod_add_div X S.n
  generalize X % S.n = a at h ⊢
  generalize X / S.n = b at h
  have h' : (a : Int) + S.n * b = X := by exact_mod_cast h
  exact ⟨S.p - b, by grind⟩

/-- `e'` is a unit when `e` is -/
theorem sig_unit {e : Nat} (he : e < S.n) (hu : unit S.n e = true) : unit S.n (S.sig e) = true := by
  apply unit_iff.2
  have h1 : Nat.Coprime (S.n - e) S.n := by
    unfold Nat.Coprime; rw [Nat.gcd_self_sub_left (Nat.le_of_lt he)]; exact unit_iff.1 hu
  have h2 : Nat.Coprime (S.p * (S.n - e)) S.n := Nat.coprime_mul_iff_left.2 ⟨S.coprime_p_n, h1⟩
  unfold sig Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h2

/-- `e ↦ e'` is an involution on `[0, n)`, so it permutes the units -/
theorem sig_sig {e : Nat} (he : e < S.n) : S.sig (S.sig e) = e := by
  apply mod_eq_of_dvd he
  obtain ⟨c, hc⟩ := S.sig_add (Nat.le_of_lt he)
  rw [cast_mul_sub _ _ _ (Nat.le_of_lt (S.sig_lt e))]
  have h1 := S.nM_succ
  exact ⟨S.p - S.p * c + S.M * e, by grind⟩

/-- `e ↦ e'` has no fixed point on the units: a fixed point would need `n ∣ p + 1`, and then `M` would be even -/
theorem sig_ne {e : Nat} (he : e < S.n) (hu : unit S.n e = true) : S.sig e ≠ e := by
  intro hfix
  have h1 := S.sig_add (Nat.le_of_lt he)
  rw [hfix] at h1
  have h2 : S.n ∣ (S.p + 1) * e := by
    have : ((S.p + 1) * e : Nat) = ((e : Int) + S.p * e) := by push_cast; grind
    exact Int.natCast_dvd_natCast.1 (this ▸ h1)
  have hc : Nat.Coprime S.n e := (unit_iff.1 hu).symm
  obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_right h2
  have h3 : S.n * S.M = S.n * ((S.p - 1) * t) := by
    rw [S.nM]; have := S.five_le
    rcases Nat.exists_eq_add_of_le (show 1 ≤ S.p by omega) with ⟨c, hc⟩
    rw [hc] at ht ⊢
    rw [show 1 + c - 1 = c by omega, show (1 + c) ^ 2 - 1 = c * (c + 2) by grind, show c + 2 = S.n * t by omega,
      Nat.mul_left_comm]
  have h4 := Nat.eq_of_mul_eq_mul_left S.n_pos h3
  have h5 := S.M_odd
  have h6 := S.p_odd
  rw [h4, Nat.mul_mod] at h5
  have : (S.p - 1) % 2 = 0 := by omega
  rw [this] at h5; simp at h5

/-- Rubin's `r_e` is the weight `k_{e'}`: `r_e = 1 + e'M` -/
theorem r_eq {e : Nat} (he : e < S.n) : S.r e = (S.k (S.sig e) : Int) := by
  obtain ⟨c, hc⟩ := S.sig_add (Nat.le_of_lt he)
  have hnM : (S.n : Int) * S.M = (S.p : Int) ^ 2 - 1 := by
    have := S.nM_succ; grind
  have hlt : S.sig e * S.M + S.M ≤ S.n * S.M := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (S.sig_lt e)
  have hM := S.one_lt_M
  unfold r k
  push_cast
  rw [show (1 : Int) - S.p * e * S.M = (S.sig e * S.M + 1) + ((S.p : Int) ^ 2 - 1) * (-c) by grind,
    Int.add_mul_emod_self_left]
  apply Int.emod_eq_of_lt (by omega)
  have : ((S.sig e * S.M + S.M : Nat) : Int) ≤ ((S.n * S.M : Nat) : Int) := by exact_mod_cast hlt
  push_cast at this
  omega

/-- `k_e` is even and at least 4 at every unit, so `r_e = k_{e'}` is too -/
theorem k_even {e : Nat} (hu : unit S.n e = true) : S.k e % 2 = 0 := by
  have h1 := S.unit_odd hu
  have h2 := S.M_odd
  unfold k
  rw [Nat.add_mod, Nat.mul_mod, h1, h2]

theorem k_ge_four {e : Nat} (hu : unit S.n e = true) : 4 ≤ S.k e := by
  have h1 := S.unit_pos hu
  have h3 : 3 ≤ S.M := by have := S.M_odd; have := S.one_lt_M; omega
  have := Nat.mul_le_mul h1 h3
  unfold k; omega

/-! ### The sums -/

/-- `Σ_e k_e = (p² - 1)f/2 + f` -/
theorem sum_k : 2 * usum S.n S.k = (S.p ^ 2 - 1) * phi S.n + 2 * phi S.n := by
  have h1 : usum S.n S.k = usum S.n (fun e => S.M * e + 1) := by
    apply usum_congr; intro e _ _; unfold k; rw [Nat.mul_comm]
  rw [h1, usum_add, usum_mul, usum_const]
  have h2 := usum_id (show 2 ≤ S.n by have := S.eight_le_n; omega)
  rw [← S.nM]
  have : 2 * (S.M * usum S.n (fun e => e)) = S.M * (S.n * phi S.n) := by
    rw [← h2, Nat.mul_left_comm]
  rw [Nat.mul_add, this, Nat.mul_comm S.n S.M, Nat.mul_assoc]
  omega

/-- `n ∣ s` with `0 < s < 2n` gives `s = n` -/
theorem eq_of_dvd_of_lt {s n : Nat} (h : n ∣ s) (h0 : 0 < s) (h2 : s < 2 * n) : s = n := by
  obtain ⟨c, rfl⟩ := h
  rcases Nat.lt_or_ge c 2 with hc | hc
  · have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  · have := Nat.mul_le_mul_left n hc; omega

/-- `e' + (n - e)' = n` at every unit `e` -/
theorem sig_reflect {e : Nat} (he : e < S.n) (hu : unit S.n e = true) :
    S.sig e + S.sig (S.n - e) = S.n := by
  have he' : S.n - e < S.n := by have := S.unit_pos hu; omega
  have hu' : unit S.n (S.n - e) = true := by rw [unit_reflect (Nat.le_of_lt he)]; exact hu
  have a1 := S.unit_pos (S.sig_unit he hu)
  have a2 := S.unit_pos (S.sig_unit he' hu')
  obtain ⟨c1, h1⟩ := S.sig_add (Nat.le_of_lt he)
  obtain ⟨c2, h2⟩ := S.sig_add (Nat.le_of_lt he')
  apply eq_of_dvd_of_lt _ (by omega) (by have := S.sig_lt e; have := S.sig_lt (S.n - e); omega)
  apply Int.natCast_dvd_natCast.1
  have h3 : ((S.n - e : Nat) : Int) = S.n - e := by omega
  rw [h3] at h2
  exact ⟨c1 + c2 - S.p, by push_cast; grind⟩

/-- `Σ_e (r_e - 1) = Σ_e e'M = (p² - 1)f/2` -/
theorem sum_r : 2 * usum S.n (fun e => S.sig e * S.M) = (S.p ^ 2 - 1) * phi S.n := by
  have hn : 2 ≤ S.n := by have := S.eight_le_n; omega
  have h1 : usum S.n (fun e => S.sig e * S.M + S.sig (S.n - e) * S.M) = usum S.n (fun _ => S.n * S.M) := by
    apply usum_congr; intro e he hu; rw [← Nat.add_mul, S.sig_reflect he hu]
  rw [usum_add, usum_const, usum_reflect hn (fun e => S.sig e * S.M), S.nM] at h1
  omega

/-! ### Coverage -/

theorem p_ne_mul (j : Nat) : S.p ≠ j * S.n := by
  intro h
  have h1 := S.coprime_p_n
  unfold Nat.Coprime at h1
  rw [h, Nat.gcd_mul_left_left] at h1
  have := S.eight_le_n; omega

/-- `x ≡ c (mod p)` with `c ≤ x` gives `p ∣ x - c` in `ℤ` -/
theorem dvd_of_mod_eq {x c p : Nat} (h : x % p = c % p) (hc : c ≤ x) : (p : Int) ∣ (x : Int) - c := by
  have h1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
  have h2 : ((x - c : Nat) : Int) = (x : Int) - c := by omega
  rw [← h2]; exact Int.natCast_dvd_natCast.2 h1

theorem nat_dvd_of_int {p x : Nat} (h : (p : Int) ∣ (x : Int)) : p ∣ x := Int.natCast_dvd_natCast.1 h

/-- `k_e ≡ 1 (mod p)` forces `p ∣ e` -/
theorem dvd_of_k_one {e : Nat} (hu : unit S.n e = true) (h : S.k e % S.p = 1) : S.p ∣ e := by
  have h1 : S.k e % S.p = 1 % S.p := by rw [h, Nat.mod_eq_of_lt (by have := S.five_le; omega)]
  have h2 := dvd_of_mod_eq h1 (by have := S.k_ge_four hu; omega)
  have h3 : S.p ∣ e * S.M := nat_dvd_of_int (by unfold k at h2; push_cast at h2; simpa using h2)
  exact S.coprime_p_M.dvd_of_dvd_mul_right h3

/-- `k_e ≡ 2 (mod p)` forces `p ∣ e + n`, as `nM ≡ -1` -/
theorem dvd_of_k_two {e : Nat} (hu : unit S.n e = true) (h : S.k e % S.p = 2) : S.p ∣ e + S.n := by
  have h1 : S.k e % S.p = 2 % S.p := by rw [h, Nat.mod_eq_of_lt (by have := S.five_le; omega)]
  obtain ⟨c, hc⟩ := dvd_of_mod_eq h1 (by have := S.k_ge_four hu; omega)
  have h3 := S.nM_succ
  unfold k at hc; push_cast at hc
  exact nat_dvd_of_int ⟨S.p * e - S.n * c, by push_cast; grind⟩

/-- `k_e ≡ 3 (mod p)` forces `p ∣ e + 2n` -/
theorem dvd_of_k_three {e : Nat} (hu : unit S.n e = true) (h : S.k e % S.p = 3) : S.p ∣ e + 2 * S.n := by
  have h1 : S.k e % S.p = 3 % S.p := by rw [h, Nat.mod_eq_of_lt (by have := S.five_le; omega)]
  obtain ⟨c, hc⟩ := dvd_of_mod_eq h1 (by have := S.k_ge_four hu; omega)
  have h3 := S.nM_succ
  unfold k at hc; push_cast at hc
  exact nat_dvd_of_int ⟨S.p * e - S.n * c, by push_cast; grind⟩

/-- `k_e ≡ 0 (mod p)` forces `p ∣ n - e` -/
theorem dvd_of_k_zero {e : Nat} (he : e < S.n) (h : S.k e % S.p = 0) : S.p ∣ S.n - e := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  have h3 := S.nM_succ
  have hc' : ((S.k e : Nat) : Int) = S.p * c := by exact_mod_cast hc
  unfold k at hc'; push_cast at hc'
  have h4 : ((S.n - e : Nat) : Int) = S.n - e := by omega
  exact nat_dvd_of_int (h4 ▸ ⟨S.n * c - S.p * e, by grind⟩)

/-- `(eM + 1) mod p` from an identity `eM + 1 = c + p t` in `ℤ` -/
theorem k_mod_of_eq {e c : Nat} {t : Int} (hc : c < S.p) (h : ((S.k e : Nat) : Int) = c + S.p * t) :
    S.k e % S.p = c := by
  apply mod_eq_of_dvd hc
  exact ⟨t, by omega⟩

/-- `e = p` is a unit below `n` with `k_e ≡ 1` where `p < n` -/
theorem witness_one (_h : S.p < S.n) : unit S.n S.p = true ∧ S.k S.p % S.p = 1 := by
  refine ⟨unit_iff.2 S.coprime_p_n, S.k_mod_of_eq (t := S.M) (by have := S.five_le; omega) ?_⟩
  unfold k; push_cast; grind

/-- `e = p - n` is a unit below `n` with `k_e ≡ 2` where `n < p < 2n` -/
theorem witness_two (h1 : S.n < S.p) : unit S.n (S.p - S.n) = true ∧ S.k (S.p - S.n) % S.p = 2 := by
  refine ⟨?_, S.k_mod_of_eq (t := (S.M : Int) - S.p) (by have := S.five_le; omega) ?_⟩
  · apply unit_iff.2; unfold Nat.Coprime
    rw [Nat.gcd_sub_self_left (Nat.le_of_lt h1)]; exact S.coprime_p_n
  · have h3 := S.nM_succ
    have h4 : ((S.p - S.n : Nat) : Int) = S.p - S.n := by omega
    unfold k; push_cast; rw [h4]; grind

/-- `e = p - 2n` is a unit below `n` with `k_e ≡ 3` where `2n < p < 3n` -/
theorem witness_three (h1 : 2 * S.n < S.p) :
    unit S.n (S.p - 2 * S.n) = true ∧ S.k (S.p - 2 * S.n) % S.p = 3 := by
  refine ⟨?_, S.k_mod_of_eq (t := (S.M : Int) - 2 * S.p) (by have := S.five_le; omega) ?_⟩
  · apply unit_iff.2; unfold Nat.Coprime
    have h2 := Nat.gcd_add_mul_right_right S.n (S.p - 2 * S.n) 2
    rw [show S.p - 2 * S.n + 2 * S.n = S.p by omega] at h2
    rw [Nat.gcd_comm, ← h2]; exact S.coprime_p_n.symm
  · have h3 := S.nM_succ
    have h4 : ((S.p - 2 * S.n : Nat) : Int) = S.p - 2 * S.n := by omega
    unfold k; push_cast; rw [h4]; grind

/-- Coverage of Lemma R: no `k_e` is `≡ 1` or `2 (mod p)` exactly when `p > 2n` -/
theorem cover_12 :
    (∀ e, e < S.n → unit S.n e = true → S.k e % S.p ≠ 1 ∧ S.k e % S.p ≠ 2) ↔ 2 * S.n < S.p := by
  constructor
  · intro H
    have hn := S.p_ne_mul 1
    have h2n := S.p_ne_mul 2
    simp only [Nat.one_mul] at hn
    rcases Nat.lt_or_ge S.p S.n with h | h
    · exact absurd (S.witness_one h).2 (H S.p h (S.witness_one h).1).1
    · rcases Nat.lt_or_ge S.p (2 * S.n) with h' | h'
      · have hw := S.witness_two (by omega)
        exact absurd hw.2 (H _ (by omega) hw.1).2
      · omega
  · intro hp e he hu
    have he0 := S.unit_pos hu
    constructor
    · intro h1; have := Nat.le_of_dvd he0 (S.dvd_of_k_one hu h1); omega
    · intro h2; have := Nat.le_of_dvd (by omega) (S.dvd_of_k_two hu h2); omega

/-- Coverage of Theorem 4 alone: no `k_e` is `≡ 1, 2` or `3 (mod p)` exactly when `p > 3n` -/
theorem cover_123 :
    (∀ e, e < S.n → unit S.n e = true → S.k e % S.p ≠ 1 ∧ S.k e % S.p ≠ 2 ∧ S.k e % S.p ≠ 3) ↔
      3 * S.n < S.p := by
  constructor
  · intro H
    have hn := S.p_ne_mul 1
    have h2n := S.p_ne_mul 2
    have h3n := S.p_ne_mul 3
    simp only [Nat.one_mul] at hn
    rcases Nat.lt_or_ge S.p S.n with h | h
    · exact absurd (S.witness_one h).2 (H S.p h (S.witness_one h).1).1
    · rcases Nat.lt_or_ge S.p (2 * S.n) with h' | h'
      · have hw := S.witness_two (by omega)
        exact absurd hw.2 (H _ (by omega) hw.1).2.1
      · rcases Nat.lt_or_ge S.p (3 * S.n) with h'' | h''
        · have hw := S.witness_three (by omega)
          exact absurd hw.2 (H _ (by omega) hw.1).2.2
        · omega
  · intro hp e he hu
    have he0 := S.unit_pos hu
    refine ⟨?_, ?_, ?_⟩
    · intro h1; have := Nat.le_of_dvd he0 (S.dvd_of_k_one hu h1); omega
    · intro h2; have := Nat.le_of_dvd (by omega) (S.dvd_of_k_two hu h2); omega
    · intro h3; have := Nat.le_of_dvd (by omega) (S.dvd_of_k_three hu h3); omega

/-- an `r_e ≡ 0` occurs only where `p < n`, and there `e = p` gives a `k_e ≡ 1` beside it -/
theorem zero_only {e : Nat} (he : e < S.n) (hu : unit S.n e = true) (h : S.k e % S.p = 0) :
    S.p < S.n ∧ unit S.n S.p = true ∧ S.k S.p % S.p = 1 := by
  have he0 := S.unit_pos hu
  have h1 := Nat.le_of_dvd (by omega) (S.dvd_of_k_zero he h)
  exact ⟨by omega, S.witness_one (by omega)⟩

/-- statements about every `k_e` are statements about every `r_e = k_{e'}`, as `e ↦ e'` permutes the units -/
theorem forall_r_iff (P : Nat → Prop) :
    (∀ e, e < S.n → unit S.n e = true → P (S.k (S.sig e))) ↔ (∀ e, e < S.n → unit S.n e = true → P (S.k e)) := by
  constructor
  · intro H e he hu
    have := H (S.sig e) (S.sig_lt e) (S.sig_unit he hu)
    rwa [S.sig_sig he] at this
  · intro H e he hu
    exact H (S.sig e) (S.sig_lt e) (S.sig_unit he hu)

/-- each `r_e` is even and at least 4 -/
theorem r_even_ge {e : Nat} (he : e < S.n) (hu : unit S.n e = true) : S.r e % 2 = 0 ∧ 4 ≤ S.r e := by
  rw [S.r_eq he]
  have h1 := S.k_even (S.sig_unit he hu)
  have h2 := S.k_ge_four (S.sig_unit he hu)
  omega

/-- the coverage of Lemma R in terms of `r_e`: no `r_e ≡ 1, 2 (mod p)` exactly when `p > 2n` -/
theorem cover_12_r :
    (∀ e, e < S.n → unit S.n e = true → S.k (S.sig e) % S.p ≠ 1 ∧ S.k (S.sig e) % S.p ≠ 2) ↔ 2 * S.n < S.p :=
  (S.forall_r_iff (fun x => x % S.p ≠ 1 ∧ x % S.p ≠ 2)).trans S.cover_12

/-- the coverage of Theorem 4 alone in terms of `r_e`: no `r_e ≡ 1, 2, 3 (mod p)` exactly when `p > 3n` -/
theorem cover_123_r :
    (∀ e, e < S.n → unit S.n e = true →
      S.k (S.sig e) % S.p ≠ 1 ∧ S.k (S.sig e) % S.p ≠ 2 ∧ S.k (S.sig e) % S.p ≠ 3) ↔ 3 * S.n < S.p :=
  (S.forall_r_iff (fun x => x % S.p ≠ 1 ∧ x % S.p ≠ 2 ∧ x % S.p ≠ 3)).trans S.cover_123

/-- an `r_e ≡ 0 (mod p)` occurs only where `p < n` -/
theorem zero_only_r {e : Nat} (he : e < S.n) (hu : unit S.n e = true) (h : S.k (S.sig e) % S.p = 0) :
    S.p < S.n := (S.zero_only (S.sig_lt e) (S.sig_unit he hu) h).1

end Setting

/-! ### Lemma R: the exponents `j(n, k)` of Rubin's Lemma 13 at `q = p²` -/

/-- `j(n, k) = ⌊p(n' + k - 2)/(q - 1)⌋` with `q = p²` and `n' = n mod p` -/
def jf (p n k : Int) : Int := p * (n % p + k - 2) / (p ^ 2 - 1)

section LemmaR

variable {p : Int} (hp : 5 ≤ p)
include hp

theorem q1_pos' : 0 < p ^ 2 - 1 := by
  have : 25 ≤ p * p := Int.mul_le_mul hp hp (by omega) (by omega)
  rw [Int.pow_succ, Int.pow_one]; omega

omit hp in
theorem p_sq_eq : p ^ 2 = p * p := by rw [Int.pow_succ, Int.pow_one]

/-- `j(n, 1) ≥ -1` for every `n` -/
theorem jf_one_ge (n : Int) : -1 ≤ jf p n 1 := by
  unfold jf
  rw [Int.le_ediv_iff_mul_le (q1_pos' hp)]
  have h0 : 0 ≤ n % p := Int.emod_nonneg _ (by omega)
  have h1 : 0 ≤ p * (n % p) := Int.mul_nonneg (by omega) h0
  have h2 : 5 * p ≤ p * p := Int.mul_le_mul_of_nonneg_right hp (by omega)
  rw [(p_sq_eq (p := p)), show p * (n % p + 1 - 2) = p * (n % p) - p by grind]
  omega

/-- `j(n, 1) ≥ 0` where `n ≢ 0 (mod p)` -/
theorem jf_one_nonneg {n : Int} (hn : n % p ≠ 0) : 0 ≤ jf p n 1 := by
  unfold jf
  apply Int.ediv_nonneg _ (Int.le_of_lt (q1_pos' hp))
  have h0 : 1 ≤ n % p := by have := Int.emod_nonneg n (show p ≠ 0 by omega); omega
  exact Int.mul_nonneg (by omega) (by omega)

/-- `r + q - 2 ≢ 0 (mod p)` where `r ≢ 2`: the index of the term `l = 1` of `d(1)` -/
theorem l1_residue {r : Int} (hr : r % p ≠ 2) : (r - 1 + 1 * (p ^ 2 - 1)) % p ≠ 0 := by
  intro h
  rw [show r - 1 + 1 * (p ^ 2 - 1) = (r - 2) + p * p by rw [(p_sq_eq (p := p))]; omega,
    Int.add_mul_emod_self_left] at h
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
  apply hr
  rw [show r = 2 + p * c by omega, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- the terms `l ≥ 1` of `d(1)` lie in `πA` where `r ≢ 2 (mod p)`: `j(r - 1 + l(q - 1), 1) + l ≥ 1` -/
theorem d1_terms {r : Int} (hr : r % p ≠ 2) (l : Int) (hl : 1 ≤ l) :
    1 ≤ jf p (r - 1 + l * (p ^ 2 - 1)) 1 + l := by
  rcases Int.lt_or_le l 2 with h | h
  · have hl1 : l = 1 := by omega
    subst hl1
    have := jf_one_nonneg hp (l1_residue hp hr)
    omega
  · have := jf_one_ge hp (r - 1 + l * (p ^ 2 - 1))
    omega

/-- `j(r, 0) = 0` where `r ≢ 0, 1 (mod p)`: `a_r^{(0)}` is integral, `ι(r) = 0` -/
theorem j_r_zero {r : Int} (h0 : r % p ≠ 0) (h1 : r % p ≠ 1) : jf p r 0 = 0 := by
  unfold jf
  have hlo : 2 ≤ r % p := by have := Int.emod_nonneg r (show p ≠ 0 by omega); omega
  have hhi : r % p < p := Int.emod_lt_of_pos r (by omega)
  apply Int.ediv_eq_zero_of_lt
  · exact Int.mul_nonneg (by omega) (by omega)
  · have : p * (r % p + 0 - 2) ≤ p * (p - 3) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [(p_sq_eq (p := p))]
    have : p * (p - 3) = p * p - 3 * p := by grind
    omega

/-- `j(0, r) = a` for `r = ap + b`, `2 ≤ b ≤ p - 1`, `0 ≤ a ≤ p - 1` -/
theorem j_zero_r {a b : Int} (ha : 0 ≤ a) (ha' : a ≤ p - 1) (hb : 2 ≤ b) (hb' : b ≤ p - 1) :
    jf p 0 (a * p + b) = a := by
  unfold jf
  have hq := q1_pos' hp
  rw [Int.zero_emod, show p * (0 + (a * p + b) - 2) = (p * (b - 2) + a) + a * (p ^ 2 - 1) by
    rw [(p_sq_eq (p := p))]; grind, Int.add_mul_ediv_right _ _ (by omega)]
  have : p * (b - 2) ≤ p * (p - 3) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have : p * (p - 3) = p * p - 3 * p := by grind
  rw [Int.ediv_eq_zero_of_lt (by have := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ b - 2 by omega); omega)
    (by rw [(p_sq_eq (p := p))]; omega)]
  omega

/-- `j(n, k) ≥ j(0, k)`: `j` grows with `n' ≥ 0`, so the terms `l ≥ 1` of `d(r)` lie in `π^l A` -/
theorem jf_mono (n k : Int) : jf p 0 k ≤ jf p n k := by
  unfold jf
  apply Int.ediv_le_ediv (q1_pos' hp)
  rw [Int.zero_emod]
  have := Int.emod_nonneg n (show p ≠ 0 by omega)
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

end LemmaR

/-! ### Lemma R: `v_p(r!) = a` -/

/-- `r!` -/
def fact : Nat → Nat
  | 0 => 1
  | r + 1 => (r + 1) * fact r

/-- Legendre below `p²`: `r! = p^⌊r/p⌋ c` with `c` prime to `p` -/
theorem fact_split {p : Nat} (hp : IsPrime p) : ∀ r, r < p ^ 2 → ∃ c, fact r = p ^ (r / p) * c ∧ Nat.Coprime p c
  | 0, _ => ⟨1, by simp [fact], by simp [Nat.Coprime]⟩
  | r + 1, h => by
    have hp2 := hp.1
    obtain ⟨c, hc, hcop⟩ := fact_split hp r (by omega)
    by_cases hd : p ∣ r + 1
    · obtain ⟨j, hj⟩ := hd
      have hjp : j < p := by
        have : p * j < p * p := by rw [← hj, ← Nat.pow_two]; exact h
        exact Nat.lt_of_mul_lt_mul_left this
      have hj0 : 0 < j := by rcases Nat.eq_zero_or_pos j with h0 | h0 <;> simp_all
      refine ⟨j * c, ?_, Nat.Coprime.mul_right (hp.coprime_of_not_dvd (not_dvd_of_pos_of_lt hj0 hjp)) hcop⟩
      rw [Nat.succ_div_of_dvd ⟨j, hj⟩, fact, hc, hj, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · refine ⟨(r + 1) * c, ?_, Nat.Coprime.mul_right (hp.coprime_of_not_dvd hd) hcop⟩
      rw [Nat.succ_div_of_not_dvd hd, fact, hc]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- `v_p(r!) = a` for `r = ap + b < p²` with `b < p`: `p^a ∣ r!` and `p^(a+1) ∤ r!` -/
theorem legendre {p a b : Nat} (hp : IsPrime p) (hb : b < p) (hr : a * p + b < p ^ 2) :
    p ^ a ∣ fact (a * p + b) ∧ ¬ p ^ (a + 1) ∣ fact (a * p + b) := by
  have hp2 := hp.1
  have hdiv : (a * p + b) / p = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb]; omega
  obtain ⟨c, hc, hcop⟩ := fact_split hp (a * p + b) hr
  rw [hdiv] at hc
  refine ⟨⟨c, hc⟩, ?_⟩
  rintro ⟨d, hd⟩
  rw [hc, Nat.pow_succ, Nat.mul_assoc] at hd
  have hcd := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < p by omega)) hd
  have : p ∣ c := ⟨d, hcd⟩
  have h1 := hcop
  unfold Nat.Coprime at h1
  rw [Nat.gcd_eq_left this] at h1
  omega

/-! ### Theorem R: exponent arithmetic -/

section TheoremR

variable {p : Int} (hp : 5 ≤ p)
include hp

omit hp in
/-- `m ∣ x` with `|x| < m` gives `x = 0` -/
theorem eq_zero_of_dvd_of_lt {m x : Int} (hm : 0 < m) (h : m ∣ x) (h1 : -m < x) (h2 : x < m) : x = 0 := by
  obtain ⟨c, rfl⟩ := h
  rcases Int.lt_or_le c 0 with hc | hc
  · have : m * c ≤ m * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · rcases Int.lt_or_le c 1 with hc' | hc'
    · have : c = 0 := by omega
      subst this; simp
    · have : m * 1 ≤ m * c := Int.mul_le_mul_of_nonneg_left hc' (by omega)
      omega

omit hp in
/-- `r ≡ 1 - ps (mod p² - 1)` is even for odd `s` -/
theorem r_even_of_s_odd (s : Int) (hs : s % 2 = 1) (hodd : p % 2 = 1) :
    ((1 - p * s) % (p ^ 2 - 1)) % 2 = 0 := by
  have h2 : (2 : Int) ∣ p ^ 2 - 1 := by
    obtain ⟨c, hc⟩ : ∃ c, p = 2 * c + 1 := ⟨p / 2, by omega⟩
    exact ⟨2 * c * c + 2 * c, by rw [hc]; grind⟩
  rw [Int.emod_emod_of_dvd _ h2]
  have : (p * s) % 2 = 1 := by rw [Int.mul_emod, hodd, hs]; decide
  omega

/-- `χ' = ω^{ps-1}` is trivial only at `s = p` -/
theorem chi_trivial_iff {s : Int} (h0 : 0 ≤ s) (h1 : s < p ^ 2 - 1) : (p ^ 2 - 1) ∣ p * s - 1 ↔ s = p := by
  have hq := q1_pos' hp
  have hsq := (p_sq_eq (p := p))
  have h5 : 5 * p ≤ p * p := Int.mul_le_mul_of_nonneg_right hp (by omega)
  constructor
  · rintro ⟨c, hc⟩
    have : (p ^ 2 - 1) ∣ s - p := ⟨p * c - s, by grind⟩
    have := eq_zero_of_dvd_of_lt hq this (by omega) (by omega)
    omega
  · rintro rfl; exact ⟨1, by grind⟩

/-- `χ' = ω_K^{-1} = ω^{-(p+1)}` only at `s = p² - 2` -/
theorem chi_omegaK_iff {s : Int} (h0 : 0 ≤ s) (h1 : s < p ^ 2 - 1) :
    (p ^ 2 - 1) ∣ (p * s - 1) + (p + 1) ↔ s = p ^ 2 - 2 := by
  have hq := q1_pos' hp
  constructor
  · rintro ⟨c, hc⟩
    have : (p ^ 2 - 1) ∣ (s + 1) - (p ^ 2 - 1) := ⟨p * c - s - 2, by grind⟩
    have := eq_zero_of_dvd_of_lt hq this (by omega) (by omega)
    omega
  · rintro rfl; exact ⟨p, by grind⟩

end TheoremR

/-- `a^(mn) = (a^m)^n` in a commutative ring -/
theorem gpow_mul {α : Type} [Lean.Grind.CommRing α] (a : α) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]
  | n + 1 => by
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add, gpow_mul a m n, Lean.Grind.Semiring.pow_succ]

/-- `u^{q-1} = -π` and `4 ∣ f` give `u^{(q-1)f/2} = π^{f/2}`: the power of `u` in Proposition P′ -/
theorem u_pow {α : Type} [Lean.Grind.CommRing α] (u π : α) (q1 f : Nat) (hu : u ^ q1 = -π) (hf : 4 ∣ f) :
    u ^ (q1 * f / 2) = π ^ (f / 2) := by
  obtain ⟨t, rfl⟩ := hf
  have e1 : q1 * (4 * t) / 2 = q1 * 2 * t := by
    rw [show q1 * (4 * t) = 2 * (q1 * 2 * t) by grind]; omega
  have e2 : 4 * t / 2 = 2 * t := by omega
  rw [e1, e2, gpow_mul, gpow_mul, hu, gpow_mul]
  congr 1
  rw [show (2 : Nat) = 1 + 1 from rfl, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add,
    Lean.Grind.Semiring.pow_one, Lean.Grind.Semiring.pow_one]
  grind

namespace Setting

variable (S : Setting)

/-- `x^(p² - 1) ≡ 1` and `x^((p² - 1)/2) ≡ 1 (mod p)` for `x` prime to `p`, by Fermat -/
theorem pow_half_q1 {x : Nat} (hx : ¬ S.p ∣ x) (t : Nat) : (x ^ ((S.p ^ 2 - 1) / 2)) ^ t % S.p = 1 := by
  have hf := fermat S.prime hx
  have h5 := S.five_le
  have hodd := S.p_odd
  have e : (S.p ^ 2 - 1) / 2 = (S.p - 1) * ((S.p + 1) / 2) := by
    obtain ⟨c, hc⟩ : ∃ c, S.p = 2 * c + 1 := ⟨S.p / 2, by omega⟩
    rw [hc, show (2 * c + 1 + 1) / 2 = c + 1 by omega, show 2 * c + 1 - 1 = 2 * c by omega]
    rw [show (2 * c + 1) ^ 2 - 1 = 2 * (2 * c * (c + 1)) by grind]
    rw [Nat.mul_div_cancel_left _ (by omega)]
  rw [e, Nat.pow_mul, ← Nat.pow_mul, Nat.pow_mod, Nat.pow_mul, Nat.pow_mod, hf]
  simp [Nat.mod_eq_of_lt (show 1 < S.p by omega)]

/-- `Σ_e k_e = (p² - 1)(f/2) + f` and `= 4((p² - 1)/8 ⋅ 2(f/4) ⋅ ...)`: the exponents of Proposition P′ -/
theorem sum_k_eq : usum S.n S.k = (S.p ^ 2 - 1) / 2 * (phi S.n / 4) * 4 + phi S.n := by
  have h := S.sum_k
  obtain ⟨t, ht⟩ := S.four_dvd_f
  obtain ⟨w, hw⟩ := S.eight_dvd_q1
  rw [ht, hw] at h ⊢
  rw [show 8 * w / 2 = 4 * w by omega, show 4 * t / 4 = t by omega]
  have : 8 * w * (4 * t) = 2 * (4 * w * t * 4) := by grind
  omega

/-- `2^{Σ k_e} ≡ 2^f (mod p)` -/
theorem two_pow_sum_k : 2 ^ (usum S.n S.k) % S.p = 2 ^ (phi S.n) % S.p := by
  have h2 : ¬ S.p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; have := S.five_le; omega
  rw [S.sum_k_eq, Nat.pow_add, Nat.mul_assoc, Nat.pow_mul, Nat.mul_mod, S.pow_half_q1 h2, Nat.one_mul,
    Nat.mod_mod]

/-- `x^{Σ k_e/4} ≡ x^{f/4} (mod p)` for `x` prime to `p`; at `x ≡ -d` this gives
`(-d)^{-Σ k_e/4} ≡ (-d)^{-f/4}` -/
theorem pow_sum_k_div_four {x : Nat} (hx : ¬ S.p ∣ x) :
    x ^ (usum S.n S.k / 4) % S.p = x ^ (phi S.n / 4) % S.p := by
  obtain ⟨t, ht⟩ := S.four_dvd_f
  have e : usum S.n S.k / 4 = (S.p ^ 2 - 1) / 2 * t + t := by
    rw [S.sum_k_eq, ht, show 4 * t / 4 = t by omega]
    generalize (S.p ^ 2 - 1) / 2 * t = A
    omega
  rw [e, ht, show 4 * t / 4 = t by omega, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, S.pow_half_q1 hx, Nat.one_mul,
    Nat.mod_mod]

/-- `Σ_e (r_e - 1) = (p² - 1)f/2`, so `u^{Σ(r_e - 1)} = π^{f/2}` wherever `u^{p² - 1} = -π` -/
theorem u_pow_sum_r {α : Type} [Lean.Grind.CommRing α] (u π : α) (hu : u ^ (S.p ^ 2 - 1) = -π) :
    u ^ (usum S.n (fun e => S.sig e * S.M)) = π ^ (phi S.n / 2) := by
  have h := S.sum_r
  rw [show usum S.n (fun e => S.sig e * S.M) = (S.p ^ 2 - 1) * phi S.n / 2 by omega]
  exact u_pow u π _ _ hu S.four_dvd_f

end Setting

end ThetaLaws.Weights.InertP
