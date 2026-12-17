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
