import ThetaLaws.Congruent.Jacobi

namespace ThetaLaws.Congruent.Law1112

theorem sq_mod8 (x : Int) : x * x % 8 = 0 ∨ x * x % 8 = 1 ∨ x * x % 8 = 4 := by
  have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> simp [Int.mul_emod, h]

/-- `4p = w² + 3t²`, `s` odd, `t` even, `p = 12 n + 1` prime: the exponent of 2 in `t` and the odd part give `(t/p) = 1` -/
theorem t_residue (S : Jacobi) (n : Nat) (hn : 0 < n)
    (hprime : ∀ d : Nat, d ∣ 12 * n + 1 → d = 1 ∨ d = 12 * n + 1)
    (s t : Int) (hs : s % 2 = 1) (ht : t % 2 = 0) (hnorm : s * s - s * t + t * t = 12 * (n : Int) + 1) :
    S.J t (12 * n + 1) = 1 := by
  have hp2 : (12 * n + 1) % 2 = 1 := by omega
  have hp4 : (12 * n + 1) % 4 = 1 := by omega
  obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
  have hW : (s - u) * (s - u) + 3 * (u * u) = 12 * (n : Int) + 1 := by rw [hu] at hnorm; grind
  have hu0 : u % 2 = 0 := by
    rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with h1 | h1
    · exact h1
    · exfalso
      have h2 := odd_sq_mod8 h1
      have h3 := sq_mod8 (s - u)
      generalize (s - u) * (s - u) = A at *
      generalize u * u = B at *
      omega
  obtain ⟨v, hv⟩ : ∃ v, u = 2 * v := ⟨u / 2, by omega⟩
  have hW2 : (s - u) * (s - u) + 12 * (v * v) = 12 * (n : Int) + 1 := by rw [hv] at hW ⊢; grind
  generalize hw : s - u = w at hW2
  have ht4 : t = 4 * v := by omega
  -- v ≠ 0
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0] at hW2
    have hd : (12 * n + 1 : Nat) = w.natAbs * w.natAbs := by
      have := Int.natAbs_mul_self (a := w)
      omega
    rcases hprime w.natAbs ⟨w.natAbs, hd⟩ with h | h
    · rw [h] at hd; omega
    · rw [h] at hd
      have : (12 * n + 1) * 1 = (12 * n + 1) * (12 * n + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
  obtain ⟨e, v', hve, hv'⟩ := two_pow_mul_odd v.natAbs v (Nat.le_refl _) hv0
  -- the symbol of 4 and of the power of 2
  have h4 : S.J 4 (12 * n + 1) = 1 := by
    have e : (4 : Int) = 2 * 2 := by decide
    rw [e, S.mul 2 2 (12 * n + 1) hp2]
    exact S.two_sq hp2
  have hJ1 : S.J 1 (12 * n + 1) = 1 := S.one hp2
  have hw_odd : w % 2 = 1 := by
    rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with h | h
    · exfalso
      have : (w * w) % 2 = 0 := by simp [Int.mul_emod, h]
      omega
    · exact h
  have hv2 : S.J (2 ^ e : Int) (12 * n + 1) = 1 := by
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simpa using hJ1
    · have hvev : v % 2 = 0 := by
        rw [hve]
        obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
        subst hk
        rw [Int.pow_succ]
        simp [Int.mul_emod]
      have hq : (12 * n + 1) % 8 = 1 := by
        obtain ⟨r, hr⟩ : ∃ r, v = 2 * r := ⟨v / 2, by omega⟩
        have h8 := odd_sq_mod8 hw_odd
        have e1 : 12 * (v * v) = 48 * (r * r) := by rw [hr]; grind
        generalize w * w = A at *
        generalize r * r = B at *
        generalize v * v = C at *
        omega
      have h2 : S.J 2 (12 * n + 1) = 1 := by rw [S.two _ hp2]; simp [hq]
      have := Jacobi.pow_two S hp2 e
      simp only [Int.mul_one, h2, Int.one_pow] at this
      rw [hJ1] at this; exact this
  -- the odd part
  have hv'0 : v' ≠ 0 := by
    intro h; rw [h] at hve; apply hv0; rw [hve]; grind
  have hm_pos : 0 < v'.natAbs := Int.natAbs_pos.mpr hv'0
  have hm_odd : v'.natAbs % 2 = 1 := by omega
  have ha : v.natAbs = 2 ^ e * v'.natAbs := by
    rw [hve, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hapos : 0 < v.natAbs := Int.natAbs_pos.mpr hv0
  have hN : 12 * n + 1 = w.natAbs * w.natAbs + 12 * (v.natAbs * v.natAbs) := by
    have h1 := Int.natAbs_mul_self (a := w)
    have h2 := Int.natAbs_mul_self (a := v)
    generalize w.natAbs * w.natAbs = D at *
    generalize v.natAbs * v.natAbs = E at *
    generalize w * w = A at *
    generalize v * v = B at *
    omega
  have hmle : v'.natAbs ≤ v.natAbs := by
    rw [ha]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)
  have hmlt : v'.natAbs < 12 * n + 1 := by
    have h1 : v.natAbs ≤ v.natAbs * v.natAbs := Nat.le_mul_self _
    have h2 : 1 ≤ v.natAbs * v.natAbs := Nat.mul_pos hapos hapos
    generalize v.natAbs * v.natAbs = E at *
    omega
  have hcop1 : Nat.Coprime v'.natAbs (12 * n + 1) := by
    unfold Nat.Coprime
    rcases hprime _ (Nat.gcd_dvd_right v'.natAbs (12 * n + 1)) with h | h
    · exact h
    · exfalso
      have := Nat.gcd_dvd_left v'.natAbs (12 * n + 1)
      rw [h] at this
      have := Nat.le_of_dvd hm_pos this
      omega
  have hcop2 : Nat.Coprime w.natAbs v'.natAbs := by
    unfold Nat.Coprime
    have hgd := Nat.gcd_dvd_left w.natAbs v'.natAbs
    have hgm := Nat.gcd_dvd_right w.natAbs v'.natAbs
    have hga : Nat.gcd w.natAbs v'.natAbs ∣ v.natAbs := by
      rw [ha]; exact Nat.dvd_trans hgm (Nat.dvd_mul_left _ _)
    have hgp : Nat.gcd w.natAbs v'.natAbs ∣ 12 * n + 1 := by
      rw [hN]
      have h1 := Nat.mul_dvd_mul hgd hgd
      have h2 := Nat.mul_dvd_mul hga hga
      have h3 := Nat.dvd_add h1 (Nat.dvd_trans h2 (Nat.dvd_mul_left _ 12))
      exact Nat.dvd_trans (Nat.dvd_mul_right _ _) h3
    rcases hprime _ hgp with h | h
    · exact h
    · exfalso
      rw [h] at hgm
      have := Nat.le_of_dvd hm_pos hgm
      omega
  have hdm : ((12 * n + 1 : Nat) : Int) = 1 * (w * w) + (12 * ((2 : Int) ^ e * 2 ^ e) * (v'.natAbs : Int)) *
      (v'.natAbs : Int) := by
    have h1 := Int.natAbs_mul_self' v'
    have hvv : v * v = ((2 : Int) ^ e * 2 ^ e) * (v' * v') := by rw [hve]; grind
    rw [← h1] at hvv
    push_cast
    grind
  have hJm := Jacobi.of_residue S hm_odd hp2 hcop1 hdm hcop2
  have hcond : ¬ (v'.natAbs % 4 = 3 ∧ (12 * n + 1) % 4 = 3) := by omega
  simp only [hcond, if_false] at hJm
  rw [S.one hm_odd] at hJm
  have hJv' : S.J v' (12 * n + 1) = 1 := by
    rcases Int.natAbs_eq v' with h | h
    · rw [h]; simpa using hJm
    · have e1 : -(v'.natAbs : Int) = (-1) * (v'.natAbs : Int) := by grind
      rw [h, e1, S.mul _ _ _ hp2, S.neg_one _ hp2]
      simp only [hp4, if_true]
      simpa using hJm
  rw [ht4, S.mul _ _ _ hp2, h4]
  rw [hve, S.mul _ _ _ hp2, hv2, hJv']
  decide

end ThetaLaws.Congruent.Law1112
