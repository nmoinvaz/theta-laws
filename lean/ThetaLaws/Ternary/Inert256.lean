import ThetaLaws.Ternary.Inert255
import ThetaLaws.Ternary.Prime
import ThetaLaws.Weights.Basic

/-!
# Law (256): Step 7 at 15 pairs

`inert-256.md`, Step 7. For each pair `(d, q)`, the twisting formula of Steps 3–6 between two members of the family
in one of the eight classes at 2 and `q` is the hypothesis `Twist256`, and the eight base cases are the hypothesis
`Base256`, from `ellrank` and `factormod` in `inert_256_proof.py`. The identity of Step 5 on `Γ₀` does not see `q`:
it is `Inert255.cup_eq_cor`.
-/

namespace ThetaLaws.Ternary.Inert256

open Inert255 (cls2 cls2_lt)
open ThetaLaws.Ternary (IsPrime)

/-- the Euler symbol `a^((q - 1)/2) mod q` -/
def euler (q a : Nat) : Nat := a ^ ((q - 1) / 2) % q

theorem euler_mul (q a b : Nat) : euler q (a * b) = euler q a * euler q b % q := by
  unfold euler
  rw [Nat.mul_pow, Nat.mul_mod]

/-- `n` of `m = qn` or `4qn` -/
def npart (q m : Nat) : Nat := if m % 2 = 1 then m / q else m / 4 / q

/-- the class of `m` among the eight: twice its class at 2, plus 1 where `-n` is not a square mod `q` -/
def cls8 (q m : Nat) : Nat := 2 * cls2 m + (if euler q (q - npart q m % q) = 1 then 0 else 1)

theorem cls8_lt (q m : Nat) : cls8 q m < 8 := by
  have := cls2_lt m
  unfold cls8
  split <;> omega

theorem euler_sq {q x : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (hx : ¬ q ∣ x) :
    euler q x = 1 ∨ euler q x = q - 1 := by
  have hq2 := hq.1
  have hf := ThetaLaws.Weights.fermat (p := q) (x := x) hq hx
  have hk : (q - 1) / 2 + (q - 1) / 2 = q - 1 := by omega
  have hz : euler q x * euler q x % q = 1 := by
    unfold euler
    rw [← Nat.mul_mod, ← Nat.pow_add, hk, hf]
  have hlt : euler q x < q := Nat.mod_lt _ (by omega)
  have hpos : 1 ≤ euler q x := by
    rcases Nat.eq_zero_or_pos (euler q x) with h | h
    · rw [h] at hz; simp at hz
    · exact h
  obtain ⟨w, hw⟩ : ∃ w, euler q x = w + 1 := ⟨euler q x - 1, by omega⟩
  rw [hw] at hz hlt ⊢
  have hd : q ∣ w * (w + 2) := by
    have e := Nat.mod_add_div ((w + 1) * (w + 1)) q
    rw [hz] at e
    exact ⟨(w + 1) * (w + 1) / q, by grind⟩
  rcases hq.dvd_mul hd with h | h
  · left
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 h; omega
  · right
    have := Nat.le_of_dvd (by omega) h
    have : w + 2 = q := by omega
    omega

theorem euler_mod (q x : Nat) : euler q x = euler q (x % q) := by
  unfold euler
  rw [Nat.pow_mod]

theorem neg_mul_mod {q r r₀ : Nat} (hr : r ≤ q) (hr₀ : r₀ ≤ q) : (q - r) * (q - r₀) % q = r * r₀ % q := by
  obtain ⟨a, ha⟩ : ∃ a, a + r = q := ⟨q - r, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b + r₀ = q := ⟨q - r₀, by omega⟩
  have e1 : q - r = a := by omega
  have e2 : q - r₀ = b := by omega
  have key : a * b + q * r = r * r₀ + q * b := by
    have : r * (a + r) = r * (b + r₀) := by rw [ha, hb]
    subst ha
    grind
  rw [e1, e2, ← Nat.add_mul_mod_self_left (a * b) q r, key, Nat.add_mul_mod_self_left]

/-- two members of the family in one class at `q` have `nn₀` a square mod `q` in Euler's sense: `(nn₀)^((q-1)/2) ≡ 1` -/
theorem twist_q {q m m₀ : Nat} (hq : IsPrime q) (hodd : q % 2 = 1) (h1 : ¬ q ∣ npart q m) (h2 : ¬ q ∣ npart q m₀)
    (hc : cls8 q m = cls8 q m₀) : euler q (npart q m * npart q m₀) = 1 := by
  have hq2 := hq.1
  have r1 : 0 < npart q m % q := Nat.pos_of_ne_zero (fun h => h1 (Nat.dvd_of_mod_eq_zero h))
  have r2 : 0 < npart q m₀ % q := Nat.pos_of_ne_zero (fun h => h2 (Nat.dvd_of_mod_eq_zero h))
  have l1 := Nat.mod_lt (npart q m) (by omega : q > 0)
  have l2 := Nat.mod_lt (npart q m₀) (by omega : q > 0)
  have nA : ¬ q ∣ q - npart q m % q := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have nB : ¬ q ∣ q - npart q m₀ % q := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have same : (euler q (q - npart q m % q) = 1 ↔ euler q (q - npart q m₀ % q) = 1) := by
    unfold cls8 at hc
    by_cases ha : euler q (q - npart q m % q) = 1 <;> by_cases hb : euler q (q - npart q m₀ % q) = 1 <;>
      simp only [ha, hb, ite_true, ite_false] at hc <;> simp [ha, hb] <;> omega
  have prod : euler q ((q - npart q m % q) * (q - npart q m₀ % q)) = 1 := by
    rw [euler_mul]
    rcases euler_sq hq hodd nA with a | a <;> rcases euler_sq hq hodd nB with b | b <;> rw [a, b]
    · exact Nat.mod_eq_of_lt (by omega)
    · exact absurd (same.mp a) (by omega)
    · exact absurd (same.mpr b) (by omega)
    · obtain ⟨r, hr⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
      subst hr
      rw [show r + 2 - 1 = r + 1 by omega, show (r + 1) * (r + 1) = 1 + (r + 2) * r by grind,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
  rw [euler_mod, Nat.mul_mod, ← neg_mul_mod (Nat.le_of_lt l1) (Nat.le_of_lt l2), ← euler_mod]
  exact prod

/-- Steps 3–6: `t(-m) + t(-m₀) ≡ n(m) + n(m₀) (mod 2)` for members of the family in one of the eight classes, with
`t` the bit of the Cassels–Tate pairing and `n` the count of the primes of `n` in `𝒮_{d,q}` -/
def Twist256 (Fam : Nat → Prop) (q : Nat) (t n : Nat → Nat) : Prop :=
  ∀ m m₀, Fam m → Fam m₀ → cls8 q m = cls8 q m₀ → (t m + t m₀) % 2 = (n m + n m₀) % 2

/-- the base cases: `tbl c = (m, t, n)` for the class `c` -/
def Base256 (Fam : Nat → Prop) (t n : Nat → Nat) (tbl : Nat → Nat × Nat × Nat) : Prop :=
  ∀ c, c < 8 → Fam (tbl c).1 ∧ t (tbl c).1 = (tbl c).2.1 ∧ n (tbl c).1 = (tbl c).2.2

/-- one base case in each class, each with `t + n ≡ κ` -/
def Table (q κ : Nat) (tbl : Nat → Nat × Nat × Nat) : Prop :=
  ∀ c, c < 8 → cls8 q (tbl c).1 = c ∧ ((tbl c).2.1 + (tbl c).2.2) % 2 = κ

theorem step7 {Fam : Nat → Prop} {q κ : Nat} {t n : Nat → Nat} {tbl : Nat → Nat × Nat × Nat}
    (hT : Twist256 Fam q t n) (hB : Base256 Fam t n tbl) (hK : Table q κ tbl) {m : Nat} (hm : Fam m) :
    (t m + n m) % 2 = κ := by
  have hc := cls8_lt q m
  obtain ⟨f, tv, nv⟩ := hB (cls8 q m) hc
  obtain ⟨cc, kv⟩ := hK (cls8 q m) hc
  have := hT m (tbl (cls8 q m)).1 hm f cc.symm
  omega

/-- the count of a base case, 0 off the table -/
def look (tbl : Nat → Nat × Nat × Nat) (m : Nat) : Nat :=
  ((List.range 8).find? (fun c => (tbl c).1 == m)).elim 0 (fun c => (tbl c).2.2)

theorem twist_model (q κ : Nat) (n : Nat → Nat) : Twist256 (fun _ => True) q (fun m => (κ + n m) % 2) n := by
  intro m m₀ _ _ _
  show ((κ + n m) % 2 + (κ + n m₀) % 2) % 2 = (n m + n m₀) % 2
  omega

/-- the base cases at `(d, q) = (11, 13)` -/
def tbl_11_13 : Nat → Nat × Nat × Nat
  | 0 => (299, 1, 0)
  | 1 => (195, 1, 2)
  | 2 => (39, 0, 1)
  | 3 => (767, 1, 0)
  | 4 => (3588, 0, 1)
  | 5 => (260, 0, 1)
  | 6 => (52, 1, 0)
  | _ => (4628, 0, 1)

theorem table_11_13 : Table 13 1 tbl_11_13 := by
  unfold Table
  decide +kernel

/-- (256) at `(11, 13)` in its Cassels–Tate form: `t + n ≡ t(-52)`, the bit at the twist by `q` itself -/
theorem law256_11_13 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 13 t n)
    (hB : Base256 Fam t n tbl_11_13) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 52 := by
  rw [show t 52 = 1 from (hB 6 (by decide)).2.1]
  exact step7 hT hB table_11_13 hm

theorem consistent_11_13 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 13 t n ∧ Base256 Fam t n tbl_11_13 :=
  ⟨_, _, _, twist_model 13 1 (look tbl_11_13), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (19, 13)` -/
def tbl_19_13 : Nat → Nat × Nat × Nat
  | 0 => (715, 0, 1)
  | 1 => (91, 1, 0)
  | 2 => (455, 1, 0)
  | 3 => (143, 0, 1)
  | 4 => (3172, 0, 1)
  | 5 => (260, 1, 0)
  | 6 => (52, 1, 0)
  | _ => (3796, 0, 1)

theorem table_19_13 : Table 13 1 tbl_19_13 := by
  unfold Table
  decide +kernel

/-- (256) at `(19, 13)` in its Cassels–Tate form: `t + n ≡ t(-52)`, the bit at the twist by `q` itself -/
theorem law256_19_13 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 13 t n)
    (hB : Base256 Fam t n tbl_19_13) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 52 := by
  rw [show t 52 = 1 from (hB 6 (by decide)).2.1]
  exact step7 hT hB table_19_13 hm

theorem consistent_19_13 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 13 t n ∧ Base256 Fam t n tbl_19_13 :=
  ⟨_, _, _, twist_model 13 1 (look tbl_19_13), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (43, 19)` -/
def tbl_43_19 : Nat → Nat × Nat × Nat
  | 0 => (779, 0, 1)
  | 1 => (19, 1, 0)
  | 2 => (247, 0, 1)
  | 3 => (1919, 1, 0)
  | 4 => (5092, 1, 0)
  | 5 => (836, 0, 1)
  | 6 => (2356, 1, 0)
  | _ => (1748, 0, 1)

theorem table_43_19 : Table 19 1 tbl_43_19 := by
  unfold Table
  decide +kernel

/-- (256) at `(43, 19)` in its Cassels–Tate form: `t + n ≡ t(-19)`, the bit at the twist by `q` itself -/
theorem law256_43_19 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 19 t n)
    (hB : Base256 Fam t n tbl_43_19) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 19 := by
  rw [show t 19 = 1 from (hB 1 (by decide)).2.1]
  exact step7 hT hB table_43_19 hm

theorem consistent_43_19 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 19 t n ∧ Base256 Fam t n tbl_43_19 :=
  ⟨_, _, _, twist_model 19 1 (look tbl_43_19), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (67, 11)` -/
def tbl_67_11 : Nat → Nat × Nat × Nat
  | 0 => (187, 1, 0)
  | 1 => (11, 1, 0)
  | 2 => (319, 0, 1)
  | 3 => (407, 0, 1)
  | 4 => (836, 1, 0)
  | 5 => (2596, 1, 0)
  | 6 => (5588, 1, 0)
  | _ => (1012, 0, 1)

theorem table_67_11 : Table 11 1 tbl_67_11 := by
  unfold Table
  decide +kernel

/-- (256) at `(67, 11)` in its Cassels–Tate form: `t + n ≡ t(-11)`, the bit at the twist by `q` itself -/
theorem law256_67_11 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 11 t n)
    (hB : Base256 Fam t n tbl_67_11) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 11 := by
  rw [show t 11 = 1 from (hB 1 (by decide)).2.1]
  exact step7 hT hB table_67_11 hm

theorem consistent_67_11 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 11 t n ∧ Base256 Fam t n tbl_67_11 :=
  ⟨_, _, _, twist_model 11 1 (look tbl_67_11), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (163, 5)` -/
def tbl_163_5 : Nat → Nat × Nat × Nat
  | 0 => (355, 0, 0)
  | 1 => (235, 1, 1)
  | 2 => (655, 0, 0)
  | 3 => (215, 1, 1)
  | 4 => (1220, 1, 1)
  | 5 => (1060, 0, 0)
  | 6 => (20, 0, 0)
  | _ => (1940, 0, 0)

theorem table_163_5 : Table 5 0 tbl_163_5 := by
  unfold Table
  decide +kernel

/-- (256) at `(163, 5)` in its Cassels–Tate form: `t + n ≡ t(-20)`, the bit at the twist by `q` itself -/
theorem law256_163_5 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 5 t n)
    (hB : Base256 Fam t n tbl_163_5) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 20 := by
  rw [show t 20 = 0 from (hB 6 (by decide)).2.1]
  exact step7 hT hB table_163_5 hm

theorem consistent_163_5 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 5 t n ∧ Base256 Fam t n tbl_163_5 :=
  ⟨_, _, _, twist_model 5 0 (look tbl_163_5), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (11, 19)` -/
def tbl_11_19 : Nat → Nat × Nat × Nat
  | 0 => (1691, 0, 0)
  | 1 => (19, 0, 0)
  | 2 => (703, 0, 0)
  | 3 => (95, 1, 1)
  | 4 => (228, 1, 1)
  | 5 => (8740, 1, 1)
  | 6 => (1140, 0, 2)
  | _ => (1748, 0, 0)

theorem table_11_19 : Table 19 0 tbl_11_19 := by
  unfold Table
  decide +kernel

/-- (256) at `(11, 19)` in its Cassels–Tate form: `t + n ≡ t(-19)`, the bit at the twist by `q` itself -/
theorem law256_11_19 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 19 t n)
    (hB : Base256 Fam t n tbl_11_19) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 19 := by
  rw [show t 19 = 0 from (hB 1 (by decide)).2.1]
  exact step7 hT hB table_11_19 hm

theorem consistent_11_19 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 19 t n ∧ Base256 Fam t n tbl_11_19 :=
  ⟨_, _, _, twist_model 19 0 (look tbl_11_19), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (11, 29)` -/
def tbl_11_29 : Nat → Nat × Nat × Nat
  | 0 => (667, 1, 1)
  | 1 => (435, 0, 2)
  | 2 => (1711, 1, 1)
  | 3 => (87, 1, 1)
  | 4 => (580, 1, 1)
  | 5 => (4292, 1, 1)
  | 6 => (116, 0, 0)
  | _ => (10324, 1, 1)

theorem table_11_29 : Table 29 0 tbl_11_29 := by
  unfold Table
  decide +kernel

/-- (256) at `(11, 29)` in its Cassels–Tate form: `t + n ≡ t(-116)`, the bit at the twist by `q` itself -/
theorem law256_11_29 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 29 t n)
    (hB : Base256 Fam t n tbl_11_29) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 116 := by
  rw [show t 116 = 0 from (hB 6 (by decide)).2.1]
  exact step7 hT hB table_11_29 hm

theorem consistent_11_29 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 29 t n ∧ Base256 Fam t n tbl_11_29 :=
  ⟨_, _, _, twist_model 29 0 (look tbl_11_29), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (19, 31)` -/
def tbl_19_31 : Nat → Nat × Nat × Nat
  | 0 => (1891, 0, 1)
  | 1 => (155, 0, 1)
  | 2 => (527, 1, 0)
  | 3 => (31, 1, 0)
  | 4 => (6820, 0, 1)
  | 5 => (868, 0, 1)
  | 6 => (1364, 1, 0)
  | _ => (4340, 1, 2)

theorem table_19_31 : Table 31 1 tbl_19_31 := by
  unfold Table
  decide +kernel

/-- (256) at `(19, 31)` in its Cassels–Tate form: `t + n ≡ t(-31)`, the bit at the twist by `q` itself -/
theorem law256_19_31 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 31 t n)
    (hB : Base256 Fam t n tbl_19_31) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 31 := by
  rw [show t 31 = 1 from (hB 3 (by decide)).2.1]
  exact step7 hT hB table_19_31 hm

theorem consistent_19_31 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 31 t n ∧ Base256 Fam t n tbl_19_31 :=
  ⟨_, _, _, twist_model 31 1 (look tbl_19_31), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (19, 53)` -/
def tbl_19_53 : Nat → Nat × Nat × Nat
  | 0 => (371, 1, 0)
  | 1 => (2915, 1, 0)
  | 2 => (583, 1, 0)
  | 3 => (1855, 1, 0)
  | 4 => (16324, 1, 0)
  | 5 => (1060, 1, 0)
  | 6 => (212, 1, 0)
  | _ => (15476, 0, 1)

theorem table_19_53 : Table 53 1 tbl_19_53 := by
  unfold Table
  decide +kernel

/-- (256) at `(19, 53)` in its Cassels–Tate form: `t + n ≡ t(-212)`, the bit at the twist by `q` itself -/
theorem law256_19_53 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 53 t n)
    (hB : Base256 Fam t n tbl_19_53) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 212 := by
  rw [show t 212 = 1 from (hB 6 (by decide)).2.1]
  exact step7 hT hB table_19_53 hm

theorem consistent_19_53 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 53 t n ∧ Base256 Fam t n tbl_19_53 :=
  ⟨_, _, _, twist_model 53 1 (look tbl_19_53), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (43, 37)` -/
def tbl_43_37 : Nat → Nat × Nat × Nat
  | 0 => (4699, 0, 1)
  | 1 => (851, 0, 1)
  | 2 => (407, 1, 0)
  | 3 => (6919, 1, 0)
  | 4 => (7844, 0, 1)
  | 5 => (1924, 0, 1)
  | 6 => (148, 1, 0)
  | _ => (2516, 1, 0)

theorem table_43_37 : Table 37 1 tbl_43_37 := by
  unfold Table
  decide +kernel

/-- (256) at `(43, 37)` in its Cassels–Tate form: `t + n ≡ t(-148)`, the bit at the twist by `q` itself -/
theorem law256_43_37 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 37 t n)
    (hB : Base256 Fam t n tbl_43_37) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 148 := by
  rw [show t 148 = 1 from (hB 6 (by decide)).2.1]
  exact step7 hT hB table_43_37 hm

theorem consistent_43_37 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 37 t n ∧ Base256 Fam t n tbl_43_37 :=
  ⟨_, _, _, twist_model 37 1 (look tbl_43_37), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (43, 71)` -/
def tbl_43_71 : Nat → Nat × Nat × Nat
  | 0 => (923, 0, 0)
  | 1 => (7171, 0, 0)
  | 2 => (1207, 0, 0)
  | 3 => (71, 0, 0)
  | 4 => (6532, 0, 0)
  | 5 => (29252, 0, 0)
  | 6 => (3124, 1, 1)
  | _ => (23572, 1, 1)

theorem table_43_71 : Table 71 0 tbl_43_71 := by
  unfold Table
  decide +kernel

/-- (256) at `(43, 71)` in its Cassels–Tate form: `t + n ≡ t(-71)`, the bit at the twist by `q` itself -/
theorem law256_43_71 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 71 t n)
    (hB : Base256 Fam t n tbl_43_71) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 71 := by
  rw [show t 71 = 0 from (hB 3 (by decide)).2.1]
  exact step7 hT hB table_43_71 hm

theorem consistent_43_71 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 71 t n ∧ Base256 Fam t n tbl_43_71 :=
  ⟨_, _, _, twist_model 71 0 (look tbl_43_71), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (67, 41)` -/
def tbl_67_41 : Nat → Nat × Nat × Nat
  | 0 => (2419, 0, 0)
  | 1 => (779, 0, 0)
  | 2 => (943, 1, 1)
  | 3 => (1927, 0, 0)
  | 4 => (164, 0, 0)
  | 5 => (2788, 1, 1)
  | 6 => (6068, 1, 1)
  | _ => (4756, 1, 1)

theorem table_67_41 : Table 41 0 tbl_67_41 := by
  unfold Table
  decide +kernel

/-- (256) at `(67, 41)` in its Cassels–Tate form: `t + n ≡ t(-164)`, the bit at the twist by `q` itself -/
theorem law256_67_41 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 41 t n)
    (hB : Base256 Fam t n tbl_67_41) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 164 := by
  rw [show t 164 = 0 from (hB 4 (by decide)).2.1]
  exact step7 hT hB table_67_41 hm

theorem consistent_67_41 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 41 t n ∧ Base256 Fam t n tbl_67_41 :=
  ⟨_, _, _, twist_model 41 0 (look tbl_67_41), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (67, 79)` -/
def tbl_67_79 : Nat → Nat × Nat × Nat
  | 0 => (2291, 0, 0)
  | 1 => (14299, 0, 0)
  | 2 => (1343, 0, 0)
  | 3 => (79, 0, 0)
  | 4 => (14852, 0, 0)
  | 5 => (7268, 1, 1)
  | 6 => (18644, 1, 1)
  | _ => (6004, 0, 0)

theorem table_67_79 : Table 79 0 tbl_67_79 := by
  unfold Table
  decide +kernel

/-- (256) at `(67, 79)` in its Cassels–Tate form: `t + n ≡ t(-79)`, the bit at the twist by `q` itself -/
theorem law256_67_79 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 79 t n)
    (hB : Base256 Fam t n tbl_67_79) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 79 := by
  rw [show t 79 = 0 from (hB 3 (by decide)).2.1]
  exact step7 hT hB table_67_79 hm

theorem consistent_67_79 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 79 t n ∧ Base256 Fam t n tbl_67_79 :=
  ⟨_, _, _, twist_model 79 0 (look tbl_67_79), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (163, 11)` -/
def tbl_163_11 : Nat → Nat × Nat × Nat
  | 0 => (451, 0, 0)
  | 1 => (11, 0, 0)
  | 2 => (671, 1, 1)
  | 3 => (583, 1, 1)
  | 4 => (1892, 0, 0)
  | 5 => (11044, 1, 1)
  | 6 => (6644, 1, 1)
  | _ => (2068, 0, 0)

theorem table_163_11 : Table 11 0 tbl_163_11 := by
  unfold Table
  decide +kernel

/-- (256) at `(163, 11)` in its Cassels–Tate form: `t + n ≡ t(-11)`, the bit at the twist by `q` itself -/
theorem law256_163_11 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 11 t n)
    (hB : Base256 Fam t n tbl_163_11) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 11 := by
  rw [show t 11 = 0 from (hB 1 (by decide)).2.1]
  exact step7 hT hB table_163_11 hm

theorem consistent_163_11 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 11 t n ∧ Base256 Fam t n tbl_163_11 :=
  ⟨_, _, _, twist_model 11 0 (look tbl_163_11), by unfold Base256; decide +kernel⟩

/-- the base cases at `(d, q) = (163, 23)` -/
def tbl_163_23 : Nat → Nat × Nat × Nat
  | 0 => (1219, 1, 0)
  | 1 => (3979, 0, 1)
  | 2 => (2231, 1, 0)
  | 3 => (23, 1, 0)
  | 4 => (33764, 1, 0)
  | 5 => (4324, 1, 0)
  | 6 => (3956, 0, 1)
  | _ => (12052, 1, 0)

theorem table_163_23 : Table 23 1 tbl_163_23 := by
  unfold Table
  decide +kernel

/-- (256) at `(163, 23)` in its Cassels–Tate form: `t + n ≡ t(-23)`, the bit at the twist by `q` itself -/
theorem law256_163_23 {Fam : Nat → Prop} {t n : Nat → Nat} (hT : Twist256 Fam 23 t n)
    (hB : Base256 Fam t n tbl_163_23) {m : Nat} (hm : Fam m) : (t m + n m) % 2 = t 23 := by
  rw [show t 23 = 1 from (hB 3 (by decide)).2.1]
  exact step7 hT hB table_163_23 hm

theorem consistent_163_23 : ∃ Fam : Nat → Prop, ∃ t n : Nat → Nat, Twist256 Fam 23 t n ∧ Base256 Fam t n tbl_163_23 :=
  ⟨_, _, _, twist_model 23 1 (look tbl_163_23), by unfold Base256; decide +kernel⟩

end ThetaLaws.Ternary.Inert256
