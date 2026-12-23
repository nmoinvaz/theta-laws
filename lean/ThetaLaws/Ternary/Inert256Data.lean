import ThetaLaws.Ternary.Inert256K

/-!
# Law (256): the 48 pairs, from three base cases and `b₃`

`inert-256.md`, Steps 7 and 8. One table of eight base cases `(m, t, n)` of an admissible `α` for each pair
`(d, q)`, with `m` the least member of the class `c = x₁ + 2x₂ + 4x₃`, `t = [s = 2]` from `ellrank` and `n` the
count of primes of `n` at which `α` is a nonsquare. `Table3` checks the classes of the eight, `n = 0` at `m = q*`,
`A = t + n` at the class 0, `b₁, b₂` at the classes `e₁, e₂`, and that these three with `b₃` predict the other five.
Written by `laws/inert_lean_data.py`.
-/

namespace ThetaLaws.Ternary.Inert256Data

open Inert256K

/-- the eight base cases at `(d, q) = (11, 13)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_13 : Nat → Nat × Nat × Nat
  | 0 => (52, 1, 0)
  | 1 => (299, 1, 1)
  | 2 => (3588, 0, 2)
  | 3 => (39, 0, 1)
  | 4 => (4628, 0, 1)
  | 5 => (195, 1, 1)
  | 6 => (260, 0, 0)
  | _ => (767, 1, 0)

theorem table_11_13 : Table3 13 1 1 1 0 tbl_11_13 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 13)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_13 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 13 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_13) (hR : Reps8 Fam 13) (hS : Shift8 Fam 13 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_11_13 hm

theorem consistent_11_13 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 13 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_13 ∧ Reps8 Fam 13 ∧
      Shift8 Fam 13 n n' 1 1 0 :=
  model_of_table table_11_13

/-- the eight base cases at `(d, q) = (11, 19)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_19 : Nat → Nat × Nat × Nat
  | 0 => (19, 0, 0)
  | 1 => (1748, 0, 0)
  | 2 => (95, 1, 1)
  | 3 => (8740, 1, 1)
  | 4 => (1691, 0, 0)
  | 5 => (1140, 0, 2)
  | 6 => (703, 0, 0)
  | _ => (228, 1, 1)

theorem table_11_19 : Table3 19 0 0 0 0 tbl_11_19 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 19)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_19 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 19 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_19) (hR : Reps8 Fam 19) (hS : Shift8 Fam 19 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_11_19 hm

theorem consistent_11_19 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 19 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_19 ∧ Reps8 Fam 19 ∧
      Shift8 Fam 19 n n' 0 0 0 :=
  model_of_table table_11_19

/-- the eight base cases at `(d, q) = (11, 29)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_29 : Nat → Nat × Nat × Nat
  | 0 => (116, 0, 0)
  | 1 => (667, 1, 0)
  | 2 => (580, 1, 0)
  | 3 => (1711, 1, 1)
  | 4 => (10324, 1, 1)
  | 5 => (435, 0, 1)
  | 6 => (4292, 1, 0)
  | _ => (87, 1, 1)

theorem table_11_29 : Table3 29 0 1 1 0 tbl_11_29 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 29)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_29 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 29 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_29) (hR : Reps8 Fam 29) (hS : Shift8 Fam 29 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_11_29 hm

theorem consistent_11_29 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 29 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_29 ∧ Reps8 Fam 29 ∧
      Shift8 Fam 29 n n' 1 1 0 :=
  model_of_table table_11_29

/-- the eight base cases at `(d, q) = (11, 41)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_41 : Nat → Nat × Nat × Nat
  | 0 => (164, 1, 0)
  | 1 => (943, 1, 0)
  | 2 => (820, 0, 1)
  | 3 => (2419, 1, 0)
  | 4 => (14596, 0, 1)
  | 5 => (615, 0, 1)
  | 6 => (11316, 1, 0)
  | _ => (123, 1, 0)

theorem table_11_41 : Table3 41 1 0 0 0 tbl_11_41 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 41)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_41 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 41 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_41) (hR : Reps8 Fam 41) (hS : Shift8 Fam 41 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_11_41 hm

theorem consistent_11_41 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 41 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_41 ∧ Reps8 Fam 41 ∧
      Shift8 Fam 41 n n' 0 0 0 :=
  model_of_table table_11_41

/-- the eight base cases at `(d, q) = (11, 61)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_61 : Nat → Nat × Nat × Nat
  | 0 => (244, 1, 0)
  | 1 => (915, 0, 0)
  | 2 => (1220, 1, 0)
  | 3 => (183, 0, 0)
  | 4 => (21716, 0, 1)
  | 5 => (1403, 0, 0)
  | 6 => (9028, 0, 1)
  | _ => (3599, 1, 1)

theorem table_11_61 : Table3 61 1 1 0 0 tbl_11_61 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 61)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_61 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 61 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_61) (hR : Reps8 Fam 61) (hS : Shift8 Fam 61 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_11_61 hm

theorem consistent_11_61 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 61 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_61 ∧ Reps8 Fam 61 ∧
      Shift8 Fam 61 n n' 1 0 0 :=
  model_of_table table_11_61

/-- the eight base cases at `(d, q) = (11, 73)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_73 : Nat → Nat × Nat × Nat
  | 0 => (292, 1, 0)
  | 1 => (1679, 1, 1)
  | 2 => (10804, 0, 0)
  | 3 => (219, 1, 0)
  | 4 => (32996, 1, 0)
  | 5 => (1095, 1, 1)
  | 6 => (1460, 1, 1)
  | _ => (4307, 1, 0)

theorem table_11_73 : Table3 73 1 1 1 0 tbl_11_73 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 73)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_73 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 73 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_73) (hR : Reps8 Fam 73) (hS : Shift8 Fam 73 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_11_73 hm

theorem consistent_11_73 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 73 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_73 ∧ Reps8 Fam 73 ∧
      Shift8 Fam 73 n n' 1 1 0 :=
  model_of_table table_11_73

/-- the eight base cases at `(d, q) = (11, 127)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_127 : Nat → Nat × Nat × Nat
  | 0 => (127, 1, 0)
  | 1 => (7620, 0, 0)
  | 2 => (4699, 1, 0)
  | 3 => (58420, 0, 0)
  | 4 => (11303, 0, 1)
  | 5 => (11684, 0, 0)
  | 6 => (635, 1, 0)
  | _ => (1524, 0, 0)

theorem table_11_127 : Table3 127 1 1 0 0 tbl_11_127 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 127)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_127 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 127 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_127) (hR : Reps8 Fam 127) (hS : Shift8 Fam 127 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_11_127 hm

theorem consistent_11_127 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 127 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_127 ∧ Reps8 Fam 127 ∧
      Shift8 Fam 127 n n' 1 0 0 :=
  model_of_table table_11_127

/-- the eight base cases at `(d, q) = (11, 167)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_167 : Nat → Nat × Nat × Nat
  | 0 => (167, 0, 0)
  | 1 => (20708, 1, 0)
  | 2 => (15531, 1, 1)
  | 3 => (2004, 0, 1)
  | 4 => (18871, 0, 0)
  | 5 => (10020, 1, 2)
  | 6 => (835, 1, 1)
  | _ => (39412, 0, 1)

theorem table_11_167 : Table3 167 0 1 0 0 tbl_11_167 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 167)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_167 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 167 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_167) (hR : Reps8 Fam 167) (hS : Shift8 Fam 167 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_11_167 hm

theorem consistent_11_167 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 167 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_167 ∧ Reps8 Fam 167 ∧
      Shift8 Fam 167 n n' 1 0 0 :=
  model_of_table table_11_167

/-- the eight base cases at `(d, q) = (11, 193)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_11_193 : Nat → Nat × Nat × Nat
  | 0 => (772, 0, 0)
  | 1 => (4439, 1, 0)
  | 2 => (53268, 0, 0)
  | 3 => (579, 1, 0)
  | 4 => (68708, 1, 1)
  | 5 => (2895, 0, 1)
  | 6 => (3860, 1, 1)
  | _ => (22195, 0, 1)

theorem table_11_193 : Table3 193 0 1 0 0 tbl_11_193 := by
  unfold Table3
  decide +kernel

/-- (256) at `(11, 193)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_11_193 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 193 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_11_193) (hR : Reps8 Fam 193) (hS : Shift8 Fam 193 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_11_193 hm

theorem consistent_11_193 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 193 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_11_193 ∧ Reps8 Fam 193 ∧
      Shift8 Fam 193 n n' 1 0 0 :=
  model_of_table table_11_193

/-- the eight base cases at `(d, q) = (19, 13)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_13 : Nat → Nat × Nat × Nat
  | 0 => (52, 1, 0)
  | 1 => (715, 0, 0)
  | 2 => (3172, 0, 1)
  | 3 => (455, 1, 1)
  | 4 => (3796, 0, 1)
  | 5 => (91, 1, 1)
  | 6 => (260, 1, 0)
  | _ => (143, 0, 0)

theorem table_19_13 : Table3 13 1 1 0 0 tbl_19_13 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 13)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_13 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 13 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_13) (hR : Reps8 Fam 13) (hS : Shift8 Fam 13 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_19_13 hm

theorem consistent_19_13 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 13 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_13 ∧ Reps8 Fam 13 ∧
      Shift8 Fam 13 n n' 1 0 0 :=
  model_of_table table_19_13

/-- the eight base cases at `(d, q) = (19, 31)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_31 : Nat → Nat × Nat × Nat
  | 0 => (31, 1, 0)
  | 1 => (868, 0, 0)
  | 2 => (155, 0, 1)
  | 3 => (4340, 1, 1)
  | 4 => (527, 1, 0)
  | 5 => (6820, 0, 2)
  | 6 => (1891, 0, 1)
  | _ => (1364, 1, 1)

theorem table_19_31 : Table3 31 1 1 0 0 tbl_19_31 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 31)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_31 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 31 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_31) (hR : Reps8 Fam 31) (hS : Shift8 Fam 31 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_19_31 hm

theorem consistent_19_31 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 31 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_31 ∧ Reps8 Fam 31 ∧
      Shift8 Fam 31 n n' 1 0 0 :=
  model_of_table table_19_31

/-- the eight base cases at `(d, q) = (19, 53)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_53 : Nat → Nat × Nat × Nat
  | 0 => (212, 1, 0)
  | 1 => (371, 1, 0)
  | 2 => (16324, 1, 0)
  | 3 => (583, 1, 0)
  | 4 => (15476, 0, 1)
  | 5 => (2915, 1, 0)
  | 6 => (1060, 1, 0)
  | _ => (1855, 1, 0)

theorem table_19_53 : Table3 53 1 0 0 0 tbl_19_53 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 53)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_53 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 53 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_53) (hR : Reps8 Fam 53) (hS : Shift8 Fam 53 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_19_53 hm

theorem consistent_19_53 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 53 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_53 ∧ Reps8 Fam 53 ∧
      Shift8 Fam 53 n n' 0 0 0 :=
  model_of_table table_19_53

/-- the eight base cases at `(d, q) = (19, 67)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_67 : Nat → Nat × Nat × Nat
  | 0 => (67, 0, 0)
  | 1 => (12596, 1, 0)
  | 2 => (5159, 0, 0)
  | 3 => (9380, 1, 0)
  | 4 => (9179, 1, 1)
  | 5 => (1876, 1, 0)
  | 6 => (335, 0, 0)
  | _ => (2948, 1, 0)

theorem table_19_67 : Table3 67 0 1 0 0 tbl_19_67 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 67)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_67 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 67 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_67) (hR : Reps8 Fam 67) (hS : Shift8 Fam 67 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_19_67 hm

theorem consistent_19_67 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 67 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_67 ∧ Reps8 Fam 67 ∧
      Shift8 Fam 67 n n' 1 0 0 :=
  model_of_table table_19_67

/-- the eight base cases at `(d, q) = (19, 79)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_79 : Nat → Nat × Nat × Nat
  | 0 => (79, 0, 0)
  | 1 => (17380, 1, 2)
  | 2 => (395, 1, 1)
  | 3 => (3476, 0, 1)
  | 4 => (1343, 0, 0)
  | 5 => (2212, 1, 0)
  | 6 => (4819, 1, 1)
  | _ => (11060, 0, 1)

theorem table_19_79 : Table3 79 0 1 0 0 tbl_19_79 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 79)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_79 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 79 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_79) (hR : Reps8 Fam 79) (hS : Shift8 Fam 79 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_19_79 hm

theorem consistent_19_79 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 79 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_79 ∧ Reps8 Fam 79 ∧
      Shift8 Fam 79 n n' 1 0 0 :=
  model_of_table table_19_79

/-- the eight base cases at `(d, q) = (19, 89)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_89 : Nat → Nat × Nat × Nat
  | 0 => (356, 1, 0)
  | 1 => (4183, 0, 1)
  | 2 => (1780, 0, 1)
  | 3 => (979, 0, 1)
  | 4 => (48772, 0, 1)
  | 5 => (623, 0, 1)
  | 6 => (21716, 0, 1)
  | _ => (3115, 1, 2)

theorem table_19_89 : Table3 89 1 0 0 0 tbl_19_89 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 89)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_89 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 89 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_89) (hR : Reps8 Fam 89) (hS : Shift8 Fam 89 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_19_89 hm

theorem consistent_19_89 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 89 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_89 ∧ Reps8 Fam 89 ∧
      Shift8 Fam 89 n n' 0 0 0 :=
  model_of_table table_19_89

/-- the eight base cases at `(d, q) = (19, 97)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_97 : Nat → Nat × Nat × Nat
  | 0 => (388, 0, 0)
  | 1 => (4559, 0, 1)
  | 2 => (23668, 0, 0)
  | 3 => (1067, 1, 0)
  | 4 => (6596, 0, 0)
  | 5 => (679, 0, 1)
  | 6 => (1940, 1, 1)
  | _ => (12707, 1, 0)

theorem table_19_97 : Table3 97 0 1 0 0 tbl_19_97 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 97)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_97 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 97 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_97) (hR : Reps8 Fam 97) (hS : Shift8 Fam 97 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_19_97 hm

theorem consistent_19_97 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 97 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_97 ∧ Reps8 Fam 97 ∧
      Shift8 Fam 97 n n' 1 0 0 :=
  model_of_table table_19_97

/-- the eight base cases at `(d, q) = (19, 109)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_109 : Nat → Nat × Nat × Nat
  | 0 => (436, 0, 0)
  | 1 => (763, 1, 0)
  | 2 => (2180, 0, 0)
  | 3 => (3815, 1, 0)
  | 4 => (7412, 1, 1)
  | 5 => (5123, 0, 1)
  | 6 => (33572, 0, 0)
  | _ => (1199, 1, 0)

theorem table_19_109 : Table3 109 0 1 0 0 tbl_19_109 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 109)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_109 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 109 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_109) (hR : Reps8 Fam 109) (hS : Shift8 Fam 109 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_19_109 hm

theorem consistent_19_109 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 109 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_109 ∧ Reps8 Fam 109 ∧
      Shift8 Fam 109 n n' 1 0 0 :=
  model_of_table table_19_109

/-- the eight base cases at `(d, q) = (19, 193)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_19_193 : Nat → Nat × Nat × Nat
  | 0 => (772, 0, 0)
  | 1 => (1351, 1, 1)
  | 2 => (65620, 0, 0)
  | 3 => (8299, 0, 0)
  | 4 => (13124, 0, 0)
  | 5 => (9071, 1, 1)
  | 6 => (3860, 0, 0)
  | _ => (2123, 0, 0)

theorem table_19_193 : Table3 193 0 0 0 0 tbl_19_193 := by
  unfold Table3
  decide +kernel

/-- (256) at `(19, 193)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_19_193 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 193 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_19_193) (hR : Reps8 Fam 193) (hS : Shift8 Fam 193 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_19_193 hm

theorem consistent_19_193 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 193 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_19_193 ∧ Reps8 Fam 193 ∧
      Shift8 Fam 193 n n' 0 0 0 :=
  model_of_table table_19_193

/-- the eight base cases at `(d, q) = (43, 19)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_19 : Nat → Nat × Nat × Nat
  | 0 => (19, 1, 0)
  | 1 => (1748, 0, 0)
  | 2 => (1919, 1, 0)
  | 3 => (836, 0, 0)
  | 4 => (779, 0, 1)
  | 5 => (2356, 1, 1)
  | 6 => (247, 0, 1)
  | _ => (5092, 1, 1)

theorem table_43_19 : Table3 19 1 1 0 0 tbl_43_19 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 19)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_19 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 19 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_19) (hR : Reps8 Fam 19) (hS : Shift8 Fam 19 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_19 hm

theorem consistent_43_19 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 19 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_19 ∧ Reps8 Fam 19 ∧
      Shift8 Fam 19 n n' 1 0 0 :=
  model_of_table table_43_19

/-- the eight base cases at `(d, q) = (43, 37)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_37 : Nat → Nat × Nat × Nat
  | 0 => (148, 1, 0)
  | 1 => (4699, 0, 0)
  | 2 => (7844, 0, 1)
  | 3 => (407, 1, 1)
  | 4 => (2516, 1, 0)
  | 5 => (851, 0, 0)
  | 6 => (1924, 0, 1)
  | _ => (6919, 1, 1)

theorem table_43_37 : Table3 37 1 1 0 0 tbl_43_37 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 37)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_37 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 37 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_37) (hR : Reps8 Fam 37) (hS : Shift8 Fam 37 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_37 hm

theorem consistent_43_37 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 37 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_37 ∧ Reps8 Fam 37 ∧
      Shift8 Fam 37 n n' 1 0 0 :=
  model_of_table table_43_37

/-- the eight base cases at `(d, q) = (43, 71)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_71 : Nat → Nat × Nat × Nat
  | 0 => (71, 0, 0)
  | 1 => (29252, 0, 1)
  | 2 => (7171, 0, 0)
  | 3 => (23572, 1, 0)
  | 4 => (1207, 0, 0)
  | 5 => (6532, 0, 1)
  | 6 => (923, 0, 0)
  | _ => (3124, 1, 0)

theorem table_43_71 : Table3 71 0 1 0 0 tbl_43_71 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 71)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_71 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 71 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_71) (hR : Reps8 Fam 71) (hS : Shift8 Fam 71 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_43_71 hm

theorem consistent_43_71 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 71 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_71 ∧ Reps8 Fam 71 ∧
      Shift8 Fam 71 n n' 1 0 0 :=
  model_of_table table_43_71

/-- the eight base cases at `(d, q) = (43, 113)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_113 : Nat → Nat × Nat × Nat
  | 0 => (452, 1, 0)
  | 1 => (3503, 0, 0)
  | 2 => (5876, 1, 1)
  | 3 => (1243, 0, 1)
  | 4 => (7684, 0, 1)
  | 5 => (2599, 0, 0)
  | 6 => (45652, 0, 0)
  | _ => (7571, 0, 1)

theorem table_43_113 : Table3 113 1 1 1 0 tbl_43_113 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 113)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_113 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 113 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_113) (hR : Reps8 Fam 113) (hS : Shift8 Fam 113 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_113 hm

theorem consistent_43_113 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 113 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_113 ∧ Reps8 Fam 113 ∧
      Shift8 Fam 113 n n' 1 1 0 :=
  model_of_table table_43_113

/-- the eight base cases at `(d, q) = (43, 131)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_131 : Nat → Nat × Nat × Nat
  | 0 => (131, 1, 0)
  | 1 => (74932, 0, 1)
  | 2 => (1703, 0, 0)
  | 3 => (5764, 1, 1)
  | 4 => (2227, 1, 0)
  | 5 => (12052, 0, 1)
  | 6 => (28951, 0, 0)
  | _ => (35108, 0, 0)

theorem table_43_131 : Table3 131 1 0 1 0 tbl_43_131 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 131)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_131 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 131 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_131) (hR : Reps8 Fam 131) (hS : Shift8 Fam 131 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_131 hm

theorem consistent_43_131 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 131 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_131 ∧ Reps8 Fam 131 ∧
      Shift8 Fam 131 n n' 0 1 0 :=
  model_of_table table_43_131

/-- the eight base cases at `(d, q) = (43, 137)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_137 : Nat → Nat × Nat × Nat
  | 0 => (548, 1, 0)
  | 1 => (14111, 0, 0)
  | 2 => (55348, 1, 1)
  | 3 => (1507, 1, 0)
  | 4 => (22468, 1, 0)
  | 5 => (3151, 0, 0)
  | 6 => (7124, 1, 1)
  | _ => (9179, 0, 1)

theorem table_43_137 : Table3 137 1 1 1 0 tbl_43_137 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 137)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_137 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 137 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_137) (hR : Reps8 Fam 137) (hS : Shift8 Fam 137 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_137 hm

theorem consistent_43_137 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 137 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_137 ∧ Reps8 Fam 137 ∧
      Shift8 Fam 137 n n' 1 1 0 :=
  model_of_table table_43_137

/-- the eight base cases at `(d, q) = (43, 149)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_149 : Nat → Nat × Nat × Nat
  | 0 => (596, 1, 0)
  | 1 => (4619, 1, 1)
  | 2 => (31588, 0, 0)
  | 3 => (9983, 0, 1)
  | 4 => (24436, 0, 1)
  | 5 => (3427, 1, 1)
  | 6 => (7748, 0, 0)
  | _ => (1639, 1, 0)

theorem table_43_149 : Table3 149 1 1 1 0 tbl_43_149 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 149)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_149 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 149 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_149) (hR : Reps8 Fam 149) (hS : Shift8 Fam 149 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_149 hm

theorem consistent_43_149 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 149 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_149 ∧ Reps8 Fam 149 ∧
      Shift8 Fam 149 n n' 1 1 0 :=
  model_of_table table_43_149

/-- the eight base cases at `(d, q) = (43, 157)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_157 : Nat → Nat × Nat × Nat
  | 0 => (628, 1, 0)
  | 1 => (4867, 1, 1)
  | 2 => (8164, 1, 1)
  | 3 => (1727, 1, 0)
  | 4 => (25748, 1, 0)
  | 5 => (3611, 0, 0)
  | 6 => (33284, 1, 1)
  | _ => (13031, 1, 0)

theorem table_43_157 : Table3 157 1 1 1 0 tbl_43_157 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 157)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_157 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 157 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_157) (hR : Reps8 Fam 157) (hS : Shift8 Fam 157 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_157 hm

theorem consistent_43_157 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 157 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_157 ∧ Reps8 Fam 157 ∧
      Shift8 Fam 157 n n' 1 1 0 :=
  model_of_table table_43_157

/-- the eight base cases at `(d, q) = (43, 191)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_191 : Nat → Nat × Nat × Nat
  | 0 => (191, 1, 0)
  | 1 => (17572, 1, 0)
  | 2 => (2483, 0, 1)
  | 3 => (51188, 1, 0)
  | 4 => (7831, 0, 1)
  | 5 => (23684, 1, 0)
  | 6 => (10123, 0, 1)
  | _ => (8404, 1, 0)

theorem table_43_191 : Table3 191 1 0 0 0 tbl_43_191 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 191)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_191 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 191 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_191) (hR : Reps8 Fam 191) (hS : Shift8 Fam 191 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_43_191 hm

theorem consistent_43_191 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 191 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_191 ∧ Reps8 Fam 191 ∧
      Shift8 Fam 191 n n' 0 0 0 :=
  model_of_table table_43_191

/-- the eight base cases at `(d, q) = (43, 199)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_43_199 : Nat → Nat × Nat × Nat
  | 0 => (199, 0, 0)
  | 1 => (18308, 0, 0)
  | 2 => (2587, 1, 0)
  | 3 => (110644, 1, 0)
  | 4 => (3383, 0, 0)
  | 5 => (101092, 1, 1)
  | 6 => (20099, 1, 0)
  | _ => (8756, 1, 0)

theorem table_43_199 : Table3 199 0 0 1 0 tbl_43_199 := by
  unfold Table3
  decide +kernel

/-- (256) at `(43, 199)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_43_199 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 199 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_43_199) (hR : Reps8 Fam 199) (hS : Shift8 Fam 199 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_43_199 hm

theorem consistent_43_199 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 199 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_43_199 ∧ Reps8 Fam 199 ∧
      Shift8 Fam 199 n n' 0 1 0 :=
  model_of_table table_43_199

/-- the eight base cases at `(d, q) = (67, 11)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_67_11 : Nat → Nat × Nat × Nat
  | 0 => (11, 1, 0)
  | 1 => (1012, 0, 1)
  | 2 => (407, 0, 1)
  | 3 => (2596, 1, 0)
  | 4 => (187, 1, 0)
  | 5 => (5588, 1, 0)
  | 6 => (319, 0, 1)
  | _ => (836, 1, 0)

theorem table_67_11 : Table3 11 1 0 0 0 tbl_67_11 := by
  unfold Table3
  decide +kernel

/-- (256) at `(67, 11)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_67_11 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 11 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_67_11) (hR : Reps8 Fam 11) (hS : Shift8 Fam 11 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_67_11 hm

theorem consistent_67_11 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 11 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_67_11 ∧ Reps8 Fam 11 ∧
      Shift8 Fam 11 n n' 0 0 0 :=
  model_of_table table_67_11

/-- the eight base cases at `(d, q) = (67, 41)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_67_41 : Nat → Nat × Nat × Nat
  | 0 => (164, 0, 0)
  | 1 => (943, 1, 0)
  | 2 => (6068, 1, 1)
  | 3 => (2419, 0, 1)
  | 4 => (2788, 1, 1)
  | 5 => (1927, 0, 1)
  | 6 => (4756, 1, 1)
  | _ => (779, 0, 1)

theorem table_67_41 : Table3 41 0 1 0 0 tbl_67_41 := by
  unfold Table3
  decide +kernel

/-- (256) at `(67, 41)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_67_41 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 41 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_67_41) (hR : Reps8 Fam 41) (hS : Shift8 Fam 41 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_67_41 hm

theorem consistent_67_41 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 41 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_67_41 ∧ Reps8 Fam 41 ∧
      Shift8 Fam 41 n n' 1 0 0 :=
  model_of_table table_67_41

/-- the eight base cases at `(d, q) = (67, 79)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_67_79 : Nat → Nat × Nat × Nat
  | 0 => (79, 0, 0)
  | 1 => (7268, 1, 0)
  | 2 => (14299, 0, 0)
  | 3 => (6004, 0, 1)
  | 4 => (1343, 0, 0)
  | 5 => (14852, 0, 1)
  | 6 => (2291, 0, 0)
  | _ => (18644, 1, 0)

theorem table_67_79 : Table3 79 0 1 0 0 tbl_67_79 := by
  unfold Table3
  decide +kernel

/-- (256) at `(67, 79)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_67_79 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 79 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_67_79) (hR : Reps8 Fam 79) (hS : Shift8 Fam 79 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_67_79 hm

theorem consistent_67_79 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 79 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_67_79 ∧ Reps8 Fam 79 ∧
      Shift8 Fam 79 n n' 1 0 0 :=
  model_of_table table_67_79

/-- the eight base cases at `(d, q) = (67, 97)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_67_97 : Nat → Nat × Nat × Nat
  | 0 => (388, 0, 0)
  | 1 => (4559, 0, 0)
  | 2 => (154036, 1, 0)
  | 3 => (15811, 1, 0)
  | 4 => (6596, 0, 0)
  | 5 => (2231, 1, 1)
  | 6 => (11252, 0, 1)
  | _ => (1843, 1, 0)

theorem table_67_97 : Table3 97 0 0 1 0 tbl_67_97 := by
  unfold Table3
  decide +kernel

/-- (256) at `(67, 97)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_67_97 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 97 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_67_97) (hR : Reps8 Fam 97) (hS : Shift8 Fam 97 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_67_97 hm

theorem consistent_67_97 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 97 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_67_97 ∧ Reps8 Fam 97 ∧
      Shift8 Fam 97 n n' 0 1 0 :=
  model_of_table table_67_97

/-- the eight base cases at `(d, q) = (67, 113)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_67_113 : Nat → Nat × Nat × Nat
  | 0 => (452, 1, 0)
  | 1 => (14351, 0, 1)
  | 2 => (67348, 1, 1)
  | 3 => (18419, 1, 1)
  | 4 => (7684, 1, 0)
  | 5 => (2599, 1, 0)
  | 6 => (13108, 0, 0)
  | _ => (2147, 0, 0)

theorem table_67_113 : Table3 113 1 0 1 0 tbl_67_113 := by
  unfold Table3
  decide +kernel

/-- (256) at `(67, 113)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_67_113 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 113 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_67_113) (hR : Reps8 Fam 113) (hS : Shift8 Fam 113 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_67_113 hm

theorem consistent_67_113 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 113 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_67_113 ∧ Reps8 Fam 113 ∧
      Shift8 Fam 113 n n' 0 1 0 :=
  model_of_table table_67_113

/-- the eight base cases at `(d, q) = (67, 137)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_67_137 : Nat → Nat × Nat × Nat
  | 0 => (548, 1, 0)
  | 1 => (20687, 0, 1)
  | 2 => (20276, 1, 0)
  | 3 => (2603, 0, 1)
  | 4 => (48772, 0, 1)
  | 5 => (3151, 0, 1)
  | 6 => (15892, 0, 1)
  | _ => (22331, 1, 0)

theorem table_67_137 : Table3 137 1 0 0 0 tbl_67_137 := by
  unfold Table3
  decide +kernel

/-- (256) at `(67, 137)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_67_137 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 137 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_67_137) (hR : Reps8 Fam 137) (hS : Shift8 Fam 137 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_67_137 hm

theorem consistent_67_137 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 137 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_67_137 ∧ Reps8 Fam 137 ∧
      Shift8 Fam 137 n n' 0 0 0 :=
  model_of_table table_67_137

/-- the eight base cases at `(d, q) = (67, 179)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_67_179 : Nat → Nat × Nat × Nat
  | 0 => (179, 1, 0)
  | 1 => (33652, 1, 0)
  | 2 => (5191, 0, 0)
  | 3 => (13604, 1, 1)
  | 4 => (13067, 1, 0)
  | 5 => (16468, 1, 0)
  | 6 => (6623, 1, 1)
  | _ => (116708, 1, 1)

theorem table_67_179 : Table3 179 1 0 1 0 tbl_67_179 := by
  unfold Table3
  decide +kernel

/-- (256) at `(67, 179)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_67_179 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 179 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_67_179) (hR : Reps8 Fam 179) (hS : Shift8 Fam 179 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_67_179 hm

theorem consistent_67_179 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 179 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_67_179 ∧ Reps8 Fam 179 ∧
      Shift8 Fam 179 n n' 0 1 0 :=
  model_of_table table_67_179

/-- the eight base cases at `(d, q) = (163, 5)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_5 : Nat → Nat × Nat × Nat
  | 0 => (20, 0, 0)
  | 1 => (355, 0, 1)
  | 2 => (1220, 1, 0)
  | 3 => (655, 0, 0)
  | 4 => (1940, 0, 0)
  | 5 => (235, 1, 0)
  | 6 => (1060, 0, 1)
  | _ => (215, 1, 1)

theorem table_163_5 : Table3 5 0 1 1 0 tbl_163_5 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 5)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_5 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 5 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_5) (hR : Reps8 Fam 5) (hS : Shift8 Fam 5 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_163_5 hm

theorem consistent_163_5 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 5 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_5 ∧ Reps8 Fam 5 ∧
      Shift8 Fam 5 n n' 1 1 0 :=
  model_of_table table_163_5

/-- the eight base cases at `(d, q) = (163, 11)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_11 : Nat → Nat × Nat × Nat
  | 0 => (11, 0, 0)
  | 1 => (2068, 0, 1)
  | 2 => (583, 1, 1)
  | 3 => (11044, 1, 0)
  | 4 => (451, 0, 0)
  | 5 => (6644, 1, 0)
  | 6 => (671, 1, 1)
  | _ => (1892, 0, 1)

theorem table_163_11 : Table3 11 0 1 0 0 tbl_163_11 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 11)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_11 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 11 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_11) (hR : Reps8 Fam 11) (hS : Shift8 Fam 11 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_163_11 hm

theorem consistent_163_11 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 11 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_11 ∧ Reps8 Fam 11 ∧
      Shift8 Fam 11 n n' 1 0 0 :=
  model_of_table table_163_11

/-- the eight base cases at `(d, q) = (163, 23)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_23 : Nat → Nat × Nat × Nat
  | 0 => (23, 1, 0)
  | 1 => (4324, 1, 0)
  | 2 => (3979, 0, 0)
  | 3 => (12052, 1, 1)
  | 4 => (2231, 1, 0)
  | 5 => (33764, 1, 0)
  | 6 => (1219, 1, 1)
  | _ => (3956, 0, 0)

theorem table_163_23 : Table3 23 1 0 1 0 tbl_163_23 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 23)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_23 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 23 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_23) (hR : Reps8 Fam 23) (hS : Shift8 Fam 23 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_163_23 hm

theorem consistent_163_23 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 23 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_23 ∧ Reps8 Fam 23 ∧
      Shift8 Fam 23 n n' 0 1 0 :=
  model_of_table table_163_23

/-- the eight base cases at `(d, q) = (163, 67)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_67 : Nat → Nat × Nat × Nat
  | 0 => (67, 1, 0)
  | 1 => (12596, 1, 0)
  | 2 => (11591, 1, 1)
  | 3 => (22244, 1, 1)
  | 4 => (2747, 0, 1)
  | 5 => (98356, 0, 1)
  | 6 => (3551, 0, 0)
  | _ => (11524, 0, 0)

theorem table_163_67 : Table3 67 1 0 1 0 tbl_163_67 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 67)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_67 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 67 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_67) (hR : Reps8 Fam 67) (hS : Shift8 Fam 67 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_163_67 hm

theorem consistent_163_67 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 67 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_67 ∧ Reps8 Fam 67 ∧
      Shift8 Fam 67 n n' 0 1 0 :=
  model_of_table table_163_67

/-- the eight base cases at `(d, q) = (163, 79)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_79 : Nat → Nat × Nat × Nat
  | 0 => (79, 0, 0)
  | 1 => (47716, 0, 1)
  | 2 => (31363, 0, 1)
  | 3 => (26228, 1, 1)
  | 4 => (3239, 0, 0)
  | 5 => (14852, 0, 1)
  | 6 => (4187, 0, 1)
  | _ => (13588, 1, 1)

theorem table_163_79 : Table3 79 0 1 1 0 tbl_163_79 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 79)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_79 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 79 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_79) (hR : Reps8 Fam 79) (hS : Shift8 Fam 79 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_163_79 hm

theorem consistent_163_79 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 79 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_79 ∧ Reps8 Fam 79 ∧
      Shift8 Fam 79 n n' 1 1 0 :=
  model_of_table table_163_79

/-- the eight base cases at `(d, q) = (163, 89)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_89 : Nat → Nat × Nat × Nat
  | 0 => (356, 1, 0)
  | 1 => (4183, 0, 0)
  | 2 => (18868, 1, 0)
  | 3 => (11659, 1, 1)
  | 4 => (14596, 1, 0)
  | 5 => (13439, 1, 1)
  | 6 => (21716, 0, 1)
  | _ => (3827, 0, 0)

theorem table_163_89 : Table3 89 1 1 0 0 tbl_163_89 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 89)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_89 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 89 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_89) (hR : Reps8 Fam 89) (hS : Shift8 Fam 89 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_163_89 hm

theorem consistent_163_89 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 89 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_89 ∧ Reps8 Fam 89 ∧
      Shift8 Fam 89 n n' 1 0 0 :=
  model_of_table table_163_89

/-- the eight base cases at `(d, q) = (163, 103)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_103 : Nat → Nat × Nat × Nat
  | 0 => (103, 1, 0)
  | 1 => (91876, 0, 1)
  | 2 => (6283, 1, 1)
  | 3 => (34196, 0, 0)
  | 4 => (11639, 0, 1)
  | 5 => (19364, 1, 0)
  | 6 => (5459, 0, 0)
  | _ => (17716, 0, 0)

theorem table_163_103 : Table3 103 1 0 1 0 tbl_163_103 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 103)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_103 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 103 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_103) (hR : Reps8 Fam 103) (hS : Shift8 Fam 103 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_163_103 hm

theorem consistent_163_103 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 103 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_103 ∧ Reps8 Fam 103 ∧
      Shift8 Fam 103 n n' 0 1 0 :=
  model_of_table table_163_103

/-- the eight base cases at `(d, q) = (163, 107)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_107 : Nat → Nat × Nat × Nat
  | 0 => (107, 0, 0)
  | 1 => (20116, 1, 0)
  | 2 => (5671, 0, 1)
  | 3 => (35524, 0, 0)
  | 4 => (10379, 0, 0)
  | 5 => (30388, 0, 1)
  | 6 => (18511, 0, 1)
  | _ => (18404, 1, 1)

theorem table_163_107 : Table3 107 0 1 1 0 tbl_163_107 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 107)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_107 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 107 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_107) (hR : Reps8 Fam 107) (hS : Shift8 Fam 107 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_163_107 hm

theorem consistent_163_107 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 107 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_107 ∧ Reps8 Fam 107 ∧
      Shift8 Fam 107 n n' 1 1 0 :=
  model_of_table table_163_107

/-- the eight base cases at `(d, q) = (163, 127)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_127 : Nat → Nat × Nat × Nat
  | 0 => (127, 1, 0)
  | 1 => (23876, 0, 0)
  | 2 => (7747, 0, 1)
  | 3 => (66548, 0, 0)
  | 4 => (12319, 1, 0)
  | 5 => (76708, 1, 1)
  | 6 => (6731, 0, 1)
  | _ => (21844, 1, 1)

theorem table_163_127 : Table3 127 1 1 0 0 tbl_163_127 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 127)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_127 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 127 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_127) (hR : Reps8 Fam 127) (hS : Shift8 Fam 127 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_163_127 hm

theorem consistent_163_127 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 127 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_127 ∧ Reps8 Fam 127 ∧
      Shift8 Fam 127 n n' 1 0 0 :=
  model_of_table table_163_127

/-- the eight base cases at `(d, q) = (163, 139)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_139 : Nat → Nat × Nat × Nat
  | 0 => (139, 0, 0)
  | 1 => (26132, 0, 0)
  | 2 => (24047, 0, 1)
  | 3 => (46148, 0, 1)
  | 4 => (13483, 1, 1)
  | 5 => (83956, 1, 1)
  | 6 => (7367, 1, 0)
  | _ => (23908, 0, 1)

theorem table_163_139 : Table3 139 0 0 1 0 tbl_163_139 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 139)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_139 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 139 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_139) (hR : Reps8 Fam 139) (hS : Shift8 Fam 139 n n' 0 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_163_139 hm

theorem consistent_163_139 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 139 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_139 ∧ Reps8 Fam 139 ∧
      Shift8 Fam 139 n n' 0 1 0 :=
  model_of_table table_163_139

/-- the eight base cases at `(d, q) = (163, 149)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_149 : Nat → Nat × Nat × Nat
  | 0 => (596, 1, 0)
  | 1 => (7003, 1, 1)
  | 2 => (31588, 0, 1)
  | 3 => (37399, 1, 1)
  | 4 => (24436, 0, 1)
  | 5 => (10579, 0, 0)
  | 6 => (117412, 1, 0)
  | _ => (6407, 1, 1)

theorem table_163_149 : Table3 149 1 1 0 0 tbl_163_149 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 149)` with `κ = 1`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_149 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 149 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_149) (hR : Reps8 Fam 149) (hS : Shift8 Fam 149 n n' 1 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 1 :=
  law_of_three hT hI hB hR hS table_163_149 hm

theorem consistent_163_149 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 149 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_149 ∧ Reps8 Fam 149 ∧
      Shift8 Fam 149 n n' 1 0 0 :=
  model_of_table table_163_149

/-- the eight base cases at `(d, q) = (163, 157)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_157 : Nat → Nat × Nat × Nat
  | 0 => (628, 0, 0)
  | 1 => (7379, 0, 1)
  | 2 => (108644, 0, 1)
  | 3 => (54479, 1, 1)
  | 4 => (25748, 0, 0)
  | 5 => (23707, 1, 0)
  | 6 => (33284, 0, 1)
  | _ => (6751, 1, 1)

theorem table_163_157 : Table3 157 0 1 1 0 tbl_163_157 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 157)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_157 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 157 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_157) (hR : Reps8 Fam 157) (hS : Shift8 Fam 157 n n' 1 1 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_163_157 hm

theorem consistent_163_157 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 157 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_157 ∧ Reps8 Fam 157 ∧
      Shift8 Fam 157 n n' 1 1 0 :=
  model_of_table table_163_157

/-- the eight base cases at `(d, q) = (163, 181)`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_163_181 : Nat → Nat × Nat × Nat
  | 0 => (724, 0, 0)
  | 1 => (40363, 0, 0)
  | 2 => (142628, 1, 1)
  | 3 => (7783, 1, 1)
  | 4 => (29684, 0, 0)
  | 5 => (8507, 1, 1)
  | 6 => (38372, 1, 1)
  | _ => (15023, 0, 0)

theorem table_163_181 : Table3 181 0 0 0 0 tbl_163_181 := by
  unfold Table3
  decide +kernel

/-- (256) at `(163, 181)` with `κ = 0`: the three base cases and `b₃ = 0` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_163_181 {Fam : Nat → Prop} {t n n' : Nat → Nat} {Φ₂ Φq : Nat → Nat → Nat} {a₂ : Nat}
    (hT : Twist8 Fam 181 t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ 0)
    (hB : Base256K Fam t n tbl_163_181) (hR : Reps8 Fam 181) (hS : Shift8 Fam 181 n n' 0 0 0)
    {m : Nat} (hm : Fam m) : (t m + n' m) % 2 = 0 :=
  law_of_three hT hI hB hR hS table_163_181 hm

theorem consistent_163_181 : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam 181 t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ 0 ∧ Base256K Fam t n tbl_163_181 ∧ Reps8 Fam 181 ∧
      Shift8 Fam 181 n n' 0 0 0 :=
  model_of_table table_163_181

end ThetaLaws.Ternary.Inert256Data

#print axioms ThetaLaws.Ternary.Inert256Data.table_11_13
#print axioms ThetaLaws.Ternary.Inert256Data.law256_11_13
#print axioms ThetaLaws.Ternary.Inert256Data.consistent_11_13
#print axioms ThetaLaws.Ternary.Inert256Data.table_163_23
#print axioms ThetaLaws.Ternary.Inert256Data.law256_163_23
#print axioms ThetaLaws.Ternary.Inert256Data.consistent_163_23
