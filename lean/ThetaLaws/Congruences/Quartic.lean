import ThetaLaws.Congruences.QuarticDef
import ThetaLaws.Congruences.QuarticM01
import ThetaLaws.Congruences.QuarticM23
import ThetaLaws.Congruences.QuarticCtl1
import ThetaLaws.Congruences.QuarticCtl2

/-!
# (127): the finite check of Proposition Q at `1 + i`

`proofs/root-numbers-higher.md`, Proposition Q, and `quartic_root.py`. `K = ℚ(i)`, `𝔮 = (1 + i)`, `D = u P` with
`u = i^m (1 + i)^n` and `P` primary. At `𝔮`, `Φ_D = Φ₀ (-D, ·)_𝔮` with `Φ₀(x) = ζ` for units `x ≡ ζ (mod 2 + 2i)`,
`Φ₀^u(1 + i) = ζ₈` and `(·,·)_𝔮` the quartic Hilbert symbol. For every `m, n < 4` and every primary class `P` mod 32
(2,048 triples) the check computes the conductor `a` and the Gauss sum `τ` of `Φ_D` exactly in `ℚ(ζ₅₁₂)`, and shows

`e_𝔮(Φ_D)² = (Φ^u_D(1 + i)^{a+2} τ/|τ|)² = i^m ζ₈^n (u, P)_{𝔮,2} (-1)^{log₂ c + k}`.

As `τ ∈ ℚ(ζ₅₁₂)`, this is `τ = ±√(2^a) ζ₅₁₂^{T/2}` with `T` the exponent of the right side over
`Φ^u_D(1 + i)^{2(a+2)}`, which the check tests coefficient by coefficient. `ℤ[ζ₅₁₂] = ℤ[x]/(x²⁵⁶ + 1)`: the sum of
`ζ^{e}` over the 512 units mod 32 is kept as the counts of the exponents `e < 512`, packed as 16-bit digits of a
natural number, and `ζ^{e + 256} = -ζ^e`.

Inputs:

* The quartic symbol at `𝔮` on classes `(1 + i)^α y`, `y` a unit mod 32 (`1 + 32𝒪 ⊂ K_𝔮^{*4}`), with PARI's values
  on the generators `i, 3i, 1 + 2i` of `(𝒪/32)^*` and on `-1, i, 1 + i`, by the product formula from the tame
  symbols (`Symbol4`). `Symbol4.sym_eq` extends them by bimultiplicativity.
* The quadratic symbol at `𝔮` from `Local2` (`RootRam.F1`).
* `log₂ c + k` mod 2 at `D`, from Tate's algorithm in PARI's `elllocalred` (`tateTab`, entered).

The definitions are in `QuarticDef.lean`. The check of the 2,048 triples is split over `QuarticM01.lean` and
`QuarticM23.lean` (`quartic_m0` to `quartic_m3`), and the controls over `QuarticCtl1.lean` and `QuarticCtl2.lean`, so that no file
needs more than about 2.5 GB. This file adds the controls, the quartic symbol and `law127_finite`.
-/

namespace ThetaLaws.Congruences.Quartic

open PropTEval Local2

theorem box_ok : boxOK = true := by decide +kernel

/-- The controls: without `(u, P)_{𝔮,2}` the identity holds at 1,280 of the 2,048 triples, and without
`(-1)^{log₂ c + k}` at 640. -/
theorem quartic_control :
    [1, 2].map (fun ctl => ([0, 1, 2, 3].flatMap fun m => checkM ctl m rowSym colSym symQ tateBit).countP id)
      = [1280, 640] := by
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.countP_append, control1_m0, control1_m1, control1_m2, control1_m3, control2_m0, control2_m1,
    control2_m2, control2_m3]
  decide


/-- `quartic_root.py`'s check that the quadratic symbol at `1 + i` of two primary units mod 8 is 1 -/
theorem primary_sq : ((List.range 64).filter fun c => RootRam.kOf (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int)) == 0
    && (c % 8 + c / 8) % 2 == 1).all (fun c => (List.range 64).all fun c' =>
      !(RootRam.kOf (((c' % 8 : Nat) : Int), ((c' / 8 : Nat) : Int)) == 0 && (c' % 8 + c' / 8) % 2 == 1) ||
      symQ (((c % 8 : Nat) : Int), ((c / 8 : Nat) : Int)) (((c' % 8 : Nat) : Int), ((c' / 8 : Nat) : Int)) == 0)
    = true := by decide +kernel

/-! ## The quartic symbol -/

/-- `y` codes a unit mod 32 -/
def isU (y : Nat) : Prop := y < 1024 ∧ (y % 32 + y / 32) % 2 = 1

/-- The quartic Hilbert symbol `(·,·)_𝔮` of `K_𝔮 = ℚ₂(i)` [Neukirch, V §3], as an exponent of `i`, on classes
`(α, y)` of `(1 + i)^α y`, `y` a unit mod 32.

* `mul_left`, `mul_right`: bimultiplicativity [Neukirch V (3.2)], for classes of units. On classes this also uses
  Hensel [Neukirch II (5.5)]: `x ↦ x⁴` maps `1 + 𝔮³` onto `1 + 𝔮⁷`, so `1 + 32𝒪 ⊂ K_𝔮^{*4}`.
* `pari_hilb4`: the values `S4` on the rows `i, 3i, 1 + 2i, -1, i, 1 + i` and the columns `i, 3i, 1 + 2i, 1 + i`,
  as `quartic_root.py` computes them in PARI, by the product formula [Neukirch VI (8.1)] from the tame symbols at
  the odd primes [Neukirch V (3.4)]. -/
structure Symbol4 where
  hb : Nat × Nat → Nat × Nat → Nat
  lt : ∀ a b, hb a b < 4
  mul_left : ∀ a b c, isU a.2 → isU b.2 → isU c.2 → hb (a.1 + b.1, mul32 a.2 b.2) c = (hb a c + hb b c) % 4
  mul_right : ∀ a b c, isU a.2 → isU b.2 → isU c.2 → hb c (a.1 + b.1, mul32 a.2 b.2) = (hb c a + hb c b) % 4
  pari_hilb4 : ∀ i j, i < 6 → j < 4 → hb (rowCls i) (colCls j) = s4 i j

theorem mul32_lt (y z : Nat) : mul32 y z < 1024 := by
  unfold mul32
  dsimp only
  omega

theorem mul32_one_left {y : Nat} (h : y < 1024) : mul32 1 y = y := by
  have h1 : (1 : Nat) / 32 = 0 := rfl
  unfold mul32
  simp only [Nat.one_mod, h1, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.one_mul]
  omega

theorem parity (a b e f : Nat) (h1 : (a + b) % 2 = 1) (h2 : (e + f) % 2 = 1) :
    (a * e + 31 * b * f + (a * f + b * e)) % 2 = 1 := by
  have h : a * e + 31 * b * f + (a * f + b * e) = (a + b) * (e + f) + 30 * (b * f) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [h, Nat.add_mod, Nat.mul_mod, h1, h2]
  omega

theorem isU_mul {y z : Nat} (hy : isU y) (hz : isU z) : isU (mul32 y z) := by
  have hp := parity (y % 32) (y / 32) (z % 32) (z / 32) hy.2 hz.2
  refine ⟨mul32_lt y z, ?_⟩
  unfold mul32
  dsimp only
  omega

theorem isU_one : isU 1 := by unfold isU; decide

theorem isU_pw {g : Nat} (hg : isU g) (k : Nat) : isU (pw g k) := by
  induction k with
  | zero => exact isU_one
  | succ k ih => exact isU_mul ih hg

theorem isU_g0 : isU g0 := by unfold isU g0; decide
theorem isU_g1 : isU g1 := by unfold isU g1; decide
theorem isU_g2 : isU g2 := by unfold isU g2; decide

theorem isU_prodGen (e : List Nat) : isU (prodGen e) :=
  isU_mul (isU_mul (isU_pw isU_g0 _) (isU_pw isU_g1 _)) (isU_pw isU_g2 _)

theorem isU_rowCls (i : Nat) : isU (rowCls i).2 := by
  by_cases h : i < 6
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold isU rowCls g0 g1 g2; decide)
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩
    simp only [rowCls, List.getD_cons_succ, List.getD_nil]
    exact isU_one

theorem isU_31 : isU 31 := by unfold isU; decide

namespace Symbol4

variable (S : Symbol4)

theorem one_right (c : Nat × Nat) (hc : isU c.2) : S.hb c (0, 1) = 0 := by
  have h := S.mul_right (0, 1) (0, 1) c isU_one isU_one hc
  have h1 : mul32 1 1 = 1 := rfl
  simp only [Nat.add_zero, h1] at h
  have := S.lt c (0, 1)
  omega

theorem one_left (c : Nat × Nat) (hc : isU c.2) : S.hb (0, 1) c = 0 := by
  have h := S.mul_left (0, 1) (0, 1) c isU_one isU_one hc
  have h1 : mul32 1 1 = 1 := rfl
  simp only [Nat.add_zero, h1] at h
  have := S.lt (0, 1) c
  omega

theorem pw_right (c : Nat × Nat) (hc : isU c.2) {g : Nat} (hg : isU g) (k : Nat) :
    S.hb c (0, pw g k) = k * S.hb c (0, g) % 4 := by
  induction k with
  | zero => simp only [pw, S.one_right c hc, Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    have h := S.mul_right (0, pw g k) (0, g) c (isU_pw hg k) hg hc
    simp only [Nat.add_zero] at h
    rw [pw, h, ih, Nat.succ_mul]
    omega

theorem pw_left (c : Nat × Nat) (hc : isU c.2) {g : Nat} (hg : isU g) (k : Nat) :
    S.hb (0, pw g k) c = k * S.hb (0, g) c % 4 := by
  induction k with
  | zero => simp only [pw, S.one_left c hc, Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    have h := S.mul_left (0, pw g k) (0, g) c (isU_pw hg k) hg hc
    simp only [Nat.add_zero] at h
    rw [pw, h, ih, Nat.succ_mul]
    omega

theorem prodGen_right (c : Nat × Nat) (hc : isU c.2) (e : List Nat) : S.hb c (0, prodGen e) =
    (e.getD 0 0 * S.hb c (0, g0) + e.getD 1 0 * S.hb c (0, g1) + e.getD 2 0 * S.hb c (0, g2)) % 4 := by
  have h1 := S.mul_right (0, mul32 (pw g0 (e.getD 0 0)) (pw g1 (e.getD 1 0))) (0, pw g2 (e.getD 2 0)) c
    (isU_mul (isU_pw isU_g0 _) (isU_pw isU_g1 _)) (isU_pw isU_g2 _) hc
  have h2 := S.mul_right (0, pw g0 (e.getD 0 0)) (0, pw g1 (e.getD 1 0)) c (isU_pw isU_g0 _) (isU_pw isU_g1 _) hc
  simp only [Nat.add_zero] at h1 h2
  unfold prodGen
  rw [h1, h2, S.pw_right c hc isU_g0, S.pw_right c hc isU_g1, S.pw_right c hc isU_g2]
  omega

theorem prodGen_left (c : Nat × Nat) (hc : isU c.2) (e : List Nat) : S.hb (0, prodGen e) c =
    (e.getD 0 0 * S.hb (0, g0) c + e.getD 1 0 * S.hb (0, g1) c + e.getD 2 0 * S.hb (0, g2) c) % 4 := by
  have h1 := S.mul_left (0, mul32 (pw g0 (e.getD 0 0)) (pw g1 (e.getD 1 0))) (0, pw g2 (e.getD 2 0)) c
    (isU_mul (isU_pw isU_g0 _) (isU_pw isU_g1 _)) (isU_pw isU_g2 _) hc
  have h2 := S.mul_left (0, pw g0 (e.getD 0 0)) (0, pw g1 (e.getD 1 0)) c (isU_pw isU_g0 _) (isU_pw isU_g1 _) hc
  simp only [Nat.add_zero] at h1 h2
  unfold prodGen
  rw [h1, h2, S.pw_left c hc isU_g0, S.pw_left c hc isU_g1, S.pw_left c hc isU_g2]
  omega

theorem s4_ge (i j : Nat) (h : 6 ≤ i) : s4 i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩
  simp [s4, S4]

theorem rowCls_ge (i : Nat) (h : 6 ≤ i) : rowCls i = (0, 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩
  simp [rowCls]

/-- the rows of symbols at the units are `rowSym`, from `S4` -/
theorem rows_eq : (fun i e => S.hb (rowCls i) (0, prodGen e)) = rowSym := by
  funext i e
  rw [S.prodGen_right _ (isU_rowCls i)]
  unfold rowSym
  by_cases h : i < 6
  · have e0 := S.pari_hilb4 i 0 h (by omega)
    have e1 := S.pari_hilb4 i 1 h (by omega)
    have e2 := S.pari_hilb4 i 2 h (by omega)
    simp only [colCls, List.getD_cons_zero, List.getD_cons_succ] at e0 e1 e2
    rw [e0, e1, e2]
  · rw [rowCls_ge i (by omega), S.one_left _ isU_g0, S.one_left _ isU_g1, S.one_left _ isU_g2,
      s4_ge i 0 (by omega), s4_ge i 1 (by omega), s4_ge i 2 (by omega)]

/-- the symbols at `1 + i` are `colSym` -/
theorem col_eq : (fun i => S.hb (rowCls i) (1, 1)) = colSym := by
  funext i
  unfold colSym
  by_cases h : i < 6
  · have e3 := S.pari_hilb4 i 3 h (by omega)
    simp only [colCls, List.getD_cons_zero, List.getD_cons_succ] at e3
    exact e3
  · rw [rowCls_ge i (by omega), S.one_left _ isU_one, s4_ge i 3 (by omega)]

theorem alpha_left (α : Nat) (c : Nat × Nat) (hc : isU c.2) : S.hb (α, 1) c = α * S.hb (1, 1) c % 4 := by
  induction α with
  | zero => simp only [S.one_left c hc, Nat.zero_mul, Nat.zero_mod]
  | succ α ih =>
    have h := S.mul_left (α, 1) (1, 1) c isU_one isU_one hc
    have h1 : mul32 1 1 = 1 := rfl
    simp only [h1] at h
    rw [h, ih, Nat.succ_mul]
    omega

/-- The symbol of `-D` is the combination of the rows that the check computes: `(-D, z)_𝔮 = Σᵢ cᵢ (xᵢ, z)_𝔮` with
`c = coef m n eP`, for every class `z` of a unit. -/
theorem clsD_left (m n : Nat) (eP : List Nat) (c : Nat × Nat) (hc : isU c.2) :
    S.hb (clsD m n eP) c = dot (coef m n eP) ((List.range 6).map fun i => S.hb (rowCls i) c) % 4 := by
  have hY : mul32 31 (mul32 (pw g0 m) (prodGen eP)) < 1024 := mul32_lt _ _
  have hu1 := isU_mul (isU_pw isU_g0 m) (isU_prodGen eP)
  have h0 := S.mul_left (n, 1) (0, mul32 31 (mul32 (pw g0 m) (prodGen eP))) c isU_one (isU_mul isU_31 hu1) hc
  rw [mul32_one_left hY] at h0
  simp only [Nat.add_zero] at h0
  have h1 := S.mul_left (0, 31) (0, mul32 (pw g0 m) (prodGen eP)) c isU_31 hu1 hc
  have h2 := S.mul_left (0, pw g0 m) (0, prodGen eP) c (isU_pw isU_g0 m) (isU_prodGen eP) hc
  simp only [Nat.add_zero] at h1 h2
  unfold clsD
  rw [h0, h1, h2, S.alpha_left n c hc, S.pw_left c hc isU_g0, S.prodGen_left c hc]
  simp only [dot, coef, rowCls, List.range, List.range.loop, List.map, List.zip, List.zipWith, List.foldl,
    List.getD_cons_zero, List.getD_cons_succ, g0]
  omega

end Symbol4

/-- **(127), the finite check of Proposition Q.** Let `S` be the quartic Hilbert symbol at `𝔮 = (1 + i)` with the
properties of `Symbol4`, `Q` the quadratic one with those of `Local2.Two.Symbol2`, and `tate m n y` the bit
`log₂ c + k` mod 2 at `D = i^m (1 + i)^n y` that Tate's algorithm gives, which `pari_elllocalred` takes from PARI.
At each of the 2,048 triples `(m, n, P mod 32)`, the local constant of `Φ_D = Φ₀ (-D, ·)_𝔮` at `𝔮`, computed from
`S` with an exact Gauss sum in `ℚ(ζ₅₁₂)`, satisfies `e_𝔮(Φ_D)² = i^m ζ₈^n (u, P)_{𝔮,2} (-1)^{log₂ c + k}`.

Weaker than the page as `RootSplit.law131_d7` is: the statement is the identity of exponents that the computation
encodes, with Tate's formula `e = Φ^u(c) τ/|τ|` written into `triple`. The symbols `(-D, z)_𝔮` enter as the
combination of rows of `Symbol4.clsD_left`, kept as 16-bit digits of one natural number per row. -/
theorem law127_finite (S : Symbol4) (Q : RootRam.F1.Symbol2) (tate : Nat → Nat → Nat → Nat)
    (pari_elllocalred : ∀ m n y, tate m n y = tateBit m n y) :
    checkAll (fun i e => S.hb (rowCls i) (0, prodGen e)) (fun i => S.hb (rowCls i) (1, 1))
      (RootRam.symOf RootRam.K1 RootRam.F1 (1, 1) Q.hb) tate = true := by
  have hd : RootRam.F1.dataOK = true := by
    have := RootRam.data1
    simp only [Bool.and_eq_true] at this
    exact this.1
  have ht : tate = tateBit := funext fun m => funext fun n => funext fun y => pari_elllocalred m n y
  rw [S.rows_eq, S.col_eq, RootRam.symOf_eq RootRam.K1 RootRam.F1 (1, 1) hd Q, ht]
  show checkAll rowSym colSym symQ tateBit = true
  unfold checkAll
  simp only [List.all_cons, List.all_nil, quartic_m0, quartic_m1, quartic_m2, quartic_m3,
    Bool.and_self]

end ThetaLaws.Congruences.Quartic