import ThetaLaws.Congruences.GaussHensel

/-!
# Lemma M′ of `proofs/quartic-lines.md`

The integer part of Theorem P′: `π_n = x + yi` primary (`x` odd, `y` even) of norm `n = x² + y²`, `π̄_n² = g + fi` with
`g = x² - y²`, `f = -2xy`, `b + i = π̄_n² (r + si)` in `ℤ[i]` (the page's `π̄_n² ∣ b + i`) and `b² + 1 = n² m`. Then
`e = s` is the integer of the page, and `Setting.lemmaM1` to `Setting.det_M` prove `n²e² + 2bef + mf² = 1`,
`e ≡ 1 (mod 4)`, `f ≡ 0 (mod 4)`, `(-1)^{f/4} = (2/n)`, `det M = n²`, and the integer form of `Mw = -w̄`
(`mobius_cond`, the page's `2a Re w + β + c|w|² = 0` times `256 n²`). `m_mod8` and `m_odd` give `m ≡ 2 (mod 8)` at `b`
odd and `m` odd at `b` even, and `sign_mf` the sign `(-1)^{mf/4}` of Theorem P′.

Part (3), `(f/p) = 1` at each `p ∣ n` (`lemmaM3`), is proved from the structure `Leg` of a Legendre symbol: it is
multiplicative, constant on residues, 1 on nonzero squares, `±1` on nonzero residues, with Euler's criterion and the second
supplement. These are the cited facts; `Leg` has no model here beyond what `legModel5` shows at `p = 5`.

`n = 5`, `b = 7` is a numeric instance (`inst5`, `legModel5`).
-/

namespace ThetaLaws.Congruences.QuarticLinesM

def gg (x y : Int) : Int := x * x - y * y
def ff (x y : Int) : Int := -(2 * x * y)
def nn (x y : Int) : Int := x * x + y * y

/-- `(-1)^k` -/
def sgn (k : Int) : Int := if k % 2 = 0 then 1 else -1

/-- the second supplement: `(2/n)` for odd `n` -/
def jac2 (n : Int) : Int := if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

structure Setting where
  x : Int
  y : Int
  b : Int
  r : Int
  s : Int
  m : Int
  x_odd : x % 2 = 1
  y_even : y % 2 = 0
  dvd : (⟨b, 1⟩ : GaussHensel.GI) = (⟨x, -y⟩ * ⟨x, -y⟩ : GaussHensel.GI) * ⟨r, s⟩
  hm : b * b + 1 = nn x y * nn x y * m

namespace Setting

variable (S : Setting)

/-- the real part of `b + i = π̄_n² (r + si)` -/
theorem re : S.b = gg S.x S.y * S.r - ff S.x S.y * S.s := by
  have := congrArg GaussHensel.GI.re S.dvd
  simp only [GaussHensel.GI.mul_re, GaussHensel.GI.mul_im] at this
  unfold gg ff; grind

/-- the imaginary part -/
theorem im : 1 = gg S.x S.y * S.s + ff S.x S.y * S.r := by
  have := congrArg GaussHensel.GI.im S.dvd
  simp only [GaussHensel.GI.mul_re, GaussHensel.GI.mul_im] at this
  unfold gg ff; grind

theorem sq_odd (a : Int) (h : a % 2 = 1) : (a * a) % 8 = 1 := by
  have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [Int.mul_emod, h]

theorem y_two : ∃ k, S.y = 2 * k := ⟨S.y / 2, by have := S.y_even; omega⟩

theorem n_mod4 : nn S.x S.y % 4 = 1 := by
  have h1 := sq_odd S.x S.x_odd
  obtain ⟨k, hk⟩ := S.y_two
  unfold nn
  rw [hk]
  have : (S.x * S.x + 2 * k * (2 * k)) = S.x * S.x + 4 * (k * k) := by grind
  rw [this]
  omega

theorem n_ne : nn S.x S.y ≠ 0 := by have := S.n_mod4; omega

theorem norm_sq : gg S.x S.y * gg S.x S.y + ff S.x S.y * ff S.x S.y = nn S.x S.y * nn S.x S.y := by
  unfold gg ff nn; grind

theorem e_eq_aux (g f n b r s : Int) (re : b = g * r - f * s) (im : 1 = g * s + f * r) (hn : g * g + f * f = n * n) :
    g - f * b = n * n * s := by
  subst re
  have h1 : g = g * (g * s + f * r) := by rw [← im]; grind
  have h2 : g - f * (g * r - f * s) = s * (g * g + f * f) := by grind
  rw [h2, hn]; grind

/-- `g - fb = n² e` with `e = s` -/
theorem e_eq : gg S.x S.y - ff S.x S.y * S.b = nn S.x S.y * nn S.x S.y * S.s :=
  e_eq_aux _ _ _ _ S.r S.s S.re S.im S.norm_sq

/-- (1): `n²e² + 2bef + mf² = 1` -/
theorem lemmaM1 : nn S.x S.y * nn S.x S.y * S.s * S.s + 2 * S.b * S.s * ff S.x S.y + S.m * ff S.x S.y * ff S.x S.y = 1 := by
  have h1 := S.e_eq
  have h2 := S.norm_sq
  have h3 := S.hm
  have hn : nn S.x S.y * nn S.x S.y ≠ 0 := Int.mul_ne_zero S.n_ne S.n_ne
  have key : nn S.x S.y * nn S.x S.y * (nn S.x S.y * nn S.x S.y * S.s * S.s + 2 * S.b * S.s * ff S.x S.y
      + S.m * ff S.x S.y * ff S.x S.y) = nn S.x S.y * nn S.x S.y * 1 := by
    generalize nn S.x S.y = n at *
    generalize gg S.x S.y = g at *
    generalize ff S.x S.y = f at *
    have hg : g = n * n * S.s + f * S.b := by grind
    have : (n * n * S.s + f * S.b) * (n * n * S.s + f * S.b) + f * f = n * n := by rw [← hg]; exact h2
    grind
  exact Int.eq_of_mul_eq_mul_left hn key

theorem f_mod4 : ff S.x S.y % 4 = 0 := by
  obtain ⟨k, hk⟩ := S.y_two
  unfold ff
  rw [hk]
  have : -(2 * S.x * (2 * k)) = 4 * (-(S.x * k)) := by grind
  rw [this]; omega

theorem g_mod4 : gg S.x S.y % 4 = 1 := by
  have h1 := sq_odd S.x S.x_odd
  obtain ⟨k, hk⟩ := S.y_two
  unfold gg
  rw [hk]
  have : S.x * S.x - 2 * k * (2 * k) = S.x * S.x - 4 * (k * k) := by grind
  rw [this]; omega

/-- (1): `e ≡ 1 (mod 4)` -/
theorem e_mod4 : S.s % 4 = 1 := by
  have h := S.e_eq
  have h4 := S.f_mod4
  have hg := S.g_mod4
  have hn := S.n_mod4
  obtain ⟨u, hu⟩ : ∃ u, ff S.x S.y = 4 * u := ⟨ff S.x S.y / 4, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, nn S.x S.y = 4 * v + 1 := ⟨nn S.x S.y / 4, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, gg S.x S.y = 4 * w + 1 := ⟨gg S.x S.y / 4, by omega⟩
  rw [hu, hv, hw] at h
  have : (4 * v + 1) * (4 * v + 1) * S.s = S.s + 4 * ((4 * v * v + 2 * v) * S.s) := by grind
  rw [this] at h
  obtain ⟨T, hT⟩ : ∃ T, S.s = 4 * T + 1 := ⟨w - u * S.b - (4 * v * v + 2 * v) * S.s, by grind⟩
  omega

/-- (1): `(-1)^{f/4} = (2/n)` -/
theorem sign_f : sgn (ff S.x S.y / 4) = jac2 (nn S.x S.y) := by
  obtain ⟨k, hk⟩ := S.y_two
  have hx8 := sq_odd S.x S.x_odd
  have hxo := S.x_odd
  have hf : ff S.x S.y / 4 = -(S.x * k) := by
    unfold ff
    rw [hk]
    have : -(2 * S.x * (2 * k)) = 4 * (-(S.x * k)) := by grind
    rw [this]; omega
  have hn : nn S.x S.y = S.x * S.x + 4 * (k * k) := by unfold nn; rw [hk]; grind
  have hxk : (S.x * k) % 2 = k % 2 := by
    have : S.x % 2 = 1 := hxo
    simp [Int.mul_emod, this]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h
  · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have hkk : k * k = 4 * (j * j) := by rw [hj]; grind
    have hA : (-(S.x * k)) % 2 = 0 := by omega
    have hB : (S.x * S.x + 4 * (4 * (j * j))) % 8 = 1 := by omega
    unfold sgn jac2
    rw [hf, hn, hkk]
    split <;> split <;> omega
  · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have hkk : k * k = 4 * (j * j + j) + 1 := by rw [hj]; grind
    have hA : (-(S.x * k)) % 2 = 1 := by omega
    have hB : (S.x * S.x + 4 * (4 * (j * j + j) + 1)) % 8 = 5 := by omega
    unfold sgn jac2
    rw [hf, hn, hkk]
    split <;> split <;> omega

/-- (2): `det M = n²`, with `M = (n²e, -(2be+mf)/16; 16n²f, n²e)` -/
theorem det_M : nn S.x S.y * nn S.x S.y * (nn S.x S.y * nn S.x S.y * (S.s * S.s))
    + nn S.x S.y * nn S.x S.y * ff S.x S.y * (2 * S.b * S.s + S.m * ff S.x S.y) = nn S.x S.y * nn S.x S.y := by
  have h := S.lemmaM1
  have : nn S.x S.y * nn S.x S.y * (nn S.x S.y * nn S.x S.y * S.s * S.s + 2 * S.b * S.s * ff S.x S.y
      + S.m * ff S.x S.y * ff S.x S.y) = nn S.x S.y * nn S.x S.y * 1 := by rw [h]
  grind

/-- (2): `Mw = -w̄` as `2a Re w + β + c|w|² = 0` with `a = n²e`, `β = -(2be+mf)/16`, `c = 16n²f`, `Re w = b/(16n²)`
and `|w|² = m/(256n²)`, all times `256n²` -/
theorem mobius_cond : 2 * (nn S.x S.y * nn S.x S.y * S.s) * (16 * S.b)
    + (-(16 * (nn S.x S.y * nn S.x S.y) * (2 * S.b * S.s + S.m * ff S.x S.y)))
    + (16 * (nn S.x S.y * nn S.x S.y) * ff S.x S.y) * S.m = 0 := by grind

/-- at `b` odd, `m ≡ 2 (mod 8)` -/
theorem m_mod8 (hb : S.b % 2 = 1) : S.m % 8 = 2 := by
  have h1 := sq_odd S.b hb
  have hn : (nn S.x S.y) % 2 = 1 := by have := S.n_mod4; omega
  have h2 := sq_odd _ hn
  have h3 := S.hm
  obtain ⟨t, ht⟩ : ∃ t, nn S.x S.y * nn S.x S.y = 8 * t + 1 := ⟨nn S.x S.y * nn S.x S.y / 8, by omega⟩
  rw [ht] at h3
  have : (8 * t + 1) * S.m = S.m + 8 * (t * S.m) := by grind
  omega

/-- at `b` even, `m` is odd -/
theorem m_odd (hb : S.b % 2 = 0) : S.m % 2 = 1 := by
  have h3 := S.hm
  have hn : (nn S.x S.y) % 2 = 1 := by have := S.n_mod4; omega
  have h2 := sq_odd _ hn
  obtain ⟨t, ht⟩ : ∃ t, nn S.x S.y * nn S.x S.y = 8 * t + 1 := ⟨nn S.x S.y * nn S.x S.y / 8, by omega⟩
  rw [ht] at h3
  obtain ⟨c, hc⟩ : ∃ c, S.b = 2 * c := ⟨S.b / 2, by omega⟩
  have : (8 * t + 1) * S.m = S.m + 8 * (t * S.m) := by grind
  have : S.b * S.b = 4 * (c * c) := by rw [hc]; grind
  omega

/-- the sign `(-1)^{mf/4}` of Theorem P′: 1 at `b` odd, `(2/n)` at `b` even -/
theorem sign_mf : sgn (S.m * ff S.x S.y / 4) = if S.b % 2 = 1 then 1 else jac2 (nn S.x S.y) := by
  obtain ⟨u, hu⟩ : ∃ u, ff S.x S.y = 4 * u := ⟨ff S.x S.y / 4, by have := S.f_mod4; omega⟩
  have hmf : S.m * ff S.x S.y / 4 = S.m * u := by
    rw [hu]
    have : S.m * (4 * u) = 4 * (S.m * u) := by grind
    rw [this]; omega
  have hf4 : ff S.x S.y / 4 = u := by rw [hu]; omega
  have hs := S.sign_f
  rw [hf4] at hs
  rw [hmf]
  rcases (by omega : S.b % 2 = 1 ∨ S.b % 2 = 0) with hb | hb
  · have := S.m_mod8 hb
    obtain ⟨c, hc⟩ : ∃ c, S.m = 2 * c := ⟨S.m / 2, by omega⟩
    have : S.m * u = 2 * (c * u) := by rw [hc]; grind
    simp only [hb, ite_true]; unfold sgn; rw [this]; split <;> omega
  · have hm := S.m_odd hb
    have : (S.m * u) % 2 = u % 2 := by simp [Int.mul_emod, hm]
    have hb' : ¬ S.b % 2 = 1 := by omega
    simp only [hb', ite_false]; rw [← hs]; unfold sgn; split <;> split <;> omega

end Setting

/-! ## Part (3): `(f/p) = 1` -/

theorem neg1pow (k : Nat) : (-1 : Int) ^ k = sgn k := by
  induction k with
  | zero => simp [sgn]
  | succ k ih => rw [Int.pow_succ, ih]; unfold sgn; split <;> split <;> omega

theorem dvd_pow_sub {p a b : Int} (h : p ∣ a - b) : ∀ k : Nat, p ∣ a ^ k - b ^ k
  | 0 => by simp
  | k + 1 => by
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by
      rw [Int.pow_succ, Int.pow_succ]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (dvd_pow_sub h k)) (Int.dvd_mul_of_dvd_right h)

theorem eq_of_dvd_small {p a b : Int} (hp : 3 ≤ p) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : p ∣ a - b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · have := Int.le_of_dvd (by omega) h; omega
  · have : p ∣ -(-1 - 1 : Int) := Int.dvd_neg.mpr h
    have := Int.le_of_dvd (by omega) this; omega
  · rfl

theorem not_dvd_one {p : Int} (hp : 3 ≤ p) : ¬ p ∣ 1 := fun h => by
  have := Int.le_of_dvd (by omega) h; omega

/-- A Legendre symbol mod the odd prime `p`, by the properties that Ireland and Rosen (Ch. 5) prove: multiplicative,
constant on residues, `±1` at nonzero residues, `p` prime, Euler's criterion `(a/p) ≡ a^{(p-1)/2}` and the second
supplement. -/
structure Leg (p : Int) where
  sym : Int → Int
  odd : p % 2 = 1
  three : 3 ≤ p
  prime : ∀ a c, p ∣ a * c → p ∣ a ∨ p ∣ c
  mul : ∀ a b, sym (a * b) = sym a * sym b
  cong : ∀ a b, p ∣ a - b → sym a = sym b
  pm : ∀ a, ¬ p ∣ a → sym a = 1 ∨ sym a = -1
  euler : ∀ a, p ∣ sym a - a ^ ((p.toNat - 1) / 2)
  supp2 : sym 2 = jac2 p

namespace Leg

variable {p : Int} (L : Leg p)

/-- `(i/π_p)_2 = (-1)^{(p-1)/4} = (2/p)`: a square root `ι` of `-1` mod `p` has `(ι/p) = (2/p)` -/
theorem iota (hp4 : p % 4 = 1) (ι : Int) (hι : p ∣ ι * ι + 1) : L.sym ι = L.sym 2 := by
  have hp := L.three
  have hι0 : ¬ p ∣ ι := fun h0 => by
    have : p ∣ ι * ι := Int.dvd_mul_of_dvd_left h0
    have : p ∣ (ι * ι + 1) - ι * ι := Int.dvd_sub hι this
    have e : (ι * ι + 1) - ι * ι = 1 := by grind
    rw [e] at this
    exact not_dvd_one hp this
  obtain ⟨k, hk⟩ : ∃ k : Nat, (p.toNat - 1) / 2 = 2 * k := ⟨(p.toNat - 1) / 4, by omega⟩
  have e := L.euler ι
  rw [hk] at e
  have h2 : p ∣ ι ^ (2 * k) - (-1) ^ k := by
    have hsq : ι ^ 2 = ι * ι := by grind
    have : ι ^ (2 * k) = (ι * ι) ^ k := by rw [Int.pow_mul, hsq]
    rw [this]
    have e2 : ι * ι - -1 = ι * ι + 1 := by grind
    exact dvd_pow_sub (by rw [e2]; exact hι) k
  have h3 : p ∣ L.sym ι - (-1) ^ k := by
    have : L.sym ι - (-1) ^ k = (L.sym ι - ι ^ (2 * k)) + (ι ^ (2 * k) - (-1) ^ k) := by grind
    rw [this]
    exact Int.dvd_add e h2
  rw [neg1pow] at h3
  have hs := L.supp2
  have hpm := L.pm ι hι0
  have hk' : sgn k = 1 ∨ sgn k = -1 := by unfold sgn; split <;> simp
  have := eq_of_dvd_small hp hpm hk' h3
  unfold jac2 at hs
  unfold sgn at this
  split at this <;> split at hs <;> omega

end Leg

/-- (3): `(f/p) = 1` at `p ∣ n`, with `b ≡ ι` and `π_p ∣ π_n` as `x + yb ≡ 0 (mod p)`, `p ∤ y` -/
theorem lemmaM3 (S : Setting) {p : Int} (L : Leg p) (hp4 : p % 4 = 1) (hpn : p ∣ nn S.x S.y)
    (hxy : p ∣ S.x + S.y * S.b) (hy : ¬ p ∣ S.y) : L.sym (ff S.x S.y) = 1 := by
  have hp3 := L.three
  have hm := S.hm
  have hb2 : p ∣ S.b * S.b + 1 := by
    rw [hm]; exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hpn)
  have hb0 : ¬ p ∣ S.b := fun h0 => by
    have : p ∣ S.b * S.b := Int.dvd_mul_of_dvd_left h0
    have : p ∣ (S.b * S.b + 1) - S.b * S.b := Int.dvd_sub hb2 this
    have e : (S.b * S.b + 1) - S.b * S.b = 1 := by grind
    rw [e] at this
    exact not_dvd_one hp3 this
  have h2 : ¬ p ∣ 2 := fun h0 => by
    have := Int.le_of_dvd (by omega) h0
    omega
  have hgf : p ∣ gg S.x S.y - ff S.x S.y * S.b := by
    rw [S.e_eq]; exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hpn)
  have hdiff : ¬ p ∣ S.x - S.y * S.b := fun h0 => by
    have h1 : p ∣ 2 * S.y * S.b := by
      have : p ∣ (S.x + S.y * S.b) - (S.x - S.y * S.b) := Int.dvd_sub hxy h0
      have e : (S.x + S.y * S.b) - (S.x - S.y * S.b) = 2 * S.y * S.b := by grind
      rwa [e] at this
    rcases L.prime _ _ h1 with h | h
    · rcases L.prime _ _ h with h | h
      · exact h2 h
      · exact hy h
    · exact hb0 h
  have hsq : L.sym ((S.x - S.y * S.b) * (S.x - S.y * S.b)) = 1 := by
    have := L.mul (S.x - S.y * S.b) (S.x - S.y * S.b)
    rcases L.pm _ hdiff with h | h <;> rw [this, h] <;> decide
  have hc1 : L.sym ((S.x - S.y * S.b) * (S.x - S.y * S.b)) = L.sym (gg S.x S.y + ff S.x S.y * S.b) := by
    apply L.cong
    have e : (S.x - S.y * S.b) * (S.x - S.y * S.b) - (gg S.x S.y + ff S.x S.y * S.b) = S.y * S.y * (S.b * S.b + 1) := by
      unfold gg ff; grind
    rw [e]; exact Int.dvd_mul_of_dvd_right hb2
  have hc2 : L.sym (gg S.x S.y + ff S.x S.y * S.b) = L.sym (2 * ff S.x S.y * S.b) := by
    apply L.cong
    have e : gg S.x S.y + ff S.x S.y * S.b - 2 * ff S.x S.y * S.b = gg S.x S.y - ff S.x S.y * S.b := by grind
    rw [e]; exact hgf
  have hb := L.iota hp4 S.b hb2
  have h2pm := L.pm 2 h2
  have hr : L.sym (2 * ff S.x S.y * S.b) = L.sym 2 * L.sym (ff S.x S.y) * L.sym S.b := by rw [L.mul, L.mul]
  rw [hsq, hc2, hr, hb] at hc1
  rcases h2pm with h | h <;> rw [h] at hc1 <;> omega

/-! ## The instance `n = 5`, `b = 7` -/

def inst5 : Setting where
  x := 1
  y := 2
  b := 7
  r := -1
  s := 1
  m := 2
  x_odd := by decide
  y_even := by decide
  dvd := GaussHensel.GI.ext (by decide) (by decide)
  hm := by decide

theorem inst5_f : ff inst5.x inst5.y = -4 := by decide
theorem inst5_e : inst5.s = 1 := rfl

def sym5 (a : Int) : Int := if a % 5 = 1 ∨ a % 5 = 4 then 1 else if a % 5 = 0 then 0 else -1

theorem sym5_mul (a b : Int) : sym5 (a * b) = sym5 a * sym5 b := by
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  unfold sym5
  rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;> simp [Int.mul_emod, ha, hb]

def legModel5 : Leg 5 where
  sym := sym5
  odd := by decide
  three := by decide
  prime a c h := by
    have h := Int.emod_eq_zero_of_dvd h
    have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    have hb : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    have : a % 5 = 0 ∨ c % 5 = 0 := by
      rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;>
        simp_all [Int.mul_emod]
    rcases this with h | h
    · exact Or.inl (Int.dvd_of_emod_eq_zero h)
    · exact Or.inr (Int.dvd_of_emod_eq_zero h)
  mul := sym5_mul
  cong a b h := by
    unfold sym5
    have : a % 5 = b % 5 := by have := Int.emod_eq_zero_of_dvd h; omega
    rw [this]
  pm a h := by
    have h : a % 5 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
    have ha : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases ha with ha | ha | ha | ha <;> simp [sym5, ha]
  euler a := by
    have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    show 5 ∣ sym5 a - a ^ ((Int.toNat 5 - 1) / 2)
    have hx : (Int.toNat 5 - 1) / 2 = 2 := rfl
    have : a ^ ((Int.toNat 5 - 1) / 2) = a * a := by rw [hx]; grind
    rw [this]; apply Int.dvd_of_emod_eq_zero
    rcases ha with ha | ha | ha | ha | ha <;>
      · have h1 : (a * a) % 5 = ((a % 5) * (a % 5)) % 5 := Int.mul_emod _ _ _
        rw [ha] at h1
        simp [sym5, ha]
        omega
  supp2 := by decide

/-- the hypotheses of `lemmaM3` hold at `n = 5`, `p = 5`, and `(f/p) = (-4/5) = 1` -/
theorem inst5_M3 : legModel5.sym (ff inst5.x inst5.y) = 1 :=
  lemmaM3 inst5 legModel5 (by decide) (by decide) (by decide) (by decide)

theorem inst5_det : nn inst5.x inst5.y * nn inst5.x inst5.y = 25 := by decide

/-! ## Mutants -/

/-- without `x` odd the class of `e` fails: `π = 2 + i`... here `π̄²` with `y` odd gives `f ≢ 0 (mod 4)` -/
theorem mutant_f_mod4 : ¬ ((-(2 * (1 : Int) * 1)) % 4 = 0) := by decide

/-- the sign `(2/n)` at `n = 13` (`x = 3`, `y = 2`) is `-1`, and `(-1)^{f/4}` with `f = -12` is `-1`; `+1` would be wrong -/
theorem mutant_sign : sgn (ff 3 2 / 4) = jac2 (nn 3 2) ∧ jac2 (nn 3 2) = -1 := by decide

/-- `(a/13)` by the list of squares `1, 3, 4, 9, 10, 12` -/
def sym13 (a : Int) : Int :=
  if a % 13 = 0 then 0 else if a % 13 = 1 ∨ a % 13 = 3 ∨ a % 13 = 4 ∨ a % 13 = 9 ∨ a % 13 = 10 ∨ a % 13 = 12 then 1 else -1

/-- at `p = 13`, `ι = 5` (`ι² + 1 = 26`): `(ι/p) = (2/p) = -1`, and `(3/p) = 1` is not `(2/p)`, so the identity singles out 2 -/
theorem mutant_iota : sym13 5 = sym13 2 ∧ sym13 3 ≠ sym13 2 := by decide

end ThetaLaws.Congruences.QuarticLinesM

#print axioms ThetaLaws.Congruences.QuarticLinesM.Setting.lemmaM1
#print axioms ThetaLaws.Congruences.QuarticLinesM.Setting.e_mod4
#print axioms ThetaLaws.Congruences.QuarticLinesM.Setting.sign_f
#print axioms ThetaLaws.Congruences.QuarticLinesM.Setting.sign_mf
#print axioms ThetaLaws.Congruences.QuarticLinesM.lemmaM3
#print axioms ThetaLaws.Congruences.QuarticLinesM.inst5_M3
