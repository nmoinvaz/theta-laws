import ThetaLaws.Residue

/-!
# The Fourier coefficients of the expansion

Hecke's expansion of `Σ c(j, k)/(j + kz)`, with `c` periodic mod `N`, has the coefficient
`-(2πi/N) Σ_{kn = M} tab(k, n)` at `e^{2πi M z/N}`, with

`tab(k, n) = Σ_j (ζ_N^{nj} c(j, k) - ζ_N^{-nj} c(j, -k))`.

That formula is analytic and stays a hypothesis. Here `N = 6`, `ζ₆ = 1 + ω`, and `c(j, k) = ζ^m` when
`β = ν(j + kz) ≡ ζ (mod 2√-3)` for a cube root of unity `ζ`. Then `tab` lies in `ℤ[ω]`, and the README's
coefficients become exact identities in `ℤ[ω]`, checked by `decide` for `M ≤ 200`. The 2-adic part of the
divisor sum is the bracket `1 + (-1)^e - Σ_{f=1}^{e-1} (-1)^f`, proved for all `e`.
-/

namespace ThetaLaws

open ZW

/-! ## The brackets (statement 6) -/

/-- `Σ_{f=lo}^{hi} (-1)^f`, which is 0 when `hi < lo` -/
def altSum (lo : Nat) : Nat → Int
  | 0 => if lo = 0 then 1 else 0
  | hi + 1 => altSum lo hi + if lo ≤ hi + 1 then (-1) ^ (hi + 1) else 0

theorem neg_one_pow (f : Nat) : (-1 : Int) ^ f = if f % 2 = 0 then 1 else -1 := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [Int.pow_succ, ih]
    by_cases h : f % 2 = 0
    · have : (f + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (f + 1) % 2 = 0 := by omega
      simp [h, this]

/-- (a) `Σ_{f=0}^{e} (-1)^f` is 1 for even `e` and 0 for odd `e` -/
theorem bracket_a (e : Nat) : altSum 0 e = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [altSum, ih, neg_one_pow, Nat.zero_le, ite_true]
    by_cases h : e % 2 = 0
    · have : (e + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (e + 1) % 2 = 0 := by omega
      simp [h, this]

theorem altSum_one (e : Nat) : altSum 1 e = altSum 0 e - 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [altSum, ih, Nat.zero_le, ite_true, show 1 ≤ e + 1 by omega]
    omega

/-- (b) `1 + (-1)^e - Σ_{f=1}^{e-1} (-1)^f` is 3 for even `e ≥ 1` and 0 for odd `e` -/
theorem bracket_b (e : Nat) (he : 1 ≤ e) :
    1 + (-1) ^ e - altSum 1 (e - 1) = if e % 2 = 0 then 3 else 0 := by
  rw [altSum_one, bracket_a, neg_one_pow]
  by_cases h : e % 2 = 0
  · have : (e - 1) % 2 ≠ 0 := by omega
    simp [h, this]
  · have : (e - 1) % 2 = 0 := by omega
    simp [h, this]

/-- (c) `-1 + Σ_{f=1}^{e-1} (-1)^f - (-1)^e` is -3 for even `e ≥ 1` and 0 for odd `e` -/
theorem bracket_c (e : Nat) (he : 1 ≤ e) :
    -1 + altSum 1 (e - 1) - (-1) ^ e = if e % 2 = 0 then -3 else 0 := by
  have h := bracket_b e he
  by_cases he2 : e % 2 = 0 <;> simp only [he2, ite_true, ite_false] at h ⊢ <;> omega

/-! ## Classes mod `2√-3` -/

/-- `x ∈ 2√-3 ℤ[ω]`, tested as `x ∈ 2ℤ[ω]` and `√-3 ∣ x` (`ω ≡ 1 mod √-3`) -/
def inS (x : ZW) : Bool := x.a % 2 == 0 && x.b % 2 == 0 && (x.a + x.b) % 3 == 0

/-- the test is right: `2√-3 = 2(1 + 2ω) = 2 + 4ω` -/
theorem inS_iff (x : ZW) : inS x = true ↔ ∃ y : ZW, x = ⟨2, 4⟩ * y := by
  simp only [inS, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨ha, hb⟩, h3⟩
    refine ⟨⟨(4 * x.b - 2 * x.a) / 12, (2 * x.b - 4 * x.a) / 12⟩, ?_⟩
    apply ext <;> simp only [mul_a, mul_b] <;> omega
  · rintro ⟨y, rfl⟩
    simp only [mul_a, mul_b]
    omega

/-- `x^n` -/
def pow (x : ZW) : Nat → ZW
  | 0 => 1
  | n + 1 => x * pow x n

/-- `ζ₆ = e^{πi/3} = 1 + ω` -/
def z6 : ZW := 1 + w

theorem z6_pow_six : pow z6 6 = 1 := by decide
theorem z6_pow_three : pow z6 3 = ⟨-1, 0⟩ := by decide
/-- `√-3 = 2ω + 1 = ζ₆ - ζ₆⁻¹` -/
theorem z6_sub_inv : z6 - pow z6 5 = ⟨1, 2⟩ := by decide

/-- `β = ν(j + kz)`: `(pj + kx) + kω` on the line `λ = x + ω` (`some x`), `(j - kp) + kpω` on `λ = 1` (`none`) -/
def beta (line : Option Int) (p j k : Int) : ZW :=
  match line with
  | some x => ⟨p * j + k * x, k⟩
  | none => ⟨j - k * p, k * p⟩

/-- the coordinates of `β` mod 24 depend only on `p, x, j, k` mod 24 -/
theorem beta_congr24 (line : Option Int) (p j k : Int) :
    (beta line p j k).a % 24 = (beta (line.map (· % 24)) (p % 24) (j % 24) (k % 24)).a % 24 ∧
      (beta line p j k).b % 24 = (beta (line.map (· % 24)) (p % 24) (j % 24) (k % 24)).b % 24 := by
  cases line <;> simp only [beta, Option.map] <;> constructor <;> emod_congr

/-- and mod 6 on `p, x, j, k` mod 6 -/
theorem beta_congr6 (line : Option Int) (p j k : Int) :
    (beta line p j k).a % 6 = (beta (line.map (· % 6)) (p % 6) (j % 6) (k % 6)).a % 6 ∧
      (beta line p j k).b % 6 = (beta (line.map (· % 6)) (p % 6) (j % 6) (k % 6)).b % 6 := by
  cases line <;> simp only [beta, Option.map] <;> constructor <;> emod_congr

/-- the class of `b - z` mod `2√-3` depends only on `b` mod 6 -/
theorem inS_sub_congr (b b' : ZW) (ha : b.a % 6 = b'.a % 6) (hb : b.b % 6 = b'.b % 6) :
    ∀ z, inS (b - z) = inS (b' - z) := by
  intro z
  simp only [inS, sub_a, sub_b]
  have h1 : (b.a - z.a) % 2 = (b'.a - z.a) % 2 := by omega
  have h2 : (b.b - z.b) % 2 = (b'.b - z.b) % 2 := by omega
  have h3 : (b.a - z.a + (b.b - z.b)) % 3 = (b'.a - z.a + (b'.b - z.b)) % 3 := by omega
  rw [h1, h2, h3]

/-- `c(j, k) = ζ^m` when `β ≡ ζ (mod 2√-3)`, else 0 -/
def coef (line : Option Int) (p : Int) (m : Nat) (j k : Int) : ZW :=
  let b := beta line p j k
  if inS (b - 1) then 1
  else if inS (b - w) then pow w m
  else if inS (b - w * w) then pow (w * w) m
  else 0

/-- `c` is periodic mod 6 in `j` and `k`, and depends only on `p` and `x` mod 6. So the checks below at
`p = 7` and `x = 2, 5` cover every `p ≡ 1 (mod 6)` and every line `x + ω` with `x ≡ 2 (mod 3)`. -/
theorem coef_periodic (line : Option Int) (p : Int) (m : Nat) (j k : Int) :
    coef line p m j k = coef (line.map (· % 6)) (p % 6) m (j % 6) (k % 6) := by
  obtain ⟨ha, hb⟩ := beta_congr6 line p j k
  simp only [coef, inS_sub_congr _ _ ha hb]

/-- `tab(k, n) = Σ_{j < 6} (ζ₆^{nj} c(j, k) - ζ₆^{-nj} c(j, -k))`, which depends on `k, n` mod 6 -/
def tab (line : Option Int) (p : Int) (m k n : Nat) : ZW :=
  (List.range 6).foldl (fun acc j =>
    acc + pow z6 (n * j % 6) * coef line p m j (k % 6) -
      pow z6 ((6 - n * j % 6) % 6) * coef line p m j ((6 - k % 6) % 6)) 0

/-- `tab` on `k, n < 6`, computed once -/
def tabAll (line : Option Int) (p : Int) (m : Nat) : List (List ZW) :=
  (List.range 6).map fun k => (List.range 6).map fun n => tab line p m k n

/-- `T(M) = Σ_{kn = M} tab(k, n)`, so the coefficient of `e^{πiMz/3}` is `-(πi/3) T(M)` -/
def coefT (line : Option Int) (p : Int) (m M : Nat) : ZW :=
  let tb := tabAll line p m
  (List.range M).foldl (fun acc i =>
    if M % (i + 1) = 0 then acc + (tb.getD ((i + 1) % 6) []).getD (M / (i + 1) % 6) 0 else acc) 0

/-- the table lookup is `tab` itself -/
theorem tabAll_eq (line : Option Int) (p : Int) (m k n : Nat) :
    ((tabAll line p m).getD (k % 6) []).getD (n % 6) 0 = tab line p m k n := by
  have hk : k % 6 < 6 := Nat.mod_lt _ (by decide)
  have hn : n % 6 < 6 := Nat.mod_lt _ (by decide)
  simp only [tabAll, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    List.getElem?_range hn, Option.map_some, Option.getD_some]
  simp only [tab, Nat.mod_mod, Nat.mul_mod n, Nat.mul_mod (n % 6)]
  have e : ((k % 6 : Nat) : Int) % 6 = (k : Int) % 6 := by omega
  rw [e]

/-- `(d/3)` -/
def leg3 (d : Nat) : Int := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

/-- `r(n) = Σ_{d ∣ n} (d/3)`, so `Θ_K` has `6r(n)` terms of norm `n` -/
def r (n : Nat) : Int :=
  (List.range n).foldl (fun acc i => if n % (i + 1) = 0 then acc + leg3 (i + 1) else acc) 0

/-- `(-1)^x` with `x = 1` on the line `λ = 1` -/
def lineSign (line : Option Int) : Int :=
  match line with
  | some x => if x % 2 = 0 then 1 else -1
  | none => -1

/-- The README's coefficients, times `3i/π`. For `m = 1, 2` the coefficient of `e^{πiMz/3}` in
`Σ ζ^m/(j + kz)` is `π√3 r(M/4)` for `4 ∣ M`, 0 for `M ≡ 2 (mod 4)` and `∓(-1)^x πi r(M)` for odd `M`. For
`m = 0` it is that of `(π/(2√3)) Θ_K(z/3)`: `π√3 r(M/2)` for even `M`, 0 for odd `M`. -/
def expected (line : Option Int) (m M : Nat) : ZW :=
  if m = 0 then (if M % 2 = 0 then (3 * r (M / 2)) • (⟨1, 2⟩ : ZW) else 0)
  else if M % 4 = 0 then (3 * r (M / 4)) • (⟨1, 2⟩ : ZW)
  else if M % 2 = 0 then 0
  else ⟨3 * lineSign line * (if m = 1 then 1 else -1) * r M, 0⟩

/-- the check at every `M ≤ top` -/
def checkT (line : Option Int) (p : Int) (m top : Nat) : Bool :=
  (List.range top).all fun i => coefT line p m (i + 1) == expected line m (i + 1)

/-- The expansion of `E_1` and `E_2` (`m = 1, 2`) on the lines `x + ω` with `x ≡ 2, 5 (mod 6)` and on `λ = 1`,
at `p ≡ 1 (mod 6)`, for `M ≤ 200`. With `T = 3iC/π`, these are `(2√3ν/π) E_1 = a + √3 ηα` and
`(2√3ν/π) E_2 = a - √3 ηα`, coefficient by coefficient. -/
theorem expansion_E1_E2 :
    checkT (some 2) 7 1 200 ∧ checkT (some 5) 7 1 200 ∧ checkT none 7 1 200 ∧
    checkT (some 2) 7 2 200 ∧ checkT (some 5) 7 2 200 ∧ checkT none 7 2 200 := by
  decide +kernel

/-- and of `E_0`: `(2√3ν/π) E_0 = conj Θ_K(z/3)`, the README's closing remark -/
theorem expansion_E0 : checkT (some 2) 7 0 200 ∧ checkT (some 5) 7 0 200 ∧ checkT none 7 0 200 := by
  decide +kernel

/-- `Σ_j c(j, a)` -/
def colSum (line : Option Int) (p : Int) (m a : Nat) : ZW :=
  (List.range 6).foldl (fun acc (j : Nat) => acc + coef line p m j a) 0

/-- The constant term. `c(a, 0) = [a = 1]`, so the cotangent part `Σ_a c(a, 0) (π/6) cot(πa/6)` is
`(π/6) cot(π/6) = π/(2√3)`, and `(2√3/π) · π/(2√3) = 1` is the constant term of `Θ_K`. The other part,
`Σ_{a=1}^{5} (1 - 2a/6) Σ_j c(j, a)`, vanishes. -/
def constOK (line : Option Int) (p : Int) (m : Nat) : Bool :=
  (List.range 6).all (fun a => coef line p m a 0 == if a = 1 then 1 else 0) &&
    (List.range 5).foldl
      (fun acc (i : Nat) => acc + ((6 : Int) - 2 * ((i : Int) + 1)) • colSum line p m (i + 1)) 0 == 0

theorem expansion_constant :
    constOK (some 2) 7 0 ∧ constOK (some 5) 7 0 ∧ constOK none 7 0 ∧
    constOK (some 2) 7 1 ∧ constOK (some 5) 7 1 ∧ constOK none 7 1 ∧
    constOK (some 2) 7 2 ∧ constOK (some 5) 7 2 ∧ constOK none 7 2 := by
  decide +kernel

/-- `w(k, n)`: 1 for even `k`, and `c(1, k) + (-1)^n c(4, k)` for odd `k`. Only `j ≡ 1, 4 (mod 6)` carry
weight, and `sin(4πn/3) = (-1)^n sin(πn/3)`. -/
def wt (line : Option Int) (p : Int) (m k n : Nat) : ZW :=
  if k % 2 = 0 then 1 else coef line p m 1 k + (if n % 2 = 0 then 1 else -1 : Int) • coef line p m 4 k

/-- `S(M) = Σ_{kn = M} w(k, n) (-1)^{n+1} (n/3)`, using `2i sin(πn/3) = √-3 (-1)^{n+1} (n/3)` -/
def sumS (line : Option Int) (p : Int) (m M : Nat) : ZW :=
  (List.range M).foldl (fun acc i =>
    if M % (i + 1) = 0 then
      let n := M / (i + 1)
      acc + ((if n % 2 = 0 then -1 else 1) * leg3 n) • wt line p m (i + 1) n
    else acc) 0

/-- `T(M) = √-3 S(M)` for all `M ≤ top`, and `S(M) = 3r(M)` for even `M` -/
def checkS (line : Option Int) (p : Int) (m top : Nat) : Bool :=
  (List.range top).all fun i =>
    coefT line p m (i + 1) == (⟨1, 2⟩ : ZW) * sumS line p m (i + 1) &&
      ((i + 1) % 2 == 1 || sumS line p m (i + 1) == (⟨3 * r (i + 1), 0⟩ : ZW))

/-- The weights enter through `sin(πnj/3)` summed over `j ∈ {1, 4}`, and for even `M` the sum is `3r(M)`
(`= 3r(M/4)` for `4 ∣ M`, 0 for `M ≡ 2 mod 4`): the bracket `bracket_b` on the 2-part of `M`. -/
theorem expansion_sum_S :
    checkS (some 2) 7 1 200 ∧ checkS (some 5) 7 1 200 ∧ checkS none 7 1 200 ∧
    checkS (some 2) 7 2 200 ∧ checkS (some 5) 7 2 200 ∧ checkS none 7 2 200 := by
  decide +kernel

/-- the control: with `η` replaced by `-η` the check fails at `M = 1` -/
theorem expansion_control : coefT (some 2) 7 1 1 ≠ ⟨-3 * lineSign (some 2) * r 1, 0⟩ := by decide

end ThetaLaws
