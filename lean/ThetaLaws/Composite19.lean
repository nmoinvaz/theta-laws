import ThetaLaws.Twist
import ThetaLaws.Poisson

/-!
# Law (19) at composite `n`, and its fourth line

`proofs/composite-19.md` runs the proof of (19) at a squarefree `n` whose primes are `≡ 1 (mod 3)`. The line
of `u ∈ (ℤ/n)*` has `m = ∏_{p ∤ u - 1} p`, `n' = n/m`, `x ≡ (uw - w²)/(1 - u) (mod m)` with `x ≡ 2 (mod 3)`,
and `𝔟 = mℤ + n'(x + ω)ℤ`, so `β = mj + kn'(x + ω)`. The prime case is `m = p` or `m = 1`.

* `poisson_phase_comp`: the phase of the Poisson step with modulus `m` while `N(q) = n`, times `n'`.
* `betaComp_mod6`, `coefB_comp`: `β ≡ (nj + kx) + kω (mod 6)`, so the classes mod `2√-3`, and with them the
  expansions of `E_0, E_1, E_2`, are those of a prime line with `n` for `p`.
* `betaComp_scale`, `cTwB_scale`, `cTw_comp`: `n'β ≡ (nj + kx) + kω (mod 24)`, and the weight `(-2/Nβ)` on
  `β ≡ 1 (mod 2√-3)` does not change under `β ↦ n'β`. So the table of `E'` is that of a prime line with `n`
  for `p`, which `expansion_twist` covers through `cTw_periodic`.
* `cTw2`, `expansion_twist2`: the fourth line weighs `β` by `(2/Nβ)`. Its expansion
  `(2√3ν/π) E'' = a' - (-1/p) ηα'` is checked coefficient by coefficient for `M ≤ 200` at every line of
  `p ≡ 1, 7, 13, 19 (mod 24)`, with `cTw2_comp` for composite lines.
* `chi4_odd_pair`: `(-4/k)(-4/l) = (-1)^{(k - l)/2}` for odd `k, l`, the sign of the Poisson step of `T''_u`.

Hecke's limit, Hecke's expansion, Poisson summation, and the cancellation of the `β` that share a prime with `n`
stay hypotheses, as in the prime case.
-/

namespace ThetaLaws

open ZW

/-! ## The phase at a composite modulus -/

/-- The phase of the Poisson step with modulus `m`. Let `N(q) = n`, `Tr(q̄ g) = b` odd, `m ∣ N(g)` with `m` prime
to 6, `h` odd with `3h ≡ (1 - 2x) b (mod m)` and `x ≡ 2 (mod 3)`. Then for every `M, T`,
`12m ∣ 6hTM - (1 - 2x)(N(Mq + 2Tg) - nM²)`. -/
theorem poisson_phase_comp (q g : ZW) (n m h b x M T : Int) (hq : norm q = n) (htr : tr (conj q * g) = b)
    (hN0 : norm g % m = 0) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hh : h % 2 = 1) (hb : b % 2 = 1)
    (hx : x % 3 = 2) (hhb : (3 * h - (1 - 2 * x) * b) % m = 0) :
    (6 * h * T * M - (1 - 2 * x) * (norm (M • q + (2 * T) • g) - n * M * M)) % (12 * m) = 0 := by
  rw [norm_comb, hq, htr]
  generalize norm g = N0 at hN0
  have hL := (Int.mul_ediv_cancel_of_emod_eq_zero hhb).symm
  generalize (3 * h - (1 - 2 * x) * b) / m = L at hL
  have hN := (Int.mul_ediv_cancel_of_emod_eq_zero hN0).symm
  generalize N0 / m = N1 at hN
  subst hN
  obtain ⟨H, rfl⟩ : ∃ H, h = 2 * H + 1 := ⟨h / 2, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = 2 * B + 1 := ⟨b / 2, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, x = 3 * Y + 2 := ⟨x / 3, by omega⟩
  have e2 : 6 * (2 * H + 1) * T * M - (1 - 2 * (3 * Y + 2)) * (M * M * n + 2 * M * T * (2 * B + 1) +
      4 * (T * T) * (m * N1) - n * M * M) =
      2 * (6 * (M * T * (H + B + 1 + 2 * Y * B + Y) + T * T * (1 + 2 * Y) * (m * N1))) := by
    grind
  have ep : 6 * (M * T * (H + B + 1 + 2 * Y * B + Y) + T * T * (1 + 2 * Y) * (m * N1)) =
      m * (M * T * L + 6 * T * T * (1 + 2 * Y) * N1) := by
    grind
  have h6m := emod_six_mul (6 * (M * T * (H + B + 1 + 2 * Y * B + Y) + T * T * (1 + 2 * Y) * (m * N1))) m
    (Int.mul_emod_right _ _) (by rw [ep]; exact Int.mul_emod_right _ _) hm2 hm3
  rw [e2]
  have hK := (Int.mul_ediv_cancel_of_emod_eq_zero h6m).symm
  generalize (6 * (M * T * (H + B + 1 + 2 * Y * B + Y) + T * T * (1 + 2 * Y) * (m * N1))) / (6 * m) = K at hK
  rw [hK, show 2 * (6 * m * K) = (12 * m) * K by grind]
  exact Int.mul_emod_right _ _

/-- The composite phase `e^{πi h n' T M/m} = e^{πi (1 - 2x) n' (N(γ) - nM²)/(6m)}`: times `6m`, the two
exponents differ by a multiple of `12m`. -/
theorem poisson_phase_comp_n1 (q g : ZW) (n m n1 h b x M T : Int) (hq : norm q = n)
    (htr : tr (conj q * g) = b) (hN0 : norm g % m = 0) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hh : h % 2 = 1)
    (hb : b % 2 = 1) (hx : x % 3 = 2) (hhb : (3 * h - (1 - 2 * x) * b) % m = 0) :
    (6 * h * n1 * T * M - (1 - 2 * x) * n1 * (norm (M • q + (2 * T) • g) - n * M * M)) % (12 * m) = 0 := by
  have h0 := poisson_phase_comp q g n m h b x M T hq htr hN0 hm2 hm3 hh hb hx hhb
  have hK := (Int.mul_ediv_cancel_of_emod_eq_zero h0).symm
  generalize (6 * h * T * M - (1 - 2 * x) * (norm (M • q + (2 * T) • g) - n * M * M)) / (12 * m) = K at hK
  have e : 6 * h * n1 * T * M - (1 - 2 * x) * n1 * (norm (M • q + (2 * T) • g) - n * M * M) =
      n1 * (6 * h * T * M - (1 - 2 * x) * (norm (M • q + (2 * T) • g) - n * M * M)) := by grind
  rw [e, hK, show n1 * (12 * m * K) = (12 * m) * (n1 * K) by grind]
  exact Int.mul_emod_right _ _

/-! ## The lines of a composite `n` -/

/-- `β = mj + kn'(x + ω)` on the line with `m, n', x` -/
def betaComp (m n1 x j k : Int) : ZW := ⟨m * j + k * n1 * x, k * n1⟩

/-- a product of primes `≡ 1 (mod 3)` is `≡ 1 (mod 6)`, and then its square is `≡ 1 (mod 24)` -/
theorem sq_mod24 (n1 : Int) (h : n1 % 6 = 1) : (n1 * n1) % 24 = 1 := by
  have e : (n1 * n1) % 24 = ((n1 % 24) * (n1 % 24)) % 24 := Int.mul_emod n1 n1 24
  have : n1 % 24 = 1 ∨ n1 % 24 = 7 ∨ n1 % 24 = 13 ∨ n1 % 24 = 19 := by omega
  rcases this with h1 | h1 | h1 | h1 <;> rw [e, h1] <;> decide

/-- mod 6, `β` on a composite line is `β` on the prime line `x + ω` with `n = mn'` for `p` -/
theorem betaComp_mod6 (m n1 x j k : Int) (hm : m % 6 = 1) (hn : n1 % 6 = 1) :
    (betaComp m n1 x j k).a % 6 = (beta (some x) (m * n1) j k).a % 6 ∧
      (betaComp m n1 x j k).b % 6 = (beta (some x) (m * n1) j k).b % 6 := by
  simp only [betaComp, beta]
  constructor
  · have e1 : (m * j) % 6 = (m * n1 * j) % 6 := by
      rw [Int.mul_emod, hm, Int.mul_emod (m * n1), Int.mul_emod m n1, hm, hn]; simp
    have e2 : (k * n1 * x) % 6 = (k * x) % 6 := by
      rw [Int.mul_emod, Int.mul_emod k n1, hn, Int.mul_emod k x]; simp
    omega
  · rw [Int.mul_emod, hn]; simp

/-- `c(j, k)` of `E_m` on a raw `β` -/
def coefB (b : ZW) (mm : Nat) : ZW :=
  if inS (b - 1) then 1
  else if inS (b - w) then pow w mm
  else if inS (b - w * w) then pow (w * w) mm
  else 0

theorem coef_eq_coefB (line : Option Int) (p : Int) (mm : Nat) (j k : Int) :
    coef line p mm j k = coefB (beta line p j k) mm := rfl

/-- So the class weights of `E_0, E_1, E_2` on a composite line are those of the prime line `x + ω` with
`n` for `p`, and `expansion_E1_E2`, `expansion_E0` cover it. -/
theorem coefB_comp (m n1 x : Int) (mm : Nat) (j k : Int) (hm : m % 6 = 1) (hn : n1 % 6 = 1) :
    coefB (betaComp m n1 x j k) mm = coef (some x) (m * n1) mm j k := by
  obtain ⟨ha, hb⟩ := betaComp_mod6 m n1 x j k hm hn
  rw [coef_eq_coefB]
  simp only [coefB, inS_sub_congr _ _ ha hb]

/-- `n'β ≡ (nj + kx) + kω (mod 24)` -/
theorem betaComp_scale (m n1 x j k : Int) (hn : n1 % 6 = 1) :
    (n1 • betaComp m n1 x j k).a % 24 = (beta (some x) (m * n1) j k).a % 24 ∧
      (n1 • betaComp m n1 x j k).b % 24 = (beta (some x) (m * n1) j k).b % 24 := by
  have hsq := sq_mod24 n1 hn
  simp only [betaComp, beta, smul_a, smul_b]
  constructor
  · have e : n1 * (m * j + k * n1 * x) = m * n1 * j + k * x * (n1 * n1) := by grind
    rw [e]
    apply emod_add rfl
    rw [Int.mul_emod, hsq]; simp
  · have e : n1 * (k * n1) = k * (n1 * n1) := by grind
    rw [e, Int.mul_emod, hsq]; simp

/-- the weight of `E'` does not change under `β ↦ n'β` for `n' ≡ 1 (mod 6)`: the class mod `2√-3` is kept,
and `N(n'β) = n'² N(β)` with `n'² ≡ 1 (mod 8)` -/
theorem cTwB_scale (b : ZW) (n1 : Int) (hn : n1 % 6 = 1) : cTwB (n1 • b) = cTwB b := by
  have hsq := sq_mod24 n1 hn
  have h1 : (n1 * b.a) % 2 = b.a % 2 := by
    rw [Int.mul_emod, show n1 % 2 = 1 by omega]; simp
  have h2 : (n1 * b.b) % 2 = b.b % 2 := by
    rw [Int.mul_emod, show n1 % 2 = 1 by omega]; simp
  have h3 : (n1 * b.a + n1 * b.b) % 3 = (b.a + b.b) % 3 := by
    rw [show n1 * b.a + n1 * b.b = n1 * (b.a + b.b) by grind, Int.mul_emod, show n1 % 3 = 1 by omega]; simp
  have hN : norm (n1 • b) = (n1 * n1) * norm b := by
    simp only [norm, smul_a, smul_b]; grind
  have h4 : chi8 (norm (n1 • b)) = chi8 (norm b) := by
    apply chi8_congr
    rw [hN, Int.mul_emod, show (n1 * n1) % 8 = 1 by omega]; simp
  simp only [cTwB, smul_a, smul_b, h1, h2, h3, h4]

/-- So the table of `E'` on a composite line is the table of the prime line `x + ω` with `n` for `p`. -/
theorem cTw_comp (m n1 x j k : Int) (hn : n1 % 6 = 1) :
    cTwB (betaComp m n1 x j k) = cTw (some x) (m * n1) j k := by
  rw [← cTwB_scale _ n1 hn]
  obtain ⟨ha, hb⟩ := betaComp_scale m n1 x j k hn
  exact cTwB_congr _ _ ha hb

/-! ## The fourth line: weights `(2/Nβ)` -/

/-- `χ₈(n) = (2/n)`: `+1` for `n ≡ ±1`, `-1` for `n ≡ ±3 (mod 8)`, 0 for even `n` -/
def chi8p (n : Int) : Int :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

theorem chi8p_congr {a b : Int} (h : a % 8 = b % 8) : chi8p a = chi8p b := by
  unfold chi8p; rw [h]

/-- `c''(β) = (2/Nβ)` when `β ≡ 1 (mod 2√-3)`, else 0 -/
def cTw2B (b : ZW) : Int :=
  if b.a % 2 = 1 ∧ b.b % 2 = 0 ∧ (b.a + b.b) % 3 = 1 then chi8p (norm b) else 0

def cTw2 (line : Option Int) (p j k : Int) : Int := cTw2B (beta line p j k)

theorem cTw2B_congr (b b' : ZW) (ha : b.a % 24 = b'.a % 24) (hb : b.b % 24 = b'.b % 24) :
    cTw2B b = cTw2B b' := by
  have h1 : b.a % 2 = b'.a % 2 := by omega
  have h2 : b.b % 2 = b'.b % 2 := by omega
  have h3 : (b.a + b.b) % 3 = (b'.a + b'.b) % 3 := by omega
  have h4 : chi8p (norm b) = chi8p (norm b') := by
    apply chi8p_congr; simp only [norm]; emod_congr
  simp only [cTw2B, h1, h2, h3, h4]

/-- `c''` is periodic mod 24 in `j, k` and depends only on `p, x` mod 24 -/
theorem cTw2_periodic (line : Option Int) (p j k : Int) :
    cTw2 line p j k = cTw2 (line.map (· % 24)) (p % 24) (j % 24) (k % 24) := by
  obtain ⟨ha, hb⟩ := beta_congr24 line p j k
  exact cTw2B_congr _ _ ha hb

theorem cTw2B_scale (b : ZW) (n1 : Int) (hn : n1 % 6 = 1) : cTw2B (n1 • b) = cTw2B b := by
  have hsq := sq_mod24 n1 hn
  have h1 : (n1 * b.a) % 2 = b.a % 2 := by
    rw [Int.mul_emod, show n1 % 2 = 1 by omega]; simp
  have h2 : (n1 * b.b) % 2 = b.b % 2 := by
    rw [Int.mul_emod, show n1 % 2 = 1 by omega]; simp
  have h3 : (n1 * b.a + n1 * b.b) % 3 = (b.a + b.b) % 3 := by
    rw [show n1 * b.a + n1 * b.b = n1 * (b.a + b.b) by grind, Int.mul_emod, show n1 % 3 = 1 by omega]; simp
  have hN : norm (n1 • b) = (n1 * n1) * norm b := by
    simp only [norm, smul_a, smul_b]; grind
  have h4 : chi8p (norm (n1 • b)) = chi8p (norm b) := by
    apply chi8p_congr
    rw [hN, Int.mul_emod, show (n1 * n1) % 8 = 1 by omega]; simp
  simp only [cTw2B, smul_a, smul_b, h1, h2, h3, h4]

theorem cTw2_comp (m n1 x j k : Int) (hn : n1 % 6 = 1) :
    cTw2B (betaComp m n1 x j k) = cTw2 (some x) (m * n1) j k := by
  rw [← cTw2B_scale _ n1 hn]
  obtain ⟨ha, hb⟩ := betaComp_scale m n1 x j k hn
  exact cTw2B_congr _ _ ha hb

set_option synthInstance.maxSize 4000 in
/-- the table for `(2/N) = ±(-2/N)` at `N = A² - AB + B²`, over residues mod 8 -/
theorem chi8p_table : ∀ a : Nat, a < 8 → ∀ k : Nat, k < 8 → (a : Int) % 2 = 1 → (k : Int) % 2 = 0 →
    chi8p (norm ⟨a, k⟩) = (if (k : Int) % 4 = 0 then 1 else -1) * chi8 (norm ⟨a, k⟩) := by
  decide +kernel

/-- For `β = A + Bω` with `A` odd and `B` even, `N β ≡ 1 - B (mod 4)`, so `(2/Nβ) = (-2/Nβ)` at `4 ∣ B` and
`-(-2/Nβ)` at `B ≡ 2 (mod 4)` -/
theorem chi8p_norm (A B : Int) (hA : A % 2 = 1) (hB : B % 2 = 0) :
    chi8p (norm ⟨A, B⟩) = (if B % 4 = 0 then 1 else -1) * chi8 (norm ⟨A, B⟩) := by
  have h := chi8p_table (A % 8).toNat (by omega) (B % 8).toNat (by omega) (by omega) (by omega)
  have eA : (((A % 8).toNat : Nat) : Int) = A % 8 := Int.toNat_of_nonneg (by omega)
  have eB : (((B % 8).toNat : Nat) : Int) = B % 8 := Int.toNat_of_nonneg (by omega)
  rw [eA, eB] at h
  have hn : norm ⟨A, B⟩ % 8 = norm ⟨A % 8, B % 8⟩ % 8 := by simp only [norm]; emod_congr
  rw [chi8p_congr hn, chi8_congr hn, show B % 4 = B % 8 % 4 by omega]
  exact h

/-- So `c''(β) = c'(β)` at `4 ∣ B` and `-c'(β)` at `B ≡ 2 (mod 4)`. On a line `B = kn'` with `n'` odd, this is
`k ≡ 0` or `2 (mod 4)`: the parts `Θ_K(8z/3) - A(2z/3)` and `α'` of the expansion of `E'`, so
`(2√3ν/π) E'' = a' - (-1/n) ηα'`. -/
theorem cTw2B_eq (b : ZW) : cTw2B b = (if b.b % 4 = 0 then 1 else -1) * cTwB b := by
  unfold cTw2B cTwB
  by_cases h : b.a % 2 = 1 ∧ b.b % 2 = 0 ∧ (b.a + b.b) % 3 = 1
  · simp only [h, and_self, ↓reduceIte]
    exact chi8p_norm b.a b.b h.1 h.2.1
  · simp [h]

/-- `tab''(k, n) = Σ_{j < 24} (ζ^{nj} c''(j, k) - ζ^{-nj} c''(j, -k))` -/
def tabTw2 (line : Option Int) (p : Int) (k n : Nat) : Z24 :=
  (List.range 24).foldl (fun acc (j : Nat) =>
    let c1 := cTw2 line p j (k % 24)
    let c2 := cTw2 line p j ((24 - k % 24) % 24)
    let acc := if c1 = 0 then acc else acc + c1 • Z24.xpow (n * j % 24)
    if c2 = 0 then acc else acc + (-c2) • Z24.xpow ((24 - n * j % 24) % 24)) Z24.zero

def tabTw2All (line : Option Int) (p : Int) : List (List Z24) :=
  (List.range 24).map fun k => (List.range 24).map fun n => tabTw2 line p k n

/-- `T''(M) = Σ_{kn = M} tab''(k, n)`; the coefficient of `e^{2πiMz/24}` is `-(πi/12) T''(M)` -/
def coefTw2 (line : Option Int) (p : Int) (M : Nat) : Z24 :=
  let tb := tabTw2All line p
  (List.range M).foldl (fun acc i =>
    if M % (i + 1) = 0 then acc + (tb.getD ((i + 1) % 24) []).getD (M / (i + 1) % 24) Z24.zero
    else acc) Z24.zero

/-- the coefficient of `Θ_K(8z/3) - A(2z/3) - (-1/p) η̄ A_χ(z/6)`, times `2√-3`: `expectedTw` with the
`A_χ` part negated -/
def expectedTw2 (line : Option Int) (p : Int) (M : Nat) : Z24 :=
  let A : Int := (if M % 64 = 0 then 6 * r (M / 64) else 0) - (if M % 32 = 16 then 2 * r (M / 16) else 0)
  let B : Int := if M % 8 = 4 then chi4 p * lineSign line * 2 * r (M / 4) * chi4 (M / 4 : Nat) else 0
  (2 * A) • (Z24.xpow 0 + (2 : Int) • Z24.xpow 8) + (2 * B) • (Z24.xpow 6 + (2 : Int) • Z24.xpow 14)

def checkTw2 (line : Option Int) (p : Int) (top : Nat) : Bool :=
  (List.range top).all fun i => coefTw2 line p (i + 1) == expectedTw2 line p (i + 1)

def checkTw2All (p : Int) (top : Nat) : Bool :=
  checkTw2 none p top && [2, 5, 8, 11, 14, 17, 20, 23].all fun x => checkTw2 (some x) p top

/-- The expansion of the fourth line, `(2√3ν/π) E'' = a' - (-1/p) ηα'`, coefficient by coefficient for
`M ≤ 200` at every line of `p ≡ 7 (mod 24)` -/
theorem expansion_twist2_7 : checkTw2All 7 200 := by decide +kernel

theorem expansion_twist2_13 : checkTw2All 13 200 := by decide +kernel

theorem expansion_twist2_19 : checkTw2All 19 200 := by decide +kernel

theorem expansion_twist2_73 : checkTw2All 73 200 := by decide +kernel

/-- with `cTw2_periodic` and `cTw2_comp`, every `n` and every line -/
theorem expansion_twist2 :
    checkTw2All 7 200 ∧ checkTw2All 13 200 ∧ checkTw2All 19 200 ∧ checkTw2All 73 200 :=
  ⟨expansion_twist2_7, expansion_twist2_13, expansion_twist2_19, expansion_twist2_73⟩

def colSumTw2 (line : Option Int) (p : Int) (a : Nat) : Int :=
  (List.range 24).foldl (fun acc (j : Nat) => acc + cTw2 line p j a) 0

/-- the constant term is that of `E'`: `c''(a, 0) = [a ≡ 1 mod 6]` and the column sums cancel -/
def constTw2OK (line : Option Int) (p : Int) : Bool :=
  (List.range 24).all (fun a => cTw2 line p a 0 == if a % 6 = 1 then 1 else 0) &&
    (List.range 23).foldl (fun acc (i : Nat) => acc + (24 - 2 * ((i : Int) + 1)) * colSumTw2 line p (i + 1)) 0 == 0

theorem expansion_twist2_constant :
    [7, 13, 19, 73].all fun p => constTw2OK none p && [2, 5, 8, 11, 14, 17, 20, 23].all fun x =>
      constTw2OK (some x) p := by
  decide +kernel

/-- the control: with the sign of `E'`, `+(-1/p) ηα'`, the check fails at `M = 4` -/
theorem expansion_twist2_control : coefTw2 (some 2) 7 4 ≠ expectedTw (some 2) 7 4 := by
  decide +kernel

/-! ## The sign of `T''_u` -/

/-- `(-4/k)(-4/l) = (-1)^{(k - l)/2}` for odd `k, l` -/
theorem chi4_odd_pair (k l : Int) (hk : k % 2 = 1) (hl : l % 2 = 1) :
    chi4 k * chi4 l = negOnePow ((k - l) / 2) := by
  have hk' : k % 4 = 1 ∨ k % 4 = 3 := by omega
  have hl' : l % 4 = 1 ∨ l % 4 = 3 := by omega
  unfold chi4 negOnePow
  rcases hk' with h1 | h1 <;> rcases hl' with h2 | h2
  · have : (k - l) / 2 % 2 = 0 := by omega
    simp [h1, h2, this]
  · have : (k - l) / 2 % 2 = 1 := by omega
    simp [h1, h2, this]
  · have : (k - l) / 2 % 2 = 1 := by omega
    simp [h1, h2, this]
  · have : (k - l) / 2 % 2 = 0 := by omega
    simp [h1, h2, this]

/-- The Poisson step of `T''_u` sums `l` over a class mod `2m` with `l` odd; with `d = k - l = 2n'e`, the class of
`s = l + n'e` is `s₀ ≡ h n' e (mod m)`, `s₀ ≡ 1 + e (mod 2)`. Then `s₀ ≡ h n' e + m (mod 2m)`, so its phase
`e^{πi t s₀/m}` is that of `T_u` times `(-1)^t`, which with `(-1)^e` from `chi4_odd_pair` makes
`√(2√3) T''_u = (n/m)(a' - (-1/n) ηα')`. -/
theorem s0_shift (s0 h n1 e m : Int) (hm : m % 2 = 1) (hh : h % 2 = 1) (hn : n1 % 2 = 1)
    (h1 : (s0 - h * n1 * e) % m = 0) (h2 : s0 % 2 = (1 + e) % 2) : (s0 - h * n1 * e - m) % (2 * m) = 0 := by
  have hp : (h * n1 * e) % 2 = e % 2 := by
    rw [Int.mul_emod, Int.mul_emod h n1, hh, hn]; simp
  have hY := (Int.mul_ediv_cancel_of_emod_eq_zero h1).symm
  generalize (s0 - h * n1 * e) / m = Y at hY
  generalize h * n1 * e = X at hp hY ⊢
  have hodd : (m * Y) % 2 = 1 := by
    have := hY
    generalize m * Y = MY at this ⊢
    omega
  have hY2 : Y % 2 = 1 := by
    have : Y % 2 = 0 ∨ Y % 2 = 1 := by omega
    rcases this with h0 | h0
    · rw [Int.mul_emod, h0] at hodd; simp at hodd
    · exact h0
  obtain ⟨Z, rfl⟩ : ∃ Z, Y = 2 * Z + 1 := ⟨Y / 2, by omega⟩
  rw [show s0 - X - m = (2 * m) * Z by grind]
  exact Int.mul_emod_right _ _

end ThetaLaws
