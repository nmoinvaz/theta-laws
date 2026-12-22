import ThetaLaws.Congruent.Jacobi

/-!
# The Atkin–Lehner involutions: laws (236), (242), (249), (250) and the pairing of (233)

`proofs/atkin-lehner.md`. Theorem AL, Poisson summation for `θ_Q` under `W_m`, is analytic and stays on the page,
with the transformation law of `θ_Q` on `Γ₀(n)` (Iwaniec, *Topics in Classical Automorphic Forms*, Theorem 10.9),
Gauss's sum and the bijection of Gross–Kohnen–Zagier. This library proves the finite steps after it. Points of
`K = ℚ(√-d)` are integer pairs `(u + v√-d)/2`, and a symbol at a prime `𝔭` of degree 1 is the Jacobi symbol of the
residue, with `√-d ↦ b`. The laws of the Jacobi symbol are the hypothesis `Jacobi`
(`ThetaLaws.Congruent.Jacobi`), and (232), proved on `proofs/psi-reciprocity.md`, is a hypothesis of
`cross_of_232`.

## Formalized, by step of the proof

- Lemma H: `lemmaH`, the matrix `M` with `det M = m`, `Mτ = τ'`, `j(M, τ) = μ`, and `γ = W_m M⁻¹` integral of
  determinant 1, with the two identities for `δ`.
- Lemma S: `lemmaS`, `(m/m')(δ/n) = (mw/m')(-1/m)(b/m)(ū/m)`.
- Lemma P: `lemmaP1` from `sym_v` at `p ≡ 1`, and `lemmaP3` from `sym_qN` at `p ≡ 3 (mod 4)`.
- The product: `residue_mul`, `cross_of_232`, `product`, `prod_mod4`, `jacobi_prod`, and `law236` for `ε_m`.
- The pairing of (233): `pairing_matrix` and `pairing_symbol`.
- (249): `form249`, the form of `W_m τ` and the lattice `⟨m, Nτ⟩`.
- (250): `gamma250`, the matrix and `λ₀ (Nkτ - B) = -aNτ̄`, and `sign250` with `sym_qN`.
- (242), over `ℚ(√-2)`: Lemmas H and S at `d = 8`, Lemma P′ as `lemmaP8_1` with `sym_y` and `lemmaP8_3`, `product`
  at `κ = 1`, `prod_mod8`, and `law242` for `ε_m`. (232) over `ℚ(√-2)` is a hypothesis of `cross_of_232`, and
  the normalization of Hashimoto, Long and Yang, `x ≡ 5, 7 (mod 8)` at `y` odd, one of `lemmaP8_3`.
-/

namespace ThetaLaws.AtkinLehner

open ThetaLaws.Congruent

theorem cancel {m x y : Int} (hm : m ≠ 0) (h : m * x = m * y) : x = y := Int.eq_of_mul_eq_mul_left hm h

theorem even_sq_mod4 {x : Int} (hx : x % 2 = 0) : x * x % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
  rw [show 2 * k * (2 * k) = 4 * (k * k) by grind]; omega

theorem mul_mod_of {q B : Int} (r k : Int) (hB : B % k = r) : q * B % k = q * r % k := by
  rw [Int.mul_emod, Int.mul_emod q r k, ← hB, Int.emod_emod]

/-- `u₁² + q v₁² = a² N` with `q ≡ N ≡ 3 (mod 4)` and `u₁ + v₁` odd: `u₁` is even, `v₁` and `a` odd, and
`u₁² + q ≡ N (mod 8)` -/
theorem two_adic {u₁ v₁ a q N : Int} (h : u₁ * u₁ + q * (v₁ * v₁) = a * a * N) (hq : q % 4 = 3) (hN : N % 4 = 3)
    (hp : (u₁ + v₁) % 2 = 1) : u₁ % 2 = 0 ∧ v₁ % 2 = 1 ∧ a % 2 = 1 ∧ (u₁ * u₁ + q) % 8 = N % 8 := by
  have hC : a * a * N = N * (a * a) := by grind
  rw [hC] at h
  by_cases hv : v₁ % 2 = 0
  · have hu : u₁ % 2 = 1 := by omega
    have h1 := odd_sq_mod8 hu
    have h2 := mul_mod_of (q := q) 0 4 (even_sq_mod4 hv)
    by_cases ha : a % 2 = 0
    · have h3 := mul_mod_of (q := N) 0 4 (even_sq_mod4 ha); omega
    · have h3 := mul_mod_of (q := N) 1 8 (odd_sq_mod8 (by omega : a % 2 = 1)); omega
  · have hv' : v₁ % 2 = 1 := by omega
    have hu : u₁ % 2 = 0 := by omega
    have h1 := even_sq_mod4 hu
    have h2 := mul_mod_of (q := q) 1 8 (odd_sq_mod8 hv')
    by_cases ha : a % 2 = 0
    · have h3 := mul_mod_of (q := N) 0 4 (even_sq_mod4 ha); omega
    · have h3 := mul_mod_of (q := N) 1 8 (odd_sq_mod8 (by omega : a % 2 = 1))
      refine ⟨hu, hv', by omega, by omega⟩

theorem one_pow' : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | n + 1 => by rw [Int.pow_succ, one_pow' n]; rfl

theorem unit_of {x y : Int} (h : x * y = 1) : x * x = 1 := by
  by_cases hx : 0 ≤ x
  · rw [Int.eq_one_of_mul_eq_one_right hx h]; rfl
  · have : -x = 1 := Int.eq_one_of_mul_eq_one_right (by omega) (by rw [Int.neg_mul_neg]; exact h)
    rw [show x = -1 by omega]; rfl

theorem pm_one {x : Int} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have h1 := unit_of h
  by_cases hx : 0 ≤ x
  · exact Or.inl (Int.eq_one_of_mul_eq_one_right hx h)
  · have : -x = 1 := Int.eq_one_of_mul_eq_one_right (by omega) (by rw [Int.neg_mul_neg]; exact h)
    exact Or.inr (by omega)

/-! ## Lemma H -/

/-- **Lemma H.** `M = (M₁₁, y; vn, mw)` with `M₁₁ = m(w - vt')` and `y = wt - vc` has `det M = m`, takes
`τ = (-b + √-d)/(2n)` to `τ' = (-b' + √-d)/(2n)` with `j(M, τ) = μ = (u + v√-d)/2`, and `γ = W_m M⁻¹`, with
`W_m = (mα, β; n, m)`, is the integer matrix `(γ₁₁, γ₁₂; γ₂₁, δ)` of determinant 1, with `n ∣ γ₂₁`. `Mτ = τ'` is
`M₁₁τ + y = τ'μ` in its `√-d` and rational parts, and `W_m adj(M) = mγ` entry by entry. `mw - vb = (u - vb)/2` is
the residue of `μ̄` at the primes of `𝔑`. -/
theorem lemmaH {m m' n α β u v b b' c t t' w d y M₁₁ δ γ₁₁ γ₁₂ γ₂₁ : Int}
    (hn : n = m * m') (hW : m * α - m' * β = 1) (hw : u + v * b = 2 * (m * w))
    (ht : b - b' = 2 * (m' * t)) (ht' : b + b' = 2 * (m * t')) (hc : b * b + d = 4 * (n * c))
    (hu : u * u + d * (v * v) = 4 * m) (hm : m ≠ 0)
    (hy : y = w * t - v * c) (hM : M₁₁ = m * (w - v * t')) (hδ : δ = M₁₁ - m' * y)
    (h₁₁ : γ₁₁ = m * α * w - β * v * m') (h₁₂ : γ₁₂ = β * (w - v * t') - α * y) (h₂₁ : γ₂₁ = n * (w - v)) :
    M₁₁ * (m * w) - y * (v * n) = m ∧
    -v * b + 2 * (m * w) = u ∧
    2 * M₁₁ = u - v * b' ∧
    -2 * b * M₁₁ + 4 * n * y = -b' * u - v * d ∧
    m * γ₁₁ = m * α * (m * w) - β * (v * n) ∧
    m * γ₁₂ = -(m * α) * y + β * M₁₁ ∧
    m * γ₂₁ = n * (m * w) - m * (v * n) ∧
    m * δ = -n * y + m * M₁₁ ∧
    γ₁₁ * δ - γ₁₂ * γ₂₁ = 1 ∧
    δ = (m * w - v * b) + m' * (v * t - y) ∧
    v * δ = 1 + m * (v * w - v * v * t' - w * w + v * w * t') := by
  have hu' : u = 2 * (m * w) - v * b := by omega
  have hd : d = 4 * (n * c) - b * b := by omega
  have hb' : b' = b - 2 * (m' * t) := by omega
  have hb : b = m' * t + m * t' := by omega
  subst hn hu' hd hb' hy hM hδ h₁₁ h₁₂ h₂₁
  have hK : m * w * w - w * v * b + m' * c * v * v = 1 := by
    apply cancel (m := 4 * m) (by omega)
    grind
  subst hb
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
    by grind⟩

/-! ## Lemma S -/

/-- **Lemma S**, with the identities of Lemma H: `(m/m')(δ/n) = (mw/m')(-1/m)(b/m)(ū/m)`, where `ū = mw - vb` is
the residue of `μ̄` and `mw` that of `μ` at the primes of `𝔑`, and `b` that of `√-d`. `m w ū = m - n c v²` is
`det M = m`. -/
theorem lemmaS (S : Jacobi) {m m' : Nat} {δ v w b c K₁ K₂ : Int} (hm : m % 2 = 1) (hm' : m' % 2 = 1)
    (hδ : δ = (m * w - v * b) + m' * K₁) (hvδ : v * δ = 1 + m * K₂)
    (hdet : m * w * (m * w - v * b) = m - (m * m' : Nat) * c * (v * v))
    (hu : Nat.Coprime (m * w - v * b).natAbs m') (hb : Nat.Coprime b.natAbs m)
    (hub : Nat.Coprime (m * w - v * b).natAbs m) :
    S.J m m' * S.J δ (m * m') = S.J (m * w) m' * S.J (-1) m * S.J b m * S.J (m * w - v * b) m := by
  have e1 : S.J δ m' = S.J (m * w - v * b) m' := by
    rw [hδ, show (m * w - v * b) + m' * K₁ = (m * w - v * b) + K₁ * m' by grind, S.period _ _ _ hm']
  have e2 : S.J v m * S.J δ m = 1 := by
    rw [← S.mul _ _ _ hm, hvδ, show 1 + (m : Int) * K₂ = 1 + K₂ * m by grind, S.period _ _ _ hm, S.one hm]
  have e3 : S.J (m * w - v * b) m = S.J (-1) m * S.J v m * S.J b m := by
    rw [show m * w - v * b = (-1) * v * b + w * m by grind, S.period _ _ _ hm, S.mul _ _ _ hm, S.mul _ _ _ hm]
  have e4 : S.J (m : Int) m' = S.J (m * w) m' * S.J (m * w - v * b) m' := by
    have hr : m * w * (m * w - v * b) + (m * c * (v * v)) * m' = (m : Int) := by push_cast at hdet; grind
    have h := S.period (m * w * (m * w - v * b)) (m * c * (v * v)) m' hm'
    rw [hr] at h
    rw [h, S.mul _ _ _ hm']
  have s1 := S.sign _ _ hm' hu
  have s2 := S.sign _ _ hm hb
  have s3 := S.sign _ _ hm hub
  have s4 := unit_of e2
  have s5 : S.J (-1) m * S.J (-1) m = 1 := by rw [S.neg_one m hm]; split <;> decide
  rw [S.mul_mod _ _ _ hm hm', e1, e4]
  rcases s1 with h1 | h1 <;> rcases s2 with h2 | h2 <;> rcases s3 with h3 | h3 <;> rw [h1] <;> grind

/-! ## Lemma P -/

/-- **`(u/qN) = 1`** at `u² + qv² = 4a²N` with `q ≡ N ≡ 3 (mod 4)`, for `u = 2^e u'` with `u'` odd and prime to
`qN`, `v` and `2aN`, and `u₁ + v₁` odd where `u = 2u₁`, `v = 2v₁`: the odd part by reciprocity from
`qNv² ≡ (2aN)² (mod u')`, the power of 2 by `u₁² + q ≡ N (mod 8)`. Lemma P at `p ≡ 3 (mod 4)` and (250) use it. -/
theorem sym_qN (S : Jacobi) {q N e : Nat} {u v a u' : Int} (hq : q % 4 = 3) (hN : N % 4 = 3)
    (h : u * u + (q : Int) * (v * v) = 4 * (a * a) * (N : Int)) (hu : u = 2 ^ e * u') (hu' : u' % 2 = 1)
    (hc1 : Nat.Coprime u'.natAbs (q * N)) (hc2 : Nat.Coprime v.natAbs u'.natAbs)
    (hc3 : Nat.Coprime (2 * a * N).natAbs u'.natAbs)
    (hprim : ∀ u₁ v₁, u = 2 * u₁ → v = 2 * v₁ → (u₁ + v₁) % 2 = 1) :
    S.J u (q * N) = 1 := by
  have hqN4 : (q * N) % 4 = 1 := by rw [Nat.mul_mod, hq, hN]
  have hqN2 : (q * N) % 2 = 1 := by omega
  have hn2 : u'.natAbs % 2 = 1 := by omega
  have hA : S.J u' (q * N) = 1 := by
    have hr : ((q * N : Nat) : Int) * (v * v) =
        (2 * a * N) * (2 * a * N) + (-(2 ^ e * 2 ^ e * (N : Int) * u'.natAbs)) * u'.natAbs := by
      have hsq := Int.natAbs_mul_self' u'
      rw [hu] at h; push_cast; grind
    have h1 : S.J (((q * N : Nat) : Int) * (v * v)) u'.natAbs = 1 := by
      rw [hr, S.period _ _ _ hn2, S.sq hn2 hc3]
    rw [S.mul _ _ _ hn2, S.sq hn2 hc2, Int.mul_one] at h1
    have hrec := S.recip u'.natAbs (q * N) hn2 hqN2 hc1
    simp only [show ¬(u'.natAbs % 4 = 3 ∧ q * N % 4 = 3) by omega, ↓reduceIte] at hrec
    rw [h1, Int.mul_one] at hrec
    rw [S.split_sgn u' hqN2, S.sgn_val u' hqN2, hrec]
    simp [hqN4]
  have hB : S.J u (q * N) = S.J 2 (q * N) ^ e := by rw [hu, S.two_pow_mul e u' hqN2, hA, Int.mul_one]
  rw [hB]
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hu2 : u = 2 * (2 ^ k * u') := by rw [hu, Int.pow_succ]; grind
  have hue : u % 2 = 0 := by omega
  have h4 : (4 * (a * a) * (N : Int)) % 4 = 0 := by
    rw [show 4 * (a * a) * (N : Int) = 4 * (a * a * N) by grind]; omega
  have hve : v % 2 = 0 := by
    by_cases hv0 : v % 2 = 0
    · exact hv0
    · have hv : v % 2 = 1 := by omega
      have h1 := even_sq_mod4 hue
      have h2 := mul_mod_of (q := (q : Int)) 1 8 (odd_sq_mod8 hv)
      omega
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v = 2 * v₁ := ⟨v / 2, by omega⟩
  have h' : (2 ^ k * u') * (2 ^ k * u') + (q : Int) * (v₁ * v₁) = a * a * N := by
    apply cancel (m := 4) (by decide); rw [hu2, hv₁] at h; grind
  obtain ⟨hu1e, -, -, h8⟩ := two_adic h' (by omega) (by omega) (hprim _ v₁ hu2 hv₁)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hu1e; omega
    · exact h0
  have hsq := sq_two_pow_mod hu' hk
  by_cases hk1 : k = 1
  · subst hk1
    have := S.two_sq hqN2
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; exact this
  · rw [show (if k = 1 then (4 : Int) else 0) = 0 by simp [hk1]] at hsq
    have hqN8 : q % 8 = N % 8 := by omega
    have h2 : S.J 2 (q * N) = 1 := by
      rw [S.mul_mod 2 q N (by omega) (by omega), S.two q (by omega), S.two N (by omega), hqN8]
      split <;> decide
    rw [h2]; exact one_pow' _

/-- `(v/p) = 1` at `u² + dv² = 4p` with `p ≡ 1`, `d ≡ 3 (mod 4)`, for `v = 2^f v'`, `v'` odd and prime to `u` and
`p`: the odd part by reciprocity from `4p ≡ u² (mod v')`, the power of 2 by `p mod 8`. -/
theorem sym_v (S : Jacobi) {p d f : Nat} {u v v' : Int} (hp : p % 4 = 1) (hd : d % 4 = 3)
    (h : u * u + (d : Int) * (v * v) = 4 * (p : Int)) (hv : v = 2 ^ f * v') (hv' : v' % 2 = 1)
    (hc1 : Nat.Coprime v'.natAbs p) (hc2 : Nat.Coprime u.natAbs v'.natAbs) : S.J v p = 1 := by
  have hp2 : p % 2 = 1 := by omega
  have hn2 : v'.natAbs % 2 = 1 := by omega
  have hA : S.J v' p = 1 := by
    have hr : (4 : Int) * (p : Int) = u * u + ((d : Int) * 2 ^ f * 2 ^ f * v'.natAbs) * v'.natAbs := by
      have hsq := Int.natAbs_mul_self' v'
      rw [hv] at h; grind
    have h4 : S.J 4 v'.natAbs = 1 := by
      have hc : Nat.Coprime (2 : Int).natAbs v'.natAbs := by
        show Nat.gcd 2 v'.natAbs = 1; rw [Nat.gcd_rec, hn2]; rfl
      have := S.sq (a := 2) hn2 hc; simpa using this
    have h1 : S.J (4 * (p : Int)) v'.natAbs = 1 := by rw [hr, S.period _ _ _ hn2, S.sq hn2 hc2]
    rw [S.mul _ _ _ hn2, h4, Int.one_mul] at h1
    have hrec := S.recip v'.natAbs p hn2 hp2 hc1
    simp only [show ¬(v'.natAbs % 4 = 3 ∧ p % 4 = 3) by omega, ↓reduceIte] at hrec
    rw [h1, Int.mul_one] at hrec
    rw [S.split_sgn v' hp2, S.sgn_val v' hp2, hrec]
    simp [hp]
  have hB : S.J v p = S.J 2 p ^ f := by rw [hv, S.two_pow_mul f v' hp2, hA, Int.mul_one]
  rw [hB]
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf; simp
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  have hv2 : v = 2 * (2 ^ k * v') := by rw [hv, Int.pow_succ]; grind
  have hve : v % 2 = 0 := by omega
  have hue : u % 2 = 0 := by
    by_cases hu0 : u % 2 = 0
    · exact hu0
    · have h1 := odd_sq_mod8 (by omega : u % 2 = 1)
      have h2 := mul_mod_of (q := (d : Int)) 0 4 (even_sq_mod4 hve)
      omega
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u = 2 * u₁ := ⟨u / 2, by omega⟩
  have h' : u₁ * u₁ + (d : Int) * ((2 ^ k * v') * (2 ^ k * v')) = p := by
    apply cancel (m := 4) (by decide); rw [hu₁, hv2] at h; grind
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exfalso
    have h1 := odd_sq_mod8 (show 2 ^ 0 * v' % 2 = 1 by simpa using hv')
    have h2 := mul_mod_of (q := (d : Int)) 1 8 h1
    by_cases hu1 : u₁ % 2 = 0
    · have h3 := even_sq_mod4 hu1; omega
    · have h3 := odd_sq_mod8 (by omega : u₁ % 2 = 1); omega
  have hsq := sq_two_pow_mod hv' hk
  by_cases hk1 : k = 1
  · subst hk1
    have := S.two_sq hp2
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; exact this
  · rw [show (if k = 1 then (4 : Int) else 0) = 0 by simp [hk1]] at hsq
    have h2 := mul_mod_of (q := (d : Int)) 0 16 hsq
    have hu1 : u₁ % 2 = 1 := by
      by_cases hu1 : u₁ % 2 = 0
      · have h3 := even_sq_mod4 hu1; omega
      · omega
    have h3 := odd_sq_mod8 hu1
    have hp8 : p % 8 = 1 := by omega
    rw [S.two p hp2]; simp [hp8]; exact one_pow' _

/-- **Lemma P, `p ≡ 1 (mod 4)`.** `ψ(𝔭̄) ≡ u (mod 𝔭)`, and `(u/p) = (s/p)` with `s ≡ √-d (mod 𝔭)`, from
`u + vs ≡ 0 (mod p)` and `(v/p) = 1`. -/
theorem lemmaP1 (S : Jacobi) {p : Nat} {u v s K : Int} (hp : p % 4 = 1) (hus : u + v * s = K * p)
    (hv : S.J v p = 1) : S.J u p = S.J s p := by
  have hp2 : p % 2 = 1 := by omega
  rw [show u = (-1) * (v * s) + K * p by omega, S.period _ _ _ hp2, S.mul _ _ _ hp2, S.mul _ _ _ hp2,
    S.neg_one p hp2, hv]
  simp [hp]

/-- **Lemma P, `p ≡ 3 (mod 4)`.** `(u/p) = (u/d) = (2/d) = κ` for `ψ(𝔭) = (u + v√-d)/2`, a square mod `√-d`,
by `sym_qN` at `a = 1`, `N = p`, `q = d`. -/
theorem lemmaP3 (S : Jacobi) {p d e : Nat} {u v u' : Int} (hp : p % 4 = 3) (hd : d % 4 = 3)
    (h : u * u + (d : Int) * (v * v) = 4 * (p : Int)) (hu : u = 2 ^ e * u') (hu' : u' % 2 = 1)
    (hc1 : Nat.Coprime u'.natAbs (d * p)) (hc2 : Nat.Coprime v.natAbs u'.natAbs)
    (hc3 : Nat.Coprime (2 * 1 * p : Int).natAbs u'.natAbs)
    (hprim : ∀ u₁ v₁, u = 2 * u₁ → v = 2 * v₁ → (u₁ + v₁) % 2 = 1)
    (hsq : S.J (2 * u) d = 1) : S.J u p = S.J 2 d := by
  have hd2 : d % 2 = 1 := by omega
  have hp2 : p % 2 = 1 := by omega
  have h1 := sym_qN S (a := 1) hd hp (by rw [h]; grind) hu hu' hc1 hc2 hc3 hprim
  rw [S.mul_mod u d p hd2 hp2] at h1
  rw [S.mul _ _ _ hd2] at hsq
  have s1 := S.two_sq hd2
  grind

/-! ## The product over the primes of `m` -/

def prodL (l : List Nat) (f : Nat → Int) : Int := l.foldr (fun x acc => f x * acc) 1

def cnt3 (l : List Nat) : Nat := (l.filter (fun p => p % 4 = 3)).length

theorem cnt3_cons (p : Nat) (l : List Nat) : cnt3 (p :: l) = (if p % 4 = 3 then 1 else 0) + cnt3 l := by
  unfold cnt3; by_cases h : p % 4 = 3 <;> simp [h] <;> omega

theorem prodL_sq {l : List Nat} {σ : Nat → Int} (h : ∀ p ∈ l, σ p * σ p = 1) : prodL l σ * prodL l σ = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun p hp => h p (by simp [hp]))
    show σ x * prodL l σ * (σ x * prodL l σ) = 1
    grind

/-- the cross terms of `p` against `l`: `∏ (if q ≡ 3 then σ_p else 1)(if p ≡ 3 then σ_q else 1)` -/
theorem cross_prod {l : List Nat} {σ : Nat → Int} {p : Nat} (hp : σ p * σ p = 1) :
    prodL l (fun q => (if q % 4 = 3 then σ p else 1) * (if p % 4 = 3 then σ q else 1)) =
      (if cnt3 l % 2 = 0 then 1 else σ p) * (if p % 4 = 3 then prodL l σ else 1) := by
  induction l with
  | nil => simp [prodL, cnt3]
  | cons x l ih =>
    show (if x % 4 = 3 then σ p else 1) * (if p % 4 = 3 then σ x else 1) * prodL l _ = _
    rw [ih, cnt3_cons]
    show _ = _ * (if p % 4 = 3 then σ x * prodL l σ else 1)
    by_cases hx : x % 4 = 3 <;> by_cases hpp : p % 4 = 3 <;> by_cases hc : cnt3 l % 2 = 0 <;>
      simp only [hx, hpp, hc, ↓reduceIte] <;>
      first
      | grind
      | (have : (1 + cnt3 l) % 2 = 0 := by omega
         simp only [this, ↓reduceIte]; grind)
      | (have : ¬ (1 + cnt3 l) % 2 = 0 := by omega
         simp only [this, ↓reduceIte]; grind)
      | (simp; grind)

theorem prodL_mul (l : List Nat) (f g : Nat → Int) :
    prodL l (fun x => f x * g x) = prodL l f * prodL l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show f x * g x * prodL l (fun x => f x * g x) = f x * prodL l f * (g x * prodL l g)
    rw [ih]; grind

theorem prodL_congr {l : List Nat} {f g : Nat → Int} (h : ∀ x ∈ l, f x = g x) : prodL l f = prodL l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show f x * prodL l f = g x * prodL l g
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- **The product over the primes of `m`.** With `X q p = (ψ(𝔮̄)/𝔭)`, `σ_p = (√-d/𝔭)`, Lemma P on the diagonal and
the cross terms from (232), `(μ̄/𝔪) = ∏_{p,q} X q p` is `∏ σ_p = (√-d/𝔪)` when an even number of the primes are
`≡ 3 (mod 4)`, so `m ≡ 1 (mod 4)`, and `κ` otherwise. -/
theorem product {ps : List Nat} {σ : Nat → Int} {κ : Int} {X : Nat → Nat → Int} (hκ : κ * κ = 1)
    (hσ : ∀ p ∈ ps, σ p * σ p = 1)
    (hdiag : ∀ p ∈ ps, X p p = if p % 4 = 3 then κ else σ p)
    (hcross : ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q →
      X q p * X p q = (if q % 4 = 3 then σ p else 1) * (if p % 4 = 3 then σ q else 1))
    (hnd : ps.Nodup) :
    prodL ps (fun p => prodL ps (fun q => X q p)) = if cnt3 ps % 2 = 0 then prodL ps σ else κ := by
  induction ps with
  | nil => rfl
  | cons p l ih =>
    have hpl : p ∉ l := (List.nodup_cons.mp hnd).1
    have ih' := ih (fun r hr => hσ r (by simp [hr])) (fun r hr => hdiag r (by simp [hr]))
      (fun r hr q hq => hcross r (by simp [hr]) q (by simp [hq])) (List.nodup_cons.mp hnd).2
    have hp := hσ p (by simp)
    have hsq := prodL_sq (l := l) (fun r hr => hσ r (by simp [hr]))
    have hrow : prodL (p :: l) (fun r => prodL (p :: l) (fun q => X q r)) =
        X p p * (prodL l (fun q => X q p) * prodL l (fun r => X p r)) *
          prodL l (fun r => prodL l (fun q => X q r)) := by
      show X p p * prodL l (fun q => X q p) * prodL l (fun r => X p r * prodL l (fun q => X q r)) = _
      rw [prodL_mul]; grind
    have hc : prodL l (fun q => X q p) * prodL l (fun r => X p r) =
        (if cnt3 l % 2 = 0 then 1 else σ p) * (if p % 4 = 3 then prodL l σ else 1) := by
      rw [← prodL_mul, ← cross_prod hp]
      exact prodL_congr (fun q hq => hcross p (by simp) q (by simp [hq]) (fun h => hpl (h ▸ hq)))
    rw [hrow, hc, ih', hdiag p (by simp), cnt3_cons]
    show _ = if _ then σ p * prodL l σ else κ
    by_cases hpp : p % 4 = 3 <;> by_cases hcl : cnt3 l % 2 = 0 <;> simp only [hpp, hcl, ↓reduceIte]
    · have : ¬ (1 + cnt3 l) % 2 = 0 := by omega
      simp only [this, ↓reduceIte]; grind
    · have : (1 + cnt3 l) % 2 = 0 := by omega
      simp only [this, ↓reduceIte]; grind
    · simp only [Nat.zero_add, hcl, ↓reduceIte]; grind
    · simp only [Nat.zero_add, hcl, ↓reduceIte]; grind

/-- (232) and `ψ(𝔮̄) ψ(𝔮) = q` give the cross term of `product`: with `X q p = (ψ(𝔮̄)/𝔭)` and `Y q p = (ψ(𝔮)/𝔭)`,
`X q p X p q = (q/p)(p/q) Y q p Y p q`, and quadratic reciprocity cancels the sign of (232). -/
theorem cross_of_232 (S : Jacobi) {p q : Nat} {σp σq X₁ X₂ Y₁ Y₂ : Int} (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hpq : Nat.Coprime q p) (hY₁ : Y₁ * Y₁ = 1) (hY₂ : Y₂ * Y₂ = 1)
    (h₁ : X₁ * Y₁ = S.J q p) (h₂ : X₂ * Y₂ = S.J p q)
    (h232 : Y₂ * Y₁ = (if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) * (if q % 4 = 3 then σp else 1) *
      (if p % 4 = 3 then σq else 1)) :
    X₁ * X₂ = (if q % 4 = 3 then σp else 1) * (if p % 4 = 3 then σq else 1) := by
  have hr := S.recip q p hq hp hpq
  have hs : (if q % 4 = 3 ∧ p % 4 = 3 then (-1 : Int) else 1) = (if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) := by
    by_cases a : p % 4 = 3 <;> by_cases b : q % 4 = 3 <;> simp [a, b]
  rw [hs] at hr
  have hsq : (if p % 4 = 3 ∧ q % 4 = 3 then (-1 : Int) else 1) * (if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1) = 1 := by
    split <;> decide
  have key : X₁ * X₂ * (Y₁ * Y₂) = S.J q p * S.J p q := by rw [← h₁, ← h₂]; grind
  grind

/-- `m = ∏ p ≡ 1 (mod 4)` exactly when an even number of the `p` are `≡ 3 (mod 4)` -/
theorem prod_mod4 : ∀ (l : List Nat), (∀ p ∈ l, p % 2 = 1) →
    (l.foldr (· * ·) 1) % 4 = if cnt3 l % 2 = 0 then 1 else 3
  | [], _ => rfl
  | p :: l, h => by
    have ih := prod_mod4 l (fun r hr => h r (by simp [hr]))
    have hp := h p (by simp)
    show (p * l.foldr (· * ·) 1) % 4 = _
    rw [Nat.mul_mod, ih, cnt3_cons]
    by_cases h3 : p % 4 = 3 <;> by_cases hc : cnt3 l % 2 = 0 <;> simp only [h3, hc, ↓reduceIte]
    · have : ¬ (1 + cnt3 l) % 2 = 0 := by omega
      simp only [this, ↓reduceIte]
    · have : (1 + cnt3 l) % 2 = 0 := by omega
      simp only [this, ↓reduceIte]
    · simp only [Nat.zero_add, hc, ↓reduceIte]; omega
    · simp only [Nat.zero_add, hc, ↓reduceIte]; omega

/-- `(b/m) = ∏ (b/p)`, the symbol of `√-d` at `𝔪` -/
theorem jacobi_prod (S : Jacobi) (b : Int) : ∀ (l : List Nat), (∀ p ∈ l, p % 2 = 1) →
    S.J b (l.foldr (· * ·) 1) = l.foldr (fun p acc => S.J b p * acc) 1
  | [], _ => by
    have h := S.period 1 (b - 1) 1 rfl
    rw [show (1 : Int) + (b - 1) * ((1 : Nat) : Int) = b by omega] at h
    show S.J b 1 = 1
    rw [h]; exact S.one rfl
  | p :: l, h => by
    have hl : ∀ r ∈ l, r % 2 = 1 := fun r hr => h r (by simp [hr])
    have hp := h p (by simp)
    have hm : (l.foldr (· * ·) 1) % 2 = 1 := by
      have := prod_mod4 l hl; split at this <;> omega
    show S.J b (p * l.foldr (· * ·) 1) = S.J b p * l.foldr (fun p acc => S.J b p * acc) 1
    rw [S.mul_mod _ _ _ hp hm, jacobi_prod S b l hl]

/-- **The pairing of (233), the matrix.** At `n = dN` and `m = d`, `M = (-b, -2c; 2n, b)` has determinant `d` and
fixes `τ`, as `M₁₁τ + M₁₂ = τ √-d` is `b² - 4nc = -d`; and `γ = W_d M⁻¹`, `W_d = (dα, β; n, d)`, is the integer
matrix `(αb - 2Nβ, 2αc - βb₁; n(b₁ - 2), 2Nc - b)` of determinant 1, with `b = db₁`. -/
theorem pairing_matrix {d N n α β b b₁ c : Int} (hn : n = d * N) (hW : d * α - N * β = 1) (hb : b = d * b₁)
    (hc : b * b + d = 4 * (n * c)) (hd : d ≠ 0) :
    -b * b - (-2 * c) * (2 * n) = d ∧ b * b - 4 * (n * c) = -d ∧
    d * (α * b - 2 * N * β) = d * α * b - 2 * n * β ∧
    d * (2 * α * c - β * b₁) = 2 * d * α * c - β * b ∧
    d * (n * (b₁ - 2)) = n * b - 2 * n * d ∧
    d * (2 * N * c - b) = 2 * n * c - d * b ∧
    (α * b - 2 * N * β) * (2 * N * c - b) - (2 * α * c - β * b₁) * (n * (b₁ - 2)) = 1 := by
  subst hn hb
  have hK : 4 * (N * c) = d * (b₁ * b₁) + 1 := cancel hd (by grind)
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, ?_⟩
  apply cancel hd; grind

/-- **The pairing of (233), the symbol.** `((2Nc - b)/dN) = (2/d)(b/N)` at `N ≡ 1 (mod 4)`, `d ∣ b` and
`4Nc = db₁² + 1`; with `(d/N) = 1` the constant is `κ (√-d/𝔑)`. -/
theorem pairing_symbol (S : Jacobi) {d N : Nat} {b b₁ c : Int} (hd : d % 2 = 1) (hN : N % 4 = 1)
    (hb : b = d * b₁) (hK : 4 * (N * c) = d * (b₁ * b₁) + 1) :
    S.J (2 * N * c - b) (d * N) = S.J 2 d * S.J b N := by
  have hN2 : N % 2 = 1 := by omega
  have hc2 : Nat.Coprime (2 : Int).natAbs d := by show Nat.gcd 2 d = 1; rw [Nat.gcd_rec, hd]; rfl
  have e1 : S.J (2 * N * c - b) d = S.J 2 d := by
    rw [hb, show 2 * (N : Int) * c - d * b₁ = 2 * (N * c) + (-b₁) * d by grind, S.period _ _ _ hd,
      S.mul _ _ _ hd]
    have h4 : S.J (4 * (N * c)) d = 1 := by
      rw [hK, show (d : Int) * (b₁ * b₁) + 1 = 1 + (b₁ * b₁) * d by grind, S.period _ _ _ hd, S.one hd]
    rw [show (4 : Int) * (N * c) = (2 * 2) * (N * c) by rfl, S.mul _ _ _ hd, S.sq hd hc2, Int.one_mul] at h4
    rw [h4, Int.mul_one]
  have e2 : S.J (2 * N * c - b) N = S.J b N := by
    rw [show 2 * (N : Int) * c - b = (-1) * b + (2 * c) * N by grind, S.period _ _ _ hN2, S.mul _ _ _ hN2,
      S.neg_one N hN2]
    simp [hN]
  rw [S.mul_mod _ _ _ hd hN2, e1, e2]

/-- **(249), the form.** For `τ` a root of `f = [a'N, b, c]` and `W_m = (mα, β; N, m)`, `W_m τ` is a root of
`g(x, y) = f(mx - βy, -Nx + mαy)/m = [N(a'm - b + cm'), B_g, C_g]`, with `B_g ≡ b (mod 2m')` and
`B_g ≡ -b (mod 2m)`. In the basis `1, Nτ`, the lattice `⟨Nτ + m, N(mατ + β)⟩` holds `m` and `Nτ`, so it is
`⟨m, Nτ⟩`. -/
theorem form249 {m m' N α β a' b c : Int} (hN : N = m * m') (hW : m * α - m' * β = 1) :
    let A := a' * N
    let Ag := N * (a' * m - b + c * m')
    let Bg := b + 2 * m' * β * b - 2 * a' * N * β - 2 * c * N * α
    let Cg := a' * m' * (β * β) - b * β * α + c * m * (α * α)
    m * Ag = A * (m * m) + b * (m * -N) + c * (N * N) ∧
    m * Bg = 2 * A * (m * -β) + b * (m * (m * α) + (-β) * (-N)) + 2 * c * (-N * (m * α)) ∧
    m * Cg = A * (β * β) + b * (-β * (m * α)) + c * (m * α * (m * α)) ∧
    Bg - b = 2 * m' * (β * b - a' * m * β - c * m * α) ∧
    Bg + b = 2 * m * (α * b - a' * m' * β - c * m' * α) ∧
    m * α * m - N * β = m ∧ (1 - m * α) * m + N * β = 0 ∧ (1 - m * α) + m * α = 1 := by
  intro A Ag Bg Cg
  subst hN
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- **(250), the matrix.** For `τ` a root of `[aN, b, c]`, `D = -q`, and `λ₀ = (u + v√D)/2` of norm `a²N` with
`u - vb = 2aNk` and `aB = -(vc + kb)`: `γ = (v, -k; Nk, -B)` has determinant 1, `γτ = 1/(Nτ̄)` is
`vc + kb + aB = 0`, and `λ₀ (Nkτ - B) = -aNτ̄` is the last two identities, in the rational and `√D` parts. -/
theorem gamma250 {a N q u v b c k B : Int} (h : u * u + q * (v * v) = 4 * (a * a) * N)
    (hc : b * b + q = 4 * (a * (N * c))) (hk : u - v * b = 2 * (a * (N * k))) (hB : a * B = -(v * c + k * b))
    (ha : a ≠ 0) (hN : N ≠ 0) :
    k * (u + v * b) = 2 * a - 2 * c * (v * v) ∧ v * (-B) - (-k) * (N * k) = 1 ∧ v * c + k * b + a * B = 0 ∧
    u * k - v * (k * b + 2 * (a * B)) = 2 * a ∧ -u * (k * b + 2 * (a * B)) - v * k * q = 2 * a * b := by
  have h1 : k * (u + v * b) = 2 * a - 2 * c * (v * v) := by
    apply cancel (m := 2 * (a * N)) (by simp [ha, hN])
    have : 2 * (a * N) * (k * (u + v * b)) = (u - v * b) * (u + v * b) := by rw [hk]; grind
    rw [this]; grind
  refine ⟨h1, ?_, by grind, by grind, ?_⟩
  · apply cancel (m := 2 * a) (by omega)
    have : 2 * a * (N * (k * k)) = k * (u - v * b) := by rw [hk]; grind
    grind
  · have hu : u = v * b + 2 * (a * (N * k)) := by omega
    subst hu
    grind

/-- **(250), the symbol.** With `δ = -B`, `vδ = 1 - Nk²`, `u ≡ vb (mod N)` and `(u/qN) = 1` from `sym_qN`,
`(2λ/√D) = (χ₋N(δ) u/q)` is `(b/N) = (√D/𝔑)`. -/
theorem sign250 (S : Jacobi) {q N : Nat} {u v b δ k K : Int} (hq : q % 4 = 3) (hN : N % 2 = 1)
    (hvδ : v * δ = 1 - N * (k * k)) (hu : u = v * b + K * N) (hJ : S.J u (q * N) = 1)
    (hb : Nat.Coprime b.natAbs N) :
    S.J (S.J δ N * u) q = S.J b N := by
  have hq2 : q % 2 = 1 := by omega
  have e1 : S.J v N * S.J δ N = 1 := by
    rw [← S.mul _ _ _ hN, hvδ, show 1 - (N : Int) * (k * k) = 1 + (-(k * k)) * N by grind, S.period _ _ _ hN,
      S.one hN]
  have e2 : S.J u N = S.J v N * S.J b N := by rw [hu, S.period _ _ _ hN, S.mul _ _ _ hN]
  rw [S.mul_mod _ _ _ hq2 hN] at hJ
  have s1 := unit_of e1
  have s2 : S.J δ N * S.J δ N = 1 := unit_of (by rw [Int.mul_comm]; exact e1)
  have s3 := unit_of hJ
  have s4 : S.J u N * S.J u N = 1 := unit_of (by rw [Int.mul_comm]; exact hJ)
  have s5 := S.sign b N hN hb
  rw [S.mul _ _ _ hq2]
  rcases pm_one s2 with h | h <;> rw [h]
  · rw [S.one hq2]; rcases s5 with h5 | h5 <;> grind
  · rw [S.neg_one q hq2]; simp only [show q % 4 ≠ 1 by omega, ↓reduceIte]; rcases s5 with h5 | h5 <;> grind

/-- The residue map `(x + y√-d)/2 ↦ (x + yb)/2` mod `p ∣ b² + d` is multiplicative: with `2U = u₁u₂ - dv₁v₂` and
`2V = u₁v₂ + u₂v₁`, `(u₁ - v₁b)(u₂ - v₂b) = 2(U - Vb) + v₁v₂(b² + d)`. So `μ̄ ≡ ∏ ψ(𝔮̄) (mod 𝔭)`, and
`(μ̄/𝔪) = ∏_{p, q} (ψ(𝔮̄)/𝔭)`, the double product of `product`. -/
theorem residue_mul {u₁ v₁ u₂ v₂ U V b d : Int} (hU : 2 * U = u₁ * u₂ - d * (v₁ * v₂))
    (hV : 2 * V = u₁ * v₂ + u₂ * v₁) :
    (u₁ - v₁ * b) * (u₂ - v₂ * b) = 2 * (U - V * b) + v₁ * v₂ * (b * b + d) := by
  grind

/-- **(236).** Lemma S gives `ε = (m/m')(δ/n) = (μ/𝔫)(-1/m)(√-d/𝔪)(μ̄/𝔪)`, and `product` gives
`(μ̄/𝔪) = (√-d/𝔪)` at `m ≡ 1` and `κ` at `m ≡ 3 (mod 4)`. So `ε = (μ/𝔫)` at `m ≡ 1` and
`(μ/𝔫)(-κ(√-d/𝔪))` at `m ≡ 3 (mod 4)`: the `ε_m` of (236). -/
theorem law236 (S : Jacobi) {m : Nat} {ε A jb X κ : Int} (hm : m % 2 = 1)
    (hS : ε = A * S.J (-1) m * jb * X) (hX : X = if m % 4 = 1 then jb else κ) (hjb : jb * jb = 1) :
    ε = A * (if m % 4 = 1 then 1 else -κ * jb) := by
  rw [hS, hX, S.neg_one m hm]
  by_cases h : m % 4 = 1 <;> simp only [h, ↓reduceIte] <;> grind

/-! ## Over `ℚ(√-2)`: law (242)

`ψ(𝔭) = x + y√-2`, which is `(u + v√-8)/2` with `u = 2x`, `v = y`, so Lemmas H and S hold at `d = 8`. -/

/-- `(y/p) = 1` at `x² + 2y² = p ≡ 1 (mod 8)`, for `y = 2^f y'` with `y'` odd and prime to `x` and `p`: the odd
part by reciprocity from `p ≡ x² (mod y')`, the power of 2 as `(2/p) = 1`. -/
theorem sym_y (S : Jacobi) {p f : Nat} {x y y' : Int} (hp : p % 8 = 1) (h : x * x + 2 * (y * y) = p)
    (hy : y = 2 ^ f * y') (hy' : y' % 2 = 1) (hc1 : Nat.Coprime y'.natAbs p) (hc2 : Nat.Coprime x.natAbs y'.natAbs) :
    S.J y p = 1 := by
  have hp2 : p % 2 = 1 := by omega
  have hn2 : y'.natAbs % 2 = 1 := by omega
  have hA : S.J y' p = 1 := by
    have hr : (p : Int) = x * x + (2 * 2 ^ f * 2 ^ f * y'.natAbs) * y'.natAbs := by
      have hsq := Int.natAbs_mul_self' y'
      rw [hy] at h; grind
    have h1 : S.J (p : Int) y'.natAbs = 1 := by rw [hr, S.period _ _ _ hn2, S.sq hn2 hc2]
    have hrec := S.recip y'.natAbs p hn2 hp2 hc1
    simp only [show ¬(y'.natAbs % 4 = 3 ∧ p % 4 = 3) by omega, ↓reduceIte] at hrec
    rw [h1, Int.mul_one] at hrec
    rw [S.split_sgn y' hp2, S.sgn_val y' hp2, hrec]
    simp [show p % 4 = 1 by omega]
  rw [hy, S.two_pow_mul f y' hp2, hA, Int.mul_one, S.two p hp2]
  simp only [hp, true_or, ↓reduceIte]
  exact one_pow' _

/-- **Lemma P′, `p ≡ 1 (mod 8)`.** `ψ(𝔭̄) ≡ 2x (mod 𝔭)`, and `(2x/p) = (r/p) = σ_p` with `r ≡ √-2 (mod 𝔭)`, from
`x + yr ≡ 0 (mod p)` and `(y/p) = 1`. -/
theorem lemmaP8_1 (S : Jacobi) {p : Nat} {x y r K : Int} (hp : p % 8 = 1) (hxr : x + y * r = K * p)
    (hy : S.J y p = 1) : S.J (2 * x) p = S.J r p := by
  have hp2 : p % 2 = 1 := by omega
  rw [S.mul _ _ _ hp2, S.two p hp2, lemmaP1 S (by omega) hxr hy]
  simp [hp]

/-- **Lemma P′, `p ≡ 3 (mod 8)`.** At `x² + 2y² = p` with `x ≡ 5, 7 (mod 8)`, the normalization of Hashimoto, Long
and Yang at `y` odd: `(|x|/p) = (-2/|x|)` by reciprocity, so `(x/p) = -1` and `(2x/p) = 1`. -/
theorem lemmaP8_3 (S : Jacobi) {p : Nat} {x y : Int} (hp : p % 8 = 3) (h : x * x + 2 * (y * y) = p)
    (hx : x % 8 = 5 ∨ x % 8 = 7) (hc : Nat.Coprime x.natAbs p) (hcy : Nat.Coprime y.natAbs x.natAbs) :
    S.J (2 * x) p = 1 := by
  have hp2 : p % 2 = 1 := by omega
  have hx2 : x.natAbs % 2 = 1 := by omega
  have hr : (p : Int) = 2 * (y * y) + (x.natAbs : Int) * x.natAbs := by
    have hsq := Int.natAbs_mul_self' x
    grind
  have h1 : S.J (p : Int) x.natAbs = S.J 2 x.natAbs := by
    rw [hr, S.period _ _ _ hx2, S.mul _ _ _ hx2, S.sq hx2 hcy, Int.mul_one]
  have hrec := S.recip x.natAbs p hx2 hp2 hc
  rw [h1, S.two x.natAbs hx2] at hrec
  rw [S.mul _ _ _ hp2, S.two p hp2, S.split_sgn x hp2, S.sgn_val x hp2]
  have hcase : (0 < x ∧ (x.natAbs % 8 = 5 ∨ x.natAbs % 8 = 7)) ∨
      (¬ 0 < x ∧ (x.natAbs % 8 = 3 ∨ x.natAbs % 8 = 1)) := by omega
  rcases hcase with ⟨hpos, h5 | h7⟩ | ⟨hneg, h3 | h1'⟩
  · simp only [h5, hp, hpos, show ¬(x.natAbs % 4 = 3 ∧ p % 4 = 3) by omega] at hrec ⊢
    simp at hrec ⊢; omega
  · simp only [h7, hp, hpos, show x.natAbs % 4 = 3 ∧ p % 4 = 3 by omega] at hrec ⊢
    simp at hrec ⊢; omega
  · simp only [h3, hp, hneg, show x.natAbs % 4 = 3 ∧ p % 4 = 3 by omega] at hrec ⊢
    simp at hrec ⊢; omega
  · simp only [h1', hp, hneg, show ¬(x.natAbs % 4 = 3 ∧ p % 4 = 3) by omega, show ¬ p % 4 = 1 by omega] at hrec ⊢
    simp at hrec ⊢; omega

/-- `m ≡ 1` or `3 (mod 8)` for a product of primes `≡ 1, 3 (mod 8)`, the split primes of `ℚ(√-2)` -/
theorem prod_mod8 : ∀ (l : List Nat), (∀ p ∈ l, p % 8 = 1 ∨ p % 8 = 3) →
    (l.foldr (· * ·) 1) % 8 = 1 ∨ (l.foldr (· * ·) 1) % 8 = 3
  | [], _ => by decide
  | p :: l, h => by
    have ih := prod_mod8 l (fun r hr => h r (by simp [hr]))
    have hp := h p (by simp)
    show (p * l.foldr (· * ·) 1) % 8 = 1 ∨ (p * l.foldr (· * ·) 1) % 8 = 3
    rw [Nat.mul_mod]
    rcases hp with hp | hp <;> rcases ih with hl | hl <;> rw [hp, hl] <;> decide

/-- **(242).** Lemma S gives `ε = (μ/𝔫)(-1/m)(√-8/𝔪)(μ̄/𝔪)`, with `√-8 ↦ b = 2r`, and `product` at `κ = 1`, with
Lemma P′ on the diagonal and the cross terms from (232) over `ℚ(√-2)`, gives `(μ̄/𝔪) = (√-2/𝔪)` at `m ≡ 1` and 1 at
`m ≡ 3 (mod 4)`. As `m ≡ 1, 3 (mod 8)`, `ε = (μ/𝔫)(√-2/𝔪)^[m ≡ 3 (mod 4)]`: the `ε_m` of (242). -/
theorem law242 (S : Jacobi) {m : Nat} {ε A b r X : Int} (hm8 : m % 8 = 1 ∨ m % 8 = 3)
    (hS : ε = A * S.J (-1) m * S.J b m * X) (hb : b = 2 * r) (hX : X = if m % 4 = 1 then S.J r m else 1)
    (hr : S.J r m * S.J r m = 1) : ε = A * (if m % 4 = 1 then 1 else S.J r m) := by
  have hm2 : m % 2 = 1 := by omega
  rw [hS, hb, S.mul _ _ _ hm2, S.neg_one m hm2, S.two m hm2, hX]
  rcases hm8 with h | h
  · simp only [show m % 4 = 1 by omega, h, ↓reduceIte, true_or]; grind
  · simp only [show ¬ m % 4 = 1 by omega, h, ↓reduceIte, show ¬(3 = 1 ∨ 3 = 7) by decide]; grind

/-! ## Models

The hypotheses other than `Jacobi` hold together at a case of each law: Lemma H at `d = 7`, `N = 11 · 23`,
`m = 11`; the pairing at `d = 7`, `N = 29`; (250) at `q = 7`, `N = 11`, `X = 1`, and `sym_qN` there; `lemmaP3`
at `p = 11` and `sym_v` at `p = 29` over `ℚ(√-7)`; `product` with every symbol 1; and over `ℚ(√-2)`, Lemma H
at `N = 3 · 17`, `m = 3`, `lemmaP8_3` at `p = 3` and 11, and `sym_y` and `lemmaP8_1` at `p = 17`. -/

example :=
  lemmaH (m := 11) (m' := 161) (n := 1771) (α := 44) (β := 3) (u := 4) (v := 2) (b := 1813) (b' := 3423)
    (c := 464) (t := -5) (t' := 238) (w := 165) (d := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl

example :=
  lemmaH (m := 3) (m' := 17) (n := 51) (α := 6) (β := 1) (u := -2) (v := 1) (b := 20) (b' := 88)
    (c := 2) (t := -2) (t' := 18) (w := 3) (d := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl

example :=
  pairing_matrix (d := 7) (N := 29) (n := 203) (α := 25) (β := 6) (b := 189) (b₁ := 27) (c := 44) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example :=
  gamma250 (a := 1) (N := 11) (q := 7) (u := 4) (v := -2) (b := 9) (c := 2) (k := 1) (B := -5) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- the hypotheses of `sym_qN` at `q = 7`, `N = 11`, `u = 4`, `v = -2`, `a = 1`, of `lemmaP3` at `p = 11`,
`(u, v) = (4, 2)`, and of `sym_v` at `p = 29`, `(u, v) = (2, 4)`, over `ℚ(√-7)`, other than `Jacobi` and `hprim` -/
theorem models :
    (4 : Int) * 4 + (7 : Nat) * (-2 * -2) = 4 * (1 * 1) * (11 : Nat) ∧ (4 : Int) = 2 ^ 2 * 1 ∧
    Nat.Coprime (1 : Int).natAbs (7 * 11) ∧ Nat.Coprime (-2 : Int).natAbs (1 : Int).natAbs ∧
    Nat.Coprime (2 * 1 * (11 : Nat) : Int).natAbs (1 : Int).natAbs ∧
    (4 : Int) * 4 + (7 : Nat) * (2 * 2) = 4 * (11 : Nat) ∧
    (2 : Int) * 2 + (7 : Nat) * (4 * 4) = 4 * (29 : Nat) ∧ (4 : Int) = 2 ^ 2 * 1 ∧
    Nat.Coprime (1 : Int).natAbs 29 ∧ Nat.Coprime (2 : Int).natAbs (1 : Int).natAbs := by
  decide

/-- the hypotheses of `lemmaP8_3` at `p = 3`, `(x, y) = (-1, 1)` and `p = 11`, `(x, y) = (-3, 1)`, and of
`sym_y` and `lemmaP8_1` at `p = 17`, `(x, y) = (-3, 2)`, `r = 10`, other than `Jacobi` -/
theorem models8 :
    (-1 : Int) * -1 + 2 * (1 * 1) = (3 : Nat) ∧ (-1 : Int) % 8 = 7 ∧ Nat.Coprime (-1 : Int).natAbs 3 ∧
    Nat.Coprime (1 : Int).natAbs (-1 : Int).natAbs ∧
    (-3 : Int) * -3 + 2 * (1 * 1) = (11 : Nat) ∧ (-3 : Int) % 8 = 5 ∧ Nat.Coprime (-3 : Int).natAbs 11 ∧
    Nat.Coprime (1 : Int).natAbs (-3 : Int).natAbs ∧
    (-3 : Int) * -3 + 2 * (2 * 2) = (17 : Nat) ∧ (2 : Int) = 2 ^ 1 * 1 ∧ Nat.Coprime (1 : Int).natAbs 17 ∧
    Nat.Coprime (-3 : Int).natAbs (1 : Int).natAbs ∧ (-3 : Int) + 2 * 10 = 1 * (17 : Nat) := by
  decide

theorem models_prim : (∀ u₁ v₁ : Int, (4 : Int) = 2 * u₁ → (-2 : Int) = 2 * v₁ → (u₁ + v₁) % 2 = 1) ∧
    (∀ u₁ v₁ : Int, (4 : Int) = 2 * u₁ → (2 : Int) = 2 * v₁ → (u₁ + v₁) % 2 = 1) :=
  ⟨fun u₁ v₁ h1 h2 => by omega, fun u₁ v₁ h1 h2 => by omega⟩

theorem models_product :
    let X : Nat → Nat → Int := fun _ _ => 1
    let σ : Nat → Int := fun _ => 1
    (∀ p ∈ [11, 23], σ p * σ p = 1) ∧ (∀ p ∈ [11, 23], X p p = if p % 4 = 3 then 1 else σ p) ∧
    (∀ p ∈ [11, 23], ∀ q ∈ [11, 23], p ≠ q →
      X q p * X p q = (if q % 4 = 3 then σ p else 1) * (if p % 4 = 3 then σ q else 1)) ∧ [11, 23].Nodup := by
  intro X σ
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro p hp; simp only [X, σ]; split <;> rfl
  · intro p _ q _ _; simp only [X, σ]; split <;> split <;> rfl

end ThetaLaws.AtkinLehner
