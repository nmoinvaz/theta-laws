import ThetaLaws.Congruent.Law3Sym

/-!
# The phases of the quartic twists: the matrix, `(f/p)` and the sign `ε_φ`

`proofs/twist-phases.md`, Lemma M and the sign in Corollary F. `π = π_n = x + yi` is primary, `n = x² + y²`, and
`ν π̄² = β + i` for `β = b` or `β = b + n²`, so either parity; `m = N(ν)` and `n²e² + 4βef + 4mf² = 1`.

* `twist_M`: `m n² = β² + 1`, `M = (n²e, -mf - βe; 4n²f, n²e)` has determinant `n²` and maps
  `z = (β + i)/(2n²)` to `-z̄`, and `4n²fz + n²e = v π̄²` with `v = ±1`.
* `twist_coprime`: `π̄` is prime to every divisor `ϖ` of `π`.
* `twist_f`: at a divisor `ϖ` of `π` with the quadratic symbol mod `ϖ`, `(f/p) = (2/p)` and `(2f/p) = 1`, `p = N(ϖ)`.
* `cross_sym`: `∏_j ((c ∏_{i ≠ j} q_i)/q_j) = (c/∏ q_i)` at pairwise coprime `q_i ≡ 1 (mod 4)`, by reciprocity in
  pairs. At `c = n₂` and the primes of `n₁` it is `∏_{p ∣ n₁} ((n/p)/p) = (n₂/n₁)`.
* `twist_sign`: with `∏ χ_p(-1) = 1`, the sign `∏_{p ∣ n₁} (-χ_p(-1)) ((n/p)/p)` of `G(φ)²` is `(-1)^ω(n₁) (n₂/n₁)`.
* `twist_models`: the hypotheses of `twist_M` hold at both parities of `β` at `n = 5`, 13 and 65.
-/

namespace ThetaLaws.Congruent

open GI

/-- **Lemma M, the matrix.** From `ν π̄² = β + i` and the form: `N(ν) n² = β² + 1`, `det M = n²`, `Mz = -z̄` as
`n²e(β + i) - 2n²(mf + βe) = -(β - i)(2f(β + i) + n²e)`, and `n²e + 2f(β + i) = π̄² v` with `v = ±1`. -/
theorem twist_M {x y β e f n : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hν : (⟨β, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) (hn : n = x * x + y * y)
    (hform : n * n * e * e + 4 * β * e * f + 4 * ν.norm * (f * f) = 1) :
    ν.norm * (n * n) = β * β + 1 ∧
      (n * n * e) * (n * n * e) - (-(ν.norm * f + β * e)) * (4 * (n * n) * f) = n * n ∧
      ofInt (n * n * e) * ⟨β, 1⟩ - ofInt (2 * (n * n) * (ν.norm * f + β * e)) =
        ofInt (-1) * (conj ⟨β, 1⟩ * (ofInt (2 * f) * ⟨β, 1⟩ + ofInt (n * n * e))) ∧
      ∃ v : GI, (v = ofInt 1 ∨ v = ofInt (-1)) ∧
        ofInt (n * n * e) + ofInt (2 * f) * ⟨β, 1⟩ = conj ⟨x, y⟩ * conj ⟨x, y⟩ * v := by
  have hre := congrArg GI.re hν; have him := congrArg GI.im hν
  simp only [conj, mul_re, mul_im] at hre him
  have hn2 : n * n = (x * x - y * y) * (x * x - y * y) + (2 * x * y) * (2 * x * y) := by subst hn; grind
  have hM : ν.norm * (n * n) = β * β + 1 := by
    have h := congrArg GI.norm hν
    rw [norm_mul, norm_mul] at h
    simp only [norm, conj] at h ⊢; rw [hn2]; grind
  have hdet := congrArg (fun t => n * n * t) hform
  refine ⟨hM, by grind, ?_, ?_⟩
  · apply ext' <;> simp only [conj, ofInt, mul_re, mul_im, add_re, add_im, sub_re, sub_im] <;> grind
  -- `v = eπ² + 2fν`
  obtain ⟨v, hv⟩ : ∃ v : GI, v = ⟨e * (x * x - y * y) + 2 * f * ν.re, e * (2 * x * y) + 2 * f * ν.im⟩ := ⟨_, rfl⟩
  have hen := congrArg (fun t => e * t) hn2
  have hz : ofInt (n * n * e) + ofInt (2 * f) * ⟨β, 1⟩ = conj ⟨x, y⟩ * conj ⟨x, y⟩ * v := by
    subst hv
    apply ext' <;> simp only [conj, ofInt, mul_re, mul_im, add_re, add_im] <;> grind
  refine ⟨v, ?_, hz⟩
  -- `N(z) = n² = N(π̄²) N(v)`, so `N(v) = 1`
  have hnz : (ofInt (n * n * e) + ofInt (2 * f) * ⟨β, 1⟩ : GI).norm = n * n := by
    simp only [norm, ofInt, mul_re, mul_im, add_re, add_im]; grind
  have hnp : (conj ⟨x, y⟩ * conj ⟨x, y⟩ : GI).norm = n * n := by
    simp only [norm, conj, mul_re, mul_im]; rw [hn2]; grind
  rw [hz, norm_mul, hnp] at hnz
  have hn0 : n * n ≠ 0 := by
    have : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    have : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    have : x * x % 8 = 1 := odd_sq_mod8 hx
    have : 0 < n := by omega
    exact Int.ne_of_gt (Int.mul_pos this this)
  have hv1 : v.norm = 1 := Int.eq_of_mul_eq_mul_left hn0 (hnz.trans (Int.mul_one _).symm)
  -- `v = ±i` would make `Im z = 2f` equal to `±(x² - y²)`, which is odd
  have hz2 := congrArg GI.im hz
  simp only [ofInt, conj, mul_re, mul_im, add_im] at hz2
  have hx2 := odd_sq_mod8 hx
  have hy : y % 2 = 0 := by omega
  obtain ⟨jj, hj⟩ : ∃ jj, y = 2 * jj := ⟨y / 2, by omega⟩
  have hyy : y * y = 4 * (jj * jj) := by rw [hj]; grind
  rcases norm_one hv1 with h | h | h | h <;> rw [h] at hz2 <;> simp only at hz2
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have : 2 * f = x * x - y * y := by grind
    omega
  · exfalso
    have : 2 * f = -(x * x - y * y) := by grind
    omega

/-- **`π̄` is prime to each divisor `ϖ` of `π`.** `2i = νπ̄² - ν̄π²` and `n = ππ̄ = 2K + 1` give
`1 = π̄ (π + Kiνπ̄) - Kiν̄π²`, and `π = ϖκ`. -/
theorem twist_coprime {x y β : Int} {ν ϖ κ : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hν : (⟨β, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) (hπ : (⟨x, y⟩ : GI) = ϖ * κ) :
    GI.Coprime (conj ⟨x, y⟩) ϖ := by
  have hre := congrArg GI.re hν; have him := congrArg GI.im hν
  have hpr := congrArg GI.re hπ; have hpi := congrArg GI.im hπ
  simp only [conj, mul_re, mul_im] at hre him hpr hpi
  have hy : y % 2 = 0 := by omega
  obtain ⟨K, hK⟩ : ∃ K, x * x + y * y = 2 * K + 1 := by
    have h1 := odd_sq_mod8 hx
    obtain ⟨j, hj⟩ : ∃ j, y = 2 * j := ⟨y / 2, by omega⟩
    refine ⟨(x * x + y * y - 1) / 2, ?_⟩
    have : y * y = 4 * (j * j) := by rw [hj]; grind
    omega
  refine ⟨⟨x, y⟩ + ofInt K * (I * ν * conj ⟨x, y⟩), ofInt (-K) * (I * conj ν * ⟨x, y⟩ * κ), ?_⟩
  apply ext' <;> simp only [conj, ofInt, I, mul_re, mul_im, add_re, add_im] <;> grind

/-- **Lemma M, the symbol.** At a divisor `ϖ` of `π` of norm `p`: `z = n²e + 2f(β + i) ≡ 4fi (mod ϖ)`, as
`β - i = ν̄π²` and `π ∣ n²`. With `z = π̄² v`, `v = ±1`: `1 = χ(z) = χ(4) χ(f) χ(i)`, so `(f/p) = (i/ϖ)₂`, which is
`(2/p)`, and `(2f/p) = 1`. -/
theorem twist_f (S : Jacobi) {x y β e f n : Int} {ν ϖ κ : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hν : (⟨β, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) (hn : n = x * x + y * y)
    (hform : n * n * e * e + 4 * β * e * f + 4 * ν.norm * (f * f) = 1) (G : GSym S ϖ)
    (hπ : (⟨x, y⟩ : GI) = ϖ * κ) :
    S.J f ϖ.norm.natAbs = (if ϖ.norm % 8 = 1 then 1 else -1) ∧ S.J (2 * f) ϖ.norm.natAbs = 1 := by
  have ⟨_, _, _, v, hv, hz⟩ := twist_M hx hxy hν hn hform
  have hcop := twist_coprime hx hxy hν hπ
  have hp4 := G.norm4
  have hp0 := ϖ.norm_nonneg
  have hodd : ϖ.norm.natAbs % 2 = 1 := by omega
  -- `χ(z) = 1`
  have h1 : G.χ (ofInt (n * n * e) + ofInt (2 * f) * ⟨β, 1⟩) = 1 := by
    rw [hz, G.mul, G.sq hcop, Int.one_mul]
    rcases hv with h | h <;> rw [h, G.rat]
    · exact S.one hodd
    · rw [S.neg_one _ hodd]; simp [show ϖ.norm.natAbs % 4 = 1 by omega]
  -- `z ≡ 4fi (mod ϖ)`
  have hc := nu_conj hν
  have hcr := congrArg GI.re hc; have hci := congrArg GI.im hc
  simp only [conj, mul_re, mul_im] at hcr hci
  have hcr2 := congrArg (fun t => 2 * f * t) hcr; have hci2 := congrArg (fun t => 2 * f * t) hci
  have hW : ∀ W : GI, ϖ * (κ * W) = ⟨x, y⟩ * W := fun W => by
    rw [hπ]; apply ext' <;> simp only [mul_re, mul_im] <;> grind
  have h2 : G.χ (ofInt (n * n * e) + ofInt (2 * f) * ⟨β, 1⟩) = G.χ (ofInt 4 * ofInt f * I) := by
    apply G.congr (γ := κ * (ofInt e * (⟨x, y⟩ * conj ⟨x, y⟩ * conj ⟨x, y⟩) + ofInt (2 * f) * (conj ν * ⟨x, y⟩)))
    rw [hW]
    subst hn
    apply ext' <;> simp only [conj, ofInt, I, mul_re, mul_im, add_re, add_im] <;> grind
  rw [h1, G.mul, G.mul, G.rat, G.rat, G.unit_i] at h2
  have h4 : S.J 4 ϖ.norm.natAbs = 1 := by
    rw [show (4 : Int) = 2 * 2 from rfl]
    exact S.sq hodd (show Nat.Coprime 2 ϖ.norm.natAbs by rw [Nat.Coprime, Nat.gcd_rec, hodd]; rfl)
  rw [h4, Int.one_mul] at h2
  have hf : S.J f ϖ.norm.natAbs = if ϖ.norm % 8 = 1 then 1 else -1 := by
    by_cases h8 : ϖ.norm % 8 = 1 <;> simp only [h8, ↓reduceIte] at h2 ⊢ <;> omega
  refine ⟨hf, ?_⟩
  rw [S.mul _ _ _ hodd, hf, S.two _ hodd]
  by_cases h8 : ϖ.norm % 8 = 1
  · simp only [h8, ↓reduceIte, show ϖ.norm.natAbs % 8 = 1 by omega]; decide
  · simp only [h8, ↓reduceIte, show ϖ.norm.natAbs % 8 = 5 by omega]; decide

/-- `∏_j ((c ∏_{i ≠ j} q_i)/q_j)`, taken in order: the `j`-th factor's numerator is `c` times the `q_i` before and
after `q_j` -/
def crossSym (S : Jacobi) (c : Nat) : List Nat → Int
  | [] => 1
  | q :: L => S.J ((c * L.prod : Nat) : Int) q * crossSym S (c * q) L

theorem prod_mod4 : ∀ L : List Nat, (∀ q ∈ L, q % 4 = 1) → L.prod % 4 = 1
  | [], _ => rfl
  | q :: L, h => by
    have h1 := h q (List.mem_cons_self ..)
    have h2 := prod_mod4 L (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.prod_cons, Nat.mul_mod, h1, h2]

theorem coprime_prod {q : Nat} : ∀ L : List Nat, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => by simp [Nat.Coprime]
  | r :: L, h => by
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h r (List.mem_cons_self ..))
      (coprime_prod L (fun s hs => h s (List.mem_cons_of_mem _ hs)))

/-- `(a/1) = 1`: `(a/1)² = (a/1)` by multiplicativity in the bottom, and `(a/1) = ±1` -/
theorem jacobi_one (S : Jacobi) (a : Int) : S.J a 1 = 1 := by
  have h := S.mul_mod a 1 1 rfl rfl
  rcases S.sign a 1 rfl (Nat.coprime_one_right _) with h1 | h1 <;> rw [h1] at h ⊢
  simp at h

/-- **Reciprocity in pairs.** At pairwise coprime `q_i ≡ 1 (mod 4)`, `crossSym S c L = (c/∏ q_i)`: each pair
gives `(q_i/q_j)(q_j/q_i) = 1`. -/
theorem cross_sym (S : Jacobi) : ∀ (L : List Nat) (c : Nat), (∀ q ∈ L, q % 4 = 1) → L.Pairwise Nat.Coprime →
    crossSym S c L = S.J c L.prod
  | [], c, _, _ => by simp [crossSym, jacobi_one]
  | q :: L, c, h4, hp => by
    have hq := h4 q (List.mem_cons_self ..)
    have hL := fun r hr => h4 r (List.mem_cons_of_mem q hr)
    rw [List.pairwise_cons] at hp
    have hPL := prod_mod4 L hL
    have hqo : q % 2 = 1 := by omega
    have hLo : L.prod % 2 = 1 := by omega
    have hrec := S.recip q L.prod hqo hLo (coprime_prod L hp.1)
    simp only [show ¬(q % 4 = 3 ∧ L.prod % 4 = 3) by omega, ↓reduceIte] at hrec
    simp only [crossSym]
    rw [cross_sym S L (c * q) hL hp.2, List.prod_cons]
    push_cast
    rw [S.mul _ _ _ hqo, S.mul _ _ _ hLo, S.mul_mod _ _ _ hqo hLo]
    have : S.J (↑L.prod) q * S.J (↑q) L.prod = 1 := by rw [Int.mul_comm]; exact hrec
    calc S.J ↑c q * S.J (↑L.prod) q * (S.J ↑c L.prod * S.J (↑q) L.prod)
        = S.J ↑c q * S.J ↑c L.prod * (S.J (↑L.prod) q * S.J (↑q) L.prod) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (S.J (↑L.prod) q), ← Int.mul_assoc (S.J ↑c L.prod)]
      _ = S.J ↑c q * S.J ↑c L.prod := by rw [this, Int.mul_one]

theorem prod_neg (s : Nat → Int) : ∀ L : List Nat, (L.map (fun p => -s p)).prod = (-1) ^ L.length * (L.map s).prod
  | [] => by simp
  | q :: L => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, prod_neg s L, Int.pow_succ]
    simp only [Int.neg_mul, Int.one_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- **The sign of `G(φ)²` in Corollary F.** With `s p = χ_p(-1)` and `∏_{p ∣ n₁} χ_p(-1) = φ(-1) = 1`, the product
`∏_{p ∣ n₁} (-s p)` times `∏_{p ∣ n₁} ((n/p)/p)` is `(-1)^ω(n₁) (n₂/n₁)`. -/
theorem twist_sign (S : Jacobi) (L : List Nat) (n₂ : Nat) (s : Nat → Int) (h4 : ∀ q ∈ L, q % 4 = 1)
    (hp : L.Pairwise Nat.Coprime) (heven : (L.map s).prod = 1) :
    (L.map (fun p => -s p)).prod * crossSym S n₂ L = (-1) ^ L.length * S.J n₂ L.prod := by
  rw [prod_neg, heven, Int.mul_one, cross_sym S L n₂ h4 hp]

/-- **Models.** The hypotheses of `twist_M` hold at `β = b` and `β = b + n²` at `n = 5`, 13 and 65, with `π`, `ν`
and `(e, f)` from `proofs/twist-phases/base.py`. -/
theorem twist_models :
    (⟨32, 1⟩ : GI) = ⟨-4, 5⟩ * (conj ⟨-1, -2⟩ * conj ⟨-1, -2⟩) ∧
      5 * 5 * (-5) * (-5) + 4 * 32 * (-5) * 2 + 4 * (⟨-4, 5⟩ : GI).norm * (2 * 2) = 1 ∧
    (⟨57, 1⟩ : GI) = ⟨-7, 9⟩ * (conj ⟨-1, -2⟩ * conj ⟨-1, -2⟩) ∧
      5 * 5 * (-9) * (-9) + 4 * 57 * (-9) * 2 + 4 * (⟨-7, 9⟩ : GI).norm * (2 * 2) = 1 ∧
    (⟨70, 1⟩ : GI) = ⟨2, 5⟩ * (conj ⟨3, 2⟩ * conj ⟨3, 2⟩) ∧
      13 * 13 * (-5) * (-5) + 4 * 70 * (-5) * 6 + 4 * (⟨2, 5⟩ : GI).norm * (6 * 6) = 1 ∧
    (⟨239, 1⟩ : GI) = ⟨7, 17⟩ * (conj ⟨3, 2⟩ * conj ⟨3, 2⟩) ∧
      13 * 13 * (-17) * (-17) + 4 * 239 * (-17) * 6 + 4 * (⟨7, 17⟩ : GI).norm * (6 * 6) = 1 ∧
    (⟨8182, 1⟩ : GI) = ⟨-122, -31⟩ * (conj ⟨1, -8⟩ * conj ⟨1, -8⟩) ∧
      65 * 65 * (-31) * (-31) + 4 * 8182 * (-31) * 8 + 4 * (⟨-122, -31⟩ : GI).norm * (8 * 8) = 1 ∧
    (⟨12407, 1⟩ : GI) = ⟨-185, -47⟩ * (conj ⟨1, -8⟩ * conj ⟨1, -8⟩) ∧
      65 * 65 * (-47) * (-47) + 4 * 12407 * (-47) * 8 + 4 * (⟨-185, -47⟩ : GI).norm * (8 * 8) = 1 ∧
    (⟨1, -8⟩ : GI) = ⟨-1, -2⟩ * ⟨3, 2⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (apply ext' <;> simp only [conj, mul_re, mul_im] <;> decide)
    | (simp only [norm]; decide)

end ThetaLaws.Congruent
