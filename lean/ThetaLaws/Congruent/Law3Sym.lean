import ThetaLaws.Congruent.Symbols

/-!
# Law (3): the Fricke matrices and their symbols

`proofs/congruent-hexagonal.md`, "## Law (3) up to sign, odd" and the first bullet of "even". `π = π_n = x + yi`
is primary, `n = x² + y²`, and `ν π̄² = b + i` with `b` even, as in law (2).

* Odd: `X + iY = u ν̄` with `Y` even forces `u = ±i`; `γ = ((X + bY)/m, Y/2; -2n²Y, X - bY)`, `m = N(ν)`, is
  integral of determinant 1 in `Γ₀(4n²)`; and `d = X - bY ≡ ū ν (mod π)` with `ν ≡ 2i/π̄² (mod π)` gives
  `(d/n) = (-1)^{(n-1)/4}`.
* Even: `b' = b + n²`, `m' n² = b'² + 1`, and `n²e² + 4b'ef + 4m'f² = 1`. `M = (n²e, -m'f - b'e; 4n²f, n²e)` has
  determinant `n²` and maps `w = (b' + i)/(2n²)` to `-w̄`; `4n²fw + n²e = v π̄²` with `v = ±1`; mod `π` it is
  `4fi`, so `(f/n) = (i/π)₂ = (2/n)` and `χ(2f) = 1`.
-/

namespace ThetaLaws.Congruent

open GI

/-- the facts of law (2)'s `ν` used here: `N(ν) n² = b² + 1` and Bézout `Im ν (x² - y²) - Re ν (2xy) = 1` -/
theorem nu_facts {x y b : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1) (hb : b % 2 = 0)
    (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) :
    ν.norm * ((x * x + y * y) * (x * x + y * y)) = b * b + 1 ∧
      ν.im * (x * x - y * y) - ν.re * (2 * x * y) = 1 ∧ ν.re % 2 = 0 := by
  have ⟨hre, _, hdet, _, _⟩ := law2_matrix hx hxy hb hν 1 rfl
  have hn := congrArg GI.norm hν
  rw [norm_mul, norm_mul] at hn
  refine ⟨?_, ?_, hre⟩
  · simp only [norm, conj] at hn ⊢; grind
  · have h2 : ν.re = 2 * (ν.re / 2) := by omega
    have : 1 * ν.im * (1 * (x * x - y * y)) - 1 * (ν.re / 2) * (1 * (4 * x * y)) =
        ν.im * (x * x - y * y) - (2 * (ν.re / 2)) * (2 * x * y) := by grind
    rw [this, ← h2] at hdet; exact hdet

/-- **`π̄` and `π` are coprime**: with `A = Im ν`, `B = Re ν`, `A(π² + π̄²) + Bi(π² - π̄²) = 2`, and `n = ππ̄` is odd -/
theorem conj_coprime {x y b : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1) (hb : b % 2 = 0)
    (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) : GI.Coprime (conj ⟨x, y⟩) ⟨x, y⟩ := by
  have ⟨_, hR, _⟩ := nu_facts hx hxy hb hν
  have hy : y % 2 = 0 := by omega
  obtain ⟨K, hK⟩ : ∃ K, x * x + y * y = 2 * K + 1 := by
    have h1 := odd_sq_mod8 hx
    obtain ⟨j, hj⟩ : ∃ j, y = 2 * j := ⟨y / 2, by omega⟩
    refine ⟨(x * x + y * y - 1) / 2, ?_⟩
    have : y * y = 4 * (j * j) := by rw [hj]; grind
    omega
  refine ⟨⟨x, y⟩ + ofInt K * (⟨-ν.im, ν.re⟩ * conj ⟨x, y⟩), ofInt (-K) * (⟨ν.im, ν.re⟩ * ⟨x, y⟩), ?_⟩
  apply ext' <;> simp only [conj, ofInt, mul_re, mul_im, add_re, add_im] <;> grind

/-- `ν̄ π² = b - i`, the conjugate of `ν π̄² = b + i` -/
theorem nu_conj {x y b : Int} {ν : GI} (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) :
    conj ν * (⟨x, y⟩ * ⟨x, y⟩) = ⟨b, -1⟩ := by
  have hre' := congrArg GI.re hν; have him' := congrArg GI.im hν
  simp only [conj, mul_re, mul_im] at hre' him'
  apply ext' <;> simp only [conj, mul_re, mul_im] <;> grind

/-- **Law (3), odd, the matrix.** `X + iY = u ν̄` with `u` a unit and `Y` even: `u = ±i`; `m n² = b² + 1` with
`m = N(ν)`; `X + bY = m a` for an integer `a`; and `a (X - bY) + n² Y² = 1`, the determinant of
`γ = (a, Y/2; -2n²Y, X - bY) ∈ Γ₀(4n²)`. -/
theorem law3_odd_matrix {x y b X Y : Int} {ν u : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1) (hb : b % 2 = 0)
    (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩))
    (hu : u = ofInt 1 ∨ u = ofInt (-1) ∨ u = I ∨ u = ⟨0, -1⟩) (hXY : (⟨X, Y⟩ : GI) = u * conj ν)
    (hY : Y % 2 = 0) :
    (u = I ∨ u = ⟨0, -1⟩) ∧ ν.norm * ((x * x + y * y) * (x * x + y * y)) = b * b + 1 ∧
      ∃ a, X + b * Y = ν.norm * a ∧ a * (X - b * Y) + (x * x + y * y) * (x * x + y * y) * (Y * Y) = 1 := by
  have ⟨hm, hR, hre⟩ := nu_facts hx hxy hb hν
  have him : ν.im % 2 = 1 := by
    have hy : y % 2 = 0 := by omega
    obtain ⟨jj, hj⟩ : ∃ jj, y = 2 * jj := ⟨y / 2, by omega⟩
    have hx2 := odd_sq_mod8 hx
    have hA : (x * x - y * y) % 2 = 1 := by
      have : y * y = 4 * (jj * jj) := by rw [hj]; grind
      omega
    have e : ν.im * (x * x - y * y) = 1 + 2 * (ν.re * x * y) := by grind
    have h3 : (ν.im * (x * x - y * y)) % 2 = 1 := by omega
    rw [Int.mul_emod, hA] at h3
    rcases (by omega : ν.im % 2 = 0 ∨ ν.im % 2 = 1) with h | h <;> rw [h] at h3 <;> simp_all
  -- `u = ±1` would make `Y = ∓ Im ν` odd
  have hu' : u = I ∨ u = ⟨0, -1⟩ := by
    have hYv := congrArg GI.im hXY
    rcases hu with h | h | h | h <;> subst h <;> simp only [ofInt, I, conj, mul_im] at hYv
    · omega
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨hu', hm, ?_⟩
  -- `ν̄ π² = b - i` and `ν̄ u = X + iY`, so `X + bY = ν̄ w` with `w = u + π² Y`, and `(X + bY) ν = m w`
  have hc := nu_conj hν
  have hu2 : conj ν * u = ⟨X, Y⟩ := by
    rw [hXY]; apply ext' <;> simp only [mul_re, mul_im] <;> grind
  let w : GI := u + ⟨x, y⟩ * ⟨x, y⟩ * ofInt Y
  have hw : conj ν * w = ofInt (X + b * Y) := by
    have : conj ν * w = conj ν * u + (conj ν * (⟨x, y⟩ * ⟨x, y⟩)) * ofInt Y := by
      simp only [w]; apply ext' <;> simp only [conj, mul_re, mul_im, add_re, add_im, ofInt] <;> grind
    rw [this, hc, hu2]; apply ext' <;> simp only [ofInt, mul_re, mul_im, add_re, add_im] <;> grind
  have hnn : ν * conj ν = ofInt ν.norm := by
    apply ext' <;> simp only [conj, norm, ofInt, mul_re, mul_im] <;> grind
  have hw2 : ofInt (X + b * Y) * ν = ofInt ν.norm * w := by
    rw [← hw, ← hnn]; apply ext' <;> simp only [mul_re, mul_im] <;> grind
  have h1 := congrArg GI.re hw2; have h2 := congrArg GI.im hw2
  simp only [ofInt, mul_re, mul_im] at h1 h2
  have hq : X + b * Y = ν.norm * (w.im * (x * x - y * y) - w.re * (2 * x * y)) := by
    calc X + b * Y = (X + b * Y) * (ν.im * (x * x - y * y) - ν.re * (2 * x * y)) := by rw [hR]; grind
      _ = ν.norm * (w.im * (x * x - y * y) - w.re * (2 * x * y)) := by grind
  refine ⟨w.im * (x * x - y * y) - w.re * (2 * x * y), hq, ?_⟩
  -- `m (a (X - bY) + n² Y²) = X² + Y² = m`
  have hm0 : ν.norm ≠ 0 := by
    intro h0; rw [h0] at hm
    have : 0 ≤ b * b := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    omega
  have hXY2 : X * X + Y * Y = ν.norm := by
    have := congrArg GI.norm hu2; rw [norm_mul] at this
    have hu1 : u.norm = 1 := by rcases hu' with h | h <;> subst h <;> decide
    rw [hu1] at this; simp only [norm, conj] at this ⊢; grind
  apply Int.eq_of_mul_eq_mul_left hm0
  calc ν.norm * ((w.im * (x * x - y * y) - w.re * (2 * x * y)) * (X - b * Y) +
        (x * x + y * y) * (x * x + y * y) * (Y * Y))
      = (X + b * Y) * (X - b * Y) + ν.norm * ((x * x + y * y) * (x * x + y * y)) * (Y * Y) := by
        rw [hq]; grind
    _ = ν.norm * 1 := by rw [hm, ← hXY2]; grind

/-- **Law (3), odd, the symbol.** `d = X - bY ≡ ū ν (mod π)` as `b - i = ν̄ π²`, and `ν π̄² ≡ 2i (mod π)`, so
`(d/n) = (ū/π)₂ (2i/π)₂ = (i/π)₂² (2/n) = (2/n) = (-1)^{(n-1)/4}`. -/
theorem law3_odd_symbol (S : Jacobi) {x y b X Y : Int} {ν u : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hb : b % 2 = 0) (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩))
    (hu : u = ofInt 1 ∨ u = ofInt (-1) ∨ u = I ∨ u = ⟨0, -1⟩) (hXY : (⟨X, Y⟩ : GI) = u * conj ν)
    (hY : Y % 2 = 0) (G : GSym S ⟨x, y⟩) :
    S.J (X - b * Y) (x * x + y * y).natAbs = if (x * x + y * y) % 8 = 1 then 1 else -1 := by
  have ⟨hu', _, _⟩ := law3_odd_matrix hx hxy hb hν hu hXY hY
  have hcop := conj_coprime hx hxy hb hν
  have hN : (⟨x, y⟩ : GI).norm = x * x + y * y := rfl
  have hn4 := G.norm4; rw [hN] at hn4
  have hn0 := (⟨x, y⟩ : GI).norm_nonneg; rw [hN] at hn0
  have hodd : (x * x + y * y).natAbs % 2 = 1 := by omega
  have hc := nu_conj hν
  have hu2 : conj u * ν = ⟨X, -Y⟩ := by
    have hXr := congrArg GI.re hXY; have hXi := congrArg GI.im hXY
    simp only [conj, mul_re, mul_im] at hXr hXi
    apply ext' <;> simp only [conj, mul_re, mul_im] <;> grind
  -- `(d/n) = χ(ū) χ(ν)`: `X - bY = ū ν - Y ν̄ π²`
  have h1 : S.J (X - b * Y) (x * x + y * y).natAbs = G.χ (conj u * ν) := by
    rw [← hN, ← G.rat]
    apply G.congr (γ := ofInt (-Y) * (conj ν * ⟨x, y⟩))
    have : conj u * ν + ⟨x, y⟩ * (ofInt (-Y) * (conj ν * ⟨x, y⟩)) =
        conj u * ν + ofInt (-Y) * (conj ν * (⟨x, y⟩ * ⟨x, y⟩)) := by
      apply ext' <;> simp only [conj, ofInt, mul_re, mul_im, add_re, add_im] <;> grind
    rw [this, hc, hu2]; apply ext' <;> simp only [ofInt, mul_re, mul_im, add_re, add_im] <;> grind
  rw [G.mul] at h1
  -- `χ(ν) χ(π̄)² = χ(2i)`: `ν π̄² = b + i = 2i + π (ν̄ π)`
  have h2 : G.χ ν * G.χ (conj ⟨x, y⟩ * conj ⟨x, y⟩) = G.χ (ofInt 2) * G.χ I := by
    rw [← G.mul, ← G.mul]
    apply G.congr (γ := conj ν * ⟨x, y⟩)
    have : ofInt 2 * I + ⟨x, y⟩ * (conj ν * ⟨x, y⟩) = ofInt 2 * I + conj ν * (⟨x, y⟩ * ⟨x, y⟩) := by
      apply ext' <;> simp only [conj, ofInt, I, mul_re, mul_im, add_re, add_im] <;> grind
    rw [this, hc, ← hν]; apply ext' <;> simp only [ofInt, I, mul_re, mul_im, add_re, add_im] <;> omega
  rw [G.sq hcop, Int.mul_one, G.rat, G.unit_i, hN] at h2
  have hu1 : G.χ (conj u) = if (x * x + y * y) % 8 = 1 then 1 else -1 := by
    rcases hu' with h | h <;> subst h
    · rw [show conj I = ofInt (-1) * I by decide, G.mul, G.rat, G.unit_i, hN, S.neg_one _ hodd]
      simp only [show (x * x + y * y).natAbs % 4 = 1 by omega, ↓reduceIte, Int.one_mul]
    · rw [show conj (⟨0, -1⟩ : GI) = I by decide, G.unit_i, hN]
  rw [h1, hu1, h2, S.two _ hodd]
  by_cases h8 : (x * x + y * y) % 8 = 1
  · simp only [h8, ↓reduceIte, show (x * x + y * y).natAbs % 8 = 1 by omega]; decide
  · simp only [h8, ↓reduceIte, show (x * x + y * y).natAbs % 8 = 5 by omega]; decide

/-- **Law (3), even, the first bullet: `M`.** With `n = x² + y²`, `b' = b + n²` and `m' = N(ν) + 2b + n²`:
`m' n² = b'² + 1`. Given `n²e² + 4b'ef + 4m'f² = 1`: `det M = n²` for `M = (n²e, -m'f - b'e; 4n²f, n²e)`;
`M w = -w̄` for `w = W/(2n²)`, `W = b' + i`, here cleared as `n²e W - 2n²(m'f + b'e) = -W̄ (2fW + n²e)`; and
`z = 4n²fw + n²e = n²e + 2fW` is `π̄² v` with `v = ±1`, as `N(v) = 1` and `Im z = 2f` is even. -/
theorem law3_even_M {x y b e f n b' m' : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hb : b % 2 = 0) (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩))
    (hn : n = x * x + y * y) (hb' : b' = b + n * n) (hm' : m' = ν.norm + 2 * b + n * n)
    (hform : n * n * e * e + 4 * b' * e * f + 4 * m' * (f * f) = 1) :
    m' * (n * n) = b' * b' + 1 ∧ (n * n * e) * (n * n * e) - (-(m' * f + b' * e)) * (4 * (n * n) * f) = n * n ∧
      ofInt (n * n * e) * ⟨b', 1⟩ - ofInt (2 * (n * n) * (m' * f + b' * e)) =
        ofInt (-1) * (conj ⟨b', 1⟩ * (ofInt (2 * f) * ⟨b', 1⟩ + ofInt (n * n * e))) ∧
      ∃ v : GI, (v = ofInt 1 ∨ v = ofInt (-1)) ∧
        ofInt (n * n * e) + ofInt (2 * f) * ⟨b', 1⟩ = conj ⟨x, y⟩ * conj ⟨x, y⟩ * v := by
  have ⟨hm, hR, _⟩ := nu_facts hx hxy hb hν
  have hre' := congrArg GI.re hν
  simp only [conj, mul_re, mul_im] at hre'
  have hB : b = ν.re * (x * x - y * y) + ν.im * (2 * x * y) := by grind
  have hn2 : n * n = (x * x - y * y) * (x * x - y * y) + (2 * x * y) * (2 * x * y) := by subst hn; grind
  have hM : m' * (n * n) = b' * b' + 1 := by
    subst hm' hb'; rw [← hn] at hm; grind
  have hdet := congrArg (fun t => n * n * t) hform
  have hM2 := congrArg (fun t => 2 * f * t) hM
  have hM4 := congrArg (fun t => 4 * (f * f) * t) hM
  refine ⟨hM, by grind, ?_, ?_⟩
  · apply ext' <;> simp only [conj, ofInt, mul_re, mul_im, add_re, add_im, sub_re, sub_im] <;> grind
  -- `v = eπ² + 2f(ν + π²)`
  obtain ⟨v, hv⟩ : ∃ v : GI, v = ⟨e * (x * x - y * y) + 2 * f * (ν.re + (x * x - y * y)),
      e * (2 * x * y) + 2 * f * (ν.im + 2 * x * y)⟩ := ⟨_, rfl⟩
  have hfB := congrArg (fun t => 2 * f * t) hB
  have hfR := congrArg (fun t => 2 * f * t) hR
  have hen := congrArg (fun t => e * t) hn2
  have hfn := congrArg (fun t => 2 * f * t) hn2
  have hz : ofInt (n * n * e) + ofInt (2 * f) * ⟨b', 1⟩ = conj ⟨x, y⟩ * conj ⟨x, y⟩ * v := by
    subst hv hb'
    apply ext' <;> simp only [conj, ofInt, mul_re, mul_im, add_re, add_im] <;> grind
  refine ⟨v, ?_, hz⟩
  -- `N(z) = n² = N(π̄²) N(v)`, so `N(v) = 1`
  have hnz : (ofInt (n * n * e) + ofInt (2 * f) * ⟨b', 1⟩ : GI).norm = n * n := by
    simp only [norm, ofInt, mul_re, mul_im, add_re, add_im]; grind
  have hnp : (conj ⟨x, y⟩ * conj ⟨x, y⟩ : GI).norm = n * n := by
    simp only [norm, conj, mul_re, mul_im]; rw [hn2]; grind
  rw [hz, norm_mul, hnp] at hnz
  have hx2 := odd_sq_mod8 hx
  have hn0 : n * n ≠ 0 := by
    have : 0 ≤ y * y := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    have : 0 ≤ x * x := by rw [← sq_natAbs]; exact Int.natCast_nonneg _
    have : 0 < n := by omega
    exact Int.ne_of_gt (Int.mul_pos this this)
  have hv1 : v.norm = 1 := Int.eq_of_mul_eq_mul_left hn0 (hnz.trans (Int.mul_one _).symm)
  -- `v = ±i` would make `Im z = ±(x² - y²)` odd
  have hz2 := congrArg GI.im hz
  simp only [ofInt, conj, mul_re, mul_im, add_im] at hz2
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

/-- **Law (3), even, the first bullet: `(f/n) = (2/n)`.** `z ≡ 4fi (mod π)`, as `b - i = ν̄ π²` and `π ∣ n²`. With
`z = π̄² v`, `v = ±1`: `1 = χ(z) = χ(4) χ(f) χ(i)`, so `(f/n) = (i/π)₂ = (-1)^{(n-1)/4}`, and `χ(2f) = (2/n)(f/n) = 1`. -/
theorem law3_even_f (S : Jacobi) {x y b e f n b' m' : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hb : b % 2 = 0) (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) (G : GSym S ⟨x, y⟩)
    (hn : n = x * x + y * y) (hb' : b' = b + n * n) (hm' : m' = ν.norm + 2 * b + n * n)
    (hform : n * n * e * e + 4 * b' * e * f + 4 * m' * (f * f) = 1) :
    S.J f n.natAbs = (if n % 8 = 1 then 1 else -1) ∧ S.J (2 * f) n.natAbs = 1 := by
  have ⟨_, _, _, v, hv, hz⟩ := law3_even_M hx hxy hb hν hn hb' hm' hform
  have hcop := conj_coprime hx hxy hb hν
  have hc := nu_conj hν
  have hN : (⟨x, y⟩ : GI).norm = n := hn.symm
  have hn4 := G.norm4; rw [hN] at hn4
  have hn0 := (⟨x, y⟩ : GI).norm_nonneg; rw [hN] at hn0
  have hodd : n.natAbs % 2 = 1 := by omega
  -- `χ(z) = 1`
  have h1 : G.χ (ofInt (n * n * e) + ofInt (2 * f) * ⟨b', 1⟩) = 1 := by
    rw [hz, G.mul, G.sq hcop, Int.one_mul]
    rcases hv with h | h <;> rw [h, G.rat, hN]
    · exact S.one hodd
    · rw [S.neg_one _ hodd]; simp [show n.natAbs % 4 = 1 by omega]
  -- `z ≡ 4fi (mod π)`
  have hcr := congrArg GI.re hc; have hci := congrArg GI.im hc
  simp only [conj, mul_re, mul_im] at hcr hci
  have hcr2 := congrArg (fun t => 2 * f * t) hcr; have hci2 := congrArg (fun t => 2 * f * t) hci
  have h2 : G.χ (ofInt (n * n * e) + ofInt (2 * f) * ⟨b', 1⟩) = G.χ (ofInt 4 * ofInt f * I) := by
    apply G.congr (γ := ofInt e * (⟨x, y⟩ * conj ⟨x, y⟩ * conj ⟨x, y⟩) + ofInt (2 * f) * (conj ν * ⟨x, y⟩) +
      ofInt (2 * f) * (⟨x, y⟩ * conj ⟨x, y⟩ * conj ⟨x, y⟩))
    subst hb' hn
    apply ext' <;> simp only [conj, ofInt, I, mul_re, mul_im, add_re, add_im] <;> grind
  rw [h1, G.mul, G.mul, G.rat, G.rat, G.unit_i, hN] at h2
  have h4 : S.J 4 n.natAbs = 1 := by
    rw [show (4 : Int) = 2 * 2 from rfl]; exact S.sq hodd (show Nat.Coprime 2 n.natAbs by rw [Nat.Coprime, Nat.gcd_rec, hodd]; rfl)
  rw [h4, Int.one_mul] at h2
  have hf : S.J f n.natAbs = if n % 8 = 1 then 1 else -1 := by
    by_cases h8 : n % 8 = 1 <;> simp only [h8, ↓reduceIte] at h2 ⊢ <;> omega
  refine ⟨hf, ?_⟩
  rw [S.mul _ _ _ hodd, hf, S.two _ hodd]
  by_cases h8 : n % 8 = 1
  · simp only [h8, ↓reduceIte, show n.natAbs % 8 = 1 by omega]; decide
  · simp only [h8, ↓reduceIte, show n.natAbs % 8 = 5 by omega]; decide

end ThetaLaws.Congruent
