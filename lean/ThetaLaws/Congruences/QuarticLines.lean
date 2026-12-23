import ThetaLaws.Congruences.QuarticLinesM

/-!
# Theorem P′ of `proofs/quartic-lines.md`: the fourth power of each factor `S_ψ(w)`

Core Lean, no Mathlib. `ℂ` is any commutative ring `R` (an instance of `Lean.Grind.CommRing`) with a map `conj`; the
model `QuarticLinesModel.lean` takes `R = 𝔽₆₄₁ × 𝔽₆₄₁`. The integer steps are in `QuarticLinesM.lean` (Lemma M′).

* `Phase4`: `e^{2πik/(4q)}` as a character `ex : ℤ → R` of `ℤ/4q` with `ex q = i`; `mul_period`, `congr`, `half`
  (`ex(2q) = -1`) and `ex_sgn` (`ex(2qk) = (-1)^k`).
* `phase_int`: with `X = e - ē n̄²`, `ēe ≡ 1` and `n̄n ≡ 1 (mod 16|f|)`, `f = εF`: `2εX ≡ -2F(2b + mf) (mod 16F)`.
* `K_sq`: `n² K(w)² = i^{-b}(-1)^{mf/4} π̄_n²`, from `c² = -128 i n² f² s` (`K_core`: `c² = -8 i f π̄_n²`), the value of
  the Gauss sum `H(0)² = 2i(-4/εe)·16F` and `e^{-2πiX/(8f)} = i^b(-1)^{mf/4}`; `QuarticLinesM.sign_mf` gives
  `(-1)^{mf/4}` as 1 at `b` odd and `(2/n)` at `b` even.
* `mobius_R`, `mobius`: Lemma M′ (2) in the ring: `Mw = -w̄` from `16 n² w = b + i`, `16 n² w̄ = b - i` and the relation
  `16 (c w + a) Mw = 16 a w - (2be + mf)` that defines `Mw`, `n²` not a zero divisor.
* `thmP`: Theorem P′, `conj S_φ(w) = K(w) G(φ̄) φ̄(-8f) S_φ(w)`, from `S_ψ(Mw) = conj S_ψ̄(w)` and Lemma A′ at `φ̄`.
* `corF`: Corollary F′ and the fourth power of each factor `S_ψ(w)` (the table's (193), (195), (197)): from `thmP`, `K_sq`,
  `G(φ)² = φ(-1) ε_φ ∏ √p π_p ∏ √p π̄_p ∏ p`, `G(φ̄) = φ(-1) conj G(φ)` and `φ̄(-8f)² = φ(-1)`,
  `S⁴ ∏ p^{(4-a_p)/2} = i^b (-1)^{mf/4} ε_φ |S|⁴ ∏ π_p^{4-a_p}`. Its algebra is `V`: at each prime `PP·TT = π_p²·QQ`.

The cited inputs are hypotheses: Lemma A′ (Poisson summation, `hA`), `S_ψ(Mw) = conj S_ψ̄(w)` (`hconj`), the quadratic Gauss sum
[BEW, Theorem 1.5.4]
(`hBEW`), the evaluation of `G(φ)²` (Corollary F of `twist-phases.md`), and that `256 f²` and `n²` are not zero divisors of
`R`; `hMw` of `thmP` is `mobius`. Not formalized: the Poisson summation itself, the existence of `K` and `c` as analytic functions, and the orbit
products of (193), (195), (197).
-/

namespace ThetaLaws.Congruences.QuarticLines

open Lean.Grind
open ThetaLaws.Congruences.QuarticLinesM

attribute [local instance] Semiring.natCast Ring.intCast

section Phase

variable {R : Type} [CommRing R]

/-- `ex k = e^{2πi k/N}` with `N = 4q`: a character of `ℤ/N` into `R`, and `ex q = i` -/
structure Phase4 (R : Type) [CommRing R] (q : Nat) where
  I : R
  ex : Int → R
  add : ∀ a b, ex (a + b) = ex a * ex b
  zero : ex 0 = 1
  period : ex (4 * q) = 1
  quarter : ex q = I
  sq : I * I = -1

namespace Phase4

variable {q : Nat} (P : Phase4 R q)

theorem mul_period_nat : ∀ k : Nat, P.ex (4 * q * k) = 1
  | 0 => by simpa using P.zero
  | k + 1 => by
    have : (4 * (q : Int)) * ((k + 1 : Nat) : Int) = 4 * q * k + 4 * q := by push_cast; grind
    rw [this, P.add, mul_period_nat k, P.period]; grind

theorem mul_period (t : Int) : P.ex (4 * q * t) = 1 := by
  rcases Int.eq_nat_or_neg t with ⟨k, rfl | rfl⟩
  · exact P.mul_period_nat k
  · have h := P.add (-(4 * (q : Int) * k)) (4 * q * k)
    rw [show -(4 * (q : Int) * k) + 4 * q * k = 0 by grind, P.zero, P.mul_period_nat k] at h
    have : 4 * (q : Int) * -(k : Int) = -(4 * q * k) := by grind
    rw [this]; grind

theorem congr {a b : Int} (h : (4 * (q : Int)) ∣ a - b) : P.ex a = P.ex b := by
  obtain ⟨t, ht⟩ := h
  have : a = b + 4 * q * t := by grind
  rw [this, P.add, P.mul_period]; grind

theorem half : P.ex (2 * q) = -1 := by
  have := P.add q q
  rw [show (q : Int) + q = 2 * q by grind, P.quarter, P.sq] at this
  exact this

theorem ex_sgn (k : Int) : P.ex (2 * q * k) = ((sgn k : Int) : R) := by
  have hk : k = k % 2 + 2 * (k / 2) := by omega
  have : 2 * (q : Int) * k = 4 * q * (k / 2) + 2 * q * (k % 2) := by
    have h2 : 2 * (q : Int) * k = 2 * q * (k % 2 + 2 * (k / 2)) := by rw [← hk]
    rw [h2]; grind
  rw [this, P.add, P.mul_period]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h
  · rw [h]; unfold sgn; rw [h]; simp [P.zero]; grind
  · rw [h]; unfold sgn; rw [h]
    simp only [show ¬ (1 : Int) = 0 from by decide, ite_false, Int.mul_one]
    rw [P.half]; grind

end Phase4

end Phase

theorem sgn_neg (k : Int) : sgn (-k) = sgn k := by unfold sgn; split <;> split <;> omega

theorem ident1 (e eb n nb m b f F a c : Int)
    (hM1 : n * n * e * e + 2 * b * e * f + m * f * f = 1)
    (hE : e * eb = 1 + 16 * F * a) (hN : n * nb = 1 + 16 * F * c) :
    (e - eb * nb * nb) + f * (eb * nb * nb * (2 * b * e + m * f)) =
      -(16 * F * (2 * c + 16 * F * c * c + a + 2 * 16 * F * c * a + 16 * F * 16 * F * c * c * a) * e) := by
  grind

theorem final_comb (ε F f X Z R1 e bb Wz : Int) (hεε : ε * ε = 1) (hf : f = ε * F)
    (h1 : X + f * Z = -(16 * F * R1 * e)) (hZ : Z = bb + 8 * Wz) :
    2 * ε * X = -(2 * F * bb) + 16 * F * (-Wz - 2 * ε * R1 * e) := by
  have hX : X = -(f * Z) - 16 * F * R1 * e := by grind
  rw [hX, hZ, hf]
  grind

theorem Z_form (e eb nb m b f F a s t u : Int) (hE : e * eb = 1 + 16 * F * a) (hs : eb = 4 * s + 1)
    (ht : nb * nb = 8 * t + 1) (hu : f = 4 * u) :
    eb * nb * nb * (2 * b * e + m * f) = (2 * b + m * f) +
      8 * (4 * F * a * b * (nb * nb) + 2 * b * t + 2 * m * u * (8 * s * t + s + 2 * t)) := by
  have e1 : eb * nb * nb = eb * (nb * nb) := by grind
  rw [e1, ht]
  subst hu
  have : 2 * b * e * eb = 2 * b * (1 + 16 * F * a) := by grind
  rw [hs] at this ⊢
  grind

/-- the integer part of `e^{-2πiX/(8f)} = i^b (-1)^{mf/4}`: with `X = e - ē n̄²`, `ēe ≡ 1` and `n̄ n ≡ 1 (mod 16F)`,
`F = |f|`, `f = εF`: `2εX ≡ -2F(2b + mf) (mod 16F)` -/
theorem phase_int (ε F f e eb n nb m b a c : Int) (hεε : ε * ε = 1) (hf : f = ε * F)
    (hM1 : n * n * e * e + 2 * b * e * f + m * f * f = 1)
    (hE : e * eb = 1 + 16 * F * a) (hN : n * nb = 1 + 16 * F * c)
    (he4 : e % 4 = 1) (hn4 : n % 4 = 1) (hf4 : f % 4 = 0) :
    ∃ W : Int, 2 * ε * (e - eb * nb * nb) = -(2 * F * (2 * b + m * f)) + 16 * F * W := by
  have h1 := ident1 e eb n nb m b f F a c hM1 hE hN
  obtain ⟨e', he'⟩ : ∃ e', e = 4 * e' + 1 := ⟨e / 4, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', n = 4 * n' + 1 := ⟨n / 4, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, f = 4 * u := ⟨f / 4, by omega⟩
  have hs : ∃ s, eb = 4 * s + 1 := by
    have h : eb + 4 * (e' * eb) = 1 + 16 * (F * a) := by rw [he'] at hE; grind
    generalize e' * eb = A at h
    generalize F * a = B at h
    exact ⟨(eb - 1) / 4, by omega⟩
  have hs' : ∃ s', nb = 4 * s' + 1 := by
    have h : nb + 4 * (n' * nb) = 1 + 16 * (F * c) := by rw [hn'] at hN; grind
    generalize n' * nb = A at h
    generalize F * c = B at h
    exact ⟨(nb - 1) / 4, by omega⟩
  obtain ⟨s, hs⟩ := hs
  obtain ⟨s', hs'⟩ := hs'
  have hnb2 := Setting.sq_odd nb (by omega)
  obtain ⟨t, ht⟩ : ∃ t, nb * nb = 8 * t + 1 := ⟨(nb * nb) / 8, by omega⟩
  have hZ := Z_form e eb nb m b f F a s t u hE hs ht hu
  exact ⟨_, final_comb ε F f _ _ _ e _ _ hεε hf h1 hZ⟩


/-! ## `K(w)²` -/

/-- `(-4/a)` for odd `a` -/
def chi4 (a : Int) : Int := if a % 4 = 1 then 1 else -1

theorem chi4_eps {ε e : Int} (hε : ε = 1 ∨ ε = -1) (he : e % 4 = 1) : chi4 (ε * e) = ε := by
  unfold chi4
  rcases hε with rfl | rfl <;> split <;> omega

section Ring

variable {R : Type} [CommRing R]

def sumTo (g : Nat → R) : Nat → R
  | 0 => 0
  | k + 1 => sumTo g k + g k

theorem e2_aux (F b mf k0 : Int) (h : mf = 4 * k0) :
    -(2 * F * (2 * b + mf)) = -(4 * F * b) + 2 * (4 * F) * (-k0) := by subst h; grind

theorem eq_of_sub_zero' {a b : R} (h : a - b = 0) : a = b := by grind

theorem cast_eq {a b : Int} (h : a = b) : (a : R) = (b : R) := by rw [h]

theorem K_core_R (nR fR gR bR eR εR Fq I w sx c K H0 E1 : R)
    (hI : I * I = -1) (hεε : εR * εR = 1) (hfF : fR = εR * Fq) (he : gR - fR * bR = nR * nR * eR)
    (hw : 16 * nR * nR * w = bR + I) (hsx : 16 * fR * sx = 16 * fR * w + eR)
    (hc : c * c = -128 * nR * nR * fR * fR * I * sx) (hBEW : H0 * H0 = 2 * I * εR * (16 * Fq))
    (hK : 16 * Fq * nR * K = c * H0 * E1) :
    256 * fR * fR * (nR * nR * (K * K) - E1 * E1 * (gR + fR * I)) = 0 := by
  have hpi : 16 * nR * nR * fR * sx = gR + fR * I := by
    have h1 : nR * nR * (16 * fR * sx) = nR * nR * (16 * fR * w + eR) := by rw [hsx]
    have h2 : fR * (16 * nR * nR * w) = fR * (bR + I) := by rw [hw]
    clear hc hBEW hK hfF hεε hI
    grind
  have hcc : c * c = -8 * fR * I * (gR + fR * I) := by
    rw [hc, ← hpi]
    clear hc hBEW hK hfF hεε hI he hw hsx
    grind
  have hHH : H0 * H0 = 32 * I * fR := by
    rw [hBEW, hfF]
    clear hc hBEW hK hfF hεε hI he hw hsx hpi hcc
    grind
  have hkk : (16 * Fq * nR) * (16 * Fq * nR) * (K * K) = (c * c) * (H0 * H0) * (E1 * E1) := by
    have : (16 * Fq * nR * K) * (16 * Fq * nR * K) = (c * H0 * E1) * (c * H0 * E1) := by rw [hK]
    clear hc hBEW hK hfF hεε hI he hw hsx hpi hcc hHH
    grind
  have hFF : (16 * Fq * nR) * (16 * Fq * nR) = 256 * fR * fR * (nR * nR) := by
    rw [hfF]
    clear hc hBEW hK hfF hI he hw hsx hpi hcc hHH hkk
    grind
  rw [hFF, hcc, hHH] at hkk
  clear hc hBEW hK hfF hεε he hw hsx hpi hFF
  grind

theorem K_core (n f g b e ε : Int) (F : Nat) (I w sx c K H0 E1 : R)
    (hI : I * I = -1) (hεε : ε * ε = 1) (hfF : f = ε * F) (he : g - f * b = n * n * e)
    (hw : ((16 * n * n : Int) : R) * w = (b : R) + I)
    (hsx : ((16 * f : Int) : R) * sx = ((16 * f : Int) : R) * w + (e : R))
    (hc : c * c = ((-128 * n * n * f * f : Int) : R) * I * sx)
    (hBEW : H0 * H0 = 2 * I * (ε : R) * ((16 * F : Nat) : R))
    (hK : ((16 * F * n : Int) : R) * K = c * H0 * E1) :
    ((256 * f * f : Int) : R) * (((n * n : Int) : R) * (K * K) - E1 * E1 * ((g : R) + (f : R) * I)) = 0 := by
  have he' := cast_eq (R := R) he
  have hf' := cast_eq (R := R) hfF
  have hee' := cast_eq (R := R) hεε
  have hF' := Lean.Grind.Ring.intCast_natCast (α := R) F
  clear he hfF hεε
  have := K_core_R (n : R) (f : R) (g : R) (b : R) (e : R) (ε : R) ((F : Nat) : R) I w sx c K H0 E1 hI
    (by grind) (by grind)
    (by simp only [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul] at he'; exact he')
    (by grind) (by grind) (by grind) (by grind) (by grind)
  grind

/-- `K(w)²` of Theorem P′: `n² K² = i^{-b} (-1)^{mf/4} π̄_n²`, with `π̄_n² = g + f i`.

`P` is `e^{2πi k/(16F)}` with `F = |f|` and `i = e^{2πi/4}`; `H0 = H(0) = Σ_{x mod 16F} e^{2πi e x²/(16 f)}` is the sum
`Σ ex(ε e x²)`; `K` is `c H(0) e^{2πi X/(16f)}/(16 F n)` with `c² = -128 i n² f² s`, `s = w + e/(16f)`, and
`16 n² w = b + i`. Hypotheses: the value of the Gauss sum [BEW, Theorem 1.5.4] `H(0)² = 2i (-4/εe) 16F`, and that
`256 f²` is not a zero divisor of `R`. -/
theorem K_sq (S : Setting) (ε : Int) (F : Nat) (hε : ε = 1 ∨ ε = -1) (hfF : ff S.x S.y = ε * F)
    (P : Phase4 R (4 * F)) (eb nb a c' : Int)
    (hE : S.s * eb = 1 + 16 * F * a) (hN : nn S.x S.y * nb = 1 + 16 * F * c')
    (w sx c K : R)
    (hw : ((16 * nn S.x S.y * nn S.x S.y : Int) : R) * w = (S.b : R) + P.I)
    (hsx : ((16 * ff S.x S.y : Int) : R) * sx = ((16 * ff S.x S.y : Int) : R) * w + (S.s : R))
    (hc : c * c = ((-128 * nn S.x S.y * nn S.x S.y * ff S.x S.y * ff S.x S.y : Int) : R) * P.I * sx)
    (hBEW : sumTo (fun x : Nat => P.ex (ε * S.s * x * x)) (16 * F) * sumTo (fun x : Nat => P.ex (ε * S.s * x * x)) (16 * F)
      = 2 * P.I * ((chi4 (ε * S.s) : Int) : R) * ((16 * F : Nat) : R))
    (hK : ((16 * F * nn S.x S.y : Int) : R) * K = c * sumTo (fun x : Nat => P.ex (ε * S.s * x * x)) (16 * F)
      * P.ex (ε * (S.s - eb * nb * nb)))
    (hcan : ∀ z : R, ((256 * ff S.x S.y * ff S.x S.y : Int) : R) * z = 0 → z = 0) :
    ((nn S.x S.y * nn S.x S.y : Int) : R) * (K * K) =
      P.ex (-((4 * F : Nat) * S.b)) * ((sgn (S.m * ff S.x S.y / 4) : Int) : R)
        * (((gg S.x S.y : Int) : R) + ((ff S.x S.y : Int) : R) * P.I) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
  obtain ⟨W, hW⟩ := phase_int ε F (ff S.x S.y) S.s eb (nn S.x S.y) nb S.m S.b a c' hεε hfF S.lemmaM1 hE hN S.e_mod4
    S.n_mod4 S.f_mod4
  have hex : P.ex (2 * ε * (S.s - eb * nb * nb)) = P.ex (-((4 * F : Nat) * S.b)) * ((sgn (S.m * ff S.x S.y / 4) : Int) : R) := by
    have hmf4 : S.m * ff S.x S.y = 4 * (S.m * ff S.x S.y / 4) := by
      obtain ⟨u, hu⟩ : ∃ u, ff S.x S.y = 4 * u := ⟨ff S.x S.y / 4, by have := S.f_mod4; omega⟩
      rw [hu]
      have : S.m * (4 * u) = 4 * (S.m * u) := by grind
      rw [this]; omega
    have hd : (4 * ((4 * F : Nat) : Int)) ∣ 2 * ε * (S.s - eb * nb * nb) - (-(2 * F * (2 * S.b + S.m * ff S.x S.y))) :=
      ⟨W, by push_cast; grind⟩
    rw [P.congr hd]
    have e2 : -(2 * (F : Int) * (2 * S.b + S.m * ff S.x S.y)) =
        -(((4 * F : Nat) : Int) * S.b) + 2 * ((4 * F : Nat) : Int) * (-(S.m * ff S.x S.y / 4)) := by
      have := e2_aux (F : Int) S.b _ _ hmf4
      push_cast; exact this
    rw [e2, P.add, P.ex_sgn, sgn_neg]
  have hsq : P.ex (ε * (S.s - eb * nb * nb)) * P.ex (ε * (S.s - eb * nb * nb)) = P.ex (2 * ε * (S.s - eb * nb * nb)) := by
    rw [← P.add]; congr 1; grind
  have hchi := chi4_eps hε S.e_mod4
  rw [hchi] at hBEW
  have hcore := K_core (R := R) (nn S.x S.y) (ff S.x S.y) (gg S.x S.y) S.b S.s ε F P.I w sx c K _ _ P.sq hεε hfF S.e_eq hw hsx hc
    hBEW hK
  rw [← hex, ← hsq]
  exact eq_of_sub_zero' (hcan _ hcore)


/-- Lemma M′ (2), `Mw = -w̄`, in the ring: with `16 n² w = b + i`, `16 n² w̄ = b - i`, and `Mw` the image of `w` under
`M = (n²e, -(2be+mf)/16; 16n²f, n²e)`, that is `16 (c w + a)\, Mw = 16 a w - (2be + mf)` with `a = n²e`, `c = 16 n² f`, `Mw = -w̄`.
`n²` is not a zero divisor, so neither is `c w + a = g + f i`, whose norm is `n²`. -/
theorem mobius_R (nR fR gR bR eR mR I w wb Mw : R) (hI : I * I = -1)
    (hw : 16 * nR * nR * w = bR + I) (hwb : 16 * nR * nR * wb = bR - I)
    (he : gR - fR * bR = nR * nR * eR) (hm : bR * bR + 1 = nR * nR * mR) (hN : gR * gR + fR * fR = nR * nR)
    (hM : 16 * ((16 * nR * nR * fR) * w + nR * nR * eR) * Mw = 16 * (nR * nR * eR) * w - (2 * bR * eR + mR * fR))
    (hcan : ∀ z : R, (16 * nR * nR) * z = 0 → z = 0) : Mw = -wb := by
  have hPi : (16 * nR * nR * fR) * w + nR * nR * eR = gR + fR * I := by
    have h1 : fR * (16 * nR * nR * w) = fR * (bR + I) := by rw [hw]
    clear hM hcan hwb hm hN
    grind
  rw [hPi] at hM
  have hY : 16 * (gR + fR * I) * (-wb) = 16 * (nR * nR * eR) * w - (2 * bR * eR + mR * fR) := by
    have hz : (16 * nR * nR) * (16 * (gR + fR * I) * (-wb) - (16 * (nR * nR * eR) * w - (2 * bR * eR + mR * fR))) = 0 := by
      have h1 : (gR + fR * I) * (16 * nR * nR * wb) = (gR + fR * I) * (bR - I) := by rw [hwb]
      have h2 : (nR * nR * eR) * (16 * nR * nR * w) = (nR * nR * eR) * (bR + I) := by rw [hw]
      have e1 : (16 * nR * nR) * (16 * (gR + fR * I) * (-wb)) = -16 * ((gR + fR * I) * (16 * nR * nR * wb)) := by
        clear hM hcan hw hwb hPi hm hN he hI h1 h2; grind
      have e2 : (16 * nR * nR) * (16 * (nR * nR * eR) * w - (2 * bR * eR + mR * fR))
          = 16 * ((nR * nR * eR) * (16 * nR * nR * w)) - 16 * (nR * nR) * (2 * bR * eR + mR * fR) := by
        clear hM hcan hw hwb hPi hm hN he hI h1 h2; grind
      have e3 : -16 * ((gR + fR * I) * (bR - I)) - (16 * ((nR * nR * eR) * (bR + I)) - 16 * (nR * nR) * (2 * bR * eR + mR * fR)) = 0 := by
        clear hM hcan hw hwb hPi hN h1 h2 e1 e2; grind
      have e4 : (16 * nR * nR) * (16 * (gR + fR * I) * (-wb) - (16 * (nR * nR * eR) * w - (2 * bR * eR + mR * fR)))
          = (16 * nR * nR) * (16 * (gR + fR * I) * (-wb)) - (16 * nR * nR) * (16 * (nR * nR * eR) * w - (2 * bR * eR + mR * fR)) := by
        clear hM hcan hw hwb hPi hm hN he hI h1 h2 e1 e2 e3; grind
      rw [e4, e1, e2, h1, h2]
      exact e3
    exact eq_of_sub_zero' (hcan _ hz)
  have h3 : 16 * (gR + fR * I) * (Mw + wb) = 0 := by
    clear hcan hw hwb hPi hm hN he
    grind
  have h4 : (16 * nR * nR) * (Mw + wb) = 0 := by
    have : (gR - fR * I) * (16 * (gR + fR * I) * (Mw + wb)) = 0 := by rw [h3]; grind
    clear hcan hw hwb hPi hm he hM hY h3
    grind
  have := hcan _ h4
  clear hcan hw hwb hPi hm hN he hM hY h3 h4
  grind

/-- `mobius_R` at a `Setting`: `a = n²e`, `c = 16 n² f`, `e = s` -/
theorem mobius (S : Setting) (I w wb Mw : R) (hI : I * I = -1)
    (hw : ((16 * nn S.x S.y * nn S.x S.y : Int) : R) * w = (S.b : R) + I)
    (hwb : ((16 * nn S.x S.y * nn S.x S.y : Int) : R) * wb = (S.b : R) - I)
    (hM : 16 * (((16 * nn S.x S.y * nn S.x S.y * ff S.x S.y : Int) : R) * w + ((nn S.x S.y * nn S.x S.y * S.s : Int) : R)) * Mw
      = 16 * ((nn S.x S.y * nn S.x S.y * S.s : Int) : R) * w - (((2 * S.b * S.s + S.m * ff S.x S.y : Int)) : R))
    (hcan : ∀ z : R, ((16 * nn S.x S.y * nn S.x S.y : Int) : R) * z = 0 → z = 0) : Mw = -wb := by
  have he' := cast_eq (R := R) S.e_eq
  have hm' := cast_eq (R := R) S.hm
  have hN' := cast_eq (R := R) S.norm_sq
  exact mobius_R (nn S.x S.y : R) (ff S.x S.y : R) (gg S.x S.y : R) (S.b : R) (S.s : R) (S.m : R) I w wb Mw hI
    (by grind) (by grind)
    (by simp only [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul] at he'; exact he')
    (by simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_one] at hm'; exact hm')
    (by simp only [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_mul] at hN'; exact hN')
    (by grind) (fun z hz => hcan z (by grind))

/-! ## Theorem P′ -/

/-- Theorem P′, first identity: `conj S_φ(w) = K(w) G(φ̄) φ̄(-8f) S_φ(w)`. `Mw = -w̄` is Lemma M′ (2), whose integer form is
`mobius_cond`; `hconj` is `S_ψ(Mw) = conj S_ψ̄(w)` for every `ψ` (the `q`-expansion has coefficients `ψ(k)`); `hA` is Lemma A′
at `φ̄` and `τ = w`. -/
theorem thmP (conj : R → R) (hcc : ∀ z, conj (conj z) = z) (S : (Int → R) → R → R) (φ : Int → R)
    (w Mw K Gb ph : R) (hMw : Mw = -(conj w))
    (hconj : ∀ ψ : Int → R, S ψ (-(conj w)) = conj (S (fun k => conj (ψ k)) w))
    (hA : S (fun k => conj (φ k)) Mw = K * Gb * ph * S φ w) :
    conj (S φ w) = K * Gb * ph * S φ w := by
  have h := hconj (fun k => conj (φ k))
  have e : (fun k => conj (conj (φ k))) = φ := funext fun k => hcc (φ k)
  rw [e, ← hMw] at h
  rw [← h]; exact hA

/-! ## Corollary F′ -/

structure PrimeD (R : Type) where
  p : Int
  a : Nat
  pi : R
  pib : R
  sp : R

variable (conj : R → R)

def prodL {α : Type} (f : α → R) : List α → R
  | [] => 1
  | x :: l => f x * prodL f l

theorem prodL_mul {α : Type} (f g : α → R) (l : List α) : prodL (fun x => f x * g x) l = prodL f l * prodL g l := by
  induction l with
  | nil => unfold prodL; grind
  | cons x l ih => unfold prodL; rw [ih]; grind

theorem prodL_congr {α : Type} (f g : α → R) (l : List α) (h : ∀ x ∈ l, f x = g x) : prodL f l = prodL g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold prodL
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem prodL_conj {α : Type} (cj : R → R) (hmul : ∀ a b, cj (a * b) = cj a * cj b) (hone : cj 1 = 1) (f g : α → R)
    (l : List α) (h : ∀ x ∈ l, cj (f x) = g x) : cj (prodL f l) = prodL g l := by
  induction l with
  | nil => unfold prodL; exact hone
  | cons x l ih =>
    unfold prodL
    rw [hmul, h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- the factor of `κ²` at a prime: `√p π̄_p` at `a_p = 1`, `√p π_p` at `a_p = 3`, `p` at `a_p = 2` -/
def PP (d : PrimeD R) : R := if d.a = 1 then d.sp * d.pib else if d.a = 3 then d.sp * d.pi else (d.p : R)

/-- the factor of `G(φ)²` at a prime: `√p π_p`, `√p π̄_p`, `p` -/
def PPb (d : PrimeD R) : R := if d.a = 1 then d.sp * d.pi else if d.a = 3 then d.sp * d.pib else (d.p : R)

/-- `p^{(4 - a_p)/2}` as `√p^{4 - a_p}` -/
def QQ (d : PrimeD R) : R := d.sp ^ (4 - d.a)

def TT (d : PrimeD R) : R := d.pi ^ (4 - d.a)

structure PrimeOk (d : PrimeD R) (cj : R → R) : Prop where
  a_range : 1 ≤ d.a ∧ d.a ≤ 3
  pp : d.pi * d.pib = (d.p : R)
  spp : d.sp * d.sp = (d.p : R)
  cpi : cj d.pi = d.pib
  cpib : cj d.pib = d.pi
  csp : cj d.sp = d.sp
  cp : cj (d.p : R) = (d.p : R)

theorem V {d : PrimeD R} {cj : R → R} (h : PrimeOk d cj) : PP d * TT d = d.pi * d.pi * QQ d := by
  obtain ⟨⟨h1, h3⟩, hpp, hsp, -, -, -, -⟩ := h
  unfold PP TT QQ
  rcases (by omega : d.a = 1 ∨ d.a = 2 ∨ d.a = 3) with h | h | h <;> rw [h]
  · simp only [ite_true]
    show d.sp * d.pib * d.pi ^ 3 = d.pi * d.pi * d.sp ^ 3
    grind
  · simp only [show ¬ (2 = 1) from by decide, show ¬ (2 = 3) from by decide, ite_false]
    show (d.p : R) * d.pi ^ 2 = d.pi * d.pi * d.sp ^ 2
    grind
  · simp only [show ¬ (3 = 1) from by decide, ite_true, ite_false]
    show d.sp * d.pi * d.pi ^ 1 = d.pi * d.pi * d.sp ^ 1
    grind

theorem conj_PPb {d : PrimeD R} {cj : R → R} (hmul : ∀ a b, cj (a * b) = cj a * cj b) (h : PrimeOk d cj) :
    cj (PPb d) = PP d := by
  obtain ⟨⟨h1, h3⟩, hpp, hsp, hc1, hc2, hc3, hc4⟩ := h
  unfold PP PPb
  rcases (by omega : d.a = 1 ∨ d.a = 2 ∨ d.a = 3) with h | h | h <;> rw [h]
  · simp only [ite_true, hmul, hc1, hc3]
  · simp only [show ¬ (2 = 1) from by decide, show ¬ (2 = 3) from by decide, ite_false, hc4]
  · simp only [show ¬ (3 = 1) from by decide, ite_true, ite_false, hmul, hc2, hc3]


theorem mul_sub_zero' (a x y : R) (h : a * x = a * y) : a * (x - y) = 0 := by grind

theorem fin_alg (xi eps ex2 Q T AA S4 : R) (hxx : ex2 * xi = 1) (heps : eps * eps = 1)
    (h : xi * eps * (AA * T) = xi * eps * (ex2 * eps * Q * S4)) : S4 * Q = xi * eps * AA * T := by grind

/-- Corollary F′, in the cleared form `S⁴ ∏ p^{(4 - a_p)/2} = i^b (-1)^{mf/4} ε_φ |S|⁴ ∏ π_p^{4 - a_p}`: `hbar` is Theorem P′,
`hK2` is `K_sq` with `π̄_n² = (∏ π̄_p)²`, `hG2` and `hGb` are the evaluation of `G(φ)²` of Corollary F of `twist-phases.md`
and `G(φ̄) = φ(-1) conj G(φ)`, `hph` is `φ̄(-8f)² = φ(-1)`; `xi` is `i^b (-1)^{mf/4}`, the inverse of `ex2 = i^{-b} (-1)^{mf/4}` -/
theorem corF (cj : R → R) (hmul : ∀ a b, cj (a * b) = cj a * cj b) (hone : cj 1 = 1)
    (ds : List (PrimeD R)) (hds : ∀ d ∈ ds, PrimeOk d cj) (nR pin pinb : R)
    (hpin : prodL (fun d => d.pi) ds = pin) (hpinb : prodL (fun d => d.pib) ds = pinb) (hnorm : pin * pinb = nR)
    (hcan : ∀ z : R, (nR * nR) * z = 0 → z = 0)
    (K Gb Gp ph phim1 eps s0 A ex2 xi : R)
    (hK2 : nR * nR * (K * K) = ex2 * (pinb * pinb)) (hxx : ex2 * xi = 1)
    (hbar : cj s0 = K * Gb * ph * s0) (hA : A = s0 * cj s0)
    (hG2 : Gp * Gp = phim1 * eps * prodL PPb ds) (hGb : Gb = phim1 * cj Gp)
    (hph : ph * ph = phim1) (hpm : phim1 * phim1 = 1) (heps : eps * eps = 1)
    (hcpm : cj phim1 = phim1) (hceps : cj eps = eps) :
    s0 * s0 * s0 * s0 * prodL QQ ds = xi * eps * (A * A) * prodL TT ds := by
  have hPb : cj (prodL PPb ds) = prodL PP ds := prodL_conj cj hmul hone _ _ ds fun d hd => conj_PPb hmul (hds d hd)
  have hVprod : prodL PP ds * prodL TT ds = pin * pin * prodL QQ ds := by
    rw [← prodL_mul, prodL_congr _ (fun d => d.pi * d.pi * QQ d) ds (fun d hd => V (hds d hd)), prodL_mul,
      prodL_mul, hpin]
  have hGG : Gb * Gb = phim1 * eps * prodL PP ds := by
    have h1 : cj (Gp * Gp) = cj Gp * cj Gp := hmul _ _
    rw [hG2, hmul, hmul, hcpm, hceps, hPb] at h1
    rw [hGb]
    generalize cj Gp = X at *
    grind
  generalize prodL PP ds = P at *
  generalize prodL QQ ds = Q at *
  generalize prodL TT ds = T at *
  have hk2 : (K * Gb * ph) * (K * Gb * ph) = K * K * eps * P := by
    have : (K * Gb * ph) * (K * Gb * ph) = K * K * (Gb * Gb) * (ph * ph) := by grind
    rw [this, hGG, hph]
    grind
  have hAA : A * A = (K * Gb * ph) * (K * Gb * ph) * (s0 * s0 * s0 * s0) := by
    rw [hA, hbar]; grind
  rw [hk2] at hAA
  have h1 : nR * nR * (A * A * T) = nR * nR * (ex2 * eps * Q * (s0 * s0 * s0 * s0)) := by
    have e1 : nR * nR * (A * A * T) = (nR * nR * (K * K)) * eps * (P * T) * (s0 * s0 * s0 * s0) := by
      rw [hAA]; grind
    rw [e1, hK2, hVprod, ← hnorm, ← hpin, ← hpinb]
    grind
  have h2 : A * A * T = ex2 * eps * Q * (s0 * s0 * s0 * s0) := by
    have := hcan (A * A * T - ex2 * eps * Q * (s0 * s0 * s0 * s0)) (mul_sub_zero' _ _ _ h1)
    exact eq_of_sub_zero' this
  have h3 : xi * eps * (A * A * T) = xi * eps * (ex2 * eps * Q * (s0 * s0 * s0 * s0)) := by rw [h2]
  exact fin_alg xi eps ex2 Q T (A * A) (s0 * s0 * s0 * s0) hxx heps h3

end Ring

end ThetaLaws.Congruences.QuarticLines

#print axioms ThetaLaws.Congruences.QuarticLines.phase_int
#print axioms ThetaLaws.Congruences.QuarticLines.K_sq
#print axioms ThetaLaws.Congruences.QuarticLines.mobius
#print axioms ThetaLaws.Congruences.QuarticLines.thmP
#print axioms ThetaLaws.Congruences.QuarticLines.corF
