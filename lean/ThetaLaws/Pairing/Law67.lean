/-!
# Law (67): the algebra around Cassels's pairing

`proofs/two-adic.md`, Section 8. `K = ℚ(√−7)`, `z = z₇` with `z² = z − 2`, `s = √−7 = 2z − 1`, and `M = K(σ)`,
`σ² = s`. For `p ≡ 1 (mod 4)` split in `K`, `𝔭 = (λ)` with `λ ≡ 1 (mod 4)`, `u = 1`, `k = 1`:

  `W(p) ≡ 4 (mod 8) ⟺ (√−7/𝔭)₄ = −(z₇/𝔭)`.

Formalized here:

* the constants of `cassels7.py` and the point of the reciprocity step (`e2_eq`, `e3_eq`, `zbar4`, `point_on_H1`,
  `point_on_H3`, `L1_at_point`, `L3_at_point`, `L1L3_at_point`, `beta'_eq`), as identities in any commutative ring
  with `z² = z − 2`, `σ² = 2z − 1`;
* `norm_gamma`: `N_{M/ℚ}(γ) = 2⁶3⁴`;
* `quartic_step`: `(σ/𝔓) ≡ (s/𝔭)₄ (mod p)`;
* `pairing_eq`: Cassels's formula and reciprocity, with the local identity `A_v = R_v`, give
  `⟨Λ, Λ'⟩ = (s/𝔭)₄ (z/𝔭)`;
* `sha67_iff`: `W ≡ 4 (mod 8) ⟺ ⟨Λ, Λ'⟩ = −1`;
* `law67`.

**Not formalized**: the local identity `A_v = R_v` at the two places over 2, which `cassels7.py` checks at 17,672 and
48,072 classes of `β` split to `2^10`, and the points of `D_Λ, D_Λ'` over `ℚ₂`. They enter `law67` as the hypothesis
`LocalIdentity67`. A Lean check like `Check82.lean` needs two new local models (`M_w` is ramified over `ℚ₂` at `z₇`,
where `s ≡ 3 (mod 8)`, and unramified at `z̄₇`, where `s ≡ 5 (mod 8)`), a finite criterion for `(γσ, β)_w` in each,
and a design of points of `D_Λ(ℚ₂)` over a 2-adic `z` that fixes `v₂(L₁L₃)` at a bounded depth.
-/

namespace ThetaLaws.Pairing

/-! ## Identities in `ℤ[z, σ]` -/

/-- a commutative ring with `z² = z − 2` and `σ² = 2z − 1`, such as `𝒪_M` or its completions -/
structure Ring67 where
  R : Type
  [ring : Lean.Grind.CommRing R]
  z : R
  sigma : R
  hz : z * z = z - 2
  hs : sigma * sigma = 2 * z - 1

attribute [instance] Ring67.ring

namespace Ring67

variable (Q : Ring67)

def s : Q.R := 2 * Q.z - 1
def zb : Q.R := 1 - Q.z
def e2 : Q.R := -(Q.s * Q.z ^ 4)
def e3 : Q.R := Q.s * Q.zb ^ 4
def gamma : Q.R := 4 * Q.zb + Q.z ^ 3 + Q.sigma * Q.z ^ 4

theorem z_pow4 : Q.z ^ 4 = 2 - 3 * Q.z := by
  have := Q.hz
  have e : Q.z ^ 4 = (Q.z * Q.z) * (Q.z * Q.z) := by grind
  rw [e, this]; grind

/-- `e₂ = −s z⁴ = −10 − z`, as in `cassels7.py` -/
theorem e2_eq : Q.e2 = -10 - Q.z := by
  have := Q.hz; have h4 := Q.z_pow4
  simp only [e2, s]; rw [h4]; grind

/-- `e₃ = s z̄⁴ = −11 + z`, as in `cassels7.py` -/
theorem e3_eq : Q.e3 = -11 + Q.z := by
  have := Q.hz
  have h4 : Q.zb ^ 4 = 3 * Q.z - 1 := by
    have e : Q.zb ^ 4 = (Q.zb * Q.zb) * (Q.zb * Q.zb) := by grind
    rw [e]; simp only [zb]; grind
  simp only [e3, s]; rw [h4]; grind

/-- `z⁴ + z̄⁴ = 1` -/
theorem zbar4 : Q.z ^ 4 + Q.zb ^ 4 = 1 := by
  have := Q.hz
  have e : Q.z ^ 4 + Q.zb ^ 4 = (Q.z * Q.z) * (Q.z * Q.z) + (Q.zb * Q.zb) * (Q.zb * Q.zb) := by grind
  rw [e]; simp only [zb]; grind

variable (lam b0 b1 : Q.R)

/-- `(z̄²σ, σ, 0, 1)` is on `H₁: λz₂² − z₃² = λst²` -/
theorem point_on_H1 : lam * (Q.sigma * Q.sigma) - 0 * 0 = lam * Q.s * (1 * 1) := by
  have := Q.hs; simp only [s]; grind

/-- and on `H₃: z₁² − z₂² = e₂t²` -/
theorem point_on_H3 :
    (Q.zb ^ 2 * Q.sigma) * (Q.zb ^ 2 * Q.sigma) - Q.sigma * Q.sigma = Q.e2 * (1 * 1) := by
  have := Q.hz; have := Q.hs; have h := Q.zbar4
  simp only [e2, s]; grind

/-- `L₁ = β₀z₂ − z₃ − sβ₁t = σβ'` there, `β' = β₀ − β₁σ` -/
theorem L1_at_point : b0 * Q.sigma - 0 - Q.s * b1 * 1 = Q.sigma * (b0 - b1 * Q.sigma) := by
  have := Q.hs; simp only [s]; grind

/-- `L₃ = 2z z₁ + z³z₂ + s z⁴ t = σγ` there -/
theorem L3_at_point : 2 * Q.z * (Q.zb ^ 2 * Q.sigma) + Q.z ^ 3 * Q.sigma + Q.s * Q.z ^ 4 * 1 = Q.sigma * Q.gamma := by
  have := Q.hz; have := Q.hs
  simp only [gamma, zb, s]; grind

/-- `L₁L₃ = sβ'γ` -/
theorem L1L3_at_point :
    (b0 * Q.sigma - 0 - Q.s * b1 * 1) * (2 * Q.z * (Q.zb ^ 2 * Q.sigma) + Q.z ^ 3 * Q.sigma + Q.s * Q.z ^ 4 * 1) =
      Q.s * (b0 - b1 * Q.sigma) * Q.gamma := by
  rw [L1_at_point, L3_at_point]
  have := Q.hs; simp only [s]; grind

/-- `β' = 2β₀ − β`, so `β' ≡ 2β₀` mod `𝔓 = (β)` -/
theorem beta'_eq : b0 - b1 * Q.sigma = 2 * b0 - (b0 + b1 * Q.sigma) := by grind

end Ring67

/-! ## `N(γ)` -/

/-- `a + bz` in `ℤ[z]`, `z² = z − 2` -/
def mulZ (x y : Int × Int) : Int × Int := (x.1 * y.1 - 2 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

/-- `N_{K/ℚ}(a + bz) = a² + ab + 2b²` -/
def normZ (x : Int × Int) : Int := x.1 * x.1 + x.1 * x.2 + 2 * (x.2 * x.2)

/-- `N_{M/K}(γ) = (4z̄ + z³)² − s z⁸` for `γ = (4z̄ + z³) + σ z⁴` -/
def normGammaMK : Int × Int :=
  let zb : Int × Int := (1, -1)
  let z : Int × Int := (0, 1)
  let z3 := mulZ z (mulZ z z)
  let z4 := mulZ z z3
  let a := (4 * zb.1 + z3.1, 4 * zb.2 + z3.2)
  let a2 := mulZ a a
  let sz8 := mulZ (-1, 2) (mulZ z4 z4)
  (a2.1 - sz8.1, a2.2 - sz8.2)

/-- `N_{M/ℚ}(γ) = 2⁶3⁴`, so `γ` has even valuation over 3 -/
theorem norm_gamma : normZ normGammaMK = 2 ^ 6 * 3 ^ 4 := by decide

/-! ## The quartic symbol -/

/-- `σ ≡ r (mod 𝔓)` with `r² ≡ s`, so `(σ/𝔓) ≡ r^((p−1)/2) = s^((p−1)/4)`, which is `(s/𝔭)₄` -/
theorem quartic_step (p : Nat) (r s : Int) (hp : p % 4 = 1) (hr : (p : Int) ∣ r ^ 2 - s) :
    (p : Int) ∣ r ^ ((p - 1) / 2) - s ^ ((p - 1) / 4) := by
  have e : (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega
  rw [e, Int.pow_mul]
  induction ((p - 1) / 4) with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := hr
    exact ⟨r ^ 2 * c + s ^ n * d, by rw [Int.pow_succ, Int.pow_succ]; grind⟩

/-! ## The pairing -/

/-- the signs of Section 8 at one prime, each `±1` -/
structure Signs67 where
  /-- `⟨Λ, Λ'⟩` -/
  pairing : Int
  /-- `A_v` at `z₇, z̄₇, 𝔭`, and `R_v` at `z₇, z̄₇` -/
  Az : Int
  Azb : Int
  Ap : Int
  Rz : Int
  Rzb : Int
  /-- `(2β₀/𝔭)`, `(γ/𝔓)`, `(σ/𝔓)`, `(z/𝔭)`, `(s/𝔭)₄` -/
  twoB0 : Int
  gam : Int
  sig : Int
  zsym : Int
  quart : Int
  pm : ∀ v ∈ [pairing, Az, Azb, Ap, Rz, Rzb, twoB0, gam, sig, zsym, quart], v = 1 ∨ v = -1

/-- **Cassels's formula**: Cassels, J. reine angew. Math. 494 (1998), Section 7, as stated by Wang
([arXiv:1511.03810](https://arxiv.org/abs/1511.03810)), Section 2.2 and Lemma 2, and over a number field by Fisher
([arXiv:2208.14977](https://arxiv.org/abs/2208.14977)), Section 1. With `d'₂ = 1` and `λ` a square at `s`, only
`L₁L₃` and the places over `2λ` count: `⟨Λ, Λ'⟩ = A_{z₇} A_{z̄₇} A_𝔭`. -/
structure CasselsFormula67 (S : Signs67) : Prop where
  formula : S.pairing = S.Az * S.Azb * S.Ap

/-- **Reciprocity** (two-adic.md, Section 8, *Reciprocity*): at `𝔭`, the point `(z̄²σ, σ, 0, 1)` gives `L₁L₃ = sβ'γ`
(`Ring67.L1L3_at_point`), `β' ≡ 2β₀` and `s` a square mod `𝔭`, so `A_𝔭 = (2β₀/𝔭)(γ/𝔓)`, the tame symbol; `(s/𝔭)₄ =
(σ/𝔓)` (`quartic_step`); and Hilbert reciprocity in `K` for `(2β₀z₇, λ)`, `(−s, β₀)` and in `M` for `(γσ, β)` gives
`(2β₀z₇/𝔭)(γσ/𝔓) = R_{z₇} R_{z̄₇}`, with the residue symbols multiplicative. -/
structure Reciprocity67 (S : Signs67) : Prop where
  atP : S.Ap = S.twoB0 * S.gam
  quartic : S.quart = S.sig
  atTwo : S.Rz * S.Rzb = (S.twoB0 * S.zsym) * (S.gam * S.sig)

/-- **The local identity** `A_v = R_v` at both places over 2, checked by `cassels7.py` at every class of
`β ∈ 𝒪_w*` with `λ ≡ 1 (mod 4)`; not formalized -/
structure LocalIdentity67 (S : Signs67) : Prop where
  atZ : S.Az = S.Rz
  atZb : S.Azb = S.Rzb

/-- `⟨Λ, Λ'⟩ = (s/𝔭)₄ (z/𝔭)`. Formalized with the hypotheses `CasselsFormula67`, `Reciprocity67` and
`LocalIdentity67`. -/
theorem pairing_eq (S : Signs67) (C : CasselsFormula67 S) (R : Reciprocity67 S) (I : LocalIdentity67 S) :
    S.pairing = S.quart * S.zsym := by
  have h := S.pm
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4, -⟩ := h
  rw [C.formula, I.atZ, I.atZb, R.atP, R.quartic]
  have e : S.Rz * S.Rzb * (S.twoB0 * S.gam) = (S.twoB0 * S.zsym) * (S.gam * S.sig) * (S.twoB0 * S.gam) := by
    rw [R.atTwo]
  rw [e]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    simp [h1, h2, h3, h4]

/-! ## Ш -/

/-- the inputs of the Ш step of Section 8 -/
structure Sha67 (S : Signs67) where
  /-- the rank of `E_λ(K)` and `v₂|Ш|` -/
  r : Nat
  shaLen : Nat
  /-- `W(p) = V₁(𝔭)` -/
  W : Int
  /-- **Cassels**: the Cassels–Tate pairing on `Sel₂ = ⟨T₁, T₂⟩ ⊕ ⟨Λ, Λ'⟩` (`ρ = 1`, Lemma 8 and oneprime7.py) is
  alternating with kernel the image of `Sel₄`. Where `⟨Λ, Λ'⟩ = −1` the kernel is the 2-torsion: `r = 0` and
  `Ш[2^∞] = Ш[2]`, of order 4. -/
  kernel_neg : S.pairing = -1 → r = 0 ∧ shaLen = 2
  /-- otherwise `L = 0`, or `Ш[2] ⊂ 2Ш` and `v₂|Ш| ≥ 4` (Lemma 5) -/
  kernel_pos : S.pairing = 1 → W = 0 ∨ 4 ≤ shaLen
  /-- **Burungale–Tian**, Theorem 1.1 ([arXiv:2506.03465](https://arxiv.org/abs/2506.03465)): `r = 0 ⟹ L ≠ 0` -/
  bt : r = 0 → W ≠ 0
  /-- **(123)** with `k = 1`, `f₁ = 0`, from **Burungale–Flach**, Corollary 1
  ([arXiv:2206.09874](https://arxiv.org/abs/2206.09874)): `v₂(W) = 1 + v₂|Ш|/2` where `L ≠ 0` -/
  bsd : W ≠ 0 → ∃ m : Int, m % 2 = 1 ∧ W = 2 ^ (1 + shaLen / 2) * m

/-- **The Ш step**: `W ≡ 4 (mod 8) ⟺ ⟨Λ, Λ'⟩ = −1`. Formalized with the hypotheses of `Sha67`. -/
theorem sha67_iff (S : Signs67) (H : Sha67 S) : H.W % 8 = 4 ↔ S.pairing = -1 := by
  have h := S.pm
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rcases h.1 with hp | hp
  · rw [hp]
    simp only [show ¬((1 : Int) = -1) by decide, iff_false]
    rcases H.kernel_pos hp with hw | hs
    · rw [hw]; decide
    · intro h4
      have hw : H.W ≠ 0 := by intro e; rw [e] at h4; exact absurd h4 (by decide)
      obtain ⟨m, -, hm⟩ := H.bsd hw
      have e : 1 + H.shaLen / 2 = 3 + (H.shaLen / 2 - 2) := by omega
      rw [hm, e, Int.pow_add] at h4
      have : (2 : Int) ^ 3 * 2 ^ (H.shaLen / 2 - 2) * m = 8 * (2 ^ (H.shaLen / 2 - 2) * m) := by grind
      rw [this] at h4; omega
  · rw [hp]
    simp only [iff_true]
    obtain ⟨h0, h2⟩ := H.kernel_neg hp
    obtain ⟨m, hm, e⟩ := H.bsd (H.bt h0)
    rw [e, h2]; show (4 * m) % 8 = 4; omega

/-- **Law (67)**: `W(p) ≡ 4 (mod 8) ⟺ (√−7/𝔭)₄ = −(z₇/𝔭)`. Formalized with the hypotheses `Sha67` (Cassels, Lemmas 5
and 8, Burungale–Tian, Burungale–Flach), `CasselsFormula67`, `Reciprocity67`, and `LocalIdentity67`, which stands for
the finite check of `cassels7.py` and is not formalized. -/
theorem law67 (S : Signs67) (H : Sha67 S) (C : CasselsFormula67 S) (R : Reciprocity67 S) (I : LocalIdentity67 S) :
    H.W % 8 = 4 ↔ S.quart = -S.zsym := by
  rw [sha67_iff S H, pairing_eq S C R I]
  have h := S.pm
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, h4, h5⟩ := h
  rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> simp [h4, h5]

end ThetaLaws.Pairing
