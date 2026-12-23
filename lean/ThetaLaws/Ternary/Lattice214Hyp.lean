import ThetaLaws.Ternary.Lattice214

/-!
# Law (214), the lattice step: `hprime` and `Huni` of `Lattice214.lean` are theorems

`docs/inert-2.md`, "Hopkins's sum", the first bullet under (214). Core Lean, no Mathlib. `Lattice214.lattice_step` takes two
hypotheses: `hprime`, an element of `𝒪_K = ℤ[ω]` (`ω² = ω - c₀`) of norm `p` is prime, and `Huni`, the dual of `Λ_Q` lies in `Λ_Q`.
Both are proved here, for every `c₀` (so `d = 4c₀ - 1 = 11` is the case `c₀ = 3`) and every `p`.

* `hprime_of_prime`: for `p` prime and `δ = a + bω` of norm `p`, `δ ∣ x y` gives `δ ∣ x` or `δ ∣ y`. Class number 1 and the
  Euclidean algorithm are not used: `φ(z) = a z_y - b z_x` is the `ω`-coordinate of `z δ̄`, `p ∤ b`, `φ(x) φ(y) = -b φ(xy) + p x_y y_y`
  (`phi_mul`), and `p ∣ φ(z)` gives `δ ∣ z` (`dvd_of_phi`). Euclid's lemma for `p` is `euclid`.
* `huni`: for every `Q = [a, b, c]` with `p = 4ac - b² ≠ 0` and every `π₁ = A + ω` (`π₁.y = 1`): if `q = (u + vω)` pairs into
  `p² 𝒪_K` with every vector of `Λ_Q` (scaled by `p`), then `y = adj(M) v / p` and `x_j = (u_j - A v_j)/p` are integers with
  `q = p x + π₁ M y`. The primality of `p` is not used.
* `lattice_step_free`, `iso_iff_rep_free`: `lattice_step` and `iso_iff_rep` of `Lattice214.lean` without the two hypotheses, for
  `p` prime and `π₁ = A + ω` with `π₁ π̄₁ = k p`.
* `lattice47`, `lattice47_holds`: at `d = 11`, `p = 47`, `Q₀ = [1, 1, 12]`, `π₁ = -27 + ω`: the equivalence with no hypotheses, and
  both sides hold (`u, v` of `Lattice214.gram47`).
* Mutants: `mutant_hprime`, at the norm 9 at `c₀ = 3`, `δ = 3` divides `ω ω̄ = 3` but neither factor; `mutant_huni`, `π₁ = 47`
  (`π₁.y = 0`) at `Q₀`: `q = (1, 24)` pairs into `47² 𝒪_K` with the lattice and is not in it.

## Not formalized

The vanishing of an odd theta characteristic and Igusa's `χ₁₀` of (214); that `Λ_Q` is the lattice of the page's `τ M_Q ℤ²`
with `π₁ = (-t + √-d)/2` and `t² ≡ -d (mod 4p)` is the setting of `Lattice214.lean`, not rederived.
-/

namespace ThetaLaws.Ternary.Lattice214Hyp

open ThetaLaws.Ternary.Lattice214 ThetaLaws.Ternary.Lattice214.Oc

variable {c0 : Int}

theorem euclid (p : Int) (hpp : ∀ d : Nat, d ∣ p.natAbs → d = 1 ∨ d = p.natAbs) (A B : Int) (h : p ∣ A * B) :
    p ∣ A ∨ p ∣ B := by
  by_cases hA : p ∣ A
  · exact Or.inl hA
  · right
    have h1 : p.natAbs ∣ A.natAbs * B.natAbs := by rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr h
    have hc : Nat.Coprime p.natAbs A.natAbs := by
      unfold Nat.Coprime
      rcases hpp _ (Nat.gcd_dvd_left _ _) with h0 | h0
      · exact h0
      · exfalso; apply hA; apply Int.natAbs_dvd_natAbs.mp; rw [← h0]; exact Nat.gcd_dvd_right _ _
    exact Int.natAbs_dvd_natAbs.mp (hc.dvd_of_dvd_mul_left h1)

/-- `φ(z) = a z_y - b z_x` for `δ = a + bω`: the `ω`-coordinate of `z δ̄` -/
def phi (δ z : Oc c0) : Int := δ.x * z.y - δ.y * z.x

theorem zcj_x (δ z : Oc c0) : (z * cj δ).x = z.x * (δ.x + δ.y) + c0 * δ.y * z.y := by
  simp [cj]; grind

theorem zcj_y (δ z : Oc c0) : (z * cj δ).y = phi δ z := by
  simp [cj, phi]; grind

theorem norm_of (δ : Oc c0) (p : Int) (hδ : δ * cj δ = ((p : Int) : Oc c0)) :
    δ.x * δ.x + δ.x * δ.y + c0 * (δ.y * δ.y) = p := by
  have := congrArg Oc.x hδ
  rw [mul_cj_self] at this
  simpa using this

theorem phi_mul (δ x y : Oc c0) (p : Int) (hN : δ.x * δ.x + δ.x * δ.y + c0 * (δ.y * δ.y) = p) :
    phi δ x * phi δ y = -δ.y * phi δ (x * y) + p * x.y * y.y := by
  unfold phi
  simp only [Oc.mul_x, Oc.mul_y]
  rw [← hN]; grind

/-- `p ∣ φ(z)` gives `δ ∣ z`, when `p ∤ b` -/
theorem dvd_of_phi (δ z : Oc c0) (p : Int) (hp0 : p ≠ 0) (hN : δ.x * δ.x + δ.x * δ.y + c0 * (δ.y * δ.y) = p)
    (hb : ¬ p ∣ δ.y) (hpp : ∀ d : Nat, d ∣ p.natAbs → d = 1 ∨ d = p.natAbs) (h : p ∣ phi δ z) :
    ∃ q : Oc c0, q * δ = z := by
  obtain ⟨k2, hk2⟩ := h
  have hfirst : p ∣ δ.y * (z.x * (δ.x + δ.y) + c0 * δ.y * z.y) := by
    refine ⟨z.y - (δ.x + δ.y) * k2, ?_⟩
    unfold phi at hk2
    rw [← hN]; grind
  obtain ⟨k1, hk1⟩ : p ∣ z.x * (δ.x + δ.y) + c0 * δ.y * z.y := by
    rcases euclid p hpp _ _ hfirst with h | h
    · exact absurd h hb
    · exact h
  refine ⟨⟨k1, k2⟩, ?_⟩
  unfold phi at hk2
  apply Oc.ext
  · simp only [Oc.mul_x]
    apply Int.eq_of_mul_eq_mul_left hp0
    rw [← hN] at *
    grind
  · simp only [Oc.mul_y]
    apply Int.eq_of_mul_eq_mul_left hp0
    rw [← hN] at *
    grind

/-- an element of norm `p`, `p` prime, is prime in `ℤ[ω]` (any `c₀`): `ℤ[ω]/(δ) = 𝔽_p` -/
theorem hprime_of_prime (p : Int) (hp2 : 2 ≤ p) (hpp : ∀ d : Nat, d ∣ p.natAbs → d = 1 ∨ d = p.natAbs) :
    ∀ δ : Oc c0, δ * cj δ = ((p : Int) : Oc c0) → ∀ x y : Oc c0, (∃ q, q * δ = x * y) →
      (∃ q, q * δ = x) ∨ (∃ q, q * δ = y) := by
  intro δ hδ x y ⟨q, hq⟩
  have hp0 : p ≠ 0 := by omega
  have hN := norm_of δ p hδ
  have hb : ¬ p ∣ δ.y := by
    intro ⟨m, hm⟩
    have h1 : p ∣ δ.x * δ.x := ⟨1 - δ.x * m - c0 * (p * (m * m)), by
      have h := hN
      rw [hm] at h
      grind⟩
    have hx : p ∣ δ.x := by rcases euclid p hpp _ _ h1 with h | h <;> exact h
    obtain ⟨n, hn⟩ := hx
    have h2 : p * 1 = p * (p * (n * n) + p * (n * m) + c0 * (p * (m * m))) := by
      have h := hN
      rw [hm, hn] at h
      grind
    have h3 : p ∣ 1 := ⟨n * n + n * m + c0 * (m * m), by have := Int.eq_of_mul_eq_mul_left hp0 h2; grind⟩
    have := Int.eq_one_of_dvd_one (by omega) h3
    omega
  have hz : phi δ (x * y) = p * q.y := by
    have e1 : phi δ (q * δ) = (q * δ * cj δ).y := (zcj_y δ (q * δ)).symm
    have e2 : (q * δ * cj δ).y = p * q.y := by
      rw [Lean.Grind.Semiring.mul_assoc, hδ]; simp [Oc.mul_y]; grind
    rw [← hq, e1, e2]
  have hd : p ∣ phi δ x * phi δ y := ⟨-δ.y * q.y + x.y * y.y, by rw [phi_mul δ x y p hN, hz]; grind⟩
  rcases euclid p hpp _ _ hd with h | h
  · exact Or.inl (dvd_of_phi δ x p hp0 hN hb hpp h)
  · exact Or.inr (dvd_of_phi δ y p hp0 hN hb hpp h)


/-- **`Huni`**: the dual of `Λ_Q` lies in `Λ_Q`, for every `Q = [a, b, c]` with `p = 4ac - b² ≠ 0` and every `π₁ = A + ω`.
Given `q`, take `y = adj(M) v / p` and `x_j = (u_j - A v_j)/p`, where `q_j = u_j + v_j ω`. -/
theorem huni (a b c p : Int) (hp : p = 4 * a * c - b * b) (hp0 : p ≠ 0) (π1 : Oc c0) (hπ : π1.y = 1) :
    ∀ q : V c0, (∀ x y : Int × Int, ∃ r : Oc c0,
      ((p * p : Int) : Oc c0) * r = hermM a b c q (mu p a b c π1 x y)) → ∃ x y, q = mu p a b c π1 x y := by
  intro q hprem
  obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩ := q
  obtain ⟨A, yy⟩ := π1
  simp only at hπ
  subst hπ
  obtain ⟨r1, hr1⟩ := hprem (1, 0) (0, 0)
  obtain ⟨r2, hr2⟩ := hprem (0, 1) (0, 0)
  obtain ⟨r3, hr3⟩ := hprem (0, 0) (1, 0)
  obtain ⟨r4, hr4⟩ := hprem (0, 0) (0, 1)
  have h1y := congrArg Oc.y hr1
  have h2y := congrArg Oc.y hr2
  have h3y := congrArg Oc.y hr3
  have h4y := congrArg Oc.y hr4
  simp [hermM, mu, My, Oc.cj] at h1y h2y h3y h4y
  have k1 : 2 * c * v1 - b * v2 = p * r1.y := by
    apply Int.eq_of_mul_eq_mul_left hp0; grind
  have k2 : -b * v1 + 2 * a * v2 = p * r2.y := by
    apply Int.eq_of_mul_eq_mul_left hp0; grind
  have k3 : A * v1 - u1 = p * r3.y := by
    apply Int.eq_of_mul_eq_mul_left hp0; grind
  have k4 : A * v2 - u2 = p * r4.y := by
    apply Int.eq_of_mul_eq_mul_left hp0; grind
  refine ⟨(-r3.y, -r4.y), (r1.y, r2.y), ?_⟩
  have m1 : 2 * a * r1.y + b * r2.y = v1 := by
    apply Int.eq_of_mul_eq_mul_left hp0; grind
  have m2 : b * r1.y + 2 * c * r2.y = v2 := by
    apply Int.eq_of_mul_eq_mul_left hp0; grind
  simp only [mu, My, Prod.mk.injEq]
  constructor <;> apply Oc.ext <;> simp [m1, m2] <;> grind


/-! ## The lattice step with no hypotheses on `hprime` and `Huni` -/

/-- **(214), the lattice step**, for every `c₀`, every prime `p = 4ac - b²` and every `π₁ = A + ω` with `π₁ π̄₁ = k p`: `u, v`
exist exactly when `Λ_Q ≅ 𝒪_K²`. -/
theorem lattice_step_free {p a b c k : Int} (π1 : Oc c0) (hp : p = 4 * a * c - b * b)
    (hk : π1 * cj π1 = ((k * p : Int) : Oc c0)) (hπ : π1.y = 1) (hp2 : 2 ≤ p)
    (hpp : ∀ d : Nat, d ∣ p.natAbs → d = 1 ∨ d = p.natAbs) :
    (∃ u v : V c0, Gram c0 a b c u v) ↔ IsoLat c0 p a b c π1 :=
  lattice_step π1 hp hk (hprime_of_prime p hp2 hpp) (huni a b c p hp (by omega) π1 hπ)

/-- `Λ_{Q₀} ≅ 𝒪_K²` exactly when `p = X² + dY²`, at `Q₀ = [1, 1, (p+1)/4]`, `d = 4c₀ - 1 ≥ 11`, `p ≡ 3 (mod 4)` prime -/
theorem iso_iff_rep_free {p k : Int} (hc : 3 ≤ c0) (hp4 : p % 4 = 3) (π1 : Oc c0)
    (hk : π1 * cj π1 = ((k * p : Int) : Oc c0)) (hπ : π1.y = 1) (hp2 : 2 ≤ p)
    (hpp : ∀ d : Nat, d ∣ p.natAbs → d = 1 ∨ d = p.natAbs) :
    IsoLat c0 p 1 1 ((p + 1) / 4) π1 ↔ ∃ X Y : Int, X * X + (4 * c0 - 1) * (Y * Y) = p :=
  iso_iff_rep hc hp4 π1 hk (hprime_of_prime p hp2 hpp)
    (huni 1 1 ((p + 1) / 4) p (by omega) (by omega) π1 hπ)

theorem prime47 : ∀ d : Nat, d ∣ (47 : Int).natAbs → d = 1 ∨ d = (47 : Int).natAbs := by
  intro d hd
  have hle : d ≤ 47 := Nat.le_of_dvd (by decide) hd
  have key : ∀ e : Fin 48, e.val ∣ 47 → e.val = 1 ∨ e.val = 47 := by decide
  exact key ⟨d, by omega⟩ hd

/-- the lattice step at `d = 11`, `p = 47` with no hypotheses: `u, v` exist exactly when `Λ_{Q₀} ≅ 𝒪_K²`; both hold -/
theorem lattice47 : (∃ u v : V 3, Gram 3 1 1 12 u v) ↔ IsoLat 3 47 1 1 12 π47 :=
  lattice_step_free π47 (by decide) hk47 (by decide) (by decide) prime47

theorem lattice47_holds : ∃ u v : V 3, Gram 3 1 1 12 u v := ⟨u47, v47, gram47⟩

/-! ### Mutants -/

/-- `hprime` fails for the norm 9 at `c₀ = 3`: `δ = 3` divides `ω · ω̄ = 3`, but neither `ω` nor `ω̄` -/
theorem mutant_hprime : (⟨3, 0⟩ : Oc 3) * cj ⟨3, 0⟩ = ((9 : Int) : Oc 3) ∧
    (∃ q, q * (⟨3, 0⟩ : Oc 3) = (⟨0, 1⟩ : Oc 3) * cj ⟨0, 1⟩) ∧
    ¬ (∃ q, q * (⟨3, 0⟩ : Oc 3) = (⟨0, 1⟩ : Oc 3)) ∧ ¬ (∃ q, q * (⟨3, 0⟩ : Oc 3) = cj ⟨0, 1⟩) := by
  refine ⟨by decide, ⟨⟨1, 0⟩, by decide⟩, ?_, ?_⟩
  · rintro ⟨q, h⟩
    have := congrArg Oc.y h
    simp at this
    omega
  · rintro ⟨q, h⟩
    have := congrArg Oc.y h
    simp [cj] at this
    omega

/-- `Huni` fails for `π₁ = 47` (`π₁.y = 0`) at `Q₀ = [1, 1, 12]`: `q = (1, 24)` pairs into `47² 𝒪_K` with the whole lattice
`47 ℤ² `, and `q` is not in it -/
theorem mutant_huni :
    (∀ x y : Int × Int, ∃ r : Oc 3, ((47 * 47 : Int) : Oc 3) * r =
      hermM 1 1 12 ((⟨1, 0⟩ : Oc 3), (⟨24, 0⟩ : Oc 3)) (mu 47 1 1 12 (⟨47, 0⟩ : Oc 3) x y)) ∧
    ¬ (∃ x y : Int × Int, ((⟨1, 0⟩ : Oc 3), (⟨24, 0⟩ : Oc 3)) = mu 47 1 1 12 (⟨47, 0⟩ : Oc 3) x y) := by
  constructor
  · intro x y
    refine ⟨⟨x.2 + y.1 + 24 * y.2, 0⟩, ?_⟩
    apply Oc.ext <;> simp [hermM, mu, My, Oc.cj] <;> grind
  · rintro ⟨x, y, h⟩
    have := congrArg (fun z : V 3 => z.1.x) h
    simp [mu, My] at this
    omega

end ThetaLaws.Ternary.Lattice214Hyp

#print axioms ThetaLaws.Ternary.Lattice214Hyp.hprime_of_prime
#print axioms ThetaLaws.Ternary.Lattice214Hyp.huni
#print axioms ThetaLaws.Ternary.Lattice214Hyp.lattice47
#print axioms ThetaLaws.Ternary.Lattice214Hyp.mutant_huni
