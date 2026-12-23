import ThetaLaws.Congruent.SymbolModels
import ThetaLaws.Congruent.Law910

/-!
# A model of `WSym`

For a prime `q = a + bω` of `ℤ[ω]` of prime norm `N ≡ 1 (mod 4)`, `b` is a unit mod `N`. Let `r` be an integer
with `r b ≡ -a (mod N)`. Then `r² + r + 1 ≡ 0 (mod N)`, `α = x + y ω ↦ x + r y` is a ring map `ℤ[ω] → ℤ/N` that
kills `q`, and

`χ(α) = (x + r y / N)`

is a `WSym Jacobi.model q` (`WSym.model`). Multiplicativity, periodicity and the value on rational integers are
the laws of the Jacobi symbol in `x + r y`. Euler's criterion in `WSym` holds as `N` is prime: if `α² = k` then
`(x + r y)² ≡ k (mod N)`, so `(x + r y / N) ≡ (x + r y)^{(N-1)/2} = ((x + r y)²)^{(N-1)/4} ≡ k^{(N-1)/4}`.

`phase_f_model` and `third_lines_model` are `phase_f` and `third_lines` of `ThetaLaws.Congruent.Law910` at this model,
with the primality of the norm as an added hypothesis. See the section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences GW

theorem wsym_not_dvd {q : GW} {N : Nat} (hN : IsPrime N) (hn : q.norm = N) : ¬ (N : Int) ∣ q.b := by
  rintro ⟨t, ht⟩
  have hN2 := hN.two_le
  have h1 : (N : Int) ∣ q.a * q.a := ⟨1 + q.a * t - N * (t * t), by
    simp only [GW.norm] at hn; grind⟩
  rcases hN.int_dvd_mul h1 with ⟨s, hs⟩ | ⟨s, hs⟩ <;>
  · have h2 : (N : Int) * ((N : Int) * (s * s - s * t + t * t)) = N * 1 := by
      simp only [GW.norm] at hn; grind
    have h3 := Int.eq_of_mul_eq_mul_left (by omega) h2
    have := Int.le_of_dvd (by decide) (show (N : Int) ∣ 1 from ⟨_, h3.symm⟩)
    omega

theorem wsym_bezout {b : Int} {N : Nat} (hN : IsPrime N) (hnd : ¬ (N : Int) ∣ b) :
    ∃ u v : Int, u * b + v * N = 1 := by
  have hc : Nat.Coprime b.natAbs N := (hN.coprime (fun h => hnd (Int.ofNat_dvd_left.2 h))).symm
  obtain ⟨u, v, e⟩ := bezout_nat b.natAbs N
  rw [hc] at e
  rcases (by omega : (b.natAbs : Int) = b ∨ (b.natAbs : Int) = -b) with h | h
  · rw [h] at e; exact ⟨u, v, by simpa using e⟩
  · rw [h] at e; exact ⟨-u, v, by grind⟩

theorem wsym_facts {a b u v N : Int} (hN : N = a * a - a * b + b * b) (hb : u * b + v * N = 1) :
    (-a * u) * (-a * u) + (-a * u) + 1 = N * (u * u + v * (1 + u * (b - a))) ∧
    a + (-a * u) * b = N * (a * v) ∧ (-a * u) * a - b - (-a * u) * b = N * (-u - b * v) := by
  subst hN
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem wchi_mul {N : Nat} (hN : N % 2 = 1) {r : Int} (hr : (N : Int) ∣ r * r + r + 1) (α β : GW) :
    jac ((α * β).a + r * (α * β).b) N = jac (α.a + r * α.b) N * jac (β.a + r * β.b) N := by
  obtain ⟨m, hm⟩ := hr
  have e : (α * β).a + r * (α * β).b = (α.a + r * α.b) * (β.a + r * β.b) + (-(m * (α.b * β.b))) * N := by
    simp only [mul_a, mul_b]; grind
  rw [e, jac_period hN, jac_mul_left hN]

theorem wchi_period {N : Nat} (hN : N % 2 = 1) {x y r : Int} (hx : (N : Int) ∣ x + r * y)
    (hy : (N : Int) ∣ r * x - y - r * y) (α γ : GW) :
    jac ((α + (⟨x, y⟩ : GW) * γ).a + r * (α + (⟨x, y⟩ : GW) * γ).b) N = jac (α.a + r * α.b) N := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have e : (α + (⟨x, y⟩ : GW) * γ).a + r * (α + (⟨x, y⟩ : GW) * γ).b =
      (α.a + r * α.b) + (a * γ.a + b * γ.b) * N := by
    simp only [add_a, add_b, mul_a, mul_b]; grind
  rw [e, jac_period hN]

/-- **A model of `WSym`** at a prime `q` of prime norm `N ≡ 1 (mod 4)`: `χ(x + y ω) = (x + r y / N)` with
`r Im q ≡ -Re q (mod N)` -/
noncomputable def WSym.model (q : GW) (hq : IsPrime q.norm.natAbs) (hn4 : q.norm % 4 = 1) :
    WSym Jacobi.model q :=
  have hnn : ((q.norm.natAbs : Nat) : Int) = q.norm := Int.natAbs_of_nonneg q.norm_nonneg
  have hodd : q.norm.natAbs % 2 = 1 := by omega
  have hex := wsym_bezout hq (wsym_not_dvd hq hnn.symm)
  have hfacts := wsym_facts (a := q.a) (b := q.b) (u := Classical.choose hex)
    (v := Classical.choose (Classical.choose_spec hex)) (N := (q.norm.natAbs : Nat))
    (by rw [hnn]; rfl) (Classical.choose_spec (Classical.choose_spec hex))
  { χ := fun α => jac (α.a + (-q.a * Classical.choose hex) * α.b) q.norm.natAbs
    norm4 := hn4
    mul := fun α β => wchi_mul hodd ⟨_, hfacts.1⟩ α β
    period := fun α γ => wchi_period hodd (x := q.a) (y := q.b) ⟨_, hfacts.2.1⟩ ⟨_, hfacts.2.2⟩ α γ
    rat := fun a => by simp [ofInt]; rfl
    euler_sq := fun α k hk => by
      show q.norm ∣ jac (α.a + (-q.a * Classical.choose hex) * α.b) q.norm.natAbs -
        k ^ ((q.norm.natAbs - 1) / 4)
      obtain ⟨m, hm⟩ : ((q.norm.natAbs : Nat) : Int) ∣ (-q.a * Classical.choose hex) * (-q.a * Classical.choose hex) +
          (-q.a * Classical.choose hex) + 1 := ⟨_, hfacts.1⟩
      have hka := congrArg GW.a hk
      have hkb := congrArg GW.b hk
      simp only [mul_a, mul_b, ofInt] at hka hkb
      generalize (-q.a * Classical.choose hex) = r at hm ⊢
      have hx2 : (q.norm.natAbs : Int) ∣ (α.a + r * α.b) ^ 2 - k :=
        ⟨m * (α.b * α.b), by grind⟩
      have hE := leg_euler hq hodd (α.a + r * α.b)
      rw [← jac_prime hq] at hE
      obtain ⟨m', hm'⟩ : ∃ m', (q.norm.natAbs - 1) / 2 = 2 * m' := ⟨(q.norm.natAbs - 1) / 4, by omega⟩
      have hm'' : (q.norm.natAbs - 1) / 4 = m' := by omega
      rw [hm', Int.pow_mul] at hE
      have hP := Int.dvd_trans hx2 (pow_sub_pow_dvd ((α.a + r * α.b) ^ 2) k m')
      have h := Int.dvd_sub hP hE
      rw [show ((α.a + r * α.b) ^ 2) ^ m' - k ^ m' - (((α.a + r * α.b) ^ 2) ^ m' - jac (α.a + r * α.b) q.norm.natAbs) =
        jac (α.a + r * α.b) q.norm.natAbs - k ^ m' by grind] at h
      rw [hm'', ← hnn]
      exact h }

/-- **The phases of (9) and (10)**, with the symbols proved, for `q` of prime norm -/
theorem phase_f_model {q lam : GW} (hq : IsPrime q.norm.natAbs) {B e f m k : Int}
    (hW : (⟨B + 1, 2⟩ : GW) = lam * (conj q * conj q)) (hp : q.norm = 12 * k + 1)
    (hm : m * (q.norm * q.norm) = B * B + 3)
    (hform : q.norm * q.norm * e * e + 4 * B * e * f + 4 * m * (f * f) = 1) :
    jac f q.norm.natAbs = (WSym.model q hq (by omega)).χ sqrt3 ∧
      q.norm ∣ jac f q.norm.natAbs - (-3) ^ ((q.norm.natAbs - 1) / 4) ∧
      q.norm ∣ jac (2 * f) q.norm.natAbs - (-12) ^ ((q.norm.natAbs - 1) / 4) :=
  phase_f Jacobi.model (WSym.model q hq (by omega)) hW hp hm hform

/-- **The third lines of (9) and (10)**, with the symbols proved, for `q` of prime norm -/
theorem third_lines_model {q qs c u e : GW} (hq : IsPrime q.norm.natAbs) {k : Nat}
    (hp : q.norm = 12 * k + 1) (hk : 0 < k) (hc : c.IsCube) (hu : u.IsCube) (hqu : q = u * qs)
    (hqs : qs.a % 2 = 1 ∧ qs.b % 2 = 0) (hc2 : (c - q).a % 2 = 0 ∧ (c - q).b % 2 = 0)
    (hcq : ∃ γ, c - ofInt (2 ^ (4 * k)) = q * γ) (he : e.norm = 1) (heq : ∃ γ, e - ofInt (2 ^ (2 * k)) = q * γ) :
    c = u ∧ e * e * e = ofInt (jac 2 q.norm.natAbs) ∧ e * e = c ∧ e * u = ofInt (jac 2 q.norm.natAbs) ∧
      c * c * u = ofInt 1 ∧ jac (-2) q.norm.natAbs * jac 2 q.norm.natAbs = 1 ∧
      q.norm ∣ jac 2 q.norm.natAbs * (WSym.model q hq (by omega)).χ (ofInt (-1) * sqrt3) -
        (-12) ^ ((q.norm.natAbs - 1) / 4) :=
  third_lines Jacobi.model (WSym.model q hq (by omega)) hp hk hc hu hqu hqs hc2 hcq he heq

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.wsym_not_dvd
#print axioms ThetaLaws.Congruent.wsym_bezout
#print axioms ThetaLaws.Congruent.wsym_facts
#print axioms ThetaLaws.Congruent.wchi_mul
#print axioms ThetaLaws.Congruent.wchi_period
#print axioms ThetaLaws.Congruent.WSym.model
#print axioms ThetaLaws.Congruent.phase_f_model
#print axioms ThetaLaws.Congruent.third_lines_model
