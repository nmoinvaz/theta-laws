import ThetaLaws.PowersDef

/-!
# The `θ(τ_N)` form of (178) at even characters

Core Lean only, no Mathlib. `proofs/gaussian-lines.md`, "## The θ(τ_n) form at even φ". Let `N` be built from
primes `≡ 1 (mod 4)`, `b² + 1 = N²c` with `b` even, `τ_N = (b + i)/(2N²)`, and take the lines `𝔟_u = mℤ + (A₀ + n'i)ℤ`
of (178) and (180). The claim is `L(E₀ ⊗ Φ, 1) = π|θ_Φ(τ_N)|²/(4√2 N)` at even primitive `Φ`.

* `rotate`: `a + ci` on the line of `u`, `a(1 - u) ≡ cb(1 + u) (mod N)`, gives `i(a + ci) = -c + ai` on the line of
  `-u`, as `b² ≡ -1`. So `i𝔟_u = 𝔟_{-u}` and `E₀(𝔟_u) + E₀(𝔟_{-u}) = E_w(𝔟_u)` with
  `w(β) = [β primary] + i[iβ primary]`.
* `odd_weight`: at odd `k`, `i(mj + k(A₀ + n'i))` is primary exactly at `j ≡ A₀ (mod 4)`, the same class at
  `k ≡ 1` and `k ≡ 3`, so Hecke's correction from odd `k` vanishes.
* `tau_phase`, `tau_mod4`, `tau_parities`: in the Poisson step at `b` even, `2Ms + A₀N(γ) = mY` with
  `Y = 2MK + A₀n'(ct² + M²) - 2RMt`, and `Y ≡ 0 (mod 4)` at `t ≡ M (mod 2)`, `Y ≡ A₀n'` otherwise, as `K` is even,
  `R` odd and `c ≡ 1 (mod 4)`. So the phase is `1` on `γ ∈ (1 + i)` and `i^{n'A₀} = iχ₋₄(A₀)` on odd `γ`.
* `rotations`, `tau_models`: `i𝔟_u = 𝔟_{-u}` at every line of `N = 25`, 65 and 125, and the hypotheses of the
  phase at every line there with `b` even, by decide.

Hecke's limit, Lipschitz's formula, the expansion of `E₀` from (178) and Poisson summation stay hypotheses.
-/

namespace ThetaLaws.GaussianTau

/-- **Rotation.** With `b² + 1 = NC` and `a(1 - u) - cb(1 + u) = NR`,
`(-c)(1 + u) - ab(1 - u) = -N(cC(1 + u) + Rb)`: `-c + ai` is on the line of `-u`. -/
theorem rotate {N u a c b C R : Int} (hb : b * b + 1 = N * C) (h : a * (1 - u) - c * b * (1 + u) = N * R) :
    -c * (1 + u) - a * b * (1 - u) = -N * (c * C * (1 + u) + R * b) := by
  have E1 : a * (1 - u) - c * b * (1 + u) - N * R = 0 := by omega
  have E2 : b * b + 1 - N * C = 0 := by omega
  have key : -c * (1 + u) - a * b * (1 - u) - -N * (c * C * (1 + u) + R * b) =
      -b * (a * (1 - u) - c * b * (1 + u) - N * R) - c * (1 + u) * (b * b + 1 - N * C) := by grind
  rw [E1, E2] at key
  omega

/-- **The odd-`k` weight.** With `m ≡ n' ≡ 1 (mod 4)`, `A₀` and `k` odd, `i(mj + k(A₀ + n'i)) = -kn' + (mj + kA₀)i`
is primary exactly at `j ≡ A₀ (mod 4)`. -/
theorem odd_weight {m n' A₀ j k : Int} (hm : m % 4 = 1) (hn : n' % 4 = 1) (hA : A₀ % 2 = 1) (hk : k % 2 = 1) :
    ((-(k * n')) % 2 = 1 ∧ (m * j + k * A₀) % 2 = 0 ∧ (-(k * n') + (m * j + k * A₀)) % 4 = 1) ↔
      j % 4 = A₀ % 4 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' + 1 := ⟨k / 2, by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', n' = 4 * N' + 1 := ⟨n' / 4, by omega⟩
  obtain ⟨X, rfl⟩ : ∃ X, A₀ = 2 * X + 1 := ⟨A₀ / 2, by omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', m = 4 * M' + 1 := ⟨m / 4, by omega⟩
  have e1 : -((2 * k' + 1) * (4 * N' + 1)) = 2 * (-(4 * k' * N' + k' + 2 * N')) - 1 := by grind
  have e2 : (4 * M' + 1) * j + (2 * k' + 1) * (2 * X + 1) = 2 * (2 * M' * j + 2 * k' * X + k' + X) + j + 1 := by
    grind
  have e3 : -((2 * k' + 1) * (4 * N' + 1)) + ((4 * M' + 1) * j + (2 * k' + 1) * (2 * X + 1)) =
      4 * (-2 * k' * N' - N' + M' * j + k' * X) + j + 2 * X := by grind
  rw [e3, e1, e2]
  omega

/-- **The phase at `b` even.** With `s = (2w + n')t + mK` and `A₀b - 2w - n' = mR`,
`2Ms + A₀N(γ) = m(2MK + A₀n'(ct² + M²) - 2RMt)` for `N(γ) = Nct² - 2bMt + NM²`, `N = mn'`. -/
theorem tau_phase {m n' A₀ b w c M t s K R : Int} (hs : s = (2 * w + n') * t + m * K)
    (hR : A₀ * b - 2 * w - n' = m * R) :
    2 * M * s + A₀ * ((m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M) =
      m * (2 * M * K + A₀ * n' * (c * t * t + M * M) - 2 * R * M * t) := by
  subst hs
  have E : A₀ * b - 2 * w - n' - m * R = 0 := by omega
  have key : 2 * M * ((2 * w + n') * t + m * K) + A₀ * ((m * n') * c * t * t - 2 * b * M * t + (m * n') * M * M) -
      m * (2 * M * K + A₀ * n' * (c * t * t + M * M) - 2 * R * M * t) =
      -2 * M * t * (A₀ * b - 2 * w - n' - m * R) := by grind
  rw [E] at key
  omega

/-- **The phase mod 4.** With `Q` odd, `c ≡ 1 (mod 4)`, `K` even and `R` odd, `2MK + Q(ct² + M²) - 2RMt` is
`≡ 0 (mod 4)` at `t ≡ M (mod 2)`, and `≡ Q` otherwise. -/
theorem tau_mod4 {Q c K R M t : Int} (hQ : Q % 2 = 1) (hc : c % 4 = 1) (hK : K % 2 = 0) (hR : R % 2 = 1) :
    (2 * M * K + Q * (c * t * t + M * M) - 2 * R * M * t) % 4 = if (t - M) % 2 = 0 then 0 else Q % 4 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = 2 * K' := ⟨K / 2, by omega⟩
  obtain ⟨R', rfl⟩ : ∃ R', R = 2 * R' + 1 := ⟨R / 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = 4 * c' + 1 := ⟨c / 4, by omega⟩
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = 2 * Q' + 1 := ⟨Q / 2, by omega⟩
  rcases (by omega : (t - M) % 2 = 0 ∨ (t - M) % 2 = 1) with h | h
  · obtain ⟨e, he⟩ : ∃ e, t = M + 2 * e := ⟨(t - M) / 2, by omega⟩
    subst he
    rw [ite_eq_left h]
    have e1 : 2 * M * (2 * K') + (2 * Q' + 1) * ((4 * c' + 1) * (M + 2 * e) * (M + 2 * e) + M * M) -
        2 * (2 * R' + 1) * M * (M + 2 * e) =
        4 * (M * K' + (2 * Q' + 1) * c' * (M + 2 * e) * (M + 2 * e) - R' * M * (M + 2 * e) + e * e +
          2 * Q' * e * e + Q' * (M + 2 * e) * M) := by grind
    rw [e1]
    exact Int.mul_emod_right _ _
  · obtain ⟨e, he⟩ : ∃ e, t = M + 2 * e + 1 := ⟨(t - M) / 2, by omega⟩
    subst he
    rw [ite_eq_right (by omega)]
    have e1 : 2 * M * (2 * K') + (2 * Q' + 1) * ((4 * c' + 1) * (M + 2 * e + 1) * (M + 2 * e + 1) + M * M) -
        2 * (2 * R' + 1) * M * (M + 2 * e + 1) =
        (2 * Q' + 1) + 4 * (M * K' + (2 * Q' + 1) * c' * (M + 2 * e + 1) * (M + 2 * e + 1) -
          R' * M * (M + 2 * e + 1) + e * e + e + 2 * Q' * (e * e + e) + Q' * (M + 2 * e + 1) * M) := by grind
    rw [e1, Int.add_mul_emod_self_left]

/-- **The parities.** `K` is even when `s = (2w + n')t + mK ≡ t (mod 2)` with `m, n'` odd; `R` is odd when
`A₀b - 2w - n' = mR` with `b` even and `m, n'` odd; `c ≡ 1 (mod 4)` when `b² + 1 = N²c` with `b` even, `N` odd. -/
theorem tau_parities {m n' A₀ b w c N t s K R : Int} (hm : m % 2 = 1) (hn : n' % 2 = 1) (hb : b % 2 = 0)
    (hN : N % 2 = 1) (hs : s = (2 * w + n') * t + m * K) (hst : s % 2 = t % 2) (hR : A₀ * b - 2 * w - n' = m * R)
    (hc : b * b + 1 = N * N * c) : K % 2 = 0 ∧ R % 2 = 1 ∧ c % 4 = 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, n' = 2 * a + 1 := ⟨n' / 2, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, m = 2 * p + 1 := ⟨m / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = 2 * N' + 1 := ⟨N / 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · have e : (2 * w + (2 * a + 1)) * t + (2 * p + 1) * K = 2 * (w * t + a * t + p * K) + t + K := by grind
    omega
  · have e : A₀ * (2 * b') - 2 * w - (2 * a + 1) = 2 * (A₀ * b' - w - a - 1) + 1 := by grind
    have e2 : (2 * p + 1) * R = 2 * (p * R) + R := by grind
    omega
  · have e : (2 * N' + 1) * (2 * N' + 1) * c = 4 * (N' * N' * c + N' * c) + c := by grind
    have e2 : 2 * b' * (2 * b') + 1 = 4 * (b' * b') + 1 := by grind
    omega

/-! ## Models -/

/-- `a + ci` in `mℤ + (a₀ + n'i)ℤ` -/
def inLat (a c : Int) (n' m a₀ : Nat) : Bool := c % n' == 0 && (a - (c / n') * a₀) % m == 0

/-- `i𝔟_u ⊆ 𝔟_{-u}` and `i𝔟_{-u} ⊆ 𝔟_u` for the lattices of the recipe of (180) at `b` -/
def rotOk (N b u : Nat) : Bool :=
  let B := fun u => ((b * (1 + u) : Nat) : Int)
  let (n', m, _, a₀, _) := Powers.recipe N 2 1 B u
  let (n'', m', _, a₀', _) := Powers.recipe N 2 1 B (N - u)
  inLat 0 m n'' m' a₀' && inLat (-n') a₀ n'' m' a₀' && inLat 0 m' n' m a₀ && inLat (-n'') a₀' n' m a₀

/-- **Rotations.** `i𝔟_u = 𝔟_{-u}` at every line of `N = 25`, `65` and `125`: both inclusions, and both lattices
have index `N`. -/
theorem rotations : [(25, 807), (65, 3957), (125, 14557)].all (fun (N, b) =>
    (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || rotOk N b (u + 1)) = true := by
  decide +kernel

/-- the hypotheses of `odd_weight`, `tau_phase`, `tau_mod4` and `tau_parities` at the line of `u`, `b` even -/
def tauOk (N b u : Nat) : Bool :=
  let (n', m, _, a₀, w) := Powers.recipe N 2 1 (fun u => ((b * (1 + u) : Nat) : Int)) u
  let X : Int := (a₀ * b : Int) - 2 * w - n'
  let c := (b * b + 1) / (N * N)
  (b * b + 1) % (N * N) == 0 && b % 2 == 0 && c % 4 == 1 && m % 4 == 1 && n' % 4 == 1 && a₀ % 2 == 1 &&
    X % m == 0 && (X / m) % 2 == 1

/-- **Models.** The hypotheses hold at every line of `N = 25`, 65 and 125 with `b` even. -/
theorem tau_models : [(25, 182), (65, 268), (125, 1068)].all (fun (N, b) =>
    (List.range N).all fun u => Nat.gcd (u + 1) N != 1 || tauOk N b (u + 1)) = true := by
  decide +kernel

end ThetaLaws.GaussianTau
