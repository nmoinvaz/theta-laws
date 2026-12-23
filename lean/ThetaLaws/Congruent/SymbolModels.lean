import ThetaLaws.Congruent.JacobiModel
import ThetaLaws.Congruent.Symbols
import ThetaLaws.Congruent.Law3Sym
import ThetaLaws.Congruent.TwistPhase

/-!
# A model of `GSym`

For a primary `π = x + y i` of norm `n ≡ 1 (mod 4)` with `gcd(x, y) = 1`, `y` is a unit mod `n`. Let `r` be an
integer with `r y ≡ -x (mod n)`. Then `r² ≡ -1 (mod n)`, `α = a + b i ↦ a + r b` is a ring map `ℤ[i] → ℤ/n`
that kills `π`, and

`χ(α) = (a + r b / n)`

is a `GSym Jacobi.model π` (`GSym.model`). The four laws are those of the Jacobi symbol in `a + r b`. The last,
`χ(i) = (r/n) = (-1)^{(n-1)/4}`, is `jac_sqrt_neg_one`: it holds for each prime factor `p` of `n`, as `p ∣ r² + 1`
gives `p ≡ 1 (mod 4)` and `r^{(p-1)/2} ≡ (-1)^{(p-1)/4}`, and for `n` by induction on the factors.

The theorems of `Law3Sym` and `TwistPhase` that take `(S : Jacobi)` and a `GSym` hold at the model, with `gcd(x, y) = 1`
as an added hypothesis where the original has none: `law3_odd_symbol_model`, `law3_even_f_model`, `twist_f_model`,
`twist_sign_model` and `cross_sym_model`. `ThetaLaws.Congruent.SymbolModelsFree` proves that hypothesis from `ν π̄² = b + i`.

`QSym` is modeled in `ThetaLaws.Congruent.QSymModel`, and `WSym` in `ThetaLaws.Congruent.WSymModel`. See the section `The Jacobi symbol` of `docs/lean.md`.
-/

namespace ThetaLaws.Congruent

open ThetaLaws.Congruences GI

/-- `p ∣ r² + 1` gives `p ≡ 1 (mod 4)` and `(r/p) = (-1)^{(p-1)/4}` -/
theorem leg_sqrt_neg_one {p : Nat} (hp : IsPrime p) (hpo : p % 2 = 1) {r : Int} (h : (p : Int) ∣ r * r + 1) :
    p % 4 = 1 ∧ leg r p = if p % 8 = 1 then 1 else -1 := by
  have hp3 := three_le hp hpo
  have hnd : ¬ (p : Int) ∣ r := by
    intro hd
    have h1 : (p : Int) ∣ r * r := Int.dvd_mul_of_dvd_left hd
    have h2 := Int.dvd_sub h h1
    rw [show r * r + 1 - r * r = 1 by omega] at h2
    have := Int.le_of_dvd (by decide) h2
    omega
  have hsq : leg (r * r) p = 1 := by
    rw [leg_mul hp hpo]
    rcases leg_sq_cases hnd with h1 | h1 <;> rw [h1] <;> rfl
  obtain ⟨c, hc⟩ := h
  have hm1 : leg (-1) p = 1 := by
    have := leg_period hp hpo (-1) c
    rw [← this, show -1 + c * (p : Int) = r * r by grind]
    exact hsq
  rw [leg_neg_one hp hpo] at hm1
  have h4 : p % 4 = 1 := by
    by_cases hh : p % 4 = 1
    · exact hh
    · simp [hh] at hm1
  refine ⟨h4, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, (p - 1) / 2 = 2 * m := ⟨(p - 1) / 4, by omega⟩
  have hv : leg r p = (-1) ^ m := by
    apply leg_unique hp hpo (neg_one_pow_cases m |>.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
    rw [hm, Int.pow_mul]
    have := pow_sub_pow_dvd (r ^ 2) (-1) m
    refine Int.dvd_trans ?_ this
    exact ⟨c, by grind⟩
  rw [hv, neg_one_pow]
  by_cases h8 : p % 8 = 1
  · simp [h8, show m % 2 = 0 by omega]
  · simp [h8, show ¬ m % 2 = 0 by omega]

/-- `n ∣ r² + 1` gives `n ≡ 1 (mod 4)` and `(r/n) = 1` iff `n ≡ 1 (mod 8)` -/
theorem jac_sqrt_neg_one {n : Nat} (hn : n % 2 = 1) :
    ∀ r : Int, (n : Int) ∣ r * r + 1 → n % 4 = 1 ∧ jac r n = if n % 8 = 1 then 1 else -1 := by
  refine odd_ind (fun n => ∀ r : Int, (n : Int) ∣ r * r + 1 → n % 4 = 1 ∧ jac r n = if n % 8 = 1 then 1 else -1)
    ?_ ?_ n hn
  · intro r _; simp [jac_one]
  · intro p k hp hpo hko ih r hd
    rw [Int.natCast_mul] at hd
    obtain ⟨h1, h2⟩ := leg_sqrt_neg_one hp hpo (Int.dvd_trans (Int.dvd_mul_right _ _) hd)
    obtain ⟨h3, h4⟩ := ih r (Int.dvd_trans (Int.dvd_mul_left _ _) hd)
    rw [jac_prime_mul hp _ k (odd_pos hko), h2, h4]
    refine ⟨by simp [Nat.mul_mod, h1, h3], ?_⟩
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with a | a <;> rcases (by omega : k % 8 = 1 ∨ k % 8 = 5) with b | b <;>
      simp [Nat.mul_mod, a, b]

theorem chi_mul {N : Nat} (hN : N % 2 = 1) {r : Int} (hr : (N : Int) ∣ r * r + 1) (α β : GI) :
    jac ((α * β).re + r * (α * β).im) N = jac (α.re + r * α.im) N * jac (β.re + r * β.im) N := by
  obtain ⟨m, hm⟩ := hr
  have e : (α * β).re + r * (α * β).im =
      (α.re + r * α.im) * (β.re + r * β.im) + (-(m * (α.im * β.im))) * N := by
    simp only [mul_re, mul_im]; grind
  rw [e, jac_period hN, jac_mul_left hN]

theorem chi_period {N : Nat} (hN : N % 2 = 1) {x y r : Int} (hx : (N : Int) ∣ x + r * y)
    (hy : (N : Int) ∣ r * x - y) (α γ : GI) :
    jac ((α + (⟨x, y⟩ : GI) * γ).re + r * (α + (⟨x, y⟩ : GI) * γ).im) N = jac (α.re + r * α.im) N := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have e : (α + (⟨x, y⟩ : GI) * γ).re + r * (α + (⟨x, y⟩ : GI) * γ).im =
      (α.re + r * α.im) + (a * γ.re + b * γ.im) * N := by
    simp only [add_re, add_im, mul_re, mul_im]; grind
  rw [e, jac_period hN]

theorem bezout_nat (a b : Nat) : ∃ u v : Int, u * a + v * b = (Nat.gcd a b : Int) := by
  refine Nat.gcd.induction (P := fun a b => ∃ u v : Int, u * a + v * b = (Nat.gcd a b : Int)) a b
    (fun n => ⟨0, 1, by simp⟩) (fun m n hm ih => ?_)
  obtain ⟨u, v, e⟩ := ih
  rw [← Nat.gcd_rec] at e
  have h := Nat.div_add_mod n m
  have h' : (m : Int) * ((n / m : Nat) : Int) + ((n % m : Nat) : Int) = n := by exact_mod_cast h
  exact ⟨v - u * ((n / m : Nat) : Int), u, by grind⟩

theorem gsym_bezout (x y : Int) (hg : Nat.Coprime x.natAbs y.natAbs) :
    ∃ u v : Int, u * y + v * (x * x + y * y) = 1 := by
  have hc : Nat.Coprime y.natAbs (x * x + y * y).natAbs :=
    Jacobi.coprime_of_lin (u := y) (v := x) (d := x * x + y * y) 1 y (by decide) (by grind) hg.symm
  obtain ⟨u, v, e⟩ := bezout_nat y.natAbs (x * x + y * y).natAbs
  rw [hc] at e
  have h1 : (((x * x + y * y).natAbs : Nat) : Int) = x * x + y * y := by
    have := sq_natAbs x; have := sq_natAbs y; omega
  rw [h1] at e
  rcases (by omega : (y.natAbs : Int) = y ∨ (y.natAbs : Int) = -y) with h | h
  · rw [h] at e; exact ⟨u, v, by simpa using e⟩
  · rw [h] at e; exact ⟨-u, v, by grind⟩

theorem gsym_facts {x y u v N : Int} (hN : N = x * x + y * y) (hb : u * y + v * N = 1) :
    (-x * u) * (-x * u) + 1 = N * (u * u + v * (1 + u * y)) ∧
    x + (-x * u) * y = N * (x * v) ∧ (-x * u) * x - y = N * (-u - y * v) := by
  subst hN
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **A model of `GSym`** at a primary `π` of norm `n ≡ 1 (mod 4)` with `gcd(Re π, Im π) = 1`:
`χ(a + b i) = (a + r b / n)` with `r Im π ≡ -Re π (mod n)` -/
noncomputable def GSym.model (π : GI) (hn4 : π.norm % 4 = 1) (hg : Nat.Coprime π.re.natAbs π.im.natAbs) :
    GSym Jacobi.model π :=
  have hnn : ((π.norm.natAbs : Nat) : Int) = π.norm := Int.natAbs_of_nonneg π.norm_nonneg
  have hodd : π.norm.natAbs % 2 = 1 := by omega
  have hex := gsym_bezout π.re π.im hg
  have hfacts := gsym_facts (x := π.re) (y := π.im) (u := Classical.choose hex)
    (v := Classical.choose (Classical.choose_spec hex)) (N := (π.norm.natAbs : Nat))
    (by rw [hnn]; rfl) (by rw [hnn]; exact Classical.choose_spec (Classical.choose_spec hex))
  { χ := fun α => jac (α.re + (-π.re * Classical.choose hex) * α.im) π.norm.natAbs
    norm4 := hn4
    mul := fun α β => chi_mul hodd ⟨_, hfacts.1⟩ α β
    period := fun α γ => chi_period hodd (x := π.re) (y := π.im) ⟨_, hfacts.2.1⟩ ⟨_, hfacts.2.2⟩ α γ
    rat := fun a => by simp [ofInt]; rfl
    unit_i := by
      have := (jac_sqrt_neg_one hodd _ ⟨_, hfacts.1⟩).2
      have h8 : (π.norm % 8 = 1) ↔ (π.norm.natAbs % 8 = 1) := by omega
      simpa [I, h8] using this }

theorem gsym_norm4 {x y : Int} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1) :
    (⟨x, y⟩ : GI).norm % 4 = 1 := by
  have h1 := odd_sq_mod8 hx
  have hy : y % 2 = 0 := by omega
  have h2 : y * y % 4 = 0 := by
    rcases (by omega : y % 4 = 0 ∨ y % 4 = 2) with h | h <;> simp [Int.mul_emod, h]
  simp only [GI.norm]
  omega

/-- **Law (3), odd, the symbol**, with `gcd(x, y) = 1` and the symbols proved -/
theorem law3_odd_symbol_model {x y b X Y : Int} {ν u : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hb : b % 2 = 0) (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩))
    (hu : u = ofInt 1 ∨ u = ofInt (-1) ∨ u = I ∨ u = ⟨0, -1⟩) (hXY : (⟨X, Y⟩ : GI) = u * conj ν)
    (hY : Y % 2 = 0) (hg : Nat.Coprime x.natAbs y.natAbs) :
    jac (X - b * Y) (x * x + y * y).natAbs = if (x * x + y * y) % 8 = 1 then 1 else -1 :=
  law3_odd_symbol Jacobi.model hx hxy hb hν hu hXY hY (GSym.model ⟨x, y⟩ (gsym_norm4 hx hxy) hg)

/-- **Law (3), even, the values of `f`**, with `gcd(x, y) = 1` and the symbols proved -/
theorem law3_even_f_model {x y b e f n b' m' : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hb : b % 2 = 0) (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩))
    (hg : Nat.Coprime x.natAbs y.natAbs)
    (hn : n = x * x + y * y) (hb' : b' = b + n * n) (hm' : m' = ν.norm + 2 * b + n * n)
    (hform : n * n * e * e + 4 * b' * e * f + 4 * m' * (f * f) = 1) :
    jac f n.natAbs = (if n % 8 = 1 then 1 else -1) ∧ jac (2 * f) n.natAbs = 1 :=
  law3_even_f Jacobi.model hx hxy hb hν (GSym.model ⟨x, y⟩ (gsym_norm4 hx hxy) hg) hn hb' hm' hform

/-- **The twist phase**, with `ϖ` of norm `≡ 1 (mod 4)` and prime real and imaginary parts, symbols proved -/
theorem twist_f_model {x y β e f n : Int} {ν ϖ κ : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hν : (⟨β, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) (hn : n = x * x + y * y)
    (hform : n * n * e * e + 4 * β * e * f + 4 * ν.norm * (f * f) = 1)
    (hϖ4 : ϖ.norm % 4 = 1) (hϖg : Nat.Coprime ϖ.re.natAbs ϖ.im.natAbs)
    (hπ : (⟨x, y⟩ : GI) = ϖ * κ) :
    jac f ϖ.norm.natAbs = (if ϖ.norm % 8 = 1 then 1 else -1) ∧ jac (2 * f) ϖ.norm.natAbs = 1 :=
  twist_f Jacobi.model hx hxy hν hn hform (GSym.model ϖ hϖ4 hϖg) hπ

/-- **The twist sign**, with the symbols proved -/
theorem twist_sign_model (L : List Nat) (n₂ : Nat) (s : Nat → Int) (h4 : ∀ q ∈ L, q % 4 = 1)
    (hp : L.Pairwise Nat.Coprime) (heven : (L.map s).prod = 1) :
    (L.map (fun p => -s p)).prod * crossSym Jacobi.model n₂ L = (-1) ^ L.length * jac n₂ L.prod :=
  twist_sign Jacobi.model L n₂ s h4 hp heven

theorem cross_sym_model (L : List Nat) (c : Nat) (h4 : ∀ q ∈ L, q % 4 = 1) (hp : L.Pairwise Nat.Coprime) :
    crossSym Jacobi.model c L = jac c L.prod :=
  cross_sym Jacobi.model L c h4 hp

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.leg_sqrt_neg_one
#print axioms ThetaLaws.Congruent.jac_sqrt_neg_one
#print axioms ThetaLaws.Congruent.chi_mul
#print axioms ThetaLaws.Congruent.chi_period
#print axioms ThetaLaws.Congruent.bezout_nat
#print axioms ThetaLaws.Congruent.gsym_bezout
#print axioms ThetaLaws.Congruent.gsym_facts
#print axioms ThetaLaws.Congruent.GSym.model
#print axioms ThetaLaws.Congruent.gsym_norm4
#print axioms ThetaLaws.Congruent.law3_odd_symbol_model
#print axioms ThetaLaws.Congruent.law3_even_f_model
#print axioms ThetaLaws.Congruent.twist_f_model
#print axioms ThetaLaws.Congruent.twist_sign_model
#print axioms ThetaLaws.Congruent.cross_sym_model
