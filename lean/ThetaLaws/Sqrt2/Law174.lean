import ThetaLaws.Sqrt2.Law175

/-!
# Law (174): `proofs/sqrt-2-congruences.md`, "## Law (174)"

Core Lean, no Mathlib. `s_{n+h+1} ≡ (2n + 2) (b_{h+1}/2) s_n` modulo `p` and `H_3` over `ℚ(√-3)` (`s = b, c`), and
`b_{k+h+1} ≡ (2k + 1) 2 b_{h+1} b_k` modulo `p` and `H_7` over `ℚ(√-7)`. The proof of (172) applies (`Law172.lean`, `Law175.lean`).

## Formalized, by step

* `qexp_sqrt3`, `qexp_sqrt7`: Steps 1 and 2 of (172) for `F_b = η(3τ)³`, `F_c = t F_b` (weight 3/2, `δ = 1`) and for `B`
  (weight 1/2, `δ = 0`): from Fermat on the `q`-expansions (`Dʰ f = ε f`, `D^{h+1} B = ε D B`) and `24 P + g = E_{p+1}`,
  `U = V` as `q`-series (`uv1`, `uv0` of Law175).
* `law174_sqrt3`: Step 2 from (47), `𝒟^[n] F_b = b_n(t) Gⁿ F_b` and `𝒟^[n] F_c = c_n(t) Gⁿ F_b` for RVZ's polynomials `bn`, `cn` of
  `Eta27.lean` (`Eta27.step2`, with its hypotheses on `t`, `G`, `P`, `F_b`), the division of `rec_step` and `mod_rec1`: for `s = b, c`,
  `2 s_{n+h+1} = (2n + 2) b_{h+1} s_n + b_h w` with `w` explicit, where `b_h = ε Ĥ` is the modulus up to a constant.
  The hypotheses `hs3b`, `hs3c`, `hs3b0` are `U ≡ V E_{p-1}` as forms (Katz's `q`-expansion principle).
* `law174_sqrt7`: Step 2 from RVZ §7, `f_{[n]} = 2 (A/21)ⁿ B b_n(x)`, as `hq2` with `G = A/21`, `f₀ = 2B`, `2 b_0 = 1`:
  `b_{k+h+1} = (2k + 1) 2 b_{h+1} b_k + ε Ĥ w`, with `Ĥ G^h = E_{p-1}`, so `Ĥ` is `H_7`.
* `model_mod_rec1`, `model_mod_rec0`: both shapes hold in `ℤ/5` for the sequences of Law175 (`p = 5`, `h = 2`, `ε Ĥ = 3`, `C = 2`);
  `mutant_coeff` (`2n + 1` for `2n + 2`) and `mutant_modulus` (no multiple of `b_h`) fail there.

## Not formalized

RVZ's theorems (Step 2 over `ℚ(√-7)` and the polynomials' recursion (5)), `H_3` and `H_7` as the Hasse polynomials and that
`H_3 ∣ b_h`, the division by the Hasse polynomial and the transcendence of `x`, Deuring's theorem at `ρ₃` and `z₀`, and Katz's
theorem on the coprimality of `E_{p-1}` and `E_{p+1}`. The hypotheses of `Eta27.step2` hold in `Eta27.zeroRing` only at
`t = G = P = 0`, where `G` is not a non-zero-divisor: no model of `law174_sqrt3` with `G ≠ 0` is given, so its hypotheses are not shown consistent
together. The modulus statements are checked in the page's script `rvz_shift.py` for `p < 102`.
-/

namespace ThetaLaws.Sqrt2.Law174

open ThetaLaws.Eta27 ThetaLaws.Sqrt2.Law172 ThetaLaws.Sqrt2.Law175

local instance instIntCast5 : IntCast (Fin 5) := Lean.Grind.Ring.intCast

local instance instNatCast5 : NatCast (Fin 5) := Lean.Grind.Semiring.natCast

variable {A : DiffRing}

theorem ev_b0 (t : A.R) : ev t 2 b0 = 1 := by
  simp only [ev, sumR, b0]
  simp
  grind

theorem ev_c0 (t : A.R) : ev t 2 c0 = t := by
  simp only [ev, sumR, c0]
  simp
  grind


/-- RVZ's `bₙ(t)` and `cₙ(t)` at `t` -/
def bv (t : A.R) (n : Nat) : A.R := ev t (2 * n + 2) (bn n)

def cv (t : A.R) (n : Nat) : A.R := ev t (2 * n + 2) (cn n)

/-- **(174) over `ℚ(√-3)`, Step 2 from (47).** `f = F_b = η(3τ)³` and `F_c = t F_b` (weight 3/2, `δ = 1`): Step 2 of (47),
`𝒟^[n] F_b = b_n(t) Gⁿ F_b` and `𝒟^[n] F_c = c_n(t) Gⁿ F_b` (`Eta27.step2`), Step 1 (Fermat: `Dʰ f = ε f`), Step 3 as
`U ≡ V E_{p-1}` (`hs3b`, `hs3c`, `hs3b0`) and the division of `rec_step` give, modulo `b_h = ε Ĥ`,
`s_{n+h+1} ≡ (2n + 2) (b_{h+1}/2) s_n` for `s = b, c` -/
theorem law174_sqrt3 (t G Fb P ε E0 E1 g Hh gh c : A.R) (h : Nat)
    (hDt : A.D t = (1 - 8 * t ^ 3) * G) (hDG : A.D G - 4 * P * G = 16 * t ^ 2 * G ^ 2)
    (hDFb : A.D Fb - 3 * P * Fb = 9 * t ^ 2 * G * Fb) (hQ : A.Qf P = 4 * t * G ^ 2)
    (hHh : Hh * G ^ h = E0) (hgh : gh * (24 * G) = g) (hc : c * (24 * G ^ (h + 1)) = ε * E1)
    (cancel : ∀ (k : Nat) (x y : A.R), 24 * Fb * G ^ k * x = 24 * Fb * G ^ k * y → x = y)
    (hs3b0 : 24 * A.dd 3 P Fb h = E0 * (ε * (24 * A.dd 3 P Fb 0)))
    (hs3b : ∀ m : Nat, 24 * A.dd 3 P Fb (m + 1 + h) -
        ε * ((2 * ((m : Int) + 1) + 1 - 1 : Int) : A.R) * E1 * A.dd 3 P Fb m =
      E0 * (ε * (24 * A.dd 3 P Fb (m + 1) - ((2 * ((m : Int) + 1) + 1 - 1 : Int) : A.R) * g * A.dd 3 P Fb m)))
    (hs3c : ∀ m : Nat, 24 * A.dd 3 P (t * Fb) (m + 1 + h) -
        ε * ((2 * ((m : Int) + 1) + 1 - 1 : Int) : A.R) * E1 * A.dd 3 P (t * Fb) m =
      E0 * (ε * (24 * A.dd 3 P (t * Fb) (m + 1) -
        ((2 * ((m : Int) + 1) + 1 - 1 : Int) : A.R) * g * A.dd 3 P (t * Fb) m))) (n : Nat) :
    (∃ w, 2 * bv t (n + 1 + h) = ((2 * (n : Int) + 2 : Int) : A.R) * bv t (h + 1) * bv t n + bv t h * w) ∧
    (∃ w, 2 * cv t (n + 1 + h) = ((2 * (n : Int) + 2 : Int) : A.R) * bv t (h + 1) * cv t n + bv t h * w) := by
  have hb : ∀ r : Nat, A.dd 3 P Fb r = bv t r * G ^ r * Fb := fun r => by
    have := step2 t G Fb P hDt hDG hDFb hQ (x0 := b0) (fun j hj => by simp [b0]; omega) r
    rw [ev_b0, show (1 : A.R) * Fb = Fb by grind] at this
    exact this
  have hcv : ∀ r : Nat, A.dd 3 P (t * Fb) r = cv t r * G ^ r * Fb := fun r => by
    have := step2 t G Fb P hDt hDG hDFb hQ (x0 := c0) (fun j hj => by simp [c0]; omega) r
    rw [ev_c0] at this
    exact this
  have hb0 : bv t 0 = 1 := by
    show ev t 2 (seq b0 0) = 1
    rw [seq_zero]; exact ev_b0 t
  have hbh : bv t h = ε * Hh := by
    have := rec_zero h (A.dd 3 P Fb) (bv t) Fb G E0 ε Hh hb hHh cancel hs3b0
    rw [hb0] at this; grind
  have recb : ∀ m : Nat, bv t (m + 1 + h) = ε * Hh * bv t (m + 1) +
      ((2 * (m : Int) + 2 : Int) : A.R) * (c - ε * Hh * gh) * bv t m := fun m => by
    have := rec_step h (A.dd 3 P Fb) (bv t) Fb G E0 E1 g ε Hh gh c 1 hb hHh hgh hc cancel m (hs3b m)
    rw [show (2 * ((m : Int) + 1) + 1 - 1 : Int) = 2 * (m : Int) + 2 by omega] at this
    exact this
  have recc : ∀ m : Nat, cv t (m + 1 + h) = ε * Hh * cv t (m + 1) +
      ((2 * (m : Int) + 2 : Int) : A.R) * (c - ε * Hh * gh) * cv t m := fun m => by
    have := rec_step h (A.dd 3 P (t * Fb)) (cv t) Fb G E0 E1 g ε Hh gh c 1 hcv hHh hgh hc cancel m (hs3c m)
    rw [show (2 * ((m : Int) + 1) + 1 - 1 : Int) = 2 * (m : Int) + 2 by omega] at this
    exact this
  refine ⟨⟨_, mod_rec1 h (ε * Hh) (c - ε * Hh * gh) (bv t) (bv t) hb0 hbh recb recb n⟩,
    ⟨_, mod_rec1 h (ε * Hh) (c - ε * Hh * gh) (bv t) (cv t) hb0 hbh recb recc n⟩⟩

/-- **(174) over `ℚ(√-7)`, Step 2 from RVZ §7.** `f = B` (weight 1/2, `δ = 0`), `f_{[n]} = 2 (A/21)ⁿ B b_n(x)` with `G = A/21`,
`f₀ = 2B` and `2 b_0 = 1`; Step 1 (`D^{h+1} B = ε D B`) and Step 3 as `U ≡ V E_{p-1}`. Modulo `Ĥ = H_7`,
`b_{k+h+1} ≡ (2k + 1) 2 b_{h+1} b_k` -/
theorem law174_sqrt7 (G B f0 P ε E0 E1 g Hh gh c : A.R) (b : Nat → A.R) (h : Nat)
    (hHh : Hh * G ^ h = E0) (hgh : gh * (24 * G) = g) (hc : c * (24 * G ^ (h + 1)) = ε * E1)
    (hb0 : 2 * b 0 = 1) (hq2 : ∀ r : Nat, A.dd 1 P B r = b r * G ^ r * f0)
    (cancel : ∀ (k : Nat) (x y : A.R), 24 * f0 * G ^ k * x = 24 * f0 * G ^ k * y → x = y)
    (hs3 : ∀ m : Nat, 24 * A.dd 1 P B (m + 1 + h) -
        ε * ((2 * ((m : Int) + 1) + 0 - 1 : Int) : A.R) * E1 * A.dd 1 P B m =
      E0 * (ε * (24 * A.dd 1 P B (m + 1) - ((2 * ((m : Int) + 1) + 0 - 1 : Int) : A.R) * g * A.dd 1 P B m)))
    (k : Nat) :
    b (k + 1 + h) = ((2 * (k : Int) + 1 : Int) : A.R) * (2 * b (h + 1)) * b k +
      ε * Hh * (b (k + 1) - ((2 * (k : Int) + 1 : Int) : A.R) * (2 * b 1) * b k) := by
  have recb : ∀ m : Nat, b (m + 1 + h) = ε * Hh * b (m + 1) +
      ((2 * (m : Int) + 1 : Int) : A.R) * (c - ε * Hh * gh) * b m := fun m => by
    have := rec_step h (A.dd 1 P B) b f0 G E0 E1 g ε Hh gh c 0 hq2 hHh hgh hc cancel m (hs3 m)
    rw [show (2 * ((m : Int) + 1) + 0 - 1 : Int) = 2 * (m : Int) + 1 by omega] at this
    exact this
  exact mod_rec0 h (ε * Hh) (c - ε * Hh * gh) b hb0 recb k


/-- Steps 1 and 2 of (172) for `F_b` and `F_c`: from Fermat on the `q`-expansions, `U = V` as `q`-series -/
theorem qexp_sqrt3 (h : Nat) (h1 : 1 ≤ h) (hh : 2 * (h : A.R) + 1 = 0) (t Fb P ε E1 g : A.R) (hε : A.D ε = 0)
    (hFb : A.par 3 0 Fb h = ε * Fb) (hFc : A.par 3 0 (t * Fb) h = ε * (t * Fb)) (hP : 24 * P + g = E1) (m : Nat) :
    24 * A.dd 3 P Fb (m + 1 + h) - ε * ((2 * (m : Int) + 2 : Int) : A.R) * E1 * A.dd 3 P Fb m =
      ε * (24 * A.dd 3 P Fb (m + 1) - ((2 * (m : Int) + 2 : Int) : A.R) * g * A.dd 3 P Fb m) ∧
    24 * A.dd 3 P (t * Fb) (m + 1 + h) - ε * ((2 * (m : Int) + 2 : Int) : A.R) * E1 * A.dd 3 P (t * Fb) m =
      ε * (24 * A.dd 3 P (t * Fb) (m + 1) - ((2 * (m : Int) + 2 : Int) : A.R) * g * A.dd 3 P (t * Fb) m) :=
  ⟨uv1 h h1 hh P Fb ε E1 g hε hFb hP m, uv1 h h1 hh P (t * Fb) ε E1 g hε hFc hP m⟩

/-- Steps 1 and 2 of (172) for `B` over `ℚ(√-7)` -/
theorem qexp_sqrt7 (h : Nat) (hh : 2 * (h : A.R) + 1 = 0) (B P ε E1 g : A.R) (hε : A.D ε = 0)
    (hF : A.par 1 0 B (h + 1) = ε * A.D B) (hP : 24 * P + g = E1) (m : Nat) :
    24 * A.dd 1 P B (m + 1 + h) - ε * ((2 * (m : Int) + 1 : Int) : A.R) * E1 * A.dd 1 P B m =
      ε * (24 * A.dd 1 P B (m + 1) - ((2 * (m : Int) + 1 : Int) : A.R) * g * A.dd 1 P B m) :=
  uv0 h hh P B ε E1 g hε hF hP m

/-! ## A model of the two shapes in `ℤ/5` -/

/-- `δ = 1`: `b = q^{(1)}` and `s = q^{(1)}` with another `q_1`, both with `b_2 = ε Ĥ = 3`, `C = 2`; modulo `b_h`,
`2 s_{n+3} = (2n + 2) b_3 s_n + b_2 (2 s_{n+1} - (2n + 2) b_1 s_n)` -/
theorem model_mod_rec1 (n : Nat) :
    2 * qs 3 2 1 4 (n + 1 + 2) = ((2 * (n : Int) + 2 : Int) : Fin 5) * qs 3 2 1 2 (2 + 1) * qs 3 2 1 4 n +
      qs 3 2 1 2 2 * (2 * qs 3 2 1 4 (n + 1) - ((2 * (n : Int) + 2 : Int) : Fin 5) * qs 3 2 1 2 1 * qs 3 2 1 4 n) :=
  mod_rec1 (A := f5) 2 3 2 (qs 3 2 1 2) (qs 3 2 1 4) rfl rfl (R1 3 2 2) (R1 3 2 4) n

/-- `δ = 0` with `b_0 = 1/2 = 3`: `b = 3 q^{(0)}`; modulo `Ĥ`, `b_{k+3} = (2k + 1) 2 b_3 b_k + ε Ĥ (…)` -/
theorem model_mod_rec0 (k : Nat) :
    3 * qs 3 2 0 2 (k + 1 + 2) = ((2 * (k : Int) + 1 : Int) : Fin 5) * (2 * (3 * qs 3 2 0 2 (2 + 1))) * (3 * qs 3 2 0 2 k) +
      3 * (3 * qs 3 2 0 2 (k + 1) - ((2 * (k : Int) + 1 : Int) : Fin 5) * (2 * (3 * qs 3 2 0 2 1)) * (3 * qs 3 2 0 2 k)) := by
  have := mod_rec0 (A := f5) 2 3 2 (fun k => 3 * qs 3 2 0 2 k) (by decide) (fun m => by
    show 3 * qs 3 2 0 2 (m + 1 + 2) = 3 * (3 * qs 3 2 0 2 (m + 1)) + _ * 2 * (3 * qs 3 2 0 2 m)
    rw [R0 3 2 2 m]; grind) k
  grind

/-- the coefficient `2n + 1` for `2n + 2` at `δ = 1` fails at `n = 0` -/
theorem mutant_coeff : ¬ (2 * qs 3 2 1 4 (0 + 1 + 2) = ((2 * (0 : Nat) + 1 : Nat) : Fin 5) * qs 3 2 1 2 (2 + 1) * qs 3 2 1 4 0 +
      qs 3 2 1 2 2 * (2 * qs 3 2 1 4 (0 + 1) - ((2 * (0 : Nat) + 1 : Nat) : Fin 5) * qs 3 2 1 2 1 * qs 3 2 1 4 0)) := by decide

/-- without the modulus term, `2 s_{n+h+1} ≢ (2n + 2) b_{h+1} s_n` in general: the multiple of `b_h` is needed (`n = 0`) -/
theorem mutant_modulus : ¬ (2 * qs 3 2 1 4 (0 + 1 + 2) = ((2 * (0 : Nat) + 2 : Nat) : Fin 5) * qs 3 2 1 2 (2 + 1) * qs 3 2 1 4 0) := by
  decide

end ThetaLaws.Sqrt2.Law174

#print axioms ThetaLaws.Sqrt2.Law174.law174_sqrt3
#print axioms ThetaLaws.Sqrt2.Law174.law174_sqrt7
#print axioms ThetaLaws.Sqrt2.Law174.model_mod_rec0
