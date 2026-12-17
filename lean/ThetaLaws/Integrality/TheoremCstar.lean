import ThetaLaws.Integrality.TheoremI

/-!
# Theorem C\*: the Weierstrass-division step

`proofs/congruences-4.md`, Theorem C\*. Power series over `𝔇` are modeled by their values: a function `F → F`.
What is formalized:

* the root step of the division: a polynomial of degree `< p^e` that vanishes at the `p^e` points `ξ - 1`,
  `ξ^{p^e} = 1`, is zero, so `ν = q ω_e + r` with the claim `ν(ξ - 1) = 0` gives `ν = q ω_e = F L^*`;
* the last step: `L^*(T_m) ≡ L^*(T_1)` gives Theorem C's congruence, as `T_m ≡ T_1 (mod p)`;
* the valuation of `R_n` in the proof of the claim, `v(R_n) = -v(𝒢) - v(P)` for every `n`.

Not formalized here: the claim `ν(ξ - 1) = 0` itself. For `ε = χ_E` it is Theorem V (`TheoremV.lean`), fed in
by `Join.division_V`. Its proof is a limit, `ν(ξ - 1) = lim ν(T_n)`, by continuity of
`ν` and `ν'` on the maximal ideal of `𝔇`, and it rests on Gross 2.3, Katz78 (5.2.26) and Gross §2.5 formula 2); the
continuity is analysis that core Lean does not have here. The existence of the Weierstrass division and the
congruence `L^*(x) ≡ L^*(y)` for `x ≡ y` are hypotheses, as they need the completeness of `𝔇[[T]]`.
-/

namespace ThetaLaws.Integrality.TheoremCstar

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI

variable {F : Type} [CommRing F]

/-! ## Polynomials of bounded degree -/

/-- `Σ_{i<L} c_i y^i` -/
def peval (c : Nat → F) (L : Nat) (y : F) : F := ((List.range L).map (fun i => c i * y ^ i)).sum

theorem lsum_append : ∀ l₁ l₂ : List F, (l₁ ++ l₂).sum = l₁.sum + l₂.sum
  | [], l₂ => by simp only [List.nil_append, List.sum_nil]; grind
  | x :: l₁, l₂ => by simp only [List.cons_append, List.sum_cons, lsum_append l₁ l₂]; grind

theorem lsum_mul_left (a : F) (f : Nat → F) : ∀ l : List Nat, (l.map (fun i => a * f i)).sum = a * (l.map f).sum
  | [] => by simp only [List.map_nil, List.sum_nil]; grind
  | i :: l => by simp only [List.map_cons, List.sum_cons, lsum_mul_left a f l]; grind

theorem lsum_add (f g : Nat → F) : ∀ l : List Nat, (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp only [List.map_nil, List.sum_nil]; grind
  | i :: l => by simp only [List.map_cons, List.sum_cons, lsum_add f g l]; grind

theorem peval_zero (c : Nat → F) (y : F) : peval c 0 y = 0 := by simp [peval]

/-- Horner: `Σ_{i<L+1} c_i y^i = c_0 + y Σ_{i<L} c_{i+1} y^i` -/
theorem peval_succ (c : Nat → F) (L : Nat) (y : F) :
    peval c (L + 1) y = c 0 + y * peval (fun i => c (i + 1)) L y := by
  unfold peval
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, ← lsum_mul_left]
  congr 1
  · rw [Semiring.pow_zero]; grind
  · congr 1; apply List.map_congr_left; intro i _
    simp only [Function.comp, Nat.succ_eq_add_one]; rw [Semiring.pow_succ]; grind

theorem peval_add (c d : Nat → F) (L : Nat) (y : F) :
    peval (fun i => c i + d i) L y = peval c L y + peval d L y := by
  unfold peval; rw [← lsum_add]; congr 1; apply List.map_congr_left; intro i _; grind

theorem peval_smul (a : F) (c : Nat → F) (L : Nat) (y : F) : peval (fun i => a * c i) L y = a * peval c L y := by
  unfold peval; rw [← lsum_mul_left]; congr 1; apply List.map_congr_left; intro i _; grind

/-- padding: degree `< L` is degree `< L + 1` -/
theorem peval_pad (c : Nat → F) (L : Nat) (y : F) :
    peval (fun i => if i < L then c i else 0) (L + 1) y = peval c L y := by
  unfold peval
  rw [List.range_succ, List.map_append, lsum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.lt_irrefl, ↓reduceIte]
  have : (List.range L).map (fun i => (if i < L then c i else 0) * y ^ i) = (List.range L).map (fun i => c i * y ^ i) := by
    apply List.map_congr_left; intro i hi; simp [List.mem_range.1 hi]
  rw [this]; grind

/-- the factor theorem: `f(y) - f(a) = (y - a) g(y)` with `deg g < deg f` -/
theorem factor : ∀ (L : Nat) (c : Nat → F) (a : F), ∃ d : Nat → F,
    ∀ y, peval c (L + 1) y - peval c (L + 1) a = (y - a) * peval d L y
  | 0, c, a => ⟨fun _ => 0, fun y => by
      rw [peval_succ, peval_succ, peval_zero, peval_zero, peval_zero]; grind⟩
  | L + 1, c, a => by
    obtain ⟨d', hd'⟩ := factor L (fun i => c (i + 1)) a
    refine ⟨fun i => c (i + 1) + a * (if i < L then d' i else 0), fun y => ?_⟩
    rw [peval_succ c (L + 1) y, peval_succ c (L + 1) a, peval_add, peval_smul, peval_pad]
    have := hd' y
    generalize peval (fun i => c (i + 1)) (L + 1) y = Py at this ⊢
    generalize peval (fun i => c (i + 1)) (L + 1) a = Pa at this ⊢
    generalize peval d' L y = Dy at this ⊢
    grind

/-- a polynomial of degree `< N` with `N` distinct roots in a domain is zero -/
theorem roots_zero (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) :
    ∀ (N : Nat) (c : Nat → F) (x : Nat → F), (∀ k, k < N → peval c N (x k) = 0) →
      (∀ k l, k < N → l < N → k ≠ l → x k ≠ x l) → ∀ y, peval c N y = 0
  | 0, c, _, _, _, y => peval_zero c y
  | N + 1, c, x, hroot, hdist, y => by
    obtain ⟨d, hd⟩ := factor N c (x 0)
    have h0 := hroot 0 (by omega)
    have hf : ∀ z, peval c (N + 1) z = (z - x 0) * peval d N z := by
      intro z; have := hd z; rw [h0] at this; grind
    have hg : ∀ z, peval d N z = 0 := by
      apply roots_zero domain N d (fun k => x (k + 1))
      · intro k hk
        have h1 := hroot (k + 1) (by omega)
        rw [hf] at h1
        rcases domain _ _ h1 with h | h
        · exfalso; apply hdist (k + 1) 0 (by omega) (by omega) (by omega); grind
        · exact h
      · intro k l hk hl hkl
        exact hdist (k + 1) (l + 1) (by omega) (by omega) (by omega)
    rw [hf, hg]; grind

/-! ## The division step -/

/-- **Theorem C\*, the division.** `ω_e(T) = (1+T)^{p^e} - 1` vanishes at the `p^e` distinct points `ξ - 1`, which
lie in the maximal ideal `M`. If `ν = q ω_e + r` on `M` with `deg r < p^e` (`washington_7_3`, Weierstrass division)
and `ν(ξ - 1) = 0` at each (`claim`), then `r = 0` and `ν = q ω_e`, and with `F = -ω_e v`, `v` a unit (`F_factor`),
`ν = F L^*` on `M` for `L^* = -v^{-1} q`. Power series are their values on `M`. -/
theorem division (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) (M : F → Prop) (P : Nat) (ξ : Nat → F)
    (hξ : ∀ k, k < P → ξ k ^ P = 1 ∧ M (ξ k - 1)) (hdist : ∀ k l, k < P → l < P → k ≠ l → ξ k ≠ ξ l)
    (nu q vv vi Fp : F → F) (c : Nat → F)
    (washington_7_3 : ∀ x, M x → nu x = q x * ((1 + x) ^ P - 1) + peval c P x)
    (claim : ∀ k, k < P → nu (ξ k - 1) = 0)
    (F_factor : ∀ x, M x → Fp x = -((1 + x) ^ P - 1) * vv x) (hv : ∀ x, M x → vv x * vi x = 1) :
    (∀ y, peval c P y = 0) ∧ ∀ x, M x → nu x = Fp x * (-(vi x) * q x) := by
  have hr : ∀ x, peval c P x = 0 := by
    apply roots_zero domain P c (fun k => ξ k - 1)
    · intro k hk
      have := washington_7_3 (ξ k - 1) (hξ k hk).2
      rw [claim k hk, show 1 + (ξ k - 1) = ξ k by grind, (hξ k hk).1] at this
      grind
    · intro k l hk hl hkl h
      exact hdist k l hk hl hkl (by grind)
  refine ⟨hr, fun x hx => ?_⟩
  rw [washington_7_3 x hx, hr, F_factor x hx]
  have := hv x hx
  grind

/-- **Theorem C\*, the last step.** In `𝔇 ⊂ F` with `p𝔇` (`Order O I`): `T_w = (1+p)^{-w} - 1`, so `T_m ≡ T_1`
(`p ∈ p𝔇`, `(1+p)^{-1} ∈ 𝔇`), and `L^*(T_m) ≡ L^*(T_1)` (`ps_congr`, `L^*` a power series over `𝔇`, on the
maximal ideal `M`). The proof of
Theorem C writes `ν(T_m) = F(T_m) u (-Ω_p) A` and `ν(T_1) = F(T_1) (-Ω_p) B`, `u ≡ 1` (`theoremC_values`), with
`F(T_m)`, `F(T_1)` nonzero. Then `A ≡ B (mod p𝔇)`: Theorem C's congruence with no condition on `E_φ`. -/
theorem last_step {O I : F → Prop} (hO : Order O I) (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0)
    (m : Nat) (p pinv : F) (Ip : I p) (opinv : O pinv) (hp : (1 + p) * pinv = 1)
    (M : F → Prop) (hMm : M (pinv ^ m - 1)) (hM1 : M (pinv ^ 1 - 1))
    (nu Fp Ls : F → F) (u Om Omi Aside Bside : F) (oOmi : O Omi) (hOm : Om * Omi = 1) (oA : O Aside)
    (ps_congr : ∀ x y, M x → M y → I (x - y) → I (Ls x - Ls y))
    (hnu : ∀ x, M x → nu x = Fp x * Ls x)
    (hFm : Fp (pinv ^ m - 1) ≠ 0) (hF1 : Fp (pinv ^ 1 - 1) ≠ 0)
    (theoremC_values : nu (pinv ^ m - 1) = Fp (pinv ^ m - 1) * (u * (-Om) * Aside)
      ∧ nu (pinv ^ 1 - 1) = Fp (pinv ^ 1 - 1) * ((-Om) * Bside) ∧ I (u - 1)) :
    I (Aside - Bside) := by
  obtain ⟨h1, h2, hu⟩ := theoremC_values
  -- `(1+p)^{-1} ≡ 1`, so `T_m ≡ T_1`
  have hpi : I (pinv - 1) := by
    have := hO.ineg (hO.imul opinv Ip)
    rwa [show -(pinv * p) = pinv - 1 * ((1 + p) * pinv) by grind, hp, show pinv - 1 * 1 = pinv - 1 by grind] at this
  have hT : I ((pinv ^ m - 1) - (pinv ^ 1 - 1)) := by
    have a := hO.ipow opinv hO.one hpi m
    have b := hO.ipow opinv hO.one hpi 1
    rw [Semiring.one_pow] at a b
    have := hO.isub a b
    rwa [show pinv ^ m - 1 - (pinv ^ 1 - 1) = (pinv ^ m - 1) - (pinv ^ 1 - 1) by grind] at this
  -- cancel `F(T_m)`, `F(T_1)`
  have cancel : ∀ x a b : F, Fp x ≠ 0 → Fp x * a = Fp x * b → a = b := by
    intro x a b hx h
    rcases domain (Fp x) (a - b) (by grind) with h' | h'
    · exact absurd h' hx
    · grind
  have eA : Ls (pinv ^ m - 1) = u * (-Om) * Aside := cancel _ _ _ hFm (by rw [← hnu _ hMm, h1])
  have eB : Ls (pinv ^ 1 - 1) = (-Om) * Bside := cancel _ _ _ hF1 (by rw [← hnu _ hM1, h2])
  have hL := ps_congr _ _ hMm hM1 hT
  rw [eA, eB] at hL
  -- divide by `-Ω_p`
  have := hO.imul (hO.neg oOmi) hL
  have e : -Omi * (u * -Om * Aside - -Om * Bside) = (Om * Omi) * (u * Aside - Bside) := by grind
  rw [e, hOm, show (1 : F) * (u * Aside - Bside) = u * Aside - Bside by grind] at this
  have := hO.iadd this (hO.ineg (hO.imul_right oA hu))
  rwa [show u * Aside - Bside + -((u - 1) * Aside) = Aside - Bside by grind] at this

/-! ## The valuation of `R_n` -/

/-- **Theorem C\*, the claim, the valuation of `R_n`.** `R_n = (±Ω_p/c)^{w_n} λ_{n,𝔭}(2ϑ)/(ε(0, λ_{n,𝔭}) Local)`,
with `Ω_p`, `c` units, `λ_{n,𝔭}(2ϑ)` a root of unity, `ε(0, λ_{n,𝔭}) = λ_{n,𝔭}(p^f) 𝒢` with `v(λ_{n,𝔭}(p)) = -w_n`
(`tate_3_2_6_2`), and `Local = P π̄_𝔭^{f w_n}` with `v(π̄_𝔭) = 1` (`katz_5_2_26`): `v(R_n) = -v(𝒢) - v(P)`, the same
for every `n`. -/
theorem v_R {O : F → Prop} {v : F → Int} (hv : DVal O v) (f w : Nat) (R Q lam2 eps lp G Loc Pk pb : F)
    (hQ : v Q = 0) (hlam : v lam2 = 0) (hR : R * (eps * Loc) = Q ^ w * lam2)
    (tate_3_2_6_2 : eps = lp ^ f * G ∧ v lp = -(w : Int)) (katz_5_2_26 : Loc = Pk * pb ^ (f * w))
    (hlp : lp ≠ 0) (hG : G ≠ 0) (hP : Pk ≠ 0) (hpb : pb ≠ 0) (hvpb : v pb = 1) (hQ0 : Q ≠ 0) (hl0 : lam2 ≠ 0) :
    v R = - v G - v Pk := by
  obtain ⟨he, hvlp⟩ := tate_3_2_6_2
  have heps0 : eps ≠ 0 := by rw [he]; exact hv.ne_zero_mul (hv.pow_ne hlp f) hG
  have hLoc0 : Loc ≠ 0 := by rw [katz_5_2_26]; exact hv.ne_zero_mul hP (hv.pow_ne hpb _)
  have hRHS0 : Q ^ w * lam2 ≠ 0 := hv.ne_zero_mul (hv.pow_ne hQ0 w) hl0
  have hR0 : R ≠ 0 := by intro h; rw [h, show (0 : F) * (eps * Loc) = 0 by grind] at hR; exact hRHS0 hR.symm
  have := congrArg v hR
  rw [hv.mul hR0 (hv.ne_zero_mul heps0 hLoc0), hv.mul heps0 hLoc0, hv.mul (hv.pow_ne hQ0 w) hl0, hv.v_pow hQ0,
    hQ, hlam, he, hv.mul (hv.pow_ne hlp f) hG, hv.v_pow hlp, hvlp, katz_5_2_26, hv.mul hP (hv.pow_ne hpb _),
    hv.v_pow hpb, hvpb] at this
  push_cast at this
  have e : (f : Int) * -(w : Int) + (f : Int) * (w : Int) * 1 = 0 := by rw [Int.mul_one, Int.mul_neg]; omega
  omega

end ThetaLaws.Integrality.TheoremCstar
