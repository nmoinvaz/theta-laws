import ThetaLaws.Integrality.LemmaL

/-!
# Theorem I′: `Ñ ∈ ℤ` in (63)

`proofs/congruences-5.md`, Theorem I′. By Theorem I (`TheoremI.const63`),
`Ñ = σ 2^f (-d)^{-f/2} π̄_𝔭^{-f/2} ∏_e Y_e` with `σ² = 1`. What is formalized:

* at `d`: `v_d((-d)^{-f/2}) = -f/2` against `v_d(∏_e Y_e) ≥ f/2` from Lemma L, so `v_d(Ñ) ≥ 0`;
* at `p`: Theorem I part 3 with the constant of (63), where `√-d` and `2` are `p`-units;
* at `ℓ ∤ dp`: Theorem I part 2 with the constant of (63).

The step from `v_ℓ(Ñ) ≥ 0` at every `ℓ` and `Ñ ∈ ℚ` (Theorem I part 1) to `Ñ ∈ ℤ` is `IntegralAtEveryPrime.theoremIPrime_int`.
-/

namespace ThetaLaws.Integrality.TheoremIPrime

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI ThetaLaws.Integrality.Phases
open ThetaLaws.Integrality.LemmaL (Setting lsum lemmaL)
open ThetaLaws.Weights (unit phi)

variable {F : Type} [CommRing F]

theorem v_sign {O : F → Prop} {v : F → Int} (hv : DVal O v) {σ : F} (hσ : σ ^ 2 = 1) : σ ≠ 0 ∧ v σ = 0 := by
  have hs : σ * σ = 1 := by rw [← hσ]; grind
  have := hv.v_inv hs
  exact ⟨hv.ne_zero_of_mul_eq_one hs, by omega⟩

theorem mem_mul {O : F → Prop} {v : F → Int} (hv : DVal O v) {x y : F} (hx : O x) (hy : O y) : O (x * y) :=
  hv.mem_of_ge (by have := hv.ge_mul (hv.ge_of_mem hx) (hv.ge_of_mem hy); rwa [Int.add_zero] at this)

/-- **Theorem I′ at `d`**, the bookkeeping. `w = √-d` with `w² = -d` and `v(d) = 4u`, so
`v((w^{-2})^{f/2}) = -2fu`, that is `v_d((-d)^{-f/2}) = -f/2`; `σ`, `2` and `π̄_𝔭` are `d`-units; and
`v(Y_e) ≥ 2u` for each `e` (`lemmaL`). Then `Ñ` is `d`-integral. -/
theorem at_d {O : F → Prop} {v : F → Int} (hv : DVal O v) {n m : Nat} (hf : phi n = 2 * m) (u : Int)
    (Y : Nat → F) (σ w wi pb pbi h2 dd Nt : F) (hσ : σ ^ 2 = 1) (hw : w * wi = 1) (hww : w ^ 2 = -dd)
    (vd : v dd = 4 * u) (opb : O pb) (opbi : O pbi) (hpb : pb * pbi = 1) (o2 : O 2) (oh2 : O h2)
    (h2_ : 2 * h2 = 1) (const63 : Nt = σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y)
    (lemmaL : ∀ e, unit n e = true → Ge v (Y e) (2 * u)) : O Nt := by
  obtain ⟨hσ0, vσ⟩ := v_sign hv hσ
  have hw0 := hv.ne_zero_of_mul_eq_one hw
  have hwi0 := hv.ne_zero_of_mul_eq_one (show wi * w = 1 by rw [CommSemiring.mul_comm]; exact hw)
  have hdd0 : dd ≠ 0 := by
    intro h; apply hv.pow_ne hw0 2; rw [hww, h]; grind
  have vw : v w = 2 * u := by
    have := hv.v_pow hw0 2
    rw [hww, hv.v_neg hdd0, vd] at this; push_cast at this; omega
  have vwi : v wi = -(2 * u) := by rw [hv.v_inv hw, vw]
  have h20 : (2 : F) ≠ 0 := hv.ne_zero_of_mul_eq_one h2_
  have v2 : v 2 = 0 := hv.v_unit o2 oh2 h2_
  have vpbi : v pbi = 0 := hv.v_unit opbi opb (by rw [CommSemiring.mul_comm]; exact hpb)
  have hpbi0 := hv.ne_zero_of_mul_eq_one (show pbi * pb = 1 by rw [CommSemiring.mul_comm]; exact hpb)
  have g1 : Ge v ((wi ^ 2) ^ m) (-(4 * ((m : Int) * u))) := by
    right; rw [hv.v_pow (hv.pow_ne hwi0 2), hv.v_pow hwi0, vwi]; push_cast
    rw [show (m : Int) * (2 * -(2 * u)) = -(4 * ((m : Int) * u)) by grind]; exact Int.le_refl _
  have g2 : Ge v (uprod n Y) (4 * ((m : Int) * u)) := by
    have := hv.ge_uprod n Y (2 * u) lemmaL
    rw [hf] at this; push_cast at this
    rwa [show 2 * (m : Int) * (2 * u) = 4 * ((m : Int) * u) by grind] at this
  rw [const63]
  apply hv.mem_of_ge
  have := hv.ge_mul (hv.ge_mul (hv.ge_mul (hv.ge_mul (hv.ge_val (x := σ)) (hv.ge_val (x := 2 ^ phi n))) g1)
    (hv.ge_val (x := pbi ^ m))) g2
  refine hv.ge_mono this ?_
  rw [vσ, hv.v_pow h20, v2, hv.v_pow hpbi0, vpbi]; omega

/-- **Theorem I′ at `d`**, assembled: the constant of (63) (`TheoremI.const63`) and Lemma L for each `e`
(`LemmaL.lemmaL`), with `w = √-d` of square `-d`, give `v_d(Ñ) ≥ 0`. The hypotheses are those of `const63`, the
`e`-free data of Lemma L (`L`), and per `e` the values of `χ^e` (`b e`) and Rubin 7.15 (`rubin_7_15_crt`). -/
theorem at_d_full {O I : F → Prop} (hO : Order O I) {v : F → Int} (hv : DVal O v)
    (domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) {Td Tp : Type} {tds : List Td} {tps : List Tp}
    (L : Setting O I v tds tps) {n m : Nat} (hf : phi n = 2 * m) (V Y Lc : Nat → F) (b : Nat → Tp → F)
    (c q4 ζE ri cEi D4 D4i pb pbi sp spi w wi μs Nt : F) (hpb : pb * pbi = 1) (hsp : sp * spi = 1)
    (hw : w * wi = 1) (hD4 : D4 * D4i = 1) (hμs : μs ^ 2 = 1) (hq4 : q4 ^ 2 = sp)
    (lemmaA_zeta : ζE ^ 2 = 1 ∨ ζE ^ 2 = -1) (hV : ∀ e, V e = c * D4 * q4 * ζE * Lc e * ri * cEi)
    (lemmaE_Y : ∀ e, Y e = (w * pb) * Lc e * cEi) (lemmaA_r : c * ri = 2 * D4i)
    (law63 : Nt = μs * (pb * spi) ^ m * uprod n V)
    (hww : w ^ 2 = -L.dd) (opb : O pb) (opbi : O pbi)
    (ob : ∀ e r, O (b e r)) (sum_b : ∀ e, unit n e = true → lsum tps (b e) = 0)
    (rubin_7_15_crt : ∀ e, unit n e = true →
      Y e = L.h2 * lsum tds (fun s => lsum tps (fun r => L.chiE s * b e r * L.Eu s r))) :
    O Nt := by
  obtain ⟨σ, hσ, hNt⟩ := const63 hf V Y Lc c q4 ζE ri cEi D4 D4i pb pbi sp spi w wi μs Nt hpb hsp hw hD4 hμs hq4
    lemmaA_zeta hV lemmaE_Y lemmaA_r law63
  exact at_d hv hf L.u Y σ w wi pb pbi L.h2 L.dd Nt hσ hw hww L.vd opb opbi hpb (hO.ofNat 2) L.oh2 L.h2_ hNt
    (fun e he => (lemmaL hO hv domain L (b e) (Y e) (ob e) (sum_b e he) (rubin_7_15_crt e he)).2.2)

/-- **Theorem I′ at `p`**: Theorem I part 3 (`TheoremI.part3`), whose hypothesis `theoremC` now holds at every
split `p` by Theorem C\* with Theorem V, applied to `L(φ_e, 1)/c_E` times the `p`-unit `w = √-d`, as
`Y_e = √-d π̄_𝔭 L(φ_e, 1)/c_E` in (63). With `σ`, `2` and `w^{-2}` integral, `Ñ` is `p`-integral. -/
theorem at_p {O : F → Prop} {v : F → Int} (hv : DVal O v) {n m : Nat} (hn : 3 ≤ n) (hf : phi n = 2 * m)
    (Lc Y eps epsi G lp lam lami : Nat → F) (Om Omi s pp ppi pb pbi σ w wi Nt : F)
    (oOmi : O Omi) (hOm : Om * Omi = 1)
    (hlam : ∀ e, O (lam e) ∧ O (lami e) ∧ lam e * lami e = 1)
    (heps : ∀ e, eps e * epsi e = 1)
    (theoremC : ∀ e, unit n e = true → O (-(Om * lam e * epsi e * Lc e)))
    (theoremC_propP : ∀ e, unit n e = true → eps e = G e * lp e ∧ lp e ≠ 0 ∧ v (lp e) = -1)
    (hs : s * s = 1) (hse : ∀ e, unit n e = true → s ^ e = s)
    (gauss_pair : ∀ e, e < n → unit n e = true → G e * G (n - e) = s ^ e * (pp * pb))
    (opp : O pp) (oppi : O ppi) (hpp : pp * ppi = 1) (hpb : pb * pbi = 1) (vpb : v pb = 1)
    (hσ : σ ^ 2 = 1) (ow : O w) (owi : O wi) (o2 : O 2)
    (lemmaE_Y : ∀ e, Y e = (w * pb) * Lc e)
    (const63 : Nt = σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y) : O Nt := by
  have h3 := part3 hv hn hf (fun e => w * Lc e) Y eps epsi G lp lam lami Om Omi s pp ppi pb pbi oOmi hOm hlam heps
    (fun e he => by
      have := mem_mul hv ow (theoremC e he)
      rwa [show w * -(Om * lam e * epsi e * Lc e) = -(Om * lam e * epsi e * (w * Lc e)) by grind] at this)
    theoremC_propP hs hse gauss_pair opp oppi hpp hpb vpb (fun e => by rw [lemmaE_Y]; grind)
  obtain ⟨hσ0, vσ⟩ := v_sign hv hσ
  have oσ : O σ := (hv.mem hσ0).2 (by omega)
  have opow : ∀ {x : F}, O x → ∀ k : Nat, O (x ^ k) := by
    intro x hx k
    induction k with
    | zero => rw [Semiring.pow_zero]; exact (hv.mem hv.one_ne).2 (by rw [hv.v_one]; exact Int.le_refl _)
    | succ k ih => rw [Semiring.pow_succ]; exact mem_mul hv ih hx
  rw [const63, show σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y
    = σ * 2 ^ phi n * (wi ^ 2) ^ m * (pbi ^ m * uprod n Y) by grind]
  exact mem_mul hv (mem_mul hv (mem_mul hv oσ (opow o2 _)) (opow (opow owi 2) m)) h3

/-- **Theorem I′ at `ℓ ∤ dp`**: Theorem I part 2 where `μ = 1` (`TheoremI.part2_good`), with `N_P = dp` an
`ℓ`-unit and `U = σ (-d)^{-f/2} π̄_𝔭^{-f/2}` an `ℓ`-unit. -/
theorem at_good {O : F → Prop} {v : F → Int} (hv : DVal O v) {n m : Nat} (Y S : Nat → F)
    (σ w wi pb pbi P Pi h2 Nt : F) (hσ : σ ^ 2 = 1) (ow : O w) (owi : O wi) (hw : w * wi = 1)
    (opb : O pb) (opbi : O pbi) (hpb : pb * pbi = 1) (oP : O P) (oPi : O Pi) (hP : P * Pi = 1)
    (h2_ : 2 * h2 = 1)
    (lemmaE_slopes : ∀ e, unit n e = true → (2 * P) * Y e = -(1 * S e) ∧ O (S e))
    (const63 : Nt = σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y) : O Nt := by
  obtain ⟨hσ0, vσ⟩ := v_sign hv hσ
  have oσ : O σ := (hv.mem hσ0).2 (by omega)
  have opow : ∀ {x : F}, O x → ∀ k : Nat, O (x ^ k) := by
    intro x hx k
    induction k with
    | zero => rw [Semiring.pow_zero]; exact (hv.mem hv.one_ne).2 (by rw [hv.v_one]; exact Int.le_refl _)
    | succ k ih => rw [Semiring.pow_succ]; exact mem_mul hv ih hx
  have hU : (σ * (wi ^ 2) ^ m * pbi ^ m) * (σ * (w ^ 2) ^ m * pb ^ m) = 1 := by
    have a := pow_inv (wi ^ 2) (w ^ 2) (by rw [← CommSemiring.mul_pow, CommSemiring.mul_comm, hw]; grind) m
    have b := pow_inv pbi pb (by rw [CommSemiring.mul_comm]; exact hpb) m
    have c : σ * σ = 1 := by rw [← hσ]; grind
    calc (σ * (wi ^ 2) ^ m * pbi ^ m) * (σ * (w ^ 2) ^ m * pb ^ m)
        = (σ * σ) * ((wi ^ 2) ^ m * (w ^ 2) ^ m) * (pbi ^ m * pb ^ m) := by grind
      _ = 1 := by rw [a, b, c]; grind
  exact part2_good hv n Y S (σ * (wi ^ 2) ^ m * pbi ^ m) (σ * (w ^ 2) ^ m * pb ^ m) P Pi h2 Nt
    (mem_mul hv (mem_mul hv oσ (opow (opow owi 2) m)) (opow opbi m))
    (mem_mul hv (mem_mul hv oσ (opow (opow ow 2) m)) (opow opb m)) hU oP oPi hP h2_ lemmaE_slopes
    (by rw [const63]; grind)

end ThetaLaws.Integrality.TheoremIPrime
