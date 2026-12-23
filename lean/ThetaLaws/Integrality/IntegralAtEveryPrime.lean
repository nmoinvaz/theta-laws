import ThetaLaws.Integrality.Join

/-!
# Theorem I′, the last step: integral at every prime is an integer

`proofs/congruences-5.md`, Theorem I′, the last sentence of the proof. `Ñ` is rational (Theorem I part 1) and
`ℓ`-integral at every prime `ℓ`, at `d` (`TheoremIPrime.at_d_full`), at `p` (`TheoremIPrime.at_p`) and at every
other `ℓ` (`Join.at_good_E`). So `Ñ ∈ ℤ`.

The ring `F` stands for `ℂ`, with one ultrametric valuation `v ℓ` and valuation ring `O ℓ` for each prime `ℓ`
(`UVal`, as in Theorem V and `Join.at_good_E`). That `v ℓ` extends the `ℓ`-adic valuation of `ℚ` is `hpos`, `v ℓ (ℓ) > 0`,
and `hext`, `v ℓ (m) = 0` for `m` prime to `ℓ`; `hchar` says that `F` has characteristic 0. `Ñ ∈ ℚ` is
`Nt * q.den = q.num` for a `q : Rat`, whose `num` and `den` are coprime.

* `den_eq_one`: a prime `ℓ` dividing `q.den` gives `v ℓ (Nt) = -v ℓ (q.den) < 0`, since `v ℓ (q.num) = 0`; so `q.den = 1`.
* `int_of_integral`: `Nt = q.num`, an element of `ℤ` in `F`.
* `AtD`, `AtP` and `AtGood` hold the hypotheses of `at_d_full`, `at_p` and `at_good_E` as fields, and `integral` proves
  `O Nt` from them. `theoremIPrime_int` takes them at `d`, at `p` and at every other prime and concludes `Ñ ∈ ℤ`.

The `mutant_*` theorems show that the step fails without the coprimality of `num` and `den`, and without `hext`.
-/

namespace ThetaLaws.Integrality.IntegralAtEveryPrime

open Lean.Grind ThetaLaws.Integrality ThetaLaws.Integrality.TheoremI ThetaLaws.Integrality.TheoremV
open ThetaLaws.Integrality.Phases (uprod)
open ThetaLaws.Integrality.LemmaL (Setting)
open ThetaLaws.Weights (unit phi)

variable {F : Type} [CommRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- `ℓ` is a prime number -/
def IsPrime (ℓ : Nat) : Prop := 2 ≤ ℓ ∧ ∀ m, m ∣ ℓ → m = 1 ∨ m = ℓ

/-- every `n ≥ 2` has a prime divisor -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ ℓ, IsPrime ℓ ∧ ℓ ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hp : ∀ m, m ∣ n → m = 1 ∨ m = n
    · exact ⟨n, ⟨hn, hp⟩, Nat.dvd_refl n⟩
    · have : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n := by
        refine Classical.byContradiction fun h => hp fun m hm => ?_
        refine Classical.byContradiction fun h' => h ⟨m, hm, fun e => h' (Or.inl e), fun e => h' (Or.inr e)⟩
      obtain ⟨m, hm, h1, h2⟩ := this
      have hm0 : m ≠ 0 := by
        rintro rfl
        have := Nat.eq_zero_of_zero_dvd hm
        omega
      have hlt : m < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm) h2
      obtain ⟨ℓ, hℓ, hℓm⟩ := ih m hlt (by omega)
      exact ⟨ℓ, hℓ, Nat.dvd_trans hℓm hm⟩

theorem nat_integral {O : F → Prop} {v : F → Int} (hu : UVal O v) (n : Nat) : O (n : F) := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; exact hu.zero
  | succ n ih =>
    rw [Semiring.natCast_succ]
    exact hu.mem_add ih ((hu.toDVal.mem hu.one_ne).2 (by rw [hu.toDVal.v_one]; exact Int.le_refl _))

theorem natAbs_val {O : F → Prop} {v : F → Int} (hv : DVal O v) (a : Int) (hchar : (a.natAbs : F) ≠ 0)
    (h0 : v (a.natAbs : F) = 0) : (a : F) ≠ 0 ∧ v (a : F) = 0 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) :=
      (congrArg (fun z : Int => (z : F)) h).trans (Ring.intCast_natCast _)
    rw [e]; exact ⟨hchar, h0⟩
  · have e : (a : F) = -(a.natAbs : F) :=
      (congrArg (fun z : Int => (z : F)) h).trans (by rw [Ring.intCast_neg, Ring.intCast_natCast])
    rw [e]
    exact ⟨fun h => hchar (by grind), by rw [hv.v_neg hchar]; exact h0⟩

/-- **a prime in the denominator of `Ñ ∈ ℚ` is a pole**: if `Ñ` is `ℓ`-integral at every prime, `den = 1` -/
theorem den_eq_one {O : Nat → F → Prop} {v : Nat → F → Int} (hu : ∀ ℓ, IsPrime ℓ → UVal (O ℓ) (v ℓ))
    (hchar : ∀ m : Nat, 0 < m → (m : F) ≠ 0) (hpos : ∀ ℓ, IsPrime ℓ → 0 < v ℓ (ℓ : F))
    (hext : ∀ ℓ, IsPrime ℓ → ∀ m : Nat, 0 < m → ¬ ℓ ∣ m → v ℓ (m : F) = 0)
    {Nt : F} (q : Rat) (hq : Nt * (q.den : F) = (q.num : F)) (integral : ∀ ℓ, IsPrime ℓ → O ℓ Nt) : q.den = 1 := by
  refine Classical.byContradiction fun hb => ?_
  obtain ⟨ℓ, hℓ, hdvd⟩ := exists_prime_dvd q.den (by have := Rat.den_pos q; omega)
  obtain ⟨c, hc⟩ := hdvd
  have hden : 0 < q.den := Rat.den_pos q
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.mul_zero] at hc; omega
    · exact h
  have hv := (hu ℓ hℓ).toDVal
  have hℓ0 : (ℓ : F) ≠ 0 := hchar ℓ (by have := hℓ.1; omega)
  have hcF : (c : F) ≠ 0 := hchar c hc0
  have hdenF : (q.den : F) ≠ 0 := hchar _ hden
  have vden : v ℓ (q.den : F) = v ℓ (ℓ : F) + v ℓ (c : F) := by
    rw [hc, Semiring.natCast_mul]
    exact hv.mul hℓ0 hcF
  have vc : 0 ≤ v ℓ (c : F) := (hv.mem hcF).1 (nat_integral (hu ℓ hℓ) c)
  have hnatAbs_pos : 0 < q.num.natAbs := by
    rcases Nat.eq_zero_or_pos q.num.natAbs with h | h
    · have := q.reduced
      rw [h] at this
      exact absurd ((Nat.coprime_zero_left _).mp this) hb
    · exact h
  have hnd : ¬ ℓ ∣ q.num.natAbs := fun h => by
    have := Nat.dvd_gcd h ⟨c, hc⟩
    rw [q.reduced] at this
    exact absurd (Nat.dvd_one.mp this) (by have := hℓ.1; omega)
  obtain ⟨hnum0, vnum⟩ := natAbs_val hv q.num (hchar _ hnatAbs_pos) (hext ℓ hℓ _ hnatAbs_pos hnd)
  have hNt0 : Nt ≠ 0 := fun h => hnum0 (by rw [← hq, h]; grind)
  have hmul := hv.mul hNt0 hdenF
  rw [hq, vnum, vden] at hmul
  have hNt := (hv.mem hNt0).1 (integral ℓ hℓ)
  have := hpos ℓ hℓ
  omega

/-- **`Ñ ∈ ℤ`**: a rational `Ñ`, integral at every prime, is the integer `q.num` -/
theorem int_of_integral {O : Nat → F → Prop} {v : Nat → F → Int} (hu : ∀ ℓ, IsPrime ℓ → UVal (O ℓ) (v ℓ))
    (hchar : ∀ m : Nat, 0 < m → (m : F) ≠ 0) (hpos : ∀ ℓ, IsPrime ℓ → 0 < v ℓ (ℓ : F))
    (hext : ∀ ℓ, IsPrime ℓ → ∀ m : Nat, 0 < m → ¬ ℓ ∣ m → v ℓ (m : F) = 0)
    {Nt : F} (q : Rat) (hq : Nt * (q.den : F) = (q.num : F)) (integral : ∀ ℓ, IsPrime ℓ → O ℓ Nt) :
    q.den = 1 ∧ Nt = (q.num : F) := by
  have h1 := den_eq_one hu hchar hpos hext q hq integral
  refine ⟨h1, ?_⟩
  rw [h1, Semiring.natCast_one] at hq
  rw [← hq]; grind

/-- **a rational number whose denominator has no prime factor is an integer** -/
theorem den_one_of_no_prime (q : Rat) (h : ∀ ℓ, IsPrime ℓ → ¬ ℓ ∣ q.den) : q.den = 1 := by
  refine Classical.byContradiction fun hb => ?_
  obtain ⟨ℓ, hℓ, hd⟩ := exists_prime_dvd q.den (by have := Rat.den_pos q; omega)
  exact h ℓ hℓ hd

/-! ## The three cases -/

/-- the hypotheses of `TheoremIPrime.at_d_full`: `Ñ` is `d`-integral -/
structure AtD (Nt : F) (O I : F → Prop) (v : F → Int) where
  hO : Order O I
  hv : DVal O v
  domain : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0
  Td : Type
  Tp : Type
  tds : List Td
  tps : List Tp
  L : Setting O I v tds tps
  n : Nat
  m : Nat
  hf : phi n = 2 * m
  V : Nat → F
  Y : Nat → F
  Lc : Nat → F
  b : Nat → Tp → F
  c : F
  q4 : F
  ζE : F
  ri : F
  cEi : F
  D4 : F
  D4i : F
  pb : F
  pbi : F
  sp : F
  spi : F
  w : F
  wi : F
  μs : F
  hpb : pb * pbi = 1
  hsp : sp * spi = 1
  hw : w * wi = 1
  hD4 : D4 * D4i = 1
  hμs : μs ^ 2 = 1
  hq4 : q4 ^ 2 = sp
  lemmaA_zeta : ζE ^ 2 = 1 ∨ ζE ^ 2 = -1
  hV : ∀ e, V e = c * D4 * q4 * ζE * Lc e * ri * cEi
  lemmaE_Y : ∀ e, Y e = (w * pb) * Lc e * cEi
  lemmaA_r : c * ri = 2 * D4i
  law63 : Nt = μs * (pb * spi) ^ m * uprod n V
  hww : w ^ 2 = -L.dd
  opb : O pb
  opbi : O pbi
  ob : ∀ e r, O (b e r)
  sum_b : ∀ e, unit n e = true → LemmaL.lsum tps (b e) = 0
  rubin_7_15_crt : ∀ e, unit n e = true →
    Y e = L.h2 * LemmaL.lsum tds (fun s => LemmaL.lsum tps (fun r => L.chiE s * b e r * L.Eu s r))

/-- `Ñ` is `d`-integral -/
theorem AtD.integral {Nt : F} {O I : F → Prop} {v : F → Int} (A : AtD Nt O I v) : O Nt :=
  TheoremIPrime.at_d_full A.hO A.hv A.domain A.L A.hf A.V A.Y A.Lc A.b A.c A.q4 A.ζE A.ri A.cEi A.D4 A.D4i A.pb A.pbi
    A.sp A.spi A.w A.wi A.μs Nt A.hpb A.hsp A.hw A.hD4 A.hμs A.hq4 A.lemmaA_zeta A.hV A.lemmaE_Y A.lemmaA_r A.law63
    A.hww A.opb A.opbi A.ob A.sum_b A.rubin_7_15_crt

/-- the hypotheses of `TheoremIPrime.at_p`: `Ñ` is `p`-integral -/
structure AtP (Nt : F) (O : F → Prop) (v : F → Int) where
  hv : DVal O v
  n : Nat
  m : Nat
  hn : 3 ≤ n
  hf : phi n = 2 * m
  Lc : Nat → F
  Y : Nat → F
  eps : Nat → F
  epsi : Nat → F
  G : Nat → F
  lp : Nat → F
  lam : Nat → F
  lami : Nat → F
  Om : F
  Omi : F
  s : F
  pp : F
  ppi : F
  pb : F
  pbi : F
  σ : F
  w : F
  wi : F
  oOmi : O Omi
  hOm : Om * Omi = 1
  hlam : ∀ e, O (lam e) ∧ O (lami e) ∧ lam e * lami e = 1
  heps : ∀ e, eps e * epsi e = 1
  theoremC : ∀ e, unit n e = true → O (-(Om * lam e * epsi e * Lc e))
  theoremC_propP : ∀ e, unit n e = true → eps e = G e * lp e ∧ lp e ≠ 0 ∧ v (lp e) = -1
  hs : s * s = 1
  hse : ∀ e, unit n e = true → s ^ e = s
  gauss_pair : ∀ e, e < n → unit n e = true → G e * G (n - e) = s ^ e * (pp * pb)
  opp : O pp
  oppi : O ppi
  hpp : pp * ppi = 1
  hpb : pb * pbi = 1
  vpb : v pb = 1
  hσ : σ ^ 2 = 1
  ow : O w
  owi : O wi
  o2 : O 2
  lemmaE_Y : ∀ e, Y e = (w * pb) * Lc e
  const63 : Nt = σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y

/-- `Ñ` is `p`-integral -/
theorem AtP.integral {Nt : F} {O : F → Prop} {v : F → Int} (A : AtP Nt O v) : O Nt :=
  TheoremIPrime.at_p A.hv A.hn A.hf A.Lc A.Y A.eps A.epsi A.G A.lp A.lam A.lami A.Om A.Omi A.s A.pp A.ppi A.pb A.pbi
    A.σ A.w A.wi Nt A.oOmi A.hOm A.hlam A.heps A.theoremC A.theoremC_propP A.hs A.hse A.gauss_pair A.opp A.oppi A.hpp
    A.hpb A.vpb A.hσ A.ow A.owi A.o2 A.lemmaE_Y A.const63

/-- the hypotheses of `Join.at_good_E`: `Ñ` is `ℓ`-integral at `ℓ ∤ dp` -/
structure AtGood (Nt : F) (O : F → Prop) (v : F → Int) where
  hu : UVal O v
  T : Type
  ts : List T
  N : Nat
  n : Nat
  m : Nat
  hN : 2 ≤ N
  xi : Nat → T → F
  E : T → Nat → F
  A : T → Nat → F
  lam : T → Nat → F
  Y : Nat → F
  a1 : F
  h2 : F
  σ : F
  w : F
  wi : F
  pb : F
  pbi : F
  Ni : F
  hσ : σ ^ 2 = 1
  ow : O w
  owi : O wi
  hw : w * wi = 1
  opb : O pb
  opbi : O pbi
  hpb : pb * pbi = 1
  oN : O (N : F)
  oNi : O Ni
  hNi : (N : F) * Ni = 1
  h2_ : 2 * h2 = 1
  rubin_7_15 : ∀ e, unit n e = true → Y e = h2 * (ts.map (fun t => xi e t * E t 1)).sum
  rubin_7_12 : ∀ t i, E t (i + 1) = E t i + E t 1 + A t i
  odd_periodic : ∀ t, E t (N - 1) = -E t 1
  slope : ∀ t i, A t (i + 1) = 1 * (lam t (i + 1) + a1 * h2)
  xi_sum : ∀ e, unit n e = true → (ts.map (xi e)).sum = 0
  oxi : ∀ e t, O (xi e t)
  aec_7_3_1 : ∀ t i, O (lam t (i + 1))
  const63 : Nt = σ * 2 ^ phi n * (wi ^ 2) ^ m * pbi ^ m * uprod n Y

/-- `Ñ` is `ℓ`-integral -/
theorem AtGood.integral {Nt : F} {O : F → Prop} {v : F → Int} (G : AtGood Nt O v) : O Nt :=
  Join.at_good_E G.hu G.ts G.hN G.xi G.E G.A G.lam G.Y G.a1 G.h2 G.σ G.w G.wi G.pb G.pbi G.Ni Nt G.hσ G.ow G.owi G.hw
    G.opb G.opbi G.hpb G.oN G.oNi G.hNi G.h2_ G.rubin_7_15 G.rubin_7_12 G.odd_periodic G.slope G.xi_sum G.oxi G.aec_7_3_1
    G.const63

/-- **Theorem I′, `Ñ ∈ ℤ` in (63)**: `Ñ ∈ ℚ` (`hq`, Theorem I part 1) is integral at `d` (`at_d_full`), at `p` (`at_p`) and
at every other prime (`at_good_E`), so `q.den = 1` and `Ñ = q.num` -/
theorem theoremIPrime_int {O : Nat → F → Prop} {v : Nat → F → Int} (hu : ∀ ℓ, IsPrime ℓ → UVal (O ℓ) (v ℓ))
    (hchar : ∀ m : Nat, 0 < m → (m : F) ≠ 0) (hpos : ∀ ℓ, IsPrime ℓ → 0 < v ℓ (ℓ : F))
    (hext : ∀ ℓ, IsPrime ℓ → ∀ m : Nat, 0 < m → ¬ ℓ ∣ m → v ℓ (m : F) = 0)
    {Nt : F} (q : Rat) (hq : Nt * (q.den : F) = (q.num : F)) (d p : Nat) (hd : IsPrime d) (hp : IsPrime p)
    (I : F → Prop) (atd : AtD Nt (O d) I (v d)) (atp : AtP Nt (O p) (v p))
    (atg : ∀ ℓ, IsPrime ℓ → ℓ ≠ d → ℓ ≠ p → AtGood Nt (O ℓ) (v ℓ)) : q.den = 1 ∧ Nt = (q.num : F) := by
  refine int_of_integral hu hchar hpos hext q hq fun ℓ hℓ => ?_
  by_cases h1 : ℓ = d
  · subst h1; exact atd.integral
  · by_cases h2 : ℓ = p
    · subst h2; exact atp.integral
    · exact (atg ℓ hℓ h1 h2).integral

/-! ## Mutants -/

theorem two_dvd_two : (2 : Nat) ∣ 2 := Nat.dvd_refl 2

/-- integral at every prime but one is not enough: `1/2` has denominator 2, and no prime other than 2 divides it -/
theorem mutant_one_prime_missing : (mkRat 1 2).den = 2 ∧ ∀ ℓ, IsPrime ℓ → ℓ ≠ 2 → ¬ ℓ ∣ (mkRat 1 2).den := by
  have h : (mkRat 1 2).den = 2 := by decide
  refine ⟨h, fun ℓ hℓ hne hd => ?_⟩
  rw [h] at hd
  have := Nat.le_of_dvd (by omega) hd
  have := hℓ.1
  omega

/-- the trivial valuation on `ℚ` -/
theorem trivial_uval : UVal (fun _ : Rat => True) (fun _ : Rat => (0 : Int)) where
  zero := trivial
  one_ne := by decide
  ne_zero_mul := fun hx hy h => by
    rcases Rat.mul_eq_zero.mp h with h | h
    · exact hx h
    · exact hy h
  mul := fun _ _ => rfl
  mem := fun _ => ⟨fun _ => Int.le_refl _, fun _ => trivial⟩
  ultra := fun {x y m} hx hy => by
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · left; rw [hx, hy]; exact Rat.add_zero 0
      · right; exact hy
    · right; exact hx

/-- without `hpos` the step fails: on `ℚ` with the trivial valuation at every prime, `1/2` is integral everywhere,
`v ℓ (ℓ) = 0`, and its denominator is 2; every other hypothesis holds -/
theorem mutant_hpos :
    (∀ ℓ, IsPrime ℓ → UVal (fun _ : Rat => True) (fun _ : Rat => (0 : Int))) ∧
    (∀ ℓ, IsPrime ℓ → ∀ m : Nat, 0 < m → ¬ ℓ ∣ m → (fun _ : Rat => (0 : Int)) (m : Rat) = 0) ∧
    (∀ ℓ, IsPrime ℓ → ¬ 0 < (fun _ : Rat => (0 : Int)) (ℓ : Rat)) ∧ (mkRat 1 2).den ≠ 1 :=
  ⟨fun _ _ => trivial_uval, fun _ _ _ _ _ => rfl, fun _ _ => Int.lt_irrefl 0, by decide⟩

end ThetaLaws.Integrality.IntegralAtEveryPrime

#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.den_eq_one
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.int_of_integral
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.den_one_of_no_prime
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.AtD.integral
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.AtP.integral
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.AtGood.integral
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.theoremIPrime_int
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.mutant_one_prime_missing
#print axioms ThetaLaws.Integrality.IntegralAtEveryPrime.mutant_hpos
