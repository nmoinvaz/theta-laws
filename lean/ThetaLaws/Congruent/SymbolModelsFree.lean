import ThetaLaws.Congruent.SymbolModels

/-!
# `gcd(x, y) = 1` follows from `ν π̄² = b + i`

`law3_odd_symbol`, `law3_even_f` and `twist_f` take `ν π̄² = b + i` with `π = x + y i`. If `g = gcd(x, y)`, then
`g² ∣ ν π̄²` in `ℤ[i]`, so `g²` divides the imaginary part 1 of `b + i`, and `g = 1` (`coprime_of_nu`). The models of
`ThetaLaws.Congruent.SymbolModels` took `gcd(x, y) = 1` as an added hypothesis; it is a consequence of the
hypotheses the theorems already have (`law3_odd_symbol_free`, `law3_even_f_free`). In `twist_f`, `π = ϖ κ`, so a
common factor of the parts of `ϖ` divides `x` and `y`, and `ϖ` is coprime too (`twist_f_free`).

The hypothesis is redundant, so no corrected form is needed. See the section `The Jacobi symbol` of `docs/lean.md` and `docs/lean-2.md`.
-/

namespace ThetaLaws.Congruent

open GI

theorem coprime_of_nu {x y b : Int} {ν : GI}
    (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) : Nat.Coprime x.natAbs y.natAbs := by
  have him := congrArg GI.im hν
  simp only [conj, mul_re, mul_im] at him
  obtain ⟨x', hx'⟩ := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left x.natAbs y.natAbs)
  obtain ⟨y', hy'⟩ := Int.ofNat_dvd_left.2 (Nat.gcd_dvd_right x.natAbs y.natAbs)
  have h1 : ((Nat.gcd x.natAbs y.natAbs : Nat) : Int) *
      (((Nat.gcd x.natAbs y.natAbs : Nat) : Int) * (-2 * ν.re * x' * y' + ν.im * (x' * x' - y' * y'))) = 1 := by
    rw [hx', hy'] at him; grind
  have h2 : ((Nat.gcd x.natAbs y.natAbs : Nat) : Int) ∣ 1 := ⟨_, h1.symm⟩
  exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h2)

theorem coprime_of_dvd {x y : Int} (hg : Nat.Coprime x.natAbs y.natAbs) {ϖ κ : GI}
    (hπ : (⟨x, y⟩ : GI) = ϖ * κ) : Nat.Coprime ϖ.re.natAbs ϖ.im.natAbs := by
  have hr := congrArg GI.re hπ
  have hi := congrArg GI.im hπ
  simp only [mul_re, mul_im] at hr hi
  have hdr : ((Nat.gcd ϖ.re.natAbs ϖ.im.natAbs : Nat) : Int) ∣ ϖ.re :=
    Int.ofNat_dvd_left.2 (Nat.gcd_dvd_left _ _)
  have hdi : ((Nat.gcd ϖ.re.natAbs ϖ.im.natAbs : Nat) : Int) ∣ ϖ.im :=
    Int.ofNat_dvd_left.2 (Nat.gcd_dvd_right _ _)
  have hx : ((Nat.gcd ϖ.re.natAbs ϖ.im.natAbs : Nat) : Int) ∣ x := by
    rw [hr]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hdr) (Int.dvd_mul_of_dvd_left hdi)
  have hy : ((Nat.gcd ϖ.re.natAbs ϖ.im.natAbs : Nat) : Int) ∣ y := by
    rw [hi]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left hdr) (Int.dvd_mul_of_dvd_left hdi)
  have := Nat.dvd_gcd (Int.ofNat_dvd_left.1 hx) (Int.ofNat_dvd_left.1 hy)
  rw [hg] at this
  exact Nat.dvd_one.1 this

theorem law3_odd_symbol_free {x y b X Y : Int} {ν u : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hb : b % 2 = 0) (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩))
    (hu : u = ofInt 1 ∨ u = ofInt (-1) ∨ u = I ∨ u = ⟨0, -1⟩) (hXY : (⟨X, Y⟩ : GI) = u * conj ν)
    (hY : Y % 2 = 0) :
    jac (X - b * Y) (x * x + y * y).natAbs = if (x * x + y * y) % 8 = 1 then 1 else -1 :=
  law3_odd_symbol_model hx hxy hb hν hu hXY hY (coprime_of_nu hν)

theorem law3_even_f_free {x y b e f n b' m' : Int} {ν : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hb : b % 2 = 0) (hν : (⟨b, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩))
    (hn : n = x * x + y * y) (hb' : b' = b + n * n) (hm' : m' = ν.norm + 2 * b + n * n)
    (hform : n * n * e * e + 4 * b' * e * f + 4 * m' * (f * f) = 1) :
    jac f n.natAbs = (if n % 8 = 1 then 1 else -1) ∧ jac (2 * f) n.natAbs = 1 :=
  law3_even_f_model hx hxy hb hν (coprime_of_nu hν) hn hb' hm' hform

theorem twist_f_free {x y β e f n : Int} {ν ϖ κ : GI} (hx : x % 2 = 1) (hxy : (x + y) % 4 = 1)
    (hν : (⟨β, 1⟩ : GI) = ν * (conj ⟨x, y⟩ * conj ⟨x, y⟩)) (hn : n = x * x + y * y)
    (hform : n * n * e * e + 4 * β * e * f + 4 * ν.norm * (f * f) = 1)
    (hϖ4 : ϖ.norm % 4 = 1) (hπ : (⟨x, y⟩ : GI) = ϖ * κ) :
    jac f ϖ.norm.natAbs = (if ϖ.norm % 8 = 1 then 1 else -1) ∧ jac (2 * f) ϖ.norm.natAbs = 1 :=
  twist_f_model hx hxy hν hn hform hϖ4 (coprime_of_dvd (coprime_of_nu hν) hπ) hπ

end ThetaLaws.Congruent

#print axioms ThetaLaws.Congruent.coprime_of_nu
#print axioms ThetaLaws.Congruent.coprime_of_dvd
#print axioms ThetaLaws.Congruent.law3_odd_symbol_free
#print axioms ThetaLaws.Congruent.law3_even_f_free
#print axioms ThetaLaws.Congruent.twist_f_free
