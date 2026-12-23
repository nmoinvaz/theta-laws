import ThetaLaws.Congruences.RootInertDef
import ThetaLaws.Congruences.RootInertData
import ThetaLaws.Congruences.RootInertModel
import ThetaLaws.Congruences.RootInertCtl
import ThetaLaws.Congruences.RootInertC11
import ThetaLaws.Congruences.RootInertC19
import ThetaLaws.Congruences.RootInertC43
import ThetaLaws.Congruences.RootInertC67
import ThetaLaws.Congruences.RootInertC163

/-!
# (131) and (136) at the inert fields: the class check

`proofs/root-numbers.md`, section "(131) and (136)", at `d = 11, 19, 43, 67, 163`, where 2 is inert. Proposition T
writes `W_j (π̄_𝔫/|π_𝔫|)^{2j+1}` as `i^{2j+1} (-1/𝔫) χ(π_𝔫)` times the phases of Tate's local constants at the
primes `2` and `s = √-d` of `S`. This file computes that right side exactly, at every class of `π_𝔫` mod 8, and
compares it with the law. It is the computation of `local.py`'s `law131`, done again from the definitions.

Every value is a root of unity of order dividing 8, so it is kept as an exponent `k` of `ζ₈ = e^{2πi/8}`, mod 8.
The Gauss sums at 2 are computed exactly in `ℤ[ζ₈]`, and each is checked to be `2^a ζ₈^k`, which gives its phase.

Elements of `𝒪/8`, `𝒪 = ℤ[x]`, `x = (1 + √-d)/2`, `x² = x - C`, `C = (d+1)/4`, are codes `a + 8b` for `a + b x`. The
only data entered is the Gram matrix of the quadratic Hilbert symbol `(·,·)₂` at 2 on a basis of `K₂^*/K₂^{*2}`.
-/

namespace ThetaLaws.Congruences.RootInert

theorem data_of (F : Inert) (h : F ∈ [F11, F19, F43, F67, F163]) :
    F.coordOK = true ∧ F.gramOK = true ∧ F.unitsOK = true ∧ F.domOK = true := by
  have := List.all_eq_true.1 data_inert F h
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- **(131) and (136) at the inert fields.** Let `S` be the quadratic Hilbert symbol at 2, with the properties of
`Symbol2`. At `d = 11, 19, 43, 67, 163`, at each of the 48 classes of `π_𝔫` mod 8, each of the 8 units `u` and
`j = 0, 1, 2`, the right side of Proposition T times `(ūw̄/|uw|)^{2j+1}`, computed from `S` by Tate's local
constants with exact Gauss sums, is `(-1)^j (-d/2) (-1)^{[d ∣ N(D)]}`. Every Gauss sum at 2 is `2^a ζ₈^k`.

This is the finite step of (131) and (136) in `proofs/root-numbers.md`: the class check of `local.py` and the
reduction of Lemma C at 2 to the class mod 8. Weaker than the page: the statement is the identity of the
exponents of `ζ₈` that the computation encodes. The evaluation of each local phase as `ξ^u(c) τ/|τ|` (Tate
(3.2.6.1), (3.2.6.2)), the phase of `τ = 2^a ζ₈^k` as `ζ₈^k`, the phase `((2/d) i)^e` of the Gauss sum at `√-d`,
which rests on Gauss's sign [IR, Ch. 6 §4], and the tame symbols at `√-d` [Neukirch V (3.4)] are written into
`lhsWith`, not derived from a model of `ℂ`. -/
theorem law131_inert (F : Inert) (hF : F ∈ [F11, F19, F43, F67, F163]) (S : F.Symbol2) :
    F.checkWith S.hb = true := by
  obtain ⟨hc, hg, hu, hd⟩ := data_of F hF
  rw [S.checkWith_eq hc hg hu hd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact check_d11
  · exact check_d19
  · exact check_d43
  · exact check_d67
  · exact check_d163

theorem symbol2_nonempty (F : Inert) (hF : F ∈ [F11, F19, F43, F67, F163]) : Nonempty F.Symbol2 := by
  obtain ⟨hc, _, hu, _⟩ := data_of F hF
  exact ⟨F.model hc hu (List.all_eq_true.1 model_inert F hF)⟩

end ThetaLaws.Congruences.RootInert
