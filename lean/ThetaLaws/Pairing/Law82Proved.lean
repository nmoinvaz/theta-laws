import ThetaLaws.Pairing.Law82
import ThetaLaws.Pairing.OcticClassical

/-!
# Law (82) with Euler's criterion and the octic symbol proved

`Inputs82` of `Law82.lean` holds the symbols `(σ/𝔓)` and `(σ'/𝔓')` as two `SymbolsAtP` structures, whose fields are
Euler's criterion and the definition of `(2/p)₈`. `OcticClassical.lean` builds `SymbolsAtP.model` from a root
`r⁴ ≡ -2 (mod p)` of a prime `p ≡ 9 (mod 16)`, with `(σ/𝔓)` the Legendre symbol `leg r p`.

* `theta_eq_proved`: `Θ₂(ν, ν) = -(2/p)₈` with the structures replaced by the roots `rI`, `rII` and their congruences;
  Hilbert reciprocity in `L` and `L'` (`ReciprocityL`) stays a hypothesis, at `leg rI p` and `leg rII p`;
* `law82_proved`: `V₁(𝔭) ≡ 8 (mod 16)` exactly when `(σ/𝔓) = -1`, that is `(2/p)₈ = 1`.

Primality of `p`, the norm of `λ`, is added. See `docs/lean-2.md`, the section "Classical inputs in the law tables".
-/

namespace ThetaLaws.Pairing

open ThetaLaws.Congruences ThetaLaws.Congruent

/-- the inputs of (82) with the symbol structures built from the roots -/
def Inputs82.ofRoots (P : Prime82) (hpr : IsPrime P.p) (rI rII : Int) (hrI : (P.p : Int) ∣ rI ^ 4 + 2)
    (hrII : (P.p : Int) ∣ rII ^ 4 + 2) (F : FisherKernel) (S : ShaInputs F) (formula : FisherFormula P F)
    (recI : ReciprocityL (leg rI P.p)) (recI_w : recI.atW = P.M.hilL 1 (P.A.emb P.b0) (P.A.emb P.b1))
    (recII : ReciprocityL (leg rII P.p))
    (recII_w : recII.atW = P.M.hilL (-1) (P.A.emb P.c0) (P.A.emb P.c1)) : Inputs82 P where
  F := F
  S := S
  formula := formula
  symI := SymbolsAtP.model hpr P.hp rI hrI
  symII := SymbolsAtP.model hpr P.hp rII hrII
  recI := recI
  recI_w := recI_w
  recII := recII
  recII_w := recII_w

/-- **`Θ₂(ν, ν) = -(2/p)₈`**, with `(2/p)₈` the sign of `2^{(p-1)/8}` and `(σ/𝔓) = (rI/p)` -/
theorem theta_eq_proved (P : Prime82) (hpr : IsPrime P.p) (rI rII : Int) (hrI : (P.p : Int) ∣ rI ^ 4 + 2)
    (hrII : (P.p : Int) ∣ rII ^ 4 + 2) (F : FisherKernel) (S : ShaInputs F) (formula : FisherFormula P F)
    (recI : ReciprocityL (leg rI P.p)) (recI_w : recI.atW = P.M.hilL 1 (P.A.emb P.b0) (P.A.emb P.b1))
    (recII : ReciprocityL (leg rII P.p))
    (recII_w : recII.atW = P.M.hilL (-1) (P.A.emb P.c0) (P.A.emb P.c1)) :
    F.theta nuE nuE = leg rI P.p :=
  have := theta_eq P (Inputs82.ofRoots P hpr rI rII hrI hrII F S formula recI recI_w recII recII_w)
  this.trans (sigma_symbol_model hpr P.hp rI hrI).symm

/-- **Law (82)**: `V₁(𝔭) ≡ 8 (mod 16)` exactly when `(σ/𝔓) = (rI/p) = -1` -/
theorem law82_proved (P : Prime82) (hpr : IsPrime P.p) (rI rII : Int) (hrI : (P.p : Int) ∣ rI ^ 4 + 2)
    (hrII : (P.p : Int) ∣ rII ^ 4 + 2) (F : FisherKernel) (S : ShaInputs F) (formula : FisherFormula P F)
    (recI : ReciprocityL (leg rI P.p)) (recI_w : recI.atW = P.M.hilL 1 (P.A.emb P.b0) (P.A.emb P.b1))
    (recII : ReciprocityL (leg rII P.p))
    (recII_w : recII.atW = P.M.hilL (-1) (P.A.emb P.c0) (P.A.emb P.c1)) :
    S.V1 % 16 = 8 ↔ leg rI P.p = -1 := by
  have h : S.V1 % 16 = 8 ↔ (SymbolsAtP.model hpr P.hp rI hrI).oct = 1 :=
    law82 P (Inputs82.ofRoots P hpr rI rII hrI hrII F S formula recI recI_w recII recII_w)
  have hs := sigma_symbol_model hpr P.hp rI hrI
  rw [h]
  rcases (SymbolsAtP.model hpr P.hp rI hrI).oct_pm with h1 | h1 <;> rw [h1] at hs <;> simp [hs, h1]

end ThetaLaws.Pairing

#print axioms ThetaLaws.Pairing.Inputs82.ofRoots
#print axioms ThetaLaws.Pairing.theta_eq_proved
#print axioms ThetaLaws.Pairing.law82_proved
