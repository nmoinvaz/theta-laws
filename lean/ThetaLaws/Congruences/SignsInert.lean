import ThetaLaws.Congruences.RootInert

/-!
# Corollary Q and (∗) at the inert fields: the 2-adic identities of `signs.py`

`proofs/congruences.md`, Corollary Q and "The identity (∗)", at `d = 11, 19, 43, 67, 163`. The proof reduces
(53), (58), (62) and (63) to three identities at the unit classes `x` mod 8, with `η = (x, ·)₂` and `e₂` its local
phase in the normalization of Proposition T:

* (53), `N x ≡ 3 (mod 4)`: `e₂(η ω_{1/2}) = -i ζ_E²`;
* (58), `N x ≡ 1 (mod 4)`: `e₂(η ω_{1/2}) (√-d, x)₂ = (2/d) ζ_E²`;
* (62), (63), (∗): `μ(x) = -ζ_E² (√-d, x)₂`, with `μ(x) ≡ π³` or `-π³/√-d (mod 4)` as `N x ≡ 1` or `3 (mod 4)`.

As in `RootInert.lean`, the values are exponents of `ζ₈`, the Gauss sums are exact in `ℤ[ζ₈]`, and the symbol at 2
is any `Symbol2`. `ζ_E² = -1` is Lemma A, whose proof reads the sign from PARI's period lattice; it is the
hypothesis `lemmaA_zetaE_sq`.
-/

namespace ThetaLaws.Congruences.RootInert

namespace Inert

variable (F : Inert)

/-- the bit of `μ(x)`, at the inert fields where `(-d/2) = -1`: `μ ≡ x³` where `N x ≡ 1` and `μ ≡ -x³/√-d` where
`N x ≡ 3 (mod 4)`; 2 if `x³` is not `±1` or `±√-d` mod 4 -/
def muBit (x : Nat) : Nat :=
  let c := F.mul (F.mul x x) x
  let r := (c % 8 % 4, c / 8 % 4)
  if F.norm x % 4 == 1 then (if r == (1, 0) then 0 else if r == (3, 0) then 1 else 2)
  else (if r == (3, 2) then 1 else if r == (1, 2) then 0 else 2)

/-- the three identities at the class `x`, with `zb` the bit of `ζ_E²` -/
def signsAt (sym : Nat × Nat → Nat × Nat → Nat) (zb : Nat) (x : Nat) : Bool :=
  let eta := F.local2 fun y => sym (0, x) (0, y)
  let es := (4 * sym (0, x) (1, 1) * eta.1 + eta.2) % 8
  let hs := sym (0, sqd) (0, x)
  eta.2 < 8 &&
    (if F.norm x % 4 == 3 then es == (6 + 4 * zb) % 8 else (es + 4 * hs) % 8 == (4 * F.leg2 + 4 * zb) % 8) &&
    F.muBit x == (1 + zb + hs) % 2

def signsWith (sym : Nat × Nat → Nat × Nat → Nat) (zb : Nat) : Bool := F.units.all (F.signsAt sym zb)

/-- the control: (53) with `+i` for `-i`, the number of classes with `N x ≡ 3 (mod 4)` where it holds -/
def signsControl : Nat :=
  (F.units.filter fun x =>
    let eta := F.local2 fun y => F.symG (0, x) (0, y)
    F.norm x % 4 == 3 && (4 * F.symG (0, x) (1, 1) * eta.1 + eta.2) % 8 == 6).length

theorem signsWith_congr (hd : F.domOK = true) {sym sym' : Nat × Nat → Nat × Nat → Nat}
    (H : ∀ a b : Nat × Nat, a.1 < 2 → b.1 < 2 → a.2 ∈ F.units → b.2 ∈ F.units → sym a b = sym' a b) (zb : Nat) :
    F.signsWith sym zb = F.signsWith sym' zb := by
  unfold domOK at hd
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨h1, _⟩, hs⟩, _⟩ := hd
  unfold signsWith
  apply all_congr_mem
  intro x hx
  unfold signsAt
  rw [F.local2_congr (fun y hy => H (0, x) (0, y) z2 z2 hx hy), H (0, x) (1, 1) z2 o2 hx h1,
    H (0, sqd) (0, x) z2 z2 hs hx]

theorem Symbol2.signsWith_eq {F : Inert} (S : F.Symbol2) (hc : F.coordOK = true) (hg : F.gramOK = true)
    (hu : F.unitsOK = true) (hd : F.domOK = true) (zb : Nat) : F.signsWith S.hb zb = F.signsWith F.symG zb := by
  apply F.signsWith_congr hd
  intro a b ha hb hya hyb
  obtain ⟨α, y⟩ := a
  obtain ⟨β, z⟩ := b
  simp only at ha hb hya hyb
  unfold symG
  simp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact S.eq_hil hc hg hu ha hb hya hyb

end Inert

theorem signs_d11 : F11.signsWith F11.symG 1 = true := by decide +kernel
theorem signs_d19 : F19.signsWith F19.symG 1 = true := by decide +kernel
theorem signs_d43 : F43.signsWith F43.symG 1 = true := by decide +kernel
theorem signs_d67 : F67.signsWith F67.symG 1 = true := by decide +kernel
theorem signs_d163 : F163.signsWith F163.symG 1 = true := by decide +kernel

/-- **The 2-adic identities of Corollary Q and (∗), at the inert fields.** For `d = 11, 19, 43, 67, 163` and every
quadratic symbol `S` at 2 with the properties of `Symbol2`, the three identities hold at all 48 unit classes mod 8
(24 with `N x ≡ 3` and 24 with `N x ≡ 1 (mod 4)`), given `ζ_E² = -1` (`lemmaA_zetaE_sq`, Lemma A).

This is the check of `signs.py` behind (53), (58) and (62), (63) at these fields. Weaker than the page: as in
`law131_inert`, the statement is an identity of exponents of `ζ₈`, with Tate's evaluation of the phase written
into `signsAt`. `d = 7` and `d = 2` are not formalized. -/
theorem signs_inert (F : Inert) (hF : F ∈ [F11, F19, F43, F67, F163]) (S : F.Symbol2) (zb : Nat)
    (lemmaA_zetaE_sq : zb = 1) : F.signsWith S.hb zb = true := by
  subst lemmaA_zetaE_sq
  obtain ⟨hc, hg, hu, hd⟩ := data_of F hF
  rw [S.signsWith_eq hc hg hu hd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact signs_d11
  · exact signs_d19
  · exact signs_d43
  · exact signs_d67
  · exact signs_d163

/-- The control: (53) with `+i` for `-i` holds at none of the 24 classes with `N x ≡ 3 (mod 4)`. -/
theorem signs_control : [F11, F19, F43, F67, F163].map Inert.signsControl = [0, 0, 0, 0, 0] := by
  decide +kernel

end ThetaLaws.Congruences.RootInert
