import ThetaLaws.Weights.Reach152

/-!
# Where the odd bound of (152) is reached: (156)

`proofs/weights-2-adic.md`, Section 7, Theorem 4. In a run with `Z_0` odd, (152) gives `v(∇^ℓ Z_j) ≥ ℓ + 1` at
odd `ℓ`. Write `q = q_0 + κG` with `G_j = (1 - ρ^j)/2`, so that

`Z_j/C₀ = (1 + t) P_j - κ (GP)_j + (-1)^j (-t P_j + κ (GP)_j)`, `κ = 1 + 2t`, `q_0 = -t`.

With `ρ ≡ 1 (mod 8)`, `GP` lies in `2𝒞` (`InC2`), and three statements follow.

* `law156_alt`, `law156_const`: `∇^ℓ Z_{j+1} = ∇^ℓ Z_j + ∇^{ℓ+1} Z_j`, and Theorem 2 (b) says whether
  `v(∇^{ℓ+1} Z_j) = ℓ + 1`. So at odd `ℓ ≥ 3` the level `ℓ + 1` alternates in `j` where `∇² Z_0 ≡ 4 (mod 8)`
  and is constant in `j` where `8 ∣ ∇² Z_0`. The alternation needs the values in `ℤ₂`, a set `S` whose
  residues mod 2 are 0 and 1 (`Z2`): in `𝔇` the residue field is larger.
* `law156_odd`: where `∇² Z_0 ≡ 4 (mod 8)` and `v(∇^m P) ≥ m + 2` from `m = 4` on, as for `|S| ≤ 2`,
  `∇^{ℓ+4} Z_j ≡ 16 ∇^ℓ Z_j (mod 2^{ℓ+6})` at every `ℓ ≥ 2`: the level `ℓ + 1` has period 4 in `ℓ`.
* `law156_even`: where `8 ∣ ∇² Z_0` and `v(∇^m P) ≥ m + 2` from `m = m₀` on, as for `m₀ = |S| + 2`,
  `∇^{ℓ+2} Z_j ≡ 4 ∇^ℓ Z_j (mod 2^{ℓ+4})` at every `ℓ ≥ max(2, m₀)`: the level is constant in `ℓ` there.

`inD_of_inG` turns `2^s P ∈ InG 0`, Lemma 7, into the growth `v(∇^m P) ≥ m + 2` for `m ≥ s + 2`.
-/

namespace ThetaLaws.Weights.Law156

open Lean.Grind ThetaLaws.Weights ThetaLaws.Weights.TwoAdicSeq ThetaLaws.Weights.Reach152

variable {α : Type} [CommRing α]

/-! ## Differences and `T` -/

theorem nab_nab : ∀ (k i : Nat) (f : Nat → α), nab i (nab k f) = nab (i + k) f
  | 0, _, _ => rfl
  | k + 1, i, f => by
    show nab i (nab k (nabla f)) = nab (i + k + 1) f
    rw [nab_nab k i (nabla f)]; rfl

theorem inD_tpow {a : Nat} {f : Nat → α} (hf : InD a f) : ∀ l, InD (a + l) (Tpow l f)
  | 0 => hf
  | l + 1 => by rw [Tpow_succ']; exact (inD_tpow hf l).tOp

/-- `InD a (nab k f)` read at order `i + k` -/
theorem nab_at {a k : Nat} {f : Nat → α} (hf : InD a (nab k f)) (i j : Nat) :
    Dv (2 : α) (a + i) (nab (i + k) f j) := by
  have := hf i j; rwa [nab_nab] at this

theorem tpow_two (h : Nat → α) (j : Nat) : Tpow 2 h j = 4 * h j + 4 * nabla h j + nab 2 h j := by
  simp only [Tpow, T, nab, nabla]; grind

theorem tpow_four (h : Nat → α) (j : Nat) :
    Tpow 4 h j = 16 * h j + 32 * nabla h j + 24 * nab 2 h j + 8 * nab 3 h j + nab 4 h j := by
  simp only [Tpow, T, nab, nabla]; grind

/-- `T^{ℓ+k} h - c T^ℓ h = T^ℓ (T^k h - c h)`, and `T` raises the class by one -/
theorem tpow_shift {a k : Nat} {c : α} {h : Nat → α} (hh : InD a (fun j => Tpow k h j - c * h j)) (l : Nat) :
    InD (a + l) (fun j => Tpow (l + k) h j - c * Tpow l h j) := by
  have e : ∀ j, Tpow l (fun j => Tpow k h j - c * h j) j = Tpow (l + k) h j - c * Tpow l h j := by
    intro j
    have h4 : (fun j => Tpow k h j - c * h j) = (fun j => Tpow k h j + (-c) * h j) := funext fun j => by grind
    have h1 := congrFun (Tpow_add_fun l (Tpow k h) (fun j => (-c) * h j)) j
    have h2 := congrFun (Tpow_const_mul l (-c) h) j
    have h3 := congrFun (Tpow_comp l k h) j
    rw [h4, h1, h2, h3]; grind
  exact InD.congr e (inD_tpow hh l)

theorem dv_of_eq {n : Nat} {x y : α} (h : x = y) (hy : Dv (2 : α) n y) : Dv (2 : α) n x := h ▸ hy

theorem dv16 : Dv (2 : α) 4 (16 : α) := ⟨1, by grind⟩
theorem dv4 : Dv (2 : α) 2 (4 : α) := ⟨1, by grind⟩

/-- `T⁴h - 16h = 32∇h + 24∇²h + 8∇³h + ∇⁴h` -/
theorem T4_sub {h : Nat → α} (h1 : InD 1 (nabla h)) (h2 : InD 3 (nab 2 h)) (h3 : InD 3 (nab 3 h))
    (h4 : InD 6 (nab 4 h)) : InD 6 (fun j => Tpow 4 h j - 16 * h j) := by
  have d32 : Dv (2 : α) 5 (32 : α) := ⟨1, by grind⟩
  have d24 : Dv (2 : α) 3 (24 : α) := ⟨3, by grind⟩
  have d8 : Dv (2 : α) 3 (8 : α) := ⟨1, by grind⟩
  refine InD.congr (fun j => ?_)
    ((((InD.dv_mul d32 h1).add (InD.dv_mul d24 h2)).add (InD.dv_mul d8 h3)).add h4)
  rw [tpow_four]; grind

/-- `T²h - 4h = 4∇h + ∇²h` -/
theorem T2_sub {a : Nat} {h : Nat → α} (h1 : InD a (nabla h)) (h2 : InD (a + 2) (nab 2 h)) :
    InD (a + 2) (fun j => Tpow 2 h j - 4 * h j) := by
  rw [show a + 2 = 2 + a by omega] at h2 ⊢
  refine InD.congr (fun j => ?_) ((InD.dv_mul dv4 h1).add h2)
  rw [tpow_two]; grind

/-! ## The class `2𝒞` and `G = (1 - ρ^j)/2` -/

/-- `2𝒞`: `v(∇^i f) ≥ i + 1`, and `≥ i + 2` from `i = 2` on -/
def InC2 (f : Nat → α) : Prop := InD 1 f ∧ InD 4 (nab 2 f)

theorem InC2.mul {f g : Nat → α} (hf : InC2 f) (hg : InC g) : InC2 (fun j => f j * g j) := by
  rw [inC_iff] at hg
  refine ⟨InD.mul' hf.1 hg.1, ?_⟩
  refine InD.congr (fun j => (nab2_mul f g j).symm) ?_
  refine InD.add (InD.add ?_ ?_) ?_
  · exact InD.mul' hf.1.shift.shift hg.2
  · exact (InD.mul' hf.1.diff.shift hg.1.diff).two_mul
  · exact InD.mul' hf.2 hg.1

/-- `G_j = (1 - ρ^j)/2` lies in `2𝒞` where `ρ = 1 + 4r ≡ 1 (mod 8)` -/
theorem inC2_G {r : α} (hr : Dv (2 : α) 1 r) : InC2 (halfOneSub r) := by
  have e : nabla (halfOneSub r) = fun j => (-(2 * r)) * (1 + 4 * r) ^ j := by
    funext j; simp only [nabla, halfOneSub]; grind
  have h2r : Dv (2 : α) 2 (-(2 * r)) := by
    obtain ⟨y, hy⟩ := hr; exact ⟨-y, by rw [hy, Semiring.pow_one, Semiring.pow_two]; grind⟩
  have hgeom : ∀ i j, Dv (2 : α) (2 * i + 2) (nab i (nabla (halfOneSub r)) j) := by
    intro i j
    rw [e, nab_geom, show (1 + 4 * r - 1) = (2 : α) ^ 2 * r by rw [Semiring.pow_two]; grind]
    have h4 : Dv (2 : α) (2 * i) (((2 : α) ^ 2 * r) ^ i) := by
      clear j
      induction i with
      | zero => exact Dv.zero_exp _
      | succ i ih =>
        rw [Semiring.pow_succ]
        have := Dv.mul ih (Dv.self_mul (b := (2 : α)) 2 r)
        rwa [show 2 * i + 2 = 2 * (i + 1) by omega] at this
    have := Dv.mul (Dv.mul_right ((1 + 4 * r) ^ j) h2r) h4
    rwa [show 2 + 2 * i = 2 * i + 2 by omega] at this
  have h0 : ∀ j, Dv (2 : α) 1 (halfOneSub r j) := by
    intro j
    induction j with
    | zero => exact Dv.zero _
    | succ j ih =>
      show Dv _ _ (halfOneSub r j - 2 * r * (1 + 4 * r) ^ j)
      exact Dv.sub ih ⟨r * (1 + 4 * r) ^ j, by rw [Semiring.pow_one]; grind⟩
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · match i with
    | 0 => exact h0 j
    | i + 1 => exact Dv.mono (by omega) (hgeom i j)
  · have := hgeom (i + 1) j
    rw [show nab i (nab 2 (halfOneSub r)) j = nab (i + 1) (nabla (halfOneSub r)) j by
      rw [nab_nab]; rfl]
    exact Dv.mono (by omega) this

/-! ## The split of `Z` -/

/-- `Z_j/C₀ = (1 + t) P_j - κ (GP)_j + (-1)^j (-t P_j + κ (GP)_j)` -/
theorem zseq_split (C0 t r : α) (P : Nat → α) :
    Zseq C0 t r P = fun j => C0 * ((fun j => (1 + t) * P j + (-(1 + 2 * t)) * (halfOneSub r j * P j)) j +
      sgn j * (fun j => (-t) * P j + (1 + 2 * t) * (halfOneSub r j * P j)) j) := by
  funext j
  rw [Zseq_eq]
  have h2 := two_halfOneSub r j
  simp only [halfSeq]
  grind

theorem nab_zseq (C0 t r : α) (P : Nat → α) (m j : Nat) :
    nab m (Zseq C0 t r P) j = C0 * (((1 + t) * nab m P j + (-(1 + 2 * t)) * nab m (fun j => halfOneSub r j * P j) j)
      + sgn m * (sgn j * ((-t) * Tpow m P j + (1 + 2 * t) * Tpow m (fun j => halfOneSub r j * P j) j))) := by
  rw [zseq_split, nab_split, nab_add_apply, nab_const_mul_apply, nab_const_mul_apply]
  have h1 := congrFun (Tpow_add_fun m (fun j => (-t) * P j) (fun j => (1 + 2 * t) * (halfOneSub r j * P j))) j
  have h2 := congrFun (Tpow_const_mul m (-t) P) j
  have h3 := congrFun (Tpow_const_mul m (1 + 2 * t) (fun j => halfOneSub r j * P j)) j
  rw [h1, h2, h3]

theorem sgn_add_two (l : Nat) : (sgn (l + 2) : α) = sgn l := by
  rw [sgn_succ, sgn_succ]; grind

theorem sgn_add_four (l : Nat) : (sgn (l + 4) : α) = sgn l := by
  rw [show l + 4 = l + 2 + 2 by omega, sgn_add_two, sgn_add_two]

/-! ## Period 4 where `∇² Z_0 ≡ 4 (mod 8)` -/

/-- **Theorem 4 (b)**: where `t` is odd (`q_0` odd), `ρ ≡ 1 (mod 8)` and `v(∇^m P) ≥ m + 2` from `m = 4` on,
`∇^{ℓ+4} Z_j ≡ 16 ∇^ℓ Z_j (mod 2^{ℓ+6})` at every `ℓ ≥ 2` and `j` -/
theorem period4 {C0 t r : α} {P : Nat → α} (hP : InC P) (hP4 : InD 6 (nab 4 P)) (ht : Dv (2 : α) 1 (1 + t))
    (hr : Dv (2 : α) 1 r) (l : Nat) (hl : 2 ≤ l) (j : Nat) :
    Dv (2 : α) (l + 6) (nab (l + 4) (Zseq C0 t r P) j - 16 * nab l (Zseq C0 t r P) j) := by
  have hg := InC2.mul (inC2_G hr) hP
  have hC := hP
  rw [inC_iff] at hC
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  -- the `P` part
  have d1 : Dv (2 : α) (l' + 2 + 6) ((1 + t) * (nab (l' + 2 + 4) P j - 16 * nab (l' + 2) P j)) := by
    have a := nab_at hP4 (l' + 2) j
    have b := Dv.mul (dv16 (α := α)) (nab_at hC.2 l' j)
    have := Dv.mul ht (Dv.sub (Dv.mono (n := l' + 2 + 5) (by omega) a) (Dv.mono (n := l' + 2 + 5) (by omega) b))
    rwa [show 1 + (l' + 2 + 5) = l' + 2 + 6 by omega] at this
  -- the `GP` part
  have d2 : Dv (2 : α) (l' + 2 + 6) (nab (l' + 2 + 4) (fun j => halfOneSub r j * P j) j -
      16 * nab (l' + 2) (fun j => halfOneSub r j * P j) j) := by
    have a := nab_at hg.2 (l' + 2 + 2) j
    have b := Dv.mul (dv16 (α := α)) (nab_at hg.2 l' j)
    exact Dv.sub (Dv.mono (by omega) a) (Dv.mono (by omega) b)
  -- the `T` parts
  have hTP : InD 6 (fun j => Tpow 4 P j - 16 * P j) :=
    T4_sub hC.1.diff hC.2 (by rw [nab_succ']; exact hC.2.diff.mono (by omega)) hP4
  have hTg : InD 6 (fun j => Tpow 4 (fun j => halfOneSub r j * P j) j - 16 * (halfOneSub r j * P j)) := by
    refine T4_sub (hg.1.diff.mono (by omega)) (hg.2.mono (by omega))
      (by rw [nab_succ']; exact hg.2.diff.mono (by omega)) ?_
    intro i j; have := nab_at hg.2 (i + 2) j
    rwa [show i + 2 + 2 = i + 4 by omega, show 4 + (i + 2) = 6 + i by omega, ← nab_nab] at this
  have d3 := (tpow_shift hTP (l' + 2)) 0 j
  have d4 := (tpow_shift hTg (l' + 2)) 0 j
  simp only [nab] at d3 d4
  have := Dv.mul_left C0 (Dv.add (Dv.add d1 (Dv.mul_left (-(1 + 2 * t)) d2))
    (Dv.mul_left (sgn (l' + 2) * sgn j) (Dv.add (Dv.mul_left (-t) (Dv.mono (by omega) d3))
      (Dv.mul_left (1 + 2 * t) (Dv.mono (by omega) d4)))))
  refine dv_of_eq ?_ this
  rw [nab_zseq, nab_zseq, sgn_add_four]; grind

/-! ## Period 2 where `8 ∣ ∇² Z_0` -/

/-- **Theorem 4 (c)**: where `t` is even (`q_0` even), `ρ ≡ 1 (mod 8)` and `v(∇^m P) ≥ m + 2` from `m = m₀` on,
`∇^{ℓ+2} Z_j ≡ 4 ∇^ℓ Z_j (mod 2^{ℓ+4})` at every `ℓ ≥ max(2, m₀)` and `j` -/
theorem period2 {C0 t r : α} {P : Nat → α} {m0 : Nat} (hP : InC P) (hPm : InD (m0 + 2) (nab m0 P))
    (ht : Dv (2 : α) 1 t) (hr : Dv (2 : α) 1 r) (l : Nat) (hl : 2 ≤ l) (hm : m0 ≤ l) (j : Nat) :
    Dv (2 : α) (l + 4) (nab (l + 2) (Zseq C0 t r P) j - 4 * nab l (Zseq C0 t r P) j) := by
  have hg := InC2.mul (inC2_G hr) hP
  have hC := hP
  rw [inC_iff] at hC
  have d1 : Dv (2 : α) (l + 4) ((1 + t) * (nab (l + 2) P j - 4 * nab l P j)) := by
    have a := nab_at hPm (l + 2 - m0) j
    have b := Dv.mul (dv4 (α := α)) (nab_at hPm (l - m0) j)
    rw [show l + 2 - m0 + m0 = l + 2 by omega] at a
    rw [show l - m0 + m0 = l by omega] at b
    exact Dv.mul_left _ (Dv.sub (Dv.mono (by omega) a) (Dv.mono (by omega) b))
  have d2 : Dv (2 : α) (l + 4) (nab (l + 2) (fun j => halfOneSub r j * P j) j -
      4 * nab l (fun j => halfOneSub r j * P j) j) := by
    have a := nab_at hg.2 l j
    have b := Dv.mul (dv4 (α := α)) (nab_at hg.2 (l - 2) j)
    rw [show l - 2 + 2 = l by omega] at b
    exact Dv.sub (Dv.mono (by omega) a) (Dv.mono (by omega) b)
  have hTP : InD 3 (fun j => Tpow 2 P j - 4 * P j) := T2_sub (a := 1) hC.1.diff hC.2
  have hTg : InD 4 (fun j => Tpow 2 (fun j => halfOneSub r j * P j) j - 4 * (halfOneSub r j * P j)) :=
    T2_sub (a := 2) hg.1.diff hg.2
  have d3 := (tpow_shift hTP l) 0 j
  have d4 := (tpow_shift hTg l) 0 j
  simp only [nab] at d3 d4
  have d3' := Dv.mul (Dv.neg ht) d3
  have := Dv.mul_left C0 (Dv.add (Dv.add d1 (Dv.mul_left (-(1 + 2 * t)) d2))
    (Dv.mul_left (sgn l * sgn j) (Dv.add (Dv.mono (by omega) d3')
      (Dv.mul_left (1 + 2 * t) (Dv.mono (by omega) d4)))))
  refine dv_of_eq ?_ this
  rw [nab_zseq, nab_zseq, sgn_add_two]; grind

/-! ## From the class of Lemma 7 -/

/-- `2^s P ∈ InG 0` gives `v(∇^m P) ≥ m + 2` from `m = s + 2` on -/
theorem inD_of_inG (D : TwoDVR α) {s : Nat} {P : Nat → α} (hG : InG 0 (fun j => 2 ^ s * P j)) (m : Nat)
    (hm : s + 2 ≤ m) : InD (m + 2) (nab m P) := by
  intro i j
  rw [nab_nab]
  have h := hG (i + m) j
  rw [nab_const_mul_apply, show 2 * (i + m) + 0 = s + (2 * (i + m) - s) by omega, D.dv_pow_mul_iff] at h
  exact Dv.mono (by omega) h

/-! ## Values in `ℤ₂` -/

/-- the values lie in `ℤ₂ ⊂ 𝔇`: a set closed under differences and halving whose residues mod 2 are 0 and 1 -/
structure Z2 (S : α → Prop) : Prop where
  sub : ∀ x y, S x → S y → S (x - y)
  half : ∀ x a, S x → x = 2 * a → S a
  res : ∀ x, S x → Dv (2 : α) 1 x ∨ Dv (2 : α) 1 (x - 1)

theorem Z2.add {S : α → Prop} (hS : Z2 S) {x y : α} (hx : S x) (hy : S y) : S (x + y) := by
  have h0 : S (y - y) := hS.sub y y hy hy
  have := hS.sub x (y - y - y) hx (hS.sub _ _ h0 hy)
  rwa [show x - (y - y - y) = x + y by grind] at this

theorem Z2.nab {S : α → Prop} (hS : Z2 S) : ∀ (i : Nat) {Z : Nat → α}, (∀ j, S (Z j)) → ∀ j, S (nab i Z j)
  | 0, _, hZ, j => hZ j
  | i + 1, _, hZ, j => Z2.nab hS i (fun j => hS.sub _ _ (hZ (j + 1)) (hZ j)) j

theorem Z2.pow_half {S : α → Prop} (hS : Z2 S) : ∀ (n : Nat) {x : α}, S x → Dv (2 : α) n x →
    ∃ a, x = 2 ^ n * a ∧ S a
  | 0, x, hx, _ => ⟨x, by rw [Semiring.pow_zero]; grind, hx⟩
  | n + 1, x, hx, ⟨b, hb⟩ => by
    have hb' : x = 2 * (2 ^ n * b) := by rw [hb, Semiring.pow_succ]; grind
    obtain ⟨a, ha, hSa⟩ := Z2.pow_half hS n (hS.half _ _ hx hb') (Dv.self_mul n b)
    exact ⟨a, by rw [hb', ha, Semiring.pow_succ]; grind, hSa⟩

/-- with residues 0 and 1: if `v(x), v(y) ≥ n` and `v(y) = n`, then `v(x + y) > n` exactly where `v(x) = n` -/
theorem alt_core (D : TwoDVR α) {S : α → Prop} (hS : Z2 S) {x y : α} (hx : S x) (hy : S y) (n : Nat)
    (hxn : Dv (2 : α) n x) (hyn : Dv (2 : α) n y) (hy' : ¬ Dv (2 : α) (n + 1) y) :
    Dv (2 : α) (n + 1) (x + y) ↔ ¬ Dv (2 : α) (n + 1) x := by
  obtain ⟨a, rfl, ha⟩ := hS.pow_half n hx hxn
  obtain ⟨b, rfl, hb⟩ := hS.pow_half n hy hyn
  rw [show (2 : α) ^ n * a + 2 ^ n * b = 2 ^ n * (a + b) by grind, D.dv_pow_mul_iff, D.dv_pow_mul_iff] at *
  have hb1 : Dv (2 : α) 1 (b - 1) := (hS.res b hb).resolve_left hy'
  rcases hS.res a ha with h | h
  · refine ⟨fun hab => absurd ?_ hy', fun hn => absurd h hn⟩
    have := Dv.sub hab h; rwa [show a + b - a = b by grind] at this
  · have hab : Dv (2 : α) 1 (a + b) := by
      have := Dv.add (Dv.add h hb1) (Dv.pow_self (b := (2 : α)) 1)
      rwa [Semiring.pow_one, show a - 1 + (b - 1) + 2 = a + b by grind] at this
    refine ⟨fun _ ha1 => hy' ?_, fun _ => hab⟩
    have h1 := Dv.sub ha1 h; rw [show a - (a - 1) = 1 by grind] at h1
    have := Dv.add hb1 h1; rwa [show b - 1 + 1 = b by grind] at this

/-! ## In a run -/

/-- `q_0 = -t` is even or odd: `∇² Z_0/4 ≡ C₀ q_0 P_0 (mod 2)` and both `∇² Z_0/4` and `Z_0 = C₀ P_0` lie in `ℤ₂` -/
theorem t_res (D : TwoDVR α) {S : α → Prop} (hS : Z2 S) {C0 t r : α} {P : Nat → α}
    (hP : InC P) (hZ : ∀ j, S (Zseq C0 t r P j)) (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) :
    Dv (2 : α) 1 t ∨ Dv (2 : α) 1 (1 + t) := by
  have hq := InC.halfSeq t r
  have hA : InC (fun j => (1 - halfSeq t r j) * P j) :=
    InC.mul (InC.congr (fun j => by grind) (InC.add (InC.const 1) (InC.const_mul (-1) hq))) hP
  have hB : InC (fun j => halfSeq t r j * P j) := InC.mul hq hP
  have h := theorem2_even (C0 := C0) hA hB 1 (Nat.le_refl 1) 0
  rw [← Zseq_fun] at h
  have h2 : Dv (2 : α) 2 (nab 2 (Zseq C0 t r P) 0) := by
    rw [Zseq_fun]; exact theorem2a hA hB 2 0
  obtain ⟨a, ha, hSa⟩ := hS.pow_half 2 (hS.nab 2 hZ 0) h2
  have hq0 : halfSeq t r 0 = -t := by simp only [halfSeq, halfOneSub]; rw [Semiring.pow_zero]; grind
  rw [ha, hq0, sgn_even (by decide : 0 % 2 = 0)] at h
  have hZ00 := hZ 0
  rw [Zseq_zero] at hZ0 hZ00
  have h' : Dv (2 : α) 3 (2 ^ 2 * (a + t * (C0 * P 0))) := by
    rw [show (2 : α) ^ 2 * (a + t * (C0 * P 0)) = 2 ^ 2 * a - C0 * (1 * (2 ^ (2 * 1) * (-t * P 0))) by grind]
    exact h
  rw [show 3 = 2 + 1 from rfl, D.dv_pow_mul_iff] at h'
  have hz1 : Dv (2 : α) 1 (C0 * P 0 - 1) := (hS.res _ hZ00).resolve_left hZ0
  rcases hS.res a hSa with h0 | h0
  · left
    have := Dv.sub h' h0; rw [show a + t * (C0 * P 0) - a = t * (C0 * P 0) by grind] at this
    exact (D.prime _ _ this).resolve_right hZ0
  · right
    have := Dv.sub (Dv.sub h' h0) (Dv.mul_left t hz1)
    rwa [show a + t * (C0 * P 0) - (a - 1) - t * (C0 * P 0 - 1) = 1 + t by grind] at this

/-- `ρ ≡ 1 (mod 8)`: (152) at `ℓ = 3` gives `ρ ≡ κ² (mod 8)` by Theorem 2 (c), and `κ² ≡ 1 (mod 8)` as `t` is
even or odd -/
theorem r_even (D : TwoDVR α) {S : α → Prop} (hS : Z2 S) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α}
    (hP : InC P) (hZ : ∀ j, S (Zseq C0 t r P j)) (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0))
    (h1 : ∀ j, Dv (2 : α) 2 (nabla (Zseq C0 t r P) j)) (h3 : Dv (2 : α) 4 (nab 3 (Zseq C0 t r P) 0)) :
    Dv (2 : α) 1 r := by
  have hc3 := (theorem2c D hc hP hZ0 1 (Nat.le_refl 1) 0 (h1 0)).1 h3
  rw [show (1 + 4 * r) - (1 + 2 * t) * (1 + 2 * t) = 2 ^ 2 * (r - t * (1 + t)) by
    rw [Semiring.pow_two]; grind, show 3 = 2 + 1 from rfl, D.dv_pow_mul_iff] at hc3
  have htt : Dv (2 : α) 1 (t * (1 + t)) := by
    rcases t_res D hS hP hZ hZ0 with h | h
    · exact Dv.mul_right _ h
    · exact Dv.mul_left _ h
  have := Dv.add hc3 htt; rwa [show r - t * (1 + t) + t * (1 + t) = r by grind] at this

/-- **(156)**, in `j`: where `∇² Z_0 ≡ 4 (mod 8)`, at every odd `ℓ ≥ 3` the level `v(∇^ℓ Z_j) = ℓ + 1` holds at
`j + 1` exactly where it fails at `j`, so at the `j` of one parity -/
theorem law156_alt (D : TwoDVR α) {S : α → Prop} (hS : Z2 S) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α}
    (hP : InC P) (hZ : ∀ j, S (Zseq C0 t r P j)) (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0))
    (h1 : ∀ j, Dv (2 : α) 2 (nabla (Zseq C0 t r P) j)) (h3 : Dv (2 : α) 4 (nab 3 (Zseq C0 t r P) 0))
    (h2 : ¬ Dv (2 : α) 3 (nab 2 (Zseq C0 t r P) 0)) (k : Nat) (hk : 1 ≤ k) (j : Nat) :
    Dv (2 : α) (2 * k + 3) (nab (2 * k + 1) (Zseq C0 t r P) (j + 1)) ↔
      ¬ Dv (2 : α) (2 * k + 3) (nab (2 * k + 1) (Zseq C0 t r P) j) := by
  have hx := law152 D hc hP hZ0 h1 h3 (2 * k + 1) j (by omega)
  rw [show 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 2 by omega] at hx
  obtain ⟨hy, hy'⟩ := reach_even_run D hc hP hZ0 h2 (k + 1) (by omega) j
  rw [show 2 * (k + 1) = 2 * k + 2 by omega] at hy hy'
  have e : nab (2 * k + 1) (Zseq C0 t r P) (j + 1) =
      nab (2 * k + 1) (Zseq C0 t r P) j + nab (2 * k + 2) (Zseq C0 t r P) j := by
    have := congrFun (nab_succ' (2 * k + 1) (Zseq C0 t r P)) j
    simp only [nabla] at this
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at this
    grind
  rw [e]
  exact alt_core D hS (hS.nab _ hZ j) (hS.nab _ hZ j) (2 * k + 2) hx hy hy'

/-- **(156)**, in `j`: where `8 ∣ ∇² Z_0`, at every odd `ℓ ≥ 3` the level `ℓ + 1` is the same at every `j` -/
theorem law156_const (D : TwoDVR α) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α} (hP : InC P)
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) (h2 : Dv (2 : α) 3 (nab 2 (Zseq C0 t r P) 0)) (k : Nat) (j : Nat) :
    Dv (2 : α) (2 * k + 3) (nab (2 * k + 1) (Zseq C0 t r P) (j + 1)) ↔
      Dv (2 : α) (2 * k + 3) (nab (2 * k + 1) (Zseq C0 t r P) j) := by
  have hy := (theorem2b' D hc hP hZ0 (k + 1) (by omega) j).2 h2
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, nab_succ'] at hy
  simp only [nabla] at hy
  exact (Dv.sub_iff hy)

/-- **(156)**, in `ℓ`, where `∇² Z_0 ≡ 4 (mod 8)` and `v(∇^m P) ≥ m + 2` from `m = 4` on (`|S| ≤ 2`): at every
`ℓ ≥ 2` and `j`, `v(∇^{ℓ+4} Z_j) ≥ ℓ + 6` exactly where `v(∇^ℓ Z_j) ≥ ℓ + 2`. With `law156_alt`, at odd `ℓ ≥ 3`
the parity of the `j` where the bound of (152) is reached depends only on `ℓ mod 4`. -/
theorem law156_odd (D : TwoDVR α) {S : α → Prop} (hS : Z2 S) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α}
    (hP : InC P) (hP4 : InD 6 (nab 4 P)) (hZ : ∀ j, S (Zseq C0 t r P j)) (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0))
    (h1 : ∀ j, Dv (2 : α) 2 (nabla (Zseq C0 t r P) j)) (h3 : Dv (2 : α) 4 (nab 3 (Zseq C0 t r P) 0))
    (h2 : ¬ Dv (2 : α) 3 (nab 2 (Zseq C0 t r P) 0)) (l : Nat) (hl : 2 ≤ l) (j : Nat) :
    Dv (2 : α) (l + 6) (nab (l + 4) (Zseq C0 t r P) j) ↔ Dv (2 : α) (l + 2) (nab l (Zseq C0 t r P) j) := by
  have ht : Dv (2 : α) 1 (1 + t) := by
    refine (t_res D hS hP hZ hZ0).resolve_left (fun h => h2 ?_)
    refine (theorem2b D hc hP hZ0 1 (Nat.le_refl 1) 0).2 ?_
    simp only [halfSeq, halfOneSub]; rw [Semiring.pow_zero]
    have := Dv.neg h; rwa [show -t = 0 - t * 1 by grind] at this
  have E := period4 (C0 := C0) hP hP4 ht (r_even D hS hc hP hZ hZ0 h1 h3) l hl j
  rw [Dv.sub_iff E, show (16 : α) * nab l (Zseq C0 t r P) j = 2 ^ 4 * nab l (Zseq C0 t r P) j by grind,
    show l + 6 = 4 + (l + 2) by omega, D.dv_pow_mul_iff]

/-- **(156)**, in `ℓ`, where `8 ∣ ∇² Z_0` and `v(∇^m P) ≥ m + 2` from `m = m₀` on: at every `ℓ ≥ max(2, m₀)` and
`j`, `v(∇^{ℓ+2} Z_j) ≥ ℓ + 4` exactly where `v(∇^ℓ Z_j) ≥ ℓ + 2`. With `law156_const`, at odd `ℓ ≥ max(3, m₀)`
the bound of (152) is reached at every `ℓ` and `j` or at none. -/
theorem law156_even (D : TwoDVR α) {S : α → Prop} (hS : Z2 S) {C0 c t r : α} (hc : c * C0 = 1) {P : Nat → α}
    {m0 : Nat} (hP : InC P) (hPm : InD (m0 + 2) (nab m0 P)) (hZ : ∀ j, S (Zseq C0 t r P j))
    (hZ0 : ¬ Dv (2 : α) 1 (Zseq C0 t r P 0)) (h1 : ∀ j, Dv (2 : α) 2 (nabla (Zseq C0 t r P) j))
    (h3 : Dv (2 : α) 4 (nab 3 (Zseq C0 t r P) 0)) (h2 : Dv (2 : α) 3 (nab 2 (Zseq C0 t r P) 0)) (l : Nat)
    (hl : 2 ≤ l) (hm : m0 ≤ l) (j : Nat) :
    Dv (2 : α) (l + 4) (nab (l + 2) (Zseq C0 t r P) j) ↔ Dv (2 : α) (l + 2) (nab l (Zseq C0 t r P) j) := by
  have ht : Dv (2 : α) 1 t := by
    have h := (theorem2b D hc hP hZ0 1 (Nat.le_refl 1) 0).1 h2
    simp only [halfSeq, halfOneSub] at h; rw [Semiring.pow_zero] at h
    have := Dv.neg h; rwa [show -(0 - t * 1) = t by grind] at this
  have E := period2 (C0 := C0) hP hPm ht (r_even D hS hc hP hZ hZ0 h1 h3) l hl hm j
  rw [Dv.sub_iff E, show (4 : α) * nab l (Zseq C0 t r P) j = 2 ^ 2 * nab l (Zseq C0 t r P) j by grind,
    show l + 4 = 2 + (l + 2) by omega, D.dv_pow_mul_iff]

end ThetaLaws.Weights.Law156
