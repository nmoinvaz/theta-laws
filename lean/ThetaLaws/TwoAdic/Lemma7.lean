import ThetaLaws.TwoAdic.InertData
import ThetaLaws.TwoAdic.Floor

/-!
# Lemma 7: the inert fields where no `𝔭_i` splits in `L`

`proofs/two-adic.md`, Lemma 7 and the proof of (72), (73), (103)–(107), with `proofs/two_adic/inert0.py`. At `n = 0`
every `𝔭_i` is inert in `L`, and `dim Sel₂(E_D/K)` is a function `Ψ₀(u, v, σ, τ)` of the unit `u`, `v = [k₃ odd]`, the
sign `σ` of `π_𝔫³ ≡ σ√−d^{k₃} (mod 4)` and the class `τ` of `y = wπ_𝔫` at 2. `inert0.py` evaluates it at the 320
cases, five fields by 8 units, 2 parities, 2 signs and 2 classes, and checks the rule of the table of (72), (73),
(103)–(107). Lean recomputes `Ψ₀` from the tables, checks it against the printed values, and checks the rule.
-/

namespace ThetaLaws.TwoAdic

/-- `Ψ₀(u, v, σ, τ)`: `u` indexes `1, −1, √−d, −√−d, 2, −2, 2√−d, −2√−d`, `σ = +1, −1` is `sg = 0, 1`, and `τ = 0, 1`
for `y ≡ 1, 1 + 4ω` at 2. Over the seven `{2, √−d}`-generators of `L`, the norm must be a square and the class must
lie in the images at 2 and `√−d` of the class of `D = uy`: `u` times `y`, which has valuation `v` and residue symbol
`σ` at `√−d`. -/
def psi0 (T : InertTables) (u v sg tau : Nat) : Nat :=
  let cl2 := T.u2.getD u 0 ^^^ (tau * T.eta2)
  let cld := T.ud.getD u 0 ^^^ (v + 2 * sg)
  let cols := (T.normBase.zip (T.cBase.zip T.dBase)).map fun (n, cb, dc) => vcol n cb dc 0
  let U := (((T.img2.getD cl2 []).drop 1).take 2).map (· <<< 4) ++
    (((T.imgD.getD cld []).drop 1).take 2).map (· <<< 12)
  7 + rank U - rank (cols ++ U)

/-- the five inert fields -/
def inertFields : List InertTables := [tables11, tables19, tables43, tables67, tables163]

/-- `inert0.py`'s printed `ρ`, as `(d, u, v, ρ at σ = +1, ρ at σ = −1)`, the same at both classes at 2 -/
def inert0Printed : List (Nat × Nat × Nat × Nat × Nat) :=
  [(11, 0, 0, 1, 0), (11, 0, 1, 0, 0), (11, 4, 0, 1, 0), (11, 4, 1, 0, 0), (11, 6, 0, 1, 1), (11, 6, 1, 0, 0),
   (11, 1, 0, 0, 1), (11, 1, 1, 0, 0), (11, 5, 0, 0, 1), (11, 5, 1, 0, 0), (11, 7, 0, 1, 1), (11, 7, 1, 0, 0),
   (11, 3, 0, 0, 0), (11, 3, 1, 0, 1), (11, 2, 0, 0, 0), (11, 2, 1, 1, 0), (19, 0, 0, 1, 0), (19, 0, 1, 0, 0),
   (19, 4, 0, 1, 2), (19, 4, 1, 1, 1), (19, 6, 0, 0, 0), (19, 6, 1, 0, 1), (19, 1, 0, 0, 1), (19, 1, 1, 0, 0),
   (19, 5, 0, 2, 1), (19, 5, 1, 1, 1), (19, 7, 0, 0, 0), (19, 7, 1, 1, 0), (19, 3, 0, 0, 0), (19, 3, 1, 0, 1),
   (19, 2, 0, 0, 0), (19, 2, 1, 1, 0), (43, 0, 0, 1, 2), (43, 0, 1, 1, 1), (43, 4, 0, 1, 0), (43, 4, 1, 0, 0),
   (43, 6, 0, 0, 0), (43, 6, 1, 1, 0), (43, 1, 0, 2, 1), (43, 1, 1, 1, 1), (43, 5, 0, 0, 1), (43, 5, 1, 0, 0),
   (43, 7, 0, 0, 0), (43, 7, 1, 0, 1), (43, 3, 0, 1, 1), (43, 3, 1, 2, 1), (43, 2, 0, 1, 1), (43, 2, 1, 1, 2),
   (67, 0, 0, 1, 0), (67, 0, 1, 0, 0), (67, 4, 0, 1, 0), (67, 4, 1, 0, 0), (67, 6, 0, 1, 1), (67, 6, 1, 0, 0),
   (67, 1, 0, 0, 1), (67, 1, 1, 0, 0), (67, 5, 0, 0, 1), (67, 5, 1, 0, 0), (67, 7, 0, 1, 1), (67, 7, 1, 0, 0),
   (67, 3, 0, 0, 0), (67, 3, 1, 0, 1), (67, 2, 0, 0, 0), (67, 2, 1, 1, 0), (163, 0, 0, 1, 2), (163, 0, 1, 1, 1),
   (163, 4, 0, 1, 0), (163, 4, 1, 0, 0), (163, 6, 0, 0, 0), (163, 6, 1, 1, 0), (163, 1, 0, 2, 1),
   (163, 1, 1, 1, 1), (163, 5, 0, 0, 1), (163, 5, 1, 0, 0), (163, 7, 0, 0, 0), (163, 7, 1, 0, 1),
   (163, 3, 0, 1, 1), (163, 3, 1, 2, 1), (163, 2, 0, 1, 1), (163, 2, 1, 1, 2)]

/-- **Lean's `Ψ₀` against `inert0.py`**: at all 320 cases, `Ψ₀ = 2ρ` with `ρ` as printed -/
theorem psi0_printed : inert0Printed.all (fun (d, u, v, r1, r2) => inertFields.all fun T =>
    T.d != d || [0, 1].all fun tau => psi0 T u v 0 tau == 2 * r1 && psi0 T u v 1 tau == 2 * r2) = true := by
  decide +kernel

/-- the printed list covers every field, unit and parity once -/
theorem inert0Printed_complete : inertFields.all (fun T => (List.range 8).all fun u => [0, 1].all fun v =>
    (inert0Printed.filter fun (d, u', v', _, _) => d == T.d && u' == u && v' == v).length == 1) = true := by
  decide

/-- The table of (72), (73), (103)–(107), as in `laws/heegner23.py`: per law, the unit, its fields, the parity `b`
of `k₃` where the rule has a sign, whether the other parity has a law (not at (107)), and the sign `σ` per field
(0 where the rule holds always). -/
def laws0 : List (Nat × List Nat × Nat × Bool × List (Nat × Int)) :=
  [(0, [11, 19, 67], 0, true, [(11, -1), (19, -1), (67, -1)]),
   (1, [11, 19, 67], 0, true, [(11, 1), (19, 1), (67, 1)]),
   (2, [11, 19, 67], 1, true, [(11, -1), (19, -1), (67, -1)]),
   (3, [11, 19, 67], 1, true, [(11, 1), (19, 1), (67, 1)]),
   (4, [11, 43, 67, 163], 0, true, [(11, -1), (43, -1), (67, -1), (163, -1)]),
   (5, [11, 43, 67, 163], 0, true, [(11, 1), (43, 1), (67, 1), (163, 1)]),
   (6, [19, 43, 163], 1, true, [(19, 1), (43, -1), (163, -1)]),
   (7, [19, 43, 163], 1, true, [(19, -1), (43, 1), (163, 1)]),
   (6, [11, 67], 1, false, [(11, 0), (67, 0)]),
   (7, [11, 67], 1, false, [(11, 0), (67, 0)])]

/-- the rule at `(d, u, v)`, as `inert0.rules`: 0 where `ρ ≥ 1` at every `n = 0` (no law, or the other parity of
(107)), 1 where `ρ = 0` always, 2 where `ρ = 0 ⟺ σ = +1`, 3 where `ρ = 0 ⟺ σ = −1` -/
def rule0 (d u v : Nat) : Nat :=
  laws0.foldl (fun r (lu, fields, b, other, sig) =>
    if lu = u ∧ d ∈ fields then
      (if v ≠ b then (if other then 1 else 0)
       else match (sig.lookup d).getD 0 with | 1 => 2 | -1 => 3 | _ => 1)
    else r) 0

/-- `ρ = 0` is allowed by the rule at the sign `sg` -/
def ruleAllows (r sg : Nat) : Bool := r == 1 || (r == 2 && sg == 0) || (r == 3 && sg == 1)

/-- **Lemma 7, the cases** (`inert0.py`): at all 320 cases `Ψ₀` is even, and `Ψ₀ = 0` exactly where the rule of the
table holds, at both classes at 2 -/
theorem lemma7_cases : inertFields.all (fun T => (List.range 8).all fun u => [0, 1].all fun v => [0, 1].all fun sg =>
    [0, 1].all fun tau => psi0 T u v sg tau % 2 == 0 &&
      ((psi0 T u v sg tau == 0) == ruleAllows (rule0 T.d u v) sg)) = true := by
  decide +kernel

/-- One modulus `𝔫` of Lemma 7 at an inert field, with `n = 0`, and what the proof takes from outside Lean. -/
structure Lemma7Setting (T : InertTables) where
  /-- the unit, `v = [k₃ odd]`, `sg = [σ = −1]` and the class `τ` of `y` at 2 -/
  u : Nat
  v : Nat
  sg : Nat
  tau : Nat
  hu : u < 8
  hv : v < 2
  hsg : sg < 2
  htau : tau < 2
  /-- `dim Sel₂(E_D/K)` -/
  selDim : Nat
  /-- the true local data of the field -/
  loc : InertTables
  /-- **PARI**: the local data are the tables of the `Descent` of `laws/heegner35.py`, exported by
  `lean/scripts/two_adic_tables.py`, with the classes of the units at 2 and `√−d` by `ideallog` and the residue
  symbol. -/
  pari : loc = T
  /-- **Schaefer**, [arXiv:1507.08324](https://arxiv.org/abs/1507.08324), Lemma 3.8, with the descent of
  `heegner35.py` and the steps of Lemma 7: at `n = 0` each `𝔭_i` is inert in `L` and drops out by the norm, what is
  left is the `{2, √−d}`-units of `L`, and the images at 2 and `√−d` found by the search are whole by Schaefer's
  order 4. The class of `y` is `1` or `1 + 4ω` at 2 and has symbol `σ` at `√−d`. So `dim Sel₂ = Ψ₀`. -/
  schaefer : selDim = psi0 loc u v sg tau

/-- **Lemma 7 with the rule** (d any inert field). `dim Sel₂` is even, and `ρ = 0` exactly where the rule of the table
of (72), (73), (103)–(107) holds.

Formalized with the hypotheses `pari` and `schaefer` of `Lemma7Setting`; Lean checks `Ψ₀` and the rule at the 320
cases, not the descent behind them. -/
theorem lemma7 {T : InertTables} (hT : T ∈ inertFields) (x : Lemma7Setting T) :
    x.selDim % 2 = 0 ∧ (x.selDim = 0 ↔ ruleAllows (rule0 T.d x.u x.v) x.sg = true) := by
  have h := List.all_eq_true.mp lemma7_cases T hT
  have hu : x.u ∈ List.range 8 := List.mem_range.mpr x.hu
  have h := List.all_eq_true.mp h x.u hu
  have mem2 : ∀ n, n < 2 → n ∈ [0, 1] := fun n hn => by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have h := List.all_eq_true.mp h x.v (mem2 _ x.hv)
  have h := List.all_eq_true.mp h x.sg (mem2 _ x.hsg)
  have h := List.all_eq_true.mp h x.tau (mem2 _ x.htau)
  rw [x.schaefer, x.pari]
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  simp

/-- **(72), (73), (103)–(107) at `n = 0`.** With `c` the constant of the law's line, `v₂(V_u) = c` exactly where the
rule holds; elsewhere the value vanishes or `v₂(V_u) > c`. At `n ≥ 1` the floor `c + n` of (125) is past `c`.

Formalized with the hypotheses of `Lemma7Setting`, `Cited` and `lemma3` (`dim Sel₂ = 2ρ`, Lemma 3). -/
theorem law72_n0 {T : InertTables} (hT : T ∈ inertFields) (x : Lemma7Setting T) (t : Twist) {c : Int}
    (lemma3 : x.selDim = 2 * t.rho) (h : Cited t c) :
    ((¬ t.Lzero ∧ t.v2V = c) ↔ ruleAllows (rule0 T.d x.u x.v) x.sg = true) ∧
      (ruleAllows (rule0 T.d x.u x.v) x.sg = false → t.Lzero ∨ c + 1 ≤ t.v2V) := by
  have ⟨_, hL⟩ := lemma7 hT x
  have ⟨a, b⟩ := at_floor_iff h
  have hr : t.rho = 0 ↔ ruleAllows (rule0 T.d x.u x.v) x.sg = true := by
    rw [← hL, lemma3]; omega
  refine ⟨a.trans hr, fun hf => b fun h0 => ?_⟩
  have := hr.mp h0
  rw [hf] at this
  exact absurd this (by decide)

/-- At `d = 43, 163`, `u = 1`, `k₃` even and `σ = −1`, `ρ = 2` at both classes at 2: where `g` of (64) has one root,
`n = 0` and `16 ∣ W`. And `ρ ≥ 1` at every case at `u = 1`, so `4 ∣ U`, `8 ∣ W` at `n = 0`. -/
theorem psi0_64 : [tables43, tables163].all (fun T => [0, 1].all fun tau => psi0 T 0 0 1 tau == 4 &&
    [0, 1].all fun v => [0, 1].all fun sg => 2 ≤ psi0 T 0 v sg tau) = true := by
  decide +kernel

end ThetaLaws.TwoAdic
