import ThetaLaws.TwoAdic.F2
import ThetaLaws.TwoAdic.Floor
import ThetaLaws.TwoAdic.Inert
import ThetaLaws.TwoAdic.InertData
import ThetaLaws.TwoAdic.Psi11
import ThetaLaws.TwoAdic.Psi19
import ThetaLaws.TwoAdic.Psi43
import ThetaLaws.TwoAdic.Psi67
import ThetaLaws.TwoAdic.Psi163
import ThetaLaws.TwoAdic.Lemma7
import ThetaLaws.TwoAdic.Lemma14
import ThetaLaws.TwoAdic.Lemma15
import ThetaLaws.TwoAdic.Lemma15Cases
import ThetaLaws.TwoAdic.Laws15
import ThetaLaws.TwoAdic.Zeta8Data
import ThetaLaws.TwoAdic.Zeta8
import ThetaLaws.TwoAdic.Redei2Data
import ThetaLaws.TwoAdic.Redei2

/-!
# The finite parts of the 2-adic proofs

Core Lean only, no Mathlib. `proofs/two-adic.md` proves the 2-adic laws from the BSD formula of Burungale–Flach, the
2-converse of Burungale–Tian, Schaefer's local orders and the Cassels–Tate pairing, with Python scripts that reduce
each Selmer group to finitely many local cases and check every case with PARI. This library checks the finite part:
the Selmer functions, the claims at every case, and the steps from them to the laws. The cited theorems stay
hypotheses, fields of a structure named after their source (`Cited`, `Lemma14Setting`, `Lemma7Setting`).

Classes mod squares are bit vectors (`F2.lean`). The PARI tables (Hilbert symbols, classes, local images) are entered
as data (`InertData.lean`, from `lean/scripts/two_adic_tables.py`), checked for consistency (`InertTables.ok`), and
tied to the true local data by a hypothesis `pari`. Every check is kernel `decide`; no `native_decide`, no `sorry`.

## Formalized, by step of the proof

**Theorem 1, Lemmas 5 and 6, and the floor laws (123)–(125)** (`Floor.lean`):

* `Cited`: the hypotheses `burungaleFlach` (Theorem 1), `cassels` (Lemma 5) and `burungaleTian` (Lemma 6).
* `floor_law`, `at_floor_iff`, `past_floor`: where `L = 0`, `ρ ≥ 1`; where `L ≠ 0`, `v₂(V_u) ≥ f + ρ` with equality
  to `f` exactly at `ρ = 0`.

**The Selmer function `Ψ` at the inert fields** (`Inert.lean`, `Psi11.lean` … `Psi163.lean`):

* `psi`: `Ψ(c, b, s, X, w, τ)` of `inert1.py`, the dimension of the preimage of the local images under the ten
  generators of Lemma 14.
* `tables11_ok` … `tables163_ok`: the entered tables pass `InertTables.ok`.
* `psi_tab11` … `psi_tab163`: Lean's `Ψ` equals `inert1.py`'s `Psi.dim` at all 16,384 cases of each field.

**Lemma 7 and (72), (73), (103)–(107) at `n = 0`** (`Lemma7.lean`, with `inert0.py`):

* `psi0_printed`: Lean's `Ψ₀` gives the `ρ` that `inert0.py` prints at all 320 cases.
* `lemma7_cases`: at every case `Ψ₀` is even and is 0 exactly where the rule of the table holds.
* `lemma7`: `dim Sel₂` is even and is 0 exactly where the rule holds, given `pari` and `schaefer`.
* `law72_n0`: at `n = 0`, `v₂(V_u) = c` exactly where the rule holds; elsewhere `L = 0` or `v₂(V_u) > c`.
* `psi0_64`: at `d = 43, 163`, `u = 1`, `k₃` even and `σ = −1`, `ρ = 2`; at `u = 1`, `ρ ≥ 1` at every case.

**Lemma 14, (64) and (74)** (`Lemma14.lean`, with `inert1.py`):

* `galois_on_roots`: a Galois element changes an even set of the signs of `±√υ₁ ± √υ₂ ± √υ₃` and fixes a root only
  when it is 1; `quartic_of_roots`: the quartic of these roots.
* `frob_ok_43`, `frob_ok_163`: the Frobenius mask has sign product 1, and is not 1 exactly where `noRoot` holds.
* `lemma14_cases_43`, `lemma14_cases_163`: at all 16,384 cases, `Ψ` is even, the image at `𝔭_i` has order 4, and
  `Ψ = 0` exactly where `g` has no root and, at `k₃` even, `w = 1`.
* `rho_values_43`, `rho_values_163`: the values of `ρ` met are those `inert1.py` prints.
* `lemma14_43`, `lemma14_163`: the lemma, given `pari`, `schaefer`, `reciprocity` and `wParity`.
* `law74_one_split_43`, `law74_one_split_163`: (74), and (64) at `k = 1`, where one `𝔭_i` splits in `L`.

## Weaker than the written proof

* `rank` is Gaussian elimination; that it computes the dimension is not proved in Lean.
* The reductions of Lemmas 7 and 14 to `Ψ₀` and `Ψ` (the descent, Schaefer's orders, the reciprocity steps) are the
  hypotheses `schaefer` and `reciprocity`; Lean checks the functions and the cases, not those reductions.
* The PARI tables are data; `pari` says they are the true local data. Only their consistency is checked.
* Lemma 3 (`E_D(K)[2] = 0` at the inert fields) enters the law theorems as the argument `lemma3`.

## Disagreements with the Python

`inert1.py` and `two-adic.md` count 32,768 cases per field at Lemma 14; the cases are `128 · 4 · 2 · 2 · 4 · 2 =
16,384` per field, 32,768 over `d = 43` and 163 together. The values agree at every case.
-/
