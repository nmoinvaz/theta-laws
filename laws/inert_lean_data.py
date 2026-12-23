"""Lean data for Theorem K of (256): the eight base cases of one admissible α at each of the 48 pairs.

For each pair (d, q) the script takes the first solution α of the norm condition, as inert_256_kappa.py does, and
writes for the eight classes x = (x₁, x₂, x₃), numbered c = x₁ + 2 x₂ + 4 x₃, the triple (m, t, n): m the least member
of the class, t = [s = 2] from ellrank, n the number of primes of n(m) at which α is a nonsquare mod 𝔓_p. It writes
b₃ = [v_𝔔(α) odd] and the exponents (b₁, b₂) of u*. The Lean file has one table and one theorem per pair; Lean checks
the classes, the affine form and the law from these data (lean/ThetaLaws/Ternary/Inert256K.lean).

usage: cd laws && uv run --with numpy --with sympy --with cypari2 python inert_lean_data.py [--d 11 ...]
       [--workers 3] [--json OUT.json] [--lean OUT.lean]
"""

import argparse
import json
import time

import cypari2

import inert_256_kappa as K
import inert_256_q as Q
from inert_256_fit import eight_classes, family
from inert_257 import inert_primes

ORDER = [(c & 1, c >> 1 & 1, c >> 2 & 1) for c in range(8)]


def pair_data(pari, d, q, D, fam, res):
    reps = eight_classes(pari, d, q, fam)
    base = K.classes_by_coords(pari, q, reps, fam)
    pari.setrand(1)
    Lq, sel, G, W, f = Q.selmer_step(pari, d, q, D, reps)
    D["L"] = Lq
    i2 = [i for i in G if i not in f["xe"]][0]
    sols, kernel, prs = Q.norm_solutions(pari, D, d, q, sel[i2], even=False)
    al = sols[0]
    b3 = K.parity_at_degree(pari, D, al, prs, 1).pop()
    rows = []
    for x in ORDER:
        m = base[x]
        rows.append((m, int(res[m][2] == 2), Q.count_s(pari, D, al, fam[m], {})))
    A = (rows[0][1] + rows[0][2]) % 2
    b1 = (rows[1][1] + rows[1][2] + A) % 2
    b2 = (rows[2][1] + rows[2][2] + A) % 2
    return dict(d=d, q=q, rows=rows, b3=b3, A=A, b1=b1, b2=b2)


def lean_pair(P):
    d, q = P["d"], P["q"]
    tag = f"{d}_{q}"
    rows = "\n".join(f"  | {c} => ({m}, {t}, {n})" for c, (m, t, n) in enumerate(P["rows"][:-1]))
    last = P["rows"][-1]
    return f"""/-- the eight base cases at `(d, q) = ({d}, {q})`, by class `c = x₁ + 2x₂ + 4x₃`: `(m, t, n)` -/
def tbl_{tag} : Nat → Nat × Nat × Nat
{rows}
  | _ => ({last[0]}, {last[1]}, {last[2]})

theorem table_{tag} : Table3 {q} {P['A']} {P['b1']} {P['b2']} {P['b3']} tbl_{tag} := by
  unfold Table3
  decide +kernel

/-- (256) at `({d}, {q})` with `κ = {P['A']}`: the three base cases and `b₃ = {P['b3']}` fix `κ_c(α)`, and the law
holds for `α* = α u*` -/
theorem law256_{tag} {{Fam : Nat → Prop}} {{t n n' : Nat → Nat}} {{Φ₂ Φq : Nat → Nat → Nat}} {{a₂ : Nat}}
    (hT : Twist8 Fam {q} t n Φ₂ Φq) (hI : Isog8 Φ₂ Φq a₂ {P['b3']})
    (hB : Base256K Fam t n tbl_{tag}) (hR : Reps8 Fam {q}) (hS : Shift8 Fam {q} n n' {P['b1']} {P['b2']} {P['b3']})
    {{m : Nat}} (hm : Fam m) : (t m + n' m) % 2 = {P['A']} :=
  law_of_three hT hI hB hR hS table_{tag} hm

theorem consistent_{tag} : ∃ Fam : Nat → Prop, ∃ t n n' : Nat → Nat, ∃ Φ₂ Φq : Nat → Nat → Nat, ∃ a₂ : Nat,
    Twist8 Fam {q} t n Φ₂ Φq ∧ Isog8 Φ₂ Φq a₂ {P['b3']} ∧ Base256K Fam t n tbl_{tag} ∧ Reps8 Fam {q} ∧
      Shift8 Fam {q} n n' {P['b1']} {P['b2']} {P['b3']} :=
  model_of_table table_{tag}
"""


HEADER = """import ThetaLaws.Ternary.Inert256K

/-!
# Law (256): the 48 pairs, from three base cases and `b₃`

`inert-256.md`, Steps 7 and 8. One table of eight base cases `(m, t, n)` of an admissible `α` for each pair
`(d, q)`, with `m` the least member of the class `c = x₁ + 2x₂ + 4x₃`, `t = [s = 2]` from `ellrank` and `n` the
count of primes of `n` at which `α` is a nonsquare. `Table3` checks the classes of the eight, `n = 0` at `m = q*`,
`A = t + n` at the class 0, `b₁, b₂` at the classes `e₁, e₂`, and that these three with `b₃` predict the other five.
Written by `laws/inert_lean_data.py`.
-/

namespace ThetaLaws.Ternary.Inert256Data

open Inert256K

"""


AXIOMS = "\n" + "\n".join(f"#print axioms ThetaLaws.Ternary.Inert256Data.{n}" for n in (
    "table_11_13", "law256_11_13", "consistent_11_13", "table_163_23", "law256_163_23", "consistent_163_23")) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, default=500000)
    ap.add_argument("--qmax", type=int, default=200)
    ap.add_argument("--d", type=int, nargs="*", default=list(Q.DS))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--json", default=None)
    ap.add_argument("--lean", default=None)
    ap.add_argument("--from-json", default=None)
    a = ap.parse_args()
    out = []
    if a.from_json:
        out = json.load(open(a.from_json))
    else:
        pari = cypari2.Pari()
        pari.allocatemem(10 ** 9)
        t0 = time.time()
        for d in a.d:
            D = Q.fixed_field(pari, d)
            qs = [q for q in inert_primes(pari, d, a.qmax) if Q.rank2(pari, D, d, q)]
            fams = {q: family(pari, D["E"], d, q, a.X)[0] for q in qs}
            res = Q.ranks(d, sorted({m for f in fams.values() for m in f}), a.workers)
            for q in qs:
                P = pair_data(pari, d, q, D, fams[q], res)
                out.append(P)
                print(f"d = {d}, q = {q}: A = {P['A']}, b = ({P['b1']}, {P['b2']}, {P['b3']}), "
                      f"{[r[0] for r in P['rows']]}, {time.time() - t0:.0f} s", flush=True)
            if a.json:
                json.dump(out, open(a.json, "w"))
    if a.json and not a.from_json:
        json.dump(out, open(a.json, "w"))
    if a.lean:
        with open(a.lean, "w") as fh:
            fh.write(HEADER + "\n".join(lean_pair(P) for P in out) + "\nend ThetaLaws.Ternary.Inert256Data\n" + AXIOMS)


if __name__ == "__main__":
    main()
