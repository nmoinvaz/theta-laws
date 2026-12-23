# Task 42 notes

## 2026-12-23 ~15:05 UTC
- Started. Read docs/lean.md (Classical inputs), GroupAlg.lean, CharSum.lean.
- CharSum: `Ch p` is a character into `GI` (Z[i]); Gauss/Jacobi machinery is specialized to GI. Cubic needs a
  character into `GW` (Z[omega]) -> new generalized or duplicated files.
- Plan: 1) GW CommRing + cubic symbol model; 2) cubic reciprocity for 2; 3) full cubic reciprocity; 4) Stickelberger.

## 2026-12-23 ~15:20 UTC
- Done & checked: lean/ThetaLaws/Congruent/GWRing.lean (CommRing GW, no zero divisors, cube_roots), CharSumW.lean,
  GaussSumW.lean (copies of CharSum/GaussSum over GW with `ChW`; generic lemmas reused from CharSum/GaussSum).
- Plan next: CSymModel.lean (cubic symbol, setting a,b,p; phi(x+yw)=x+y*kap, kap=-a*b^(p-2); m=(p-1)/3),
  CubicGauss.lean (g,J: JJbar=p, J=-1 mod 3, pi|J, J=pi for primary pi (a%3=2,b%3=0), J=chi(2) mod 2),
  CubicTwo.lean (hc2 of cubic_two/third_lines, Law1112 eps), CubicRecip.lean (g^q frobenius general prime q),
  Stickelberger (Cubic1315 step4b: lf^3*pib=-1).
- Reciprocity route: g^3 = pi*D; g^q = chibar(q) g mod q; => (pi/lam)(p/lam)(q/pi)=1 and symmetric => (pi/lam)=(lam/pi).

## 2026-12-23 15:09 UTC
- Checked OK (each exit 0, ~540 MB peak, seconds): GWRing, CharSumW, GaussSumW, CSymModel (CSym.model, chi_euler,
  chi_zero_iff, exists_noncube), CubicGauss (jac_norm, J_mod3, J_mod2, pi_dvd_J, J_eq_pi), CubicTwo (chi_two_iff,
  x27_iff, cubic_two_proved, third_lines_proved).
- TODO: #print axioms lines for each new file; CubicRecip.lean (item 3); Law1112 eps reading (rho'(conj u) = om^e3);
  Stickelberger (item 4); docs/lean-2.md; edits to docs/lean.md (bullets, Not proved para, one link line),
  docs/lean-ternary.md row (46) hypotheses; lean/ThetaLaws.lean imports; docstring of Law910 / Law1112 where it says hypothesis.

## 2026-12-23 15:15 UTC
- Frobenius.lean (binomial, add_pow_prime, frobq) and CubicRecip.lean (g_pow_q, lemmaA, half, cubic_reciprocity)
  check OK, axioms propext/Classical.choice/Quot.sound. Whole cubic reciprocity done (item 3).
- Next: Law1112 eps reading (rho(conj u) = 2^(4n)), Stickelberger, print-axioms lines, docs, examples at p=7,13,31.
