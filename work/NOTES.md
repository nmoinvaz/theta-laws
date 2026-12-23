# Notes task 46
Wed Dec 23 05:01:59 PM UTC 2026 start: read pages.

## 2026-12-23 17:04:28 item 1 plan
- Read FIMR (arXiv 1110.6331) Sec 12 (Prop 12.1, Lemma 12.3, Cor 12.4, Lemma 12.5) in ~/dl/fimr.
- Derivation (mine): x = Tr g, n = N g, (g) = Q2' * (S0 primes). N3@2(g) = (x/q2)_L = (x,n)_{q2}. For v not in S0∪∞, v != q2:
  (x,n)_v = (x,-xiE)_v (n = -g^2 mod W when v | x; inert v gives extra -1 = (xiE/v)). Product formula twice:
  N3@2(g) = sum_{v | 2 d inf} (Tr g, -xiE N g)_v. Split v: (Tr g,-N g)_v = (g1,g2)_v by Steinberg (g1/u + g2/u = 1).
- TODO: local terms at 2 and d when F_W/L_w non-split; invariance under squares; data check.

## 2026-12-23 17:08:06 item 1 findings
- Theorem A verified numerically (60 q per d, all 5 d, g = totally positive generator, no pi): N3@2(g) = sum_{v|2 d inf} (Tr g, -xiE N g)_v. work/ex1.py.
- Invariance under g -> g h^2 (units): 0 changes in ~90 trials per v (work/ex2.py). PROOF found: Tr g * Tr(g h^2) = Tr(gh)^2 + N(g)(h - sigma h)^2 = A^2 - N(sg) B^2 (A = Tr(gh), B = 2b, h=a+bs) so (Tr g Tr(gh^2), N(sg))_v = 1. 
- Odd ramified v: phi_v(g) = (2/w)(g mod W / w); odd split: (g1,g2)_v (Steinberg); real: [g1<0][g2<0].
- Next: tables at v|2 by enumeration of finite group V_v (functions local_tables in laws/inert_kappa_field.py), ANF degree.
