# NOTES task 40

- 2026-12-23 14:03 UTC: read inert-kappa.md, inert-base.md (Thm 6, Step 6, Prop 7), inert-256.md, inert-h6.md, inert_kappa_field.py, REPORT34. No dumps from task 34 exist (work/ has only ref/). Plan: (1) out-of-range part in inert_kappa_field.py; (2) proof; (3) d=19,43,163; (4) literature (download to ~/dl/k40_*).
- 14:06: started work/run_oor.sh (out-of-range runs, 3 workers, log work/logs/oor.txt). Code: added --part oor, FIT, fit_bits, prime_order, generator to inert_kappa_field.py; checked at d=11 q in (1e3,2e4]: 0 failures.
- 14:07: lit downloaded to ~/dl/k40_{kmjoint,fu,es,mcm,red}; read KM joint Thm 1,2,3 §2.3,2.5,§5; FU 2512.14901 Thm 1.1-1.3; KU 2407.15644 Thm 1.1,Cor 1.2; McMeekin erratum Thm 1.2*. None apply: KM needs K Galois over Q (F non-Galois deg 6); FU cubic symbols, non-Galois but degree-1 primes; KU cubic. Not yet read: Redei/Pagano 1806.06250 (skimmed titles only).
