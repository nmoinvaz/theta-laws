#!/bin/zsh
cd ~/w34/laws
for d in 163 43 19 67; do
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part scan --d $d --qlo 1 --qhi 3000000 --workers 3 --dump ../work/field_$d.txt 2>&1 | grep -v "^PARI stack" >> ../work/scan_log2.txt
done
nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part scan --d 11 --qlo 1 --qhi 10000000 --workers 3 --dump ../work/field_11.txt 2>&1 | grep -v "^PARI stack" >> ../work/scan_log2.txt
echo done >> ../work/scan_log2.txt
