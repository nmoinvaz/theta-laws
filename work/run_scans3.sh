#!/bin/zsh
cd ~/w34/laws
while ! grep -q "^d = 43," ../work/scan_log2.txt; do sleep 10; done
nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part scan --d 19 --qlo 1 --qhi 3000000 --workers 3 --dump ../work/field_19.txt 2>&1 | grep -v "^PARI stack" >> ../work/scan_log2.txt
nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part scan --d 11 --qlo 1 --qhi 10000000 --workers 3 --dump ../work/field_11.txt 2>&1 | grep -v "^PARI stack" >> ../work/scan_log2.txt
echo done >> ../work/scan_log2.txt
