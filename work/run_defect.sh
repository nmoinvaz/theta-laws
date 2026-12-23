#!/bin/bash
cd ~/w40/laws
run() { echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part defect --d $1 --qlo 1 --qhi $2 --workers 3" >> ../work/logs/defect.txt
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part defect --d $1 --qlo 1 --qhi $2 --workers 3 2>&1 | grep -v "PARI stack" >> ../work/logs/defect.txt; }
run 19 1000000
run 43 1000000
run 163 1000000
run 11 500000
run 67 500000
echo DONE >> ../work/logs/defect.txt
