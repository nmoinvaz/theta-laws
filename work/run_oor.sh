#!/bin/bash
cd ~/w40/laws
run() { echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part oor --d $1 --qlo $2 --qhi $3 --workers 3" >> ../work/logs/oor.txt
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part oor --d $1 --qlo $2 --qhi $3 --workers 3 2>&1 | grep -v "PARI stack" >> ../work/logs/oor.txt; }
run 11 10000000 11500000
run 11 11500000 13000000
run 67 3000000 4500000
run 67 4500000 6000000
echo DONE >> ../work/logs/oor.txt
