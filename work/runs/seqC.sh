#!/bin/zsh
cd ~/w46/laws
run() { # d lo hi tag
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa_field.py --part spin --d $1 --qlo $2 --qhi $3 --workers 3 --dump 'SPIN_{d}_$4.json'" >> ../work/runs/spin.log
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa_field.py --part spin --d $1 --qlo $2 --qhi $3 --workers 3 --dump "../work/dumps/SPIN_{d}_$4.json" 2>&1 | grep -v "PARI stack" >> ../work/runs/spin.log
}
run 43 1 500000 a
run 43 500001 1000000 b
run 19 1 500000 a
run 19 500001 1000000 b
run 163 1 500000 a
run 163 500001 1000000 b
run 11 1 500000 a
run 11 500001 1000000 b
run 67 1 500000 a
run 67 500001 1000000 b
run 163 1000001 1500000 c
run 163 1500001 2000000 d
run 163 2000001 2500000 e
run 163 2500001 3000000 f
