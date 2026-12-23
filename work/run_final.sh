#!/bin/zsh
cd ~/w29/laws
OUT=../results/inert_kappa.txt
run() {
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py $*" >> $OUT
  local t0=$(date +%s)
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa.py "$@" 2>&1 | grep -v "PARI stack" >> $OUT
  echo "total $(( $(date +%s) - t0 )) s" >> $OUT
}
: > $OUT
run --part identity --d 11 19 43 67 163 --qhi 300000
run --part scan --d 11 19 43 67 163 --qhi 20000 --nalpha 8
run --part scan --d 11 --qhi 10000000
run --part scan --d 19 43 67 163 --qhi 5000000
run --part sample --d 11 19 43 67 163 --qlo 1000 --qhi 200000 --ns 100
run --part sample --d 11 --qlo 500000 --qhi 1000000 --ns 12 --seed 2
echo done >> ../work/final_done
