#!/bin/zsh
cd ~/w29/laws
OUT=../results/inert_kappa.txt
run() {
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_kappa.py $*" >> $OUT
  local t0=$(date +%s)
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_kappa.py "$@" 2>&1 | grep -v "PARI stack" | grep -v "^  \*\*\*" >> $OUT
  echo "total $(( $(date +%s) - t0 )) s" >> $OUT
}
run --part scan --d 11 --qhi 10000000
run --part scan --d 19 43 67 163 --qhi 3000000
echo done >> ../work/final3_done
