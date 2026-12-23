#!/bin/zsh
cd ~/w29/laws
run() {
  local name=$1; shift
  local t0=$(date +%s)
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_base.py $*" > ../work/blk_$name.txt
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_base.py "$@" 2>&1 | grep -v "PARI stack" | grep -v "^  \*\*\*" >> ../work/blk_$name.txt
  echo "total $(( $(date +%s) - t0 )) s" >> ../work/blk_$name.txt
}
run algebra --part algebra
run k2 --part classes --k 2 --Q 300 --nmax 4000 --nmax4 8000 --ntw 6 --ntw4 12 --workers 4
run k1 --part classes --k 1 --Q 200 --ntw 6 --workers 4
run k3 --part classes --k 3 --Q 60 --r4 3 --ntw 6 --ntw4 12 --workers 4
echo done > ../work/base_done
