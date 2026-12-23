#!/bin/zsh
cd /home/sprite/w17
OUT=work/out/results_new.txt
: > $OUT
run() {
  echo "# python laws/inert_261.py $*" >> $OUT
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python laws/inert_261.py "$@" 2>&1 | grep -v "^PARI stack" >> $OUT
  echo "" >> $OUT
  echo "$(date -u) done: $*" >> work/out/progress.txt
}
run --step arith --Q 200
run --step base --Q 100
run --step local --Q 200
run --step compare --Q 100 --nsample 60
run --step recip --Q 100 --nsample 60
run --step sign --d 11 19 67 --Q 800
run --step sign --d 43 163 --Q 1500
run --step bsd --Q 200 --workers 3
run --step law --k 1 2 3 4 5 6 --Q 100 --workers 3
run --step law --k 3 --Q 300 --nsample 2500 --workers 3
run --step law --d 43 163 --k 2 --Q 1000 --nsample 4000 --workers 3
run --step law --d 11 19 67 --k 3 5 --zonly --Q 400 --nsample 1500 --workers 3
run --step law --d 43 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3
run --step law --d 163 --k 3 4 5 --zonly --Q 1000 --nsample 1500 --workers 3
for d in 11 19 67; do run --step stats --d $d --Q 600 --k 3 4 --nsample 6000; done
for d in 43 163; do run --step stats --d $d --Q 1500 --k 3 4 --nsample 6000; done
for d in 11 19 67; do run --step stretch --d $d --Q 800; done
for d in 43 163; do run --step stretch --d $d --Q 1500; done
echo "$(date -u) ALL DONE" >> work/out/progress.txt
