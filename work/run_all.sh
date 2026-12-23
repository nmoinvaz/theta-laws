#!/bin/zsh
cd ~/w22/laws
run() {
  echo "## uv run --with numpy --with sympy --with cypari2 python laws/inert_h6.py $*"
  local t0=$SECONDS
  nice -n 10 uv run --with numpy --with sympy --with cypari2 python inert_h6.py "$@" 2>&1 | grep -v "PARI stack"
  echo "## wall $((SECONDS - t0)) s"
  echo
}
{
run --steps base exact control
run --steps sweep --fams 256 --cert-q 500 --cert-secs 20
run --steps sweep --fams 255 259 262 --cert-secs 10
run --steps sweep --fams 259r4 262r4 --r4 2 --cert-secs 10
} > ~/w22/work/final.log 2>&1
echo DONE >> ~/w22/work/final.log
