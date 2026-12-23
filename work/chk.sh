#!/bin/bash
# usage: chk.sh OUT FILE...  : concatenates FILEs (import lines dropped) into work/OUT and checks it
out=$1; shift
cd ~/w24/lean
: > ../work/$out
for f in "$@"; do grep -v '^import ThetaLaws' $f >> ../work/$out; echo >> ../work/$out; done
~/leancheck.sh ../work/$out ${MINS:-10} 2>&1
