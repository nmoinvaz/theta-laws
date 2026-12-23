#!/bin/bash
# usage: runmods.sh LOG MOD...   builds modules one by one with leancheck, logs time and peak
log=$1; shift
cd ~/w52/lean
for m in "$@"; do
  s=$(date +%s)
  out=$(~/leancheck.sh --build "$m" 15 2>&1)
  e=$(date +%s)
  echo "$m $((e-s))s :: $(echo "$out" | grep -E 'leancheck|error|warning|sorry' | tr '\n' '|')" >> "$log"
  echo "$out" | grep -E "error|warning" >> "$log"
done
echo DONE >> "$log"
