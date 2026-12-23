#!/bin/bash
# usage: peak.sh ARGS... (passed to ~/leancheck.sh); prints the fine-grained peak RSS of lean and the wall time
s=$(date +%s.%N)
~/leancheck.sh "$@" > /tmp/peak_out.$$ 2>&1 &
p=$!
pk=0
while kill -0 $p 2>/dev/null; do
  r=$(ps -C lean -o rss= | awk '{s+=$1} END{print s+0}')
  [ "$r" -gt "$pk" ] && pk=$r
  sleep 0.1
done
wait $p; rc=$?
e=$(date +%s)
tail -3 /tmp/peak_out.$$ | grep -v "depends on"
rm -f /tmp/peak_out.$$
echo "fine peak $((pk/1024)) MB, wall $(echo "$e - ${s%.*}" | awk "{print \$1-\$3}") s, rc $rc"
