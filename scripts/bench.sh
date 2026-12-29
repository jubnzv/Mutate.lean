#!/bin/sh
set -eu
r=$1; p=$2; shift 2
h=$(cd "$(dirname "$0")/.." && pwd)
d=$HOME/.cache/mutate-bench
mkdir -p "$d"
git -C "$h" show "$r:src/Mutate.lean" > "$d/a.lean" 2>/dev/null || git -C "$h" show "$r:Mutate.lean" > "$d/a.lean"
cp "$h/src/Mutate.lean" "$d/b.lean"
cd "$p"
for v in a b; do
  /usr/bin/time -f "$v  %es  %MKB" -o "$d/$v.t" \
    lake env lean --run "$d/$v.lean" -v --sample 40 --seed 1 "$@" > "$d/$v.log" 2>&1 || true
  awk '
    function last(s, x,   p, q) { p = 0; while ((q = index(substr(s, p + 1), x)) > 0) p += q; return p }
    function out(   t, i, q, c, m) {
      if (k == "") return
      sub(/\n+$/, "", b)
      c = "unparsed"; m = 0
      if (b ~ /  survived$/) c = "survived"
      else {
        split("killed stillborn crashed", t, " ")
        for (i = 1; i <= 3; i++) { q = last(b, "  " t[i] "  "); if (q > m) { m = q; c = t[i] } }
      }
      print k, c
      k = ""
    }
    /^\[[0-9]+\/[0-9]+\] / { out(); k = $1; sub(/^\[/, "", k); sub(/\/.*/, "", k); b = $0; next }
    /^  -- [0-9]+\/[0-9]+ / || /^killed=/ { out(); next }
    k != "" { b = b "\n" $0 }
    END { out() }' "$d/$v.log" | sort -n > "$d/$v.c"
  n=$(sed -nE 's/^\[[0-9]+\/([0-9]+)\] .*/\1/p' "$d/$v.log" | head -1)
  if [ "$(wc -l < "$d/$v.c")" != "${n:-none}" ] || grep -q unparsed "$d/$v.c"; then
    echo "$v: cannot account for every mutant, see $d/$v.log"; exit 1
  fi
done
cat "$d/a.t" "$d/b.t"
diff "$d/a.c" "$d/b.c"
echo "classes identical: $(wc -l < "$d/b.c") mutants"
