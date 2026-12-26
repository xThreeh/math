#!/bin/bash
# packages.sh: puts the packages of lake-manifest.json in place without their history. Lake would clone all of it.
set -e
python3 -c "
import json
m = json.load(open('lake-manifest.json'))
for p in m['packages']: print(m.get('packagesDir', '.lake/packages') + '/' + p['name'], p['url'], p['rev'])" |
while read -r dir url rev; do
  [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" = "$rev" ] && continue
  { git init -q "$dir"; git -C "$dir" remote add origin "$url" 2>/dev/null || true
    git -C "$dir" fetch -q --depth 1 origin "$rev" && git -C "$dir" -c advice.detachedHead=false checkout -q FETCH_HEAD; } &
done
wait
