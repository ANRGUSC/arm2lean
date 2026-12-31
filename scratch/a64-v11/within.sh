#!/bin/bash
# Diagnosis on a hosted runner (not evidence, not for merging): kernel time of `within` on made-up chunks.
# 64 KB of nonzero bytes followed by 1 MB of zeros; the reached chunk is the whole list, or starts in the middle of a block.
out=${ADHOC_OUT:-/tmp}
python3 - "$out" <<'PY'
import sys, random, pathlib
out = pathlib.Path(sys.argv[1]); rng = random.Random(11)
data = bytes(rng.randrange(1, 256) for _ in range(65536))
def chunk(base, size, bs):
    blocks = [int.from_bytes(bs[i:i + 1024], 'little') for i in range(0, len(bs), 1024)]
    return f"⟨{base:#x}#64, {size}, [{', '.join(hex(b) for b in blocks)}]⟩"
d = f"[{chunk(0x20000000, 65536, data)}, ⟨0x20010000#64, 1048576, []⟩]"
cases = {'Whole': f"[{chunk(0x20000000, 65536 + 1048576, data)}]",
         'Middle': f"[{chunk(0x20000000 + 1000, 60000, data[1000:61000])}, ⟨0x20010100#64, 500000, []⟩]",
         'Wrong': f"[{chunk(0x20000000 + 1000, 60000, data[1000:60999] + bytes([data[60999] ^ 1]))}]"}
for name, a in cases.items():
    (out / f'{name}.lean').write_text(f"""import Arm64.Machine.StartData
open Arm64.Machine
def d : List Chunk := {d}
def a : List Chunk := {a}
set_option maxRecDepth 100000 in
theorem t : within a d = true := by decide +kernel
""")
PY
for n in Whole Middle Wrong; do
  s=$(date +%s.%N)
  lake env lean "$out/$n.lean" > "$out/$n.txt" 2>&1; rc=$?
  e=$(date +%s.%N)
  echo "$n exit $rc seconds $(echo "$e - $s" | bc) lines $(wc -l < "$out/$n.txt")"
  rm -f "$out/$n.lean"; head -c 600 "$out/$n.txt" > "$out/$n.head.txt"; rm -f "$out/$n.txt"
done
