#!/usr/bin/env bash
# Deterministic replay of the L_2 DFA minimal non-word census (CensusBound 2 9).
# Compiles cert/l2_dfa_census.c from scratch and checks all 18,237 minimal DFA
# states, 161,956 minimal non-words, inv(T(W)) = 3, 1,328 IC_3 classes, and
# pinned lean-inputs/l2-census.json summary parity.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PDIR="$(cd "$SCRIPT_DIR/.." && pwd)"
BIN="$SCRIPT_DIR/.l2_dfa_census.$$"
trap 'rm -f "$BIN"' EXIT

cc -O3 -Wall -Wextra -Werror -o "$BIN" "$SCRIPT_DIR/l2_dfa_census.c"
OUT="$("$BIN")"
printf '%s\n' "$OUT"

OUT_ENV="$OUT" python3 - "$PDIR/lean-inputs/l2-census.json" <<'PY'
import json, os, sys
raw = {}
by_ord = {}
for line in os.environ["OUT_ENV"].splitlines():
    parts = line.strip().split()
    if not parts:
        continue
    if parts[0].startswith("order_"):
        n = int(parts[0].split("_", 1)[1])
        row = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in parts[1:]}
        by_ord[n] = row
    elif len(parts) == 2:
        raw[parts[0]] = parts[1]

data = json.load(open(sys.argv[1], encoding="utf-8"))
assert int(raw["subset_dfa_states"]) == data["subset_dfa_states"]
assert int(raw["subset_dfa_width"]) == data["subset_dfa_width"]
assert int(raw["minimal_dfa_states"]) == data["minimal_dfa_states"]
assert int(raw["dag_depth"]) == data["dag_depth"]
assert int(raw["min_nonwords_total"]) == data["min_nonwords_total"]
assert int(raw["max_min_nonword_length"]) == data["max_min_nonword_length"]
assert int(raw["ic3_classes_total"]) == data["ic3_classes_total"]
assert int(raw["ic3_overfull_total"]) == data["ic3_overfull_total"]
assert int(raw["ic3_non_overfull_total"]) == data["ic3_non_overfull_total"]
for row in data["by_order"]:
    n = row["n"]
    if n >= 7:
        got = by_ord[n]
        assert got["words"] == row["words"]
        assert got["classes"] == row["ic3_classes"]
        assert got["overfull"] == row["ic3_overfull"]
    else:
        assert row["words"] == 0 and row["ic3_classes"] == 0 and row["ic3_overfull"] == 0
assert raw["CENSUS_BOUND_2_9"] == "PASS"
print("L2_CENSUS_JSON_PARITY PASS")
PY
