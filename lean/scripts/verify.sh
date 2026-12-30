#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Run the proof checks and compare the results with the independent statements.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for input in RegistryChallenge.lean comparator.json; do
  if [[ ! -s "$input" ]]; then
    printf 'Missing or empty comparison input %s\n' "$input" >&2
    exit 1
  fi
done

./scripts/check.sh
lake build RegistryChallenge
lake --no-cache comparator --config=comparator.json
