#!/usr/bin/env bash
set -euo pipefail
mapfile -t modules < <(awk '$1=="public" && $2=="import" && $3 ~ /^Mathlib\./ {print $3}' Passage/*.lean LatticeFPP/*.lean Audit/*/Challenge.lean | sort -u)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"
