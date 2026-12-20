#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake update
lake exe cache get
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
lake env lean -DwarningAsError=true -o HinfEquivalence.olean HinfEquivalence.lean
lake env lean -DwarningAsError=true -o HinfQuantitative.olean HinfQuantitative.lean
lake env lean -DwarningAsError=true -o HinfInteger.olean HinfInteger.lean
lake env lean -DwarningAsError=true -o HinfTransfer.olean HinfTransfer.lean
lake env lean -DwarningAsError=true Audit.lean
