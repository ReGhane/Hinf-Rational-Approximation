#!/usr/bin/env bash
# Compiles all proofs with warnings treated as errors, then prints the statements and axioms.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake env lean --version
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
