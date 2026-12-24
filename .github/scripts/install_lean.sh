#!/bin/sh
# Install elan and the toolchain named in lean-toolchain, and put elan on
# PATH for later workflow steps. With --checkers, also put the toolchain's
# own bin directory on PATH, so later steps find lean, leanexport and
# nanoda_bin without `lake env` and without fetching mathlib.
set -eu
elan="$HOME/.elan/bin/elan"
if [ ! -x "$elan" ]; then
  init="$(mktemp)"
  curl -sSfL -o "$init" https://raw.githubusercontent.com/leanprover/elan/v4.5.0/elan-init.sh
  sh "$init" -y --no-modify-path --default-toolchain none
  rm -f "$init"
fi
"$elan" toolchain install "$(cat lean-toolchain)"
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
if [ "${1:-}" = --checkers ]; then
  dirname "$("$elan" which lean)" >> "$GITHUB_PATH"
fi
