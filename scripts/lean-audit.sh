#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -lt 3 ]; then
    echo "usage: $0 <lean-dir> <root-module> <module-prefix> [guarded-subdir...]" >&2
    exit 2
fi

lean_dir="$1"
root_mod="$2"
prefix="$3"
shift 3

cd "$lean_dir"
prefix_dir="${prefix//./\/}"

if [ ! -d "$prefix_dir" ]; then
    echo "error: module directory '$prefix_dir' does not exist in '$lean_dir'" >&2
    exit 1
fi

for subdir in "$@"; do
    if [ ! -d "$subdir" ]; then
        echo "error: guarded directory '$subdir' is missing in '$lean_dir'" >&2
        exit 1
    fi
done

expected_mods=$(
    find "$prefix_dir" -name '*.lean' | sort \
    | sed 's/\.lean$//; s|/|.|g'
)

audit_code=$(cat <<LEAN
import ${root_mod}
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [\`\`propext, \`\`Classical.choice, \`\`Quot.sound]
  let mut audited := 0
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (\`${prefix}).isPrefixOf m do continue
    if info matches .axiomInfo _ then
      throwError "{m}: forbidden axiom {c}"
    if info matches .opaqueInfo _ then
      throwError "{m}: forbidden opaque {c}"
    for a in ← collectAxioms c do
      unless allowed.contains a do
        throwError "{m}: {c} depends on forbidden axiom {a}"
    audited := audited + 1
  IO.println s!"kernel audit passed ({audited} constants in ${prefix})"
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "${prefix}." then
      IO.println s!"IMPORTED:{s}"
LEAN
)

status=0

if ! audit_out=$(printf '%s\n' "$audit_code" | lake env lean --stdin 2>&1); then
    printf '%s\n' "$audit_out" >&2
    status=1
else
    printf '%s\n' "$audit_out" | grep -v '^IMPORTED:' || true
    imported_mods=$(printf '%s\n' "$audit_out" | sed -n 's/^IMPORTED://p' | sort)
    orphans=$(comm -23 <(printf '%s\n' "$expected_mods") <(printf '%s\n' "$imported_mods"))
    if [ -n "$orphans" ]; then
        echo "error: unimported orphan Lean modules under $prefix_dir:" >&2
        printf '  %s\n' $orphans >&2
        status=1
    fi
fi

# Strip comments and string literals before scanning for forbidden proof tokens.
strip_lean() {
    awk '
        FNR == 1 { depth = 0; instr = 0 }
        {
            out = ""; i = 1; n = length($0)
            while (i <= n) {
                c = substr($0, i, 1); d = substr($0, i, 2)
                if (depth > 0) {
                    if (d == "/-") { depth++; i += 2 }
                    else if (d == "-/") { depth--; i += 2 }
                    else i++
                } else if (instr) {
                    out = out c
                    if (c == "\\") { out = out substr($0, i + 1, 1); i += 2 }
                    else { if (c == "\"") instr = 0; i++ }
                } else if (d == "/-") { depth = 1; i += 2 }
                else if (d == "--") break
                else { if (c == "\"") instr = 1; out = out c; i++ }
            }
            print FILENAME ":" FNR ": " out
        }' "$@"
}

lean_files=()
while IFS= read -r f; do
    lean_files+=("$f")
done < <(find "${prefix_dir}.lean" "$prefix_dir" -name '*.lean' 2>/dev/null | sort)

if [ "${#lean_files[@]}" -gt 0 ]; then
    if strip_lean "${lean_files[@]}" | grep -wE 'sorry|admit|native_decide|bv_decide|bv_check|ofReduceBool|axiom|opaque'; then
        echo "error: Lean source contains forbidden token" >&2
        status=1
    fi
fi

exit "$status"
