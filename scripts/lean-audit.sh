#!/usr/bin/env bash
# Lean kernel hygiene audit for Simplicity2Lean.
# Residual trust boundary: `lake build` executes Lean build-time code as the
# invoking user, and `.olean` deserialization is not hardened against crafted
# binaries; audit untrusted contract proofs from source in a clean sandbox.
set -euo pipefail

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    else
        shasum -a 256 "$1" | awk '{print $1}'
    fi
}

snapshot_trusted_artifacts() {
    local lib_dir="$1"
    local file digest
    if [ ! -d "$lib_dir" ]; then
        echo "error: trusted Lean build directory missing: $lib_dir" >&2
        return 1
    fi
    while IFS= read -r file; do
        digest="$(sha256_file "$file")"
        printf '%s  %s\n' "$digest" "$file"
    done < <(
        find "$lib_dir" \
            \( -path "$lib_dir/Simplicity2Lean.*" -o -path "$lib_dir/Simplicity2Lean/*" \) \
            \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \) \
            -type f | LC_ALL=C sort
    )
}

discover_modules() {
    local files=()
    if [ -f "Simplicity2Lean.lean" ]; then
        files+=("Simplicity2Lean.lean")
    fi
    if [ -d "Simplicity2Lean" ]; then
        local f
        while IFS= read -r f; do
            files+=("$f")
        done < <(find Simplicity2Lean -name '*.lean' -type f | LC_ALL=C sort)
    fi
    if [ "${#files[@]}" -eq 0 ]; then
        echo "error: no Lean modules found under Simplicity2Lean" >&2
        return 1
    fi
    local path
    for path in "${files[@]}"; do
        path="${path%.lean}"
        printf '%s\n' "${path//\//.}"
    done
}

main() {
    if [ "$#" -ne 1 ]; then
        echo "usage: $0 <lean-dir>" >&2
        return 2
    fi

    local lean_dir="$1"
    cd "$lean_dir"

    local mods
    mods="$(discover_modules)"

    # Phase 1: build trusted library and snapshot its artifacts.
    lake build --wfail Simplicity2Lean
    local lib_dir="$PWD/.lake/build/lib/lean"
    local before_hash
    before_hash="$(snapshot_trusted_artifacts "$lib_dir")"
    if [ -z "$before_hash" ]; then
        echo "error: no trusted Lean artifacts produced in $lib_dir" >&2
        return 1
    fi

    # Phase 2: build remaining targets and verify trusted artifacts stayed intact.
    lake build --wfail
    local after_hash
    after_hash="$(snapshot_trusted_artifacts "$lib_dir")"
    if [ "$before_hash" != "$after_hash" ]; then
        echo "error: trusted Lean build artifacts changed during full build" >&2
        return 1
    fi

    # Phase 3: data-mode Lean 4 audit (loadExts := false, zero target code execution).
    AUDIT_MODS="$mods" AUDIT_TRUSTED_LIB_DIR="$lib_dir" \
        lake env lean -DwarningAsError=true --stdin --run <<'LEAN'
import Lean

open Lean

private def parseModuleName (s : String) : Name :=
  s.splitOn "." |>.foldl Name.mkStr Name.anonymous

private def pathWithin (dir path : System.FilePath) : Bool :=
  let d := dir.toString
  let p := path.toString
  p == d || p.startsWith (d ++ "/")

def main : IO Unit := do
  let some rawMods ← IO.getEnv "AUDIT_MODS"
    | throw <| IO.userError "AUDIT_MODS is not set"
  let some rawTrustedDir ← IO.getEnv "AUDIT_TRUSTED_LIB_DIR"
    | throw <| IO.userError "AUDIT_TRUSTED_LIB_DIR is not set"

  let mods : Array Name :=
    (rawMods.splitOn "\n"
      |>.map (fun s => s.trimAscii.toString)
      |>.filter (!·.isEmpty)
      |>.map parseModuleName).toArray
  if mods.isEmpty then
    throw <| IO.userError "AUDIT_MODS is empty"

  let sysrootLibDir ← IO.FS.realPath (← getLibDir (← findSysroot))
  let trustedLibDir ← IO.FS.realPath (System.FilePath.mk rawTrustedDir)

  let env ← importModules (mods.map ({ module := · })) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)

  let allowedPrefixes : List Name := [`Init, `Simplicity2Lean, `SimplicityCore.Spec]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

  let mut checkedMods := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless allowedPrefixes.any (·.isPrefixOf m) do
      throw <| IO.userError s!"forbidden module in transitive closure: {m}"

    let oleanPath ← IO.FS.realPath (← findOLean m)
    if (`Init).isPrefixOf m && !pathWithin sysrootLibDir oleanPath then
      throw <| IO.userError s!"{m}: Init module resolved outside Lean sysroot ({oleanPath})"
    if (`Simplicity2Lean).isPrefixOf m && !pathWithin trustedLibDir oleanPath then
      throw <| IO.userError s!"{m}: Simplicity2Lean module resolved outside trusted build dir ({oleanPath})"

    if mods.contains m then
      let md := env.header.moduleData[i]!
      if md.isModule then
        throw <| IO.userError s!"{m}: module system (`module`) forbidden on audited modules"
      for imp in md.imports do
        unless allowedPrefixes.any (·.isPrefixOf imp.module) do
          throw <| IO.userError s!"{m}: forbidden direct import {imp.module}"
      checkedMods := checkedMods + 1

  if checkedMods != mods.size then
    throw <| IO.userError s!"expected {mods.size} audited modules, found {checkedMods}"

  let mut audited := 0
  let mut coreState : Core.State := { env }
  let coreCtx : Core.Context := { fileName := "<audit>", fileMap := default }

  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless mods.contains m do continue

    if info.isUnsafe then
      throw <| IO.userError s!"{m}: forbidden unsafe declaration {c}"
    match info with
    | .axiomInfo _ => throw <| IO.userError s!"{m}: forbidden axiom {c}"
    | .opaqueInfo _ => throw <| IO.userError s!"{m}: forbidden opaque {c}"
    | .defnInfo dv =>
      match dv.safety with
      | .safe => pure ()
      | .unsafe => throw <| IO.userError s!"{m}: forbidden unsafe def {c}"
      | .partial =>
        match c with
        | .str base "_unsafe_rec" =>
          match env.find? base with
          | some (.defnInfo bv) =>
            if bv.safety != .safe then
              throw <| IO.userError s!"{m}: non-safe partial helper {c}"
          | _ => throw <| IO.userError s!"{m}: orphan partial helper {c}"
        | _ => throw <| IO.userError s!"{m}: forbidden partial def {c}"
    | _ => pure ()

    let (axs, s') ← (Lean.collectAxioms c : CoreM _).toIO coreCtx coreState
    coreState := s'
    for a in axs do
      unless allowedAxioms.contains a do
        throw <| IO.userError s!"{m}: {c} depends on forbidden axiom {a}"
    audited := audited + 1

  IO.println s!"kernel audit passed: {checkedMods} modules, {audited} constants ({env.header.moduleNames.size} closure modules)"
LEAN

    # Phase 4: independent kernel replay (catches debug.skipKernelTC bypasses).
    lake env leanchecker Simplicity2Lean
}

main "$@"
exit $?
