#!/usr/bin/env bash
# The audit reads data only. Lake builds still execute build-time code, and
# .olean deserialization assumes well-formed binaries. Use a clean sandbox
# when building untrusted contract proofs from source.
set -euo pipefail
export LC_ALL=C

die() { echo "error: $*" >&2; exit 1; }

snapshot_trusted_artifacts() {
    local digest=(sha256sum)
    command -v sha256sum >/dev/null || digest=(shasum -a 256)
    [[ -f "$lib/Simplicity2Lean.olean" && -f "$spec/SimplicityCore/Spec.olean" ]] ||
        die "missing Simplicity2Lean or SimplicityCore.Spec build"
    find "$lib" "$spec" -type f \
        \( -path "$lib/Simplicity2Lean.*" -o -path "$lib/Simplicity2Lean/*" \
           -o -path "$spec/SimplicityCore/Spec.*" -o -path "$spec/SimplicityCore/Spec/*" \) \
        \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ir' \) \
        -exec "${digest[@]}" {} + | sort
}

discover_modules() {
    local root
    for root in Simplicity2Lean Examples; do
        if [[ -f "$root.lean" ]]; then echo "$root"; fi
        if [[ -d "$root" ]]; then
            find "$root" -type f -name '*.lean' | sed 's/\.lean$//;s|/|.|g' | sort
        fi
    done
}

thm= cmr= target=
replay=(SimplicityCore.Spec Simplicity2Lean)
if [[ $# == 4 && $1 == verify ]]; then
    thm=$3 cmr=$4
    ident='[a-zA-Z_][a-zA-Z0-9_]*'
    [[ $thm =~ ^$ident(\.$ident)+$ && .$thm. != *._.* ]] || die "invalid theorem name: $thm"
    [[ $cmr =~ ^[0-9a-fA-F]{64}$ ]] || die "expected exactly 64 hexadecimal CMR digits"
    contract=${thm%.*}
    [[ $contract != Spec ]] || die "missing contract prefix before Spec"
    target=${contract%.Spec}.Spec
    mods=$target
    replay+=("$target")
    cd -- "$2"
elif [[ $# == 1 && $1 != verify ]]; then
    cd -- "$1"
    mods=$(discover_modules)
    [[ $mods == Simplicity2Lean* ]] || die "no Simplicity2Lean modules found"
    if [[ $mods == *$'\n'Examples* ]]; then replay+=(Examples); fi
else
    die "usage: $0 <lean-dir> | $0 verify <lean-dir> <Thm> <cmr-hex>"
fi

# 1. Pin the trusted artifacts before building any contract.
lake build --wfail SimplicityCore.Spec Simplicity2Lean
lib="$PWD/.lake/build/lib/lean"
spec="$PWD/.lake/packages/simplicity-spec/rust/crates/core/proofs/spec/.lake/build/lib/lean"
before=$(snapshot_trusted_artifacts)
[[ -n $before ]] || die "no trusted Lean artifacts"

# 2. Build only the requested spec, or all default targets for hygiene.
lake build --wfail ${target:+"$target"}
after=$(snapshot_trusted_artifacts)
[[ $before == "$after" ]] || die "trusted Lean artifacts changed during build"

# 3. Pass arguments as data. Never load contract code or environment extensions.
audit() {
    lake env lean -DwarningAsError=true --stdin --run - "$lib" "$spec" "$mods" "$thm" "$cmr" <<'LEAN'
import Lean
open Lean

private def trusted (m : Name) : Bool :=
  [`Init, `SimplicityCore.Spec, `Simplicity2Lean].any (·.isPrefixOf m)

private def owner (env : Environment) (c : Name) : IO Name := do
  let some i := env.getModuleIdxFor? c | throw <| IO.userError s!"missing owner for {c}"
  return env.header.moduleNames[i.toNat]!

private def checkPolicyImports (env : Environment) (policy : Name) : IO Unit := do
  let mut queue := Std.Queue.empty.enqueue policy
  let mut seen := NameHashSet.empty.insert policy
  while let some (m, rest) := queue.dequeue? do
    queue := rest
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"missing module {m}"
    for imp in env.header.moduleData[i.toNat]!.imports do
      if seen.contains imp.module then continue
      unless trusted imp.module do
        throw <| IO.userError s!"{policy}: forbidden import {imp.module} via {m}"
      seen := seen.insert imp.module
      queue := queue.enqueue imp.module

-- Match src/main.rs hash() literally, including nat_lit widths and big-endian word order.
private def expectedHash (cmr : String) : IO Expr := do
  let some n := Syntax.decodeNatLitVal? ("0x" ++ cmr) | throw <| IO.userError "invalid CMR"
  let mut hash := mkConst `Simplicity.Hash256.mk
  for i in [:8] do
    let w := (n >>> (32 * (7 - i))) % 2^32
    hash := mkApp hash (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit w))
  return hash

private def checkContract (env : Environment) (spec policy thm : Name) (cmr : String) : IO Unit := do
  let some (.thmInfo tv) := env.find? thm | throw <| IO.userError s!"expected theorem {thm}"
  unless tv.levelParams.isEmpty && (← owner env thm) == spec do
    throw <| IO.userError s!"{thm}: expected a monomorphic theorem in {spec}"
  -- The certificate itself binds the skeleton to H. Do not reduce or constrain k.
  let .app (.app (.app (.const `Simplicity2Lean.ElementsCertified []) (.const h [])) _) (.const p []) :=
      tv.type | throw <| IO.userError s!"{thm}: expected ElementsCertified H k P with named H and P"
  unless (← owner env `Simplicity2Lean.ElementsCertified) == `Simplicity2Lean.Elements do
    throw <| IO.userError "untrusted ElementsCertified"
  let some (.defnInfo hv) := env.find? h | throw <| IO.userError s!"expected CMR definition {h}"
  unless hv.safety == .safe && hv.levelParams.isEmpty && hv.value == (← expectedHash cmr) do
    throw <| IO.userError s!"{h}: expected canonical CMR {cmr}"
  unless (← owner env p) == policy do
    throw <| IO.userError s!"{p}: policy must be declared in {policy}"
  checkPolicyImports env policy

-- Follow types, bodies and recursor rules directly, never the imported axiom cache.
private def auditDecls (env : Environment) (roots : Array Name) : IO Nat := do
  let mut work := roots
  let mut seen : NameHashSet := {}
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throw <| IO.userError s!"missing declaration {c}"
    let m ← owner env c
    if info matches .axiomInfo _ then
      unless (`Init).isPrefixOf m && [``propext, ``Classical.choice, ``Quot.sound].contains c do
        throw <| IO.userError s!"{m}: forbidden axiom {c}"
    unless (`Init).isPrefixOf m do
      if info.isUnsafe then throw <| IO.userError s!"{m}: forbidden unsafe declaration {c}"
      if info matches .opaqueInfo _ then throw <| IO.userError s!"{m}: forbidden opaque {c}"
      if info.isPartial then
        -- Lean emits partial implementation helpers for safe recursive definitions.
        unless (c matches .str _ "_unsafe_rec") && env.isSafeDefinition c.getPrefix do
          throw <| IO.userError s!"{m}: forbidden partial definition {c}"
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do work := work.push dep
    if let .recInfo r := info then
      for rule in r.rules do work := work ++ rule.rhs.getUsedConstants
  return seen.size

def main (args : List String) : IO Unit := do
  let [lib, spec, names, thm, cmr] := args | throw <| IO.userError "invalid audit arguments"
  let mods := (names.splitOn "\n").toArray.map String.toName
  let verify := !thm.isEmpty
  let specMod := mods[0]!
  let policyMod := specMod.getPrefix ++ `Policy
  let imports := if verify then #[specMod] else mods.push `SimplicityCore.Spec
  let env ← importModules (imports.map ({ module := · })) {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let sysroot ← IO.FS.realPath (← getLibDir (← findSysroot))
  let buildLibDir ← IO.FS.realPath lib
  let specLibDir ← IO.FS.realPath spec
  let mut roots := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    let isInit := (`Init).isPrefixOf m
    let isSpec := (`SimplicityCore.Spec).isPrefixOf m
    unless verify || isInit || isSpec || mods.contains m do
      throw <| IO.userError s!"forbidden module in transitive closure: {m}"
    let dir := if isInit then sysroot else if isSpec then specLibDir else buildLibDir
    let path ← IO.FS.realPath (← findOLean m)
    unless path.toString.startsWith (dir.toString ++ "/") do
      throw <| IO.userError s!"{m}: resolved outside {dir} ({path})"
    if isInit then continue
    if md.isModule then throw <| IO.userError s!"{m}: module system forbidden"
    if trusted m then
      for imp in md.imports do
        unless trusted imp.module do throw <| IO.userError s!"{m}: forbidden import {imp.module}"
    if !verify || m == specMod || m == policyMod then roots := roots ++ md.constNames
  if verify then checkContract env specMod policyMod thm.toName cmr
  let reachable ← auditDecls env roots
  IO.eprintln s!"kernel audit passed: {roots.size} declarations, {reachable} reachable"
  -- leanchecker replays only named prefixes. Include sibling modules such as Skel and Policy.
  if verify then
    for m in env.header.moduleNames do
      if !trusted m && m != specMod then IO.println m
LEAN
}
extra=$(audit) || { echo "$extra" >&2; exit 1; }

# 4. Independently replay declarations with the kernel, including skipKernelTC builds.
while IFS= read -r mod; do
    if [[ -n $mod ]]; then replay+=("$mod"); fi
done <<< "$extra"
lake env leanchecker "${replay[@]}"
