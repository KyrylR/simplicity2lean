import Lake.Check.Axioms
import Lake.Check.Compare

open Lean

/- Only exported data crosses from the author. Compare the entire meaning of the
   requested proposition, including its policy, before asking leanchecker to replay
   the very same private snapshot from an empty kernel environment. -/
def readExport (file : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile file .read fun handle => LeanExport.parseStream (.ofHandle handle)

def main (args : List String) : IO Unit := do
  let expected ← readExport "expected.ndjson"
  let proof ← readExport "proof.ndjson"
  let some (.defnInfo goal) := expected.constMap[`requestedPolicy]? |
    throw <| IO.userError "missing reviewer statement"
  let some (.thmInfo thm) := proof.constMap[`verifiedPolicy]? |
    throw <| IO.userError "expected the verifiedPolicy theorem"

  unless thm.levelParams.isEmpty && Expr.equal goal.value thm.type do
    throw <| IO.userError "proof does not match the requested CMR and policy"

  let axioms := #[``propext, ``Quot.sound]
  let roots := goal.value.getUsedConstants ++ (args.map String.toName).toArray
  IO.ofExcept <| Lake.Check.compareAt expected proof axioms #[] roots
  IO.ofExcept <| Lake.Check.checkAxioms proof #[`verifiedPolicy] #[] axioms
