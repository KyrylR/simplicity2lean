import Lean.Elab.Command
import Simplicity2Lean.UVal

-- Elaboration-time import-closure guard: `Simplicity2Lean` must depend only on
-- Lean core and `rust4simplicity`'s pure-`Init` spec (never Mathlib, Aeneas,
-- or Hax), keeping standalone contract verification fast and TCB-minimal.
open Lean Elab Command in
run_cmd do
  let allowed : List Name := [`Init, `Lean, `Std, `Simplicity2Lean, `SimplicityCore.Spec]
  for m in (← getEnv).header.moduleNames do
    if !(allowed.any (fun p => p.isPrefixOf m)) then
      throwError "Simplicity2Lean must not depend on {m}"
