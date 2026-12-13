import Simplicity2Lean.Statement

open Simplicity Simplicity2Lean

namespace Examples.HashLoop

def expectedHash : Hash256 :=
  Hash256.ofBitVec 0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880#256

def allBytes : List (BitVec 8) := (List.range 256).map (BitVec.ofNat 8)

def Policy (_env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  SHA256.hashBytes allBytes = expectedHash ∧
  ∃ s, ⟨.core .sha256Ctx8Finalize, s, CoreJet.ofHash256 expectedHash⟩ ∈ tr

end Examples.HashLoop
