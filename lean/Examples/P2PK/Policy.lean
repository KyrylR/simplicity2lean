import Simplicity2Lean.Statement

open Simplicity2Lean

namespace Examples.P2PK

def alicePk : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

def Policy : ElementsEnv → ElementsTrace → Prop := SignedBy alicePk

end Examples.P2PK
