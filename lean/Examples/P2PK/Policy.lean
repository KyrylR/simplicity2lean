import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean

namespace Examples.P2PK

def alicePk : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

def Policy (env : ElementsEnv) (tr : ElementsTrace) : Prop := SignedBy alicePk env tr

end Examples.P2PK
