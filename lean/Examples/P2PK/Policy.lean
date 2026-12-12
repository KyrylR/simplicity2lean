import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean

namespace Examples.P2PK

def alicePk : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

def Policy (env : ElementsEnv) : Prop :=
  ∃ r s : Nat, Secp.bip0340Verify alicePk env.sigAllHash.toBitVec.toNat r s = true

end Examples.P2PK
