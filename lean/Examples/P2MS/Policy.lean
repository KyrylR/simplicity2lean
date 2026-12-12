import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean

namespace Examples.P2MS

def pk1 : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def pk2 : Nat := 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
def pk3 : Nat := 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9

def SignedBy (pk : Nat) (env : ElementsEnv) : Prop :=
  ∃ r s : Nat, Secp.bip0340Verify pk env.sigAllHash.toBitVec.toNat r s = true

def Policy (env : ElementsEnv) : Prop :=
  (SignedBy pk1 env ∧ SignedBy pk2 env) ∨ (SignedBy pk1 env ∧ SignedBy pk3 env) ∨
  (SignedBy pk2 env ∧ SignedBy pk3 env)

end Examples.P2MS
