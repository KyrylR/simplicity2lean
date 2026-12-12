import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean

namespace Examples.P2MS

def pk1 : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def pk2 : Nat := 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
def pk3 : Nat := 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9

def SignedBy (pk : Nat) (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  ∃ r s, ⟨.core (.curve .bip0340Verify),
    ((SecpJet.write pk, CoreJet.ofHash256 env.sigAllHash), r, s), ()⟩ ∈ tr ∧
    Secp.bip0340Verify pk env.sigAllHash.toBitVec.toNat (SecpJet.read r) (SecpJet.read s) = true

def Policy (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  (SignedBy pk1 env tr ∧ SignedBy pk2 env tr) ∨
  (SignedBy pk1 env tr ∧ SignedBy pk3 env tr) ∨
  (SignedBy pk2 env tr ∧ SignedBy pk3 env tr)

end Examples.P2MS
