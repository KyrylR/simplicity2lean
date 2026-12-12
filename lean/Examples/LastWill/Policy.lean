import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean

namespace Examples.LastWill

def inheritorPk : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def coldPk : Nat := 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
def hotPk : Nat := 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9

def SignedBy (pk : Nat) (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  ∃ r s, ⟨.core (.curve .bip0340Verify),
    ((SecpJet.write pk, CoreJet.ofHash256 env.sigAllHash), r, s), ()⟩ ∈ tr ∧
    Secp.bip0340Verify pk env.sigAllHash.toBitVec.toNat (SecpJet.read r) (SecpJet.read s) = true

def InheritSpend (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  2 ≤ env.cache.tx.header.version.toNat ∧
  (∃ cur, Elements.current env = some cur ∧ cur.base.sequence.toNat < 2 ^ 31 ∧
    cur.base.sequence.getLsbD 22 = false ∧ 25920 ≤ (cur.base.sequence.setWidth 16).toNat) ∧
  SignedBy inheritorPk env tr

def ColdSpend (env : ElementsEnv) (tr : ElementsTrace) : Prop := SignedBy coldPk env tr

def HotRefreshSpend (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  SignedBy hotPk env tr ∧ env.cache.tx.outputs.length = 2 ∧
  ∃ cur out0 out1, Elements.current env = some cur ∧
    env.cache.tx.outputs[0]? = some out0 ∧ env.cache.tx.outputs[1]? = some out1 ∧
    out0.script = cur.base.spentScriptHash ∧ Elements.isFee out1 = true

def Policy (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  InheritSpend env tr ∨ ColdSpend env tr ∨ HotRefreshSpend env tr

end Examples.LastWill
