import Simplicity2Lean.Statement

open Simplicity Simplicity2Lean

namespace Examples.LastWill

def inheritorPk : Nat := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
def coldPk : Nat := 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
def hotPk : Nat := 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9

def RelativeBlockLock (blocks : Nat) (env : ElementsEnv) : Prop :=
  2 ≤ env.cache.tx.header.version.toNat ∧
  ∃ cur, Elements.current env = some cur ∧
    cur.base.sequence.toNat < 2 ^ 31 ∧
    cur.base.sequence.getLsbD 22 = false ∧
    blocks ≤ (cur.base.sequence.setWidth 16).toNat

def RefreshCovenant (env : ElementsEnv) : Prop :=
  ∃ cur out0 out1, Elements.current env = some cur ∧
    env.cache.tx.outputs = [out0, out1] ∧
    out0.script = cur.base.spentScriptHash ∧
    Elements.isFee out1 = true

def Policy (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  (RelativeBlockLock 25920 env ∧ SignedBy inheritorPk env tr) ∨
  SignedBy coldPk env tr ∨
  (SignedBy hotPk env tr ∧ RefreshCovenant env)

end Examples.LastWill
