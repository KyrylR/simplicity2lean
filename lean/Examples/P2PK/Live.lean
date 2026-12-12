import Examples.P2PK.Skel
open Simplicity
namespace Examples.P2PK

structure Witness where
  w0 : ((.word 9) : Ty).Sem

private def t0 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .unit
private theorem agree_t0 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n0 (t0 w) := .unit

private def t1 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private theorem agree_t1 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n1 (t1 w) := .word

private def t2 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .comp (t0 w) (t1 w)
private theorem agree_t2 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n2 (t2 w) := .comp (agree_t0 w) (agree_t1 w)

private def t3 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .jet (.sigAllHash)
private theorem agree_t3 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n3 (t3 w) := .jet

private def t4 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .comp (t0 w) (t3 w)
private theorem agree_t4 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n4 (t4 w) := .comp (agree_t0 w) (agree_t3 w)

private def t5 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 9) := .pair (t2 w) (t4 w)
private theorem agree_t5 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n5 (t5 w) := .pair (agree_t2 w) (agree_t4 w)

private def t6 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 9) := .witness w.w0
private theorem agree_t6 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n6 (t6 w) := .witness

private def t7 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 10) := .pair (t5 w) (t6 w)
private theorem agree_t7 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n7 (t7 w) := .pair (agree_t5 w) (agree_t6 w)

private def t8 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 10) .unit := .jet (.core (.curve .bip0340Verify))
private theorem agree_t8 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n8 (t8 w) := .jet

private def t9 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .comp (t7 w) (t8 w)
private theorem agree_t9 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n9 (t9 w) := .comp (agree_t7 w) (agree_t8 w)

def prog (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := t9 w
theorem prog_agree (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot skel (prog w) := agree_t9 w

end Examples.P2PK
