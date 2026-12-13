import Examples.P2PK.Skel
open Simplicity Simplicity2Lean
namespace Examples.P2PK

structure Witness where
  w0 : (.word 9 : Ty).Sem

def prog (w : Witness) : Term ElementsJet .unit .unit :=
  .comp (.pair (.pair (.comp .unit
          (.word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798))
        (.comp .unit (.jet .sigAllHash)))
      (.witness w.w0))
    (.jet (.core (.curve .bip0340Verify)))

theorem prog_agree (w : Witness) : Agree ElementsJet.jetRoot skel (prog w) := by
  repeat constructor

end Examples.P2PK
