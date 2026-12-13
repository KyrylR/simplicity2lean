import Examples.P2MS.Skel
open Simplicity Simplicity2Lean
namespace Examples.P2MS

private abbrev a0 : Ty := .sum .unit (.word 9)
private abbrev a1 : Ty := .prod a0 (.prod a0 a0)

structure Witness where
  w0 : (a1 : Ty).Sem

private def t0 : Term ElementsJet (.prod (.word 3) (.prod (.word 8) a0)) (.word 3) :=
  .comp (.pair (.drop (.drop .iden)) .iden)
    (.case (.drop (.take .iden))
      (.comp (.pair (.comp (.pair (.drop (.drop (.take .iden))) (.take .iden))
            (.comp (.pair (.comp .unit (.jet .sigAllHash)) .iden)
            (.comp (.pair (.comp (.pair (.pair (.drop (.take .iden)) (.take .iden))
                    (.drop (.drop .iden)))
                  (.jet (.core (.curve .bip0340Verify)))) .unit)
            (.drop .iden))))
          (.comp (.pair (.comp (.drop (.take .iden)) (.jet (.core (.scalar (.increment .w8))))) .iden)
            (.comp (.pair (.comp (.comp (.take (.take .iden))
                    (.comp .iden (.jet (.core (.scalar (.complement .w1))))))
                  (.jet (.core .verify)))
                (.take (.drop .iden)))
            (.drop .iden))))
        (.drop .iden)))
private theorem agree_t0 : Agree ElementsJet.jetRoot s5 t0 := by
  repeat constructor

def prog (w : Witness) : Term ElementsJet .unit .unit :=
  .comp (.pair (.pair (.comp .unit
          (.word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798))
        (.pair (.comp .unit
            (.word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5))
          (.comp .unit (.word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9))))
      .iden)
    (.comp (.pair (.comp (B := .prod (.prod (.word 8) (.word 9)) a1) (.pair (.take .iden)
            (.witness w.w0))
          (.comp (.pair (.take .iden) .iden)
          (.comp (.pair (.drop (.drop .iden)) .iden)
          (.comp (.pair (.comp (.pair (.comp .unit (.word 3 0x00))
                  (.pair (.drop (.take (.take .iden))) (.take (.take .iden)))) t0) .iden)
          (.comp (.pair (.comp (.pair (.take .iden)
                  (.pair (.drop (.drop (.take (.drop (.take .iden)))))
                    (.drop (.take (.drop (.take .iden)))))) t0) .iden)
          (.comp (.pair (.comp (.pair (.take .iden)
                  (.pair (.drop (.drop (.drop (.take (.drop (.drop .iden))))))
                    (.drop (.drop (.take (.drop (.drop .iden))))))) t0) .iden)
          (.comp (.pair (.comp .unit (.word 3 0x02)) .iden)
          (.comp (.pair (.comp (.comp (.pair (.drop (.take .iden)) (.take .iden))
                  (.jet (.core (.scalar (.eq .w8)))))
                (.jet (.core .verify))) .unit)
          (.drop .iden))))))))) .unit)
    (.drop .iden))

theorem prog_agree (w : Witness) : Agree ElementsJet.jetRoot skel (prog w) := by
  repeat first | exact agree_t0 | constructor

end Examples.P2MS
