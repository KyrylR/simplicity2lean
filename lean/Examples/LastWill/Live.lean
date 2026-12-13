import Examples.LastWill.Skel
open Simplicity Simplicity2Lean
namespace Examples.LastWill

private abbrev a0 : Ty := .sum (.word 9) (.sum (.word 9) (.word 9))

structure Witness where
  w0 : (a0 : Ty).Sem

private def t0 : Term ElementsJet (.prod (.word 8) (.word 9)) .unit :=
  .comp (.pair (.comp .unit (.jet .sigAllHash)) .iden)
    (.comp (.pair (.comp (.pair (.pair (.drop (.take .iden)) (.take .iden)) (.drop (.drop .iden)))
          (.jet (.core (.curve .bip0340Verify)))) .unit)
    (.drop .iden))
private theorem agree_t0 : Agree ElementsJet.jetRoot s4 t0 := by
  repeat constructor

def prog (w : Witness) : Term ElementsJet .unit .unit :=
  .comp (B := .prod a0 .unit) (.pair (.witness w.w0) .iden)
    (.case (.comp (.take .iden)
        (.comp (.pair (.comp .unit (.word 4 0x6540)) .iden)
        (.comp (.pair (.comp (.take .iden)
              (.comp (.pair (.comp (.comp (.pair (.comp .unit (.word 5 0x00000002))
                        (.comp .unit (.jet .version)))
                      (.jet (.core (.scalar (.le .w32)))))
                    (.jet (.core .verify)))
                  (.comp (.pair (.comp (.comp (.comp .unit (.jet .currentSequence))
                          (.jet (.core (.scalar .parseSequence))))
                        (.comp (.pair .iden .unit) (.case (.fail .zero .zero) (.take .iden)))) .iden)
                    (.comp (.pair (.comp (.take .iden)
                          (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))) .iden)
                    (.comp (.pair (.comp (.comp (.pair (.drop (.drop .iden)) (.take .iden))
                            (.jet (.core (.scalar (.le .w16)))))
                          (.jet (.core .verify))) .unit)
                    (.drop .iden)))))
              (.drop .iden)))
            (.comp (.pair (.comp .unit
                  (.word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798)) .iden)
              (.comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden))) t0) .unit)
              (.drop .iden))))
        (.drop .iden))))
      (.case (.comp (.take .iden)
          (.comp (.pair (.comp .unit
                (.word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5)) .iden)
          (.comp (.pair (.comp (.pair (.take .iden) (.drop .iden)) t0) .unit) (.drop .iden))))
        (.comp (.take .iden)
          (.comp (.pair (.comp .unit
                (.word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9)) .iden)
          (.comp (.pair (.comp (.pair (.take .iden) (.drop .iden)) t0)
              (.comp (.pair (.comp .unit
                    (.comp (.pair (.comp (.comp (.pair (.comp .unit (.jet .numOutputs))
                              (.comp .unit (.word 5 0x00000002)))
                            (.jet (.core (.scalar (.eq .w32)))))
                          (.jet (.core .verify)))
                        (.comp (.pair (.comp .unit (.jet .currentScriptHash)) .iden)
                          (.comp (.pair (.comp (.comp (.comp .unit (.word 5 0x00000000))
                                  (.jet .outputScriptHash))
                                (.comp (.pair .iden .unit) (.case (.fail .zero .zero) (.take .iden))))
                              .iden)
                          (.comp (.pair (.comp (.comp (.pair (.drop (.take .iden)) (.take .iden))
                                  (.jet (.core .eq256)))
                                (.jet (.core .verify)))
                              (.comp (.pair (.comp (.comp (.comp (.comp .unit (.word 5 0x00000001))
                                        (.jet .outputIsFee))
                                      (.comp (.pair .iden .unit)
                                      (.case (.fail .zero .zero) (.take .iden))))
                                    (.jet (.core .verify))) .unit)
                                (.drop .iden)))
                          (.drop .iden)))))
                    (.drop .iden))) .unit)
                (.drop .iden)))
          (.drop .iden))))))

theorem prog_agree (w : Witness) : Agree ElementsJet.jetRoot skel (prog w) := by
  repeat first | exact agree_t0 | constructor

end Examples.LastWill
