import Examples.HashLoop.Skel
open Simplicity Simplicity2Lean
namespace Examples.HashLoop

private abbrev a0 : Ty :=
  .prod (.prod (.sum .unit (.word 8))
      (.prod (.sum .unit (.word 7))
        (.prod (.sum .unit (.word 6))
          (.prod (.sum .unit (.word 5)) (.prod (.sum .unit (.word 4)) (.sum .unit (.word 3)))))))
    (.prod (.word 6) (.word 8))
private abbrev a1 : Ty := .prod .unit (.word 2)
private abbrev a2 : Ty := .prod (.prod a1 (.word 1)) (.word 0)
private abbrev a3 : Ty := .sum (.word 8) a0
private abbrev a4 : Ty := .prod a1 (.word 0)
private abbrev a5 : Ty := .prod (.prod .unit (.word 1)) (.word 0)
private abbrev a6 : Ty := .prod .unit (.word 0)

structure Witness where

private def t0 : Term ElementsJet (.prod a0 (.prod a2 (.word 0))) a3 :=
  .comp (.pair (.take .iden)
      (.pair (.drop (.take (.take .iden)))
        (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden)))))
    (.comp (.pair (.take .iden)
      (.pair (.drop (.take (.take .iden)))
        (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden)))))
    (.comp (.pair (.take .iden)
      (.pair (.drop (.take (.take .iden)))
        (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden)))))
    (.comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden)))
        (.jet (.core (.sha256Ctx8Add .b1))))
      .iden)
    (.comp (.pair (.comp (.drop (.drop (.drop .iden))) (.jet (.core (.scalar (.all .w8)))))
      .iden)
    (.case (.injr (.drop (.take .iden)))
      (.injl (.comp (.drop (.take .iden)) (.jet (.core .sha256Ctx8Finalize)))))))))
private theorem agree_t0 : Agree ElementsJet.jetRoot (.comp s1 (.comp s1 (.comp s1 s2))) t0 := by repeat constructor
private def t1 : Term ElementsJet (.prod a0 a2) a3 :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t0)
      (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t0))
private theorem agree_t1 : Agree ElementsJet.jetRoot s4 t1 := by repeat first | exact agree_t0 | constructor
private def t2 : Term ElementsJet (.prod a0 (.prod a4 (.word 0))) a3 :=
  .comp (.pair (.take .iden)
      (.pair (.drop (.take (.take .iden)))
        (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden)))))
    (.comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t1)
      (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t1)))
private theorem agree_t2 : Agree ElementsJet.jetRoot s5 t2 := by repeat first | exact agree_t1 | constructor
private def t3 : Term ElementsJet (.prod a0 a4) a3 :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t2)
      (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t2))
private theorem agree_t3 : Agree ElementsJet.jetRoot s6 t3 := by repeat first | exact agree_t2 | constructor
private def t4 : Term ElementsJet (.prod a0 (.prod a5 (.word 0))) a3 :=
  .comp (.pair (.take .iden)
      (.pair (.drop (.take (.take .iden)))
        (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden)))))
    (.comp (.pair (.take .iden)
      (.pair (.drop (.take (.take .iden)))
        (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden)))))
    (.comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t3)
      (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t3))))
private theorem agree_t4 : Agree ElementsJet.jetRoot s7 t4 := by repeat first | exact agree_t3 | constructor
private def t5 : Term ElementsJet (.prod a0 a5) a3 :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t4)
      (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t4))
private theorem agree_t5 : Agree ElementsJet.jetRoot s8 t5 := by repeat first | exact agree_t4 | constructor
private def t6 : Term ElementsJet (.prod a0 (.prod a6 (.word 0))) a3 :=
  .comp (.pair (.take .iden)
      (.pair (.drop (.take (.take .iden)))
        (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden)))))
    (.comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t5)
      (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t5)))
private theorem agree_t6 : Agree ElementsJet.jetRoot s9 t6 := by repeat first | exact agree_t5 | constructor
private def t7 : Term ElementsJet (.prod a0 a6) a3 :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t6)
      (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t6))
private theorem agree_t7 : Agree ElementsJet.jetRoot s10 t7 := by repeat first | exact agree_t6 | constructor

def prog (_w : Witness) : Term ElementsJet .unit .unit :=
  .comp (.pair (.comp .unit (.jet (.core .sha256Ctx8Init))) .iden)
    (.comp (.pair (.comp (.pair (.take .iden) .unit)
        (.comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) t7)
          (.drop .iden))
        (.case (.injl (.take .iden))
          (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) t7))))
      .iden)
    (.comp (.pair (.comp .unit
        (.word 8 0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880))
      .iden)
    (.comp (.pair (.comp (.comp (.pair (.take .iden)
            (.comp (.drop (.take .iden))
              (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))))
          (.jet (.core .eq256)))
        (.jet (.core .verify)))
      .unit)
    (.drop .iden))))
theorem prog_agree (w : Witness) : Agree ElementsJet.jetRoot skel (prog w) := by repeat first | exact agree_t7 | constructor

end Examples.HashLoop
