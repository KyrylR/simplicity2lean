import Examples.LastWill.Skel
open Simplicity
namespace Examples.LastWill

private abbrev a0 : Ty := .sum (.word 9) (.word 9)
private abbrev a1 : Ty := .sum (.word 9) a0
private abbrev a2 : Ty := .prod a1 .unit
private abbrev a3 : Ty := .prod (.word 9) .unit
private abbrev a4 : Ty := .prod (.word 4) (.word 9)
private abbrev a5 : Ty := .sum (.word 4) (.word 4)
private abbrev a6 : Ty := .sum .unit a5
private abbrev a7 : Ty := .prod a6 .unit
private abbrev a8 : Ty := .prod a5 .unit
private abbrev a9 : Ty := .prod a5 (.word 4)
private abbrev a10 : Ty := .prod (.word 4) .unit
private abbrev a11 : Ty := .prod (.word 4) a9
private abbrev a12 : Ty := .prod .unit .unit
private abbrev a13 : Ty := .prod (.word 8) a4
private abbrev a14 : Ty := .prod (.word 8) (.word 9)
private abbrev a15 : Ty := .prod (.word 8) a14
private abbrev a16 : Ty := .prod (.word 8) .unit
private abbrev a17 : Ty := .sum .unit (.word 8)
private abbrev a18 : Ty := .prod a17 .unit
private abbrev a19 : Ty := .prod (.word 8) a16
private abbrev a20 : Ty := .sum .unit (.word 0)
private abbrev a21 : Ty := .prod a20 .unit
private abbrev a22 : Ty := .prod (.word 0) .unit
private abbrev a23 : Ty := .prod a0 .unit
structure Witness where
  w0 : (a1 : Ty).Sem

private def t0 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit a1 := .witness w.w0
private theorem agree_t0 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n0 (t0 w) := .witness

private def t1 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .iden
private theorem agree_t1 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n1 (t1 w) := .iden

private def t2 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit a2 := .pair (t0 w) (t1 w)
private theorem agree_t2 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n2 (t2 w) := .pair (agree_t0 w) (agree_t1 w)

private def t3 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 9) := .iden
private theorem agree_t3 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n3 (t3 w) := .iden

private def t4 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a3 (.word 9) := .take (t3 w)
private theorem agree_t4 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n4 (t4 w) := .take (agree_t3 w)

private def t5 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) .unit := .unit
private theorem agree_t5 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n5 (t5 w) := .unit

private def t6 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 4) := .word 4 0x6540
private theorem agree_t6 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n6 (t6 w) := .word

private def t7 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 4) := .comp (t5 w) (t6 w)
private theorem agree_t7 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n7 (t7 w) := .comp (agree_t5 w) (agree_t6 w)

private def t8 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) a4 := .pair (t7 w) (t3 w)
private theorem agree_t8 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n8 (t8 w) := .pair (agree_t7 w) (agree_t3 w)

private def t9 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) (.word 4) := .iden
private theorem agree_t9 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n9 (t9 w) := .iden

private def t10 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 (.word 4) := .take (t9 w)
private theorem agree_t10 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n10 (t10 w) := .take (agree_t9 w)

private def t11 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) .unit := .unit
private theorem agree_t11 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n11 (t11 w) := .unit

private def t12 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .word 5 0x00000002
private theorem agree_t12 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n12 (t12 w) := .word

private def t13 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) (.word 5) := .comp (t11 w) (t12 w)
private theorem agree_t13 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n13 (t13 w) := .comp (agree_t11 w) (agree_t12 w)

private def t14 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .jet (.version)
private theorem agree_t14 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n14 (t14 w) := .jet

private def t15 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) (.word 5) := .comp (t11 w) (t14 w)
private theorem agree_t15 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n15 (t15 w) := .comp (agree_t11 w) (agree_t14 w)

private def t16 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) (.word 6) := .pair (t13 w) (t15 w)
private theorem agree_t16 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n16 (t16 w) := .pair (agree_t13 w) (agree_t15 w)

private def t17 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 6) (.word 0) := .jet (.core (.scalar (.le .w32)))
private theorem agree_t17 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n17 (t17 w) := .jet

private def t18 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) (.word 0) := .comp (t16 w) (t17 w)
private theorem agree_t18 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n18 (t18 w) := .comp (agree_t16 w) (agree_t17 w)

private def t19 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 0) .unit := .jet (.core (.verify))
private theorem agree_t19 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n19 (t19 w) := .jet

private def t20 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) .unit := .comp (t18 w) (t19 w)
private theorem agree_t20 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n20 (t20 w) := .comp (agree_t18 w) (agree_t19 w)

private def t21 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .jet (.currentSequence)
private theorem agree_t21 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n21 (t21 w) := .jet

private def t22 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) (.word 5) := .comp (t11 w) (t21 w)
private theorem agree_t22 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n22 (t22 w) := .comp (agree_t11 w) (agree_t21 w)

private def t23 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 5) a6 := .jet (.core (.scalar .parseSequence))
private theorem agree_t23 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n23 (t23 w) := .jet

private def t24 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) a6 := .comp (t22 w) (t23 w)
private theorem agree_t24 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n24 (t24 w) := .comp (agree_t22 w) (agree_t23 w)

private def t25 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 a6 := .iden
private theorem agree_t25 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n25 (t25 w) := .iden

private def t26 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 .unit := .unit
private theorem agree_t26 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n26 (t26 w) := .unit

private def t27 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 a7 := .pair (t25 w) (t26 w)
private theorem agree_t27 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n27 (t27 w) := .pair (agree_t25 w) (agree_t26 w)

private def t28 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 a5 := .iden
private theorem agree_t28 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n28 (t28 w) := .iden

private def t29 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a8 a5 := .take (t28 w)
private theorem agree_t29 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n29 (t29 w) := .take (agree_t28 w)

private def t30 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a5 := .case (.fail .zero .zero) (t29 w)
private theorem agree_t30 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n30 (t30 w) := .case .fail (agree_t29 w)

private def t31 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 a5 := .comp (t27 w) (t30 w)
private theorem agree_t31 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n31 (t31 w) := .comp (agree_t27 w) (agree_t30 w)

private def t32 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) a5 := .comp (t24 w) (t31 w)
private theorem agree_t32 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n32 (t32 w) := .comp (agree_t24 w) (agree_t31 w)

private def t33 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) a9 := .pair (t32 w) (t9 w)
private theorem agree_t33 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n33 (t33 w) := .pair (agree_t32 w) (agree_t9 w)

private def t34 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 a5 := .take (t28 w)
private theorem agree_t34 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n34 (t34 w) := .take (agree_t28 w)

private def t35 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 .unit := .unit
private theorem agree_t35 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n35 (t35 w) := .unit

private def t36 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 a8 := .pair (t28 w) (t35 w)
private theorem agree_t36 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n36 (t36 w) := .pair (agree_t28 w) (agree_t35 w)

private def t37 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a10 (.word 4) := .take (t9 w)
private theorem agree_t37 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n37 (t37 w) := .take (agree_t9 w)

private def t38 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a8 (.word 4) := .case (t37 w) (.fail .zero .zero)
private theorem agree_t38 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n38 (t38 w) := .case (agree_t37 w) .fail

private def t39 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 (.word 4) := .comp (t36 w) (t38 w)
private theorem agree_t39 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n39 (t39 w) := .comp (agree_t36 w) (agree_t38 w)

private def t40 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 (.word 4) := .comp (t34 w) (t39 w)
private theorem agree_t40 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n40 (t40 w) := .comp (agree_t34 w) (agree_t39 w)

private def t41 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 a9 := .iden
private theorem agree_t41 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n41 (t41 w) := .iden

private def t42 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 a11 := .pair (t40 w) (t41 w)
private theorem agree_t42 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n42 (t42 w) := .pair (agree_t40 w) (agree_t41 w)

private def t43 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 (.word 4) := .drop (t9 w)
private theorem agree_t43 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n43 (t43 w) := .drop (agree_t9 w)

private def t44 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 (.word 4) := .drop (t43 w)
private theorem agree_t44 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n44 (t44 w) := .drop (agree_t43 w)

private def t45 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 (.word 4) := .take (t9 w)
private theorem agree_t45 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n45 (t45 w) := .take (agree_t9 w)

private def t46 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 (.word 5) := .pair (t44 w) (t45 w)
private theorem agree_t46 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n46 (t46 w) := .pair (agree_t44 w) (agree_t45 w)

private def t47 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 5) (.word 0) := .jet (.core (.scalar (.le .w16)))
private theorem agree_t47 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n47 (t47 w) := .jet

private def t48 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 (.word 0) := .comp (t46 w) (t47 w)
private theorem agree_t48 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n48 (t48 w) := .comp (agree_t46 w) (agree_t47 w)

private def t49 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 .unit := .comp (t48 w) (t19 w)
private theorem agree_t49 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n49 (t49 w) := .comp (agree_t48 w) (agree_t19 w)

private def t50 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 .unit := .unit
private theorem agree_t50 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n50 (t50 w) := .unit

private def t51 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 a12 := .pair (t49 w) (t50 w)
private theorem agree_t51 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n51 (t51 w) := .pair (agree_t49 w) (agree_t50 w)

private def t52 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 .unit := .drop (t1 w)
private theorem agree_t52 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n52 (t52 w) := .drop (agree_t1 w)

private def t53 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 .unit := .comp (t51 w) (t52 w)
private theorem agree_t53 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n53 (t53 w) := .comp (agree_t51 w) (agree_t52 w)

private def t54 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 .unit := .comp (t42 w) (t53 w)
private theorem agree_t54 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n54 (t54 w) := .comp (agree_t42 w) (agree_t53 w)

private def t55 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) .unit := .comp (t33 w) (t54 w)
private theorem agree_t55 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n55 (t55 w) := .comp (agree_t33 w) (agree_t54 w)

private def t56 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) a12 := .pair (t20 w) (t55 w)
private theorem agree_t56 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n56 (t56 w) := .pair (agree_t20 w) (agree_t55 w)

private def t57 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) .unit := .comp (t56 w) (t52 w)
private theorem agree_t57 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n57 (t57 w) := .comp (agree_t56 w) (agree_t52 w)

private def t58 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 .unit := .comp (t10 w) (t57 w)
private theorem agree_t58 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n58 (t58 w) := .comp (agree_t10 w) (agree_t57 w)

private def t59 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 .unit := .unit
private theorem agree_t59 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n59 (t59 w) := .unit

private def t60 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private theorem agree_t60 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n60 (t60 w) := .word

private def t61 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 (.word 8) := .comp (t59 w) (t60 w)
private theorem agree_t61 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n61 (t61 w) := .comp (agree_t59 w) (agree_t60 w)

private def t62 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 a4 := .iden
private theorem agree_t62 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n62 (t62 w) := .iden

private def t63 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 a13 := .pair (t61 w) (t62 w)
private theorem agree_t63 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n63 (t63 w) := .pair (agree_t61 w) (agree_t62 w)

private def t64 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 8) (.word 8) := .iden
private theorem agree_t64 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n64 (t64 w) := .iden

private def t65 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 (.word 8) := .take (t64 w)
private theorem agree_t65 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n65 (t65 w) := .take (agree_t64 w)

private def t66 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 (.word 9) := .drop (t3 w)
private theorem agree_t66 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n66 (t66 w) := .drop (agree_t3 w)

private def t67 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 (.word 9) := .drop (t66 w)
private theorem agree_t67 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n67 (t67 w) := .drop (agree_t66 w)

private def t68 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 a14 := .pair (t65 w) (t67 w)
private theorem agree_t68 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n68 (t68 w) := .pair (agree_t65 w) (agree_t67 w)

private def t69 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .unit
private theorem agree_t69 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n69 (t69 w) := .unit

private def t70 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .jet (.sigAllHash)
private theorem agree_t70 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n70 (t70 w) := .jet

private def t71 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 (.word 8) := .comp (t69 w) (t70 w)
private theorem agree_t71 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n71 (t71 w) := .comp (agree_t69 w) (agree_t70 w)

private def t72 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 a14 := .iden
private theorem agree_t72 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n72 (t72 w) := .iden

private def t73 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 a15 := .pair (t71 w) (t72 w)
private theorem agree_t73 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n73 (t73 w) := .pair (agree_t71 w) (agree_t72 w)

private def t74 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 (.word 8) := .take (t64 w)
private theorem agree_t74 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n74 (t74 w) := .take (agree_t64 w)

private def t75 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 (.word 8) := .drop (t74 w)
private theorem agree_t75 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n75 (t75 w) := .drop (agree_t74 w)

private def t76 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 (.word 8) := .take (t64 w)
private theorem agree_t76 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n76 (t76 w) := .take (agree_t64 w)

private def t77 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 (.word 9) := .pair (t75 w) (t76 w)
private theorem agree_t77 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n77 (t77 w) := .pair (agree_t75 w) (agree_t76 w)

private def t78 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 (.word 9) := .drop (t3 w)
private theorem agree_t78 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n78 (t78 w) := .drop (agree_t3 w)

private def t79 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 (.word 9) := .drop (t78 w)
private theorem agree_t79 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n79 (t79 w) := .drop (agree_t78 w)

private def t80 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 (.word 10) := .pair (t77 w) (t79 w)
private theorem agree_t80 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n80 (t80 w) := .pair (agree_t77 w) (agree_t79 w)

private def t81 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 10) .unit := .jet (.core (.curve .bip0340Verify))
private theorem agree_t81 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n81 (t81 w) := .jet

private def t82 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 .unit := .comp (t80 w) (t81 w)
private theorem agree_t82 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n82 (t82 w) := .comp (agree_t80 w) (agree_t81 w)

private def t83 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 .unit := .unit
private theorem agree_t83 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n83 (t83 w) := .unit

private def t84 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 a12 := .pair (t82 w) (t83 w)
private theorem agree_t84 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n84 (t84 w) := .pair (agree_t82 w) (agree_t83 w)

private def t85 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 .unit := .comp (t84 w) (t52 w)
private theorem agree_t85 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n85 (t85 w) := .comp (agree_t84 w) (agree_t52 w)

private def t86 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .comp (t73 w) (t85 w)
private theorem agree_t86 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n86 (t86 w) := .comp (agree_t73 w) (agree_t85 w)

private def t87 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 .unit := .comp (t68 w) (t86 w)
private theorem agree_t87 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n87 (t87 w) := .comp (agree_t68 w) (agree_t86 w)

private def t88 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 .unit := .unit
private theorem agree_t88 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n88 (t88 w) := .unit

private def t89 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 a12 := .pair (t87 w) (t88 w)
private theorem agree_t89 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n89 (t89 w) := .pair (agree_t87 w) (agree_t88 w)

private def t90 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 .unit := .comp (t89 w) (t52 w)
private theorem agree_t90 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n90 (t90 w) := .comp (agree_t89 w) (agree_t52 w)

private def t91 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 .unit := .comp (t63 w) (t90 w)
private theorem agree_t91 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n91 (t91 w) := .comp (agree_t63 w) (agree_t90 w)

private def t92 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 a12 := .pair (t58 w) (t91 w)
private theorem agree_t92 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n92 (t92 w) := .pair (agree_t58 w) (agree_t91 w)

private def t93 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 .unit := .comp (t92 w) (t52 w)
private theorem agree_t93 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n93 (t93 w) := .comp (agree_t92 w) (agree_t52 w)

private def t94 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) .unit := .comp (t8 w) (t93 w)
private theorem agree_t94 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n94 (t94 w) := .comp (agree_t8 w) (agree_t93 w)

private def t95 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a3 .unit := .comp (t4 w) (t94 w)
private theorem agree_t95 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n95 (t95 w) := .comp (agree_t4 w) (agree_t94 w)

private def t96 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
private theorem agree_t96 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n96 (t96 w) := .word

private def t97 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 8) := .comp (t5 w) (t96 w)
private theorem agree_t97 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n97 (t97 w) := .comp (agree_t5 w) (agree_t96 w)

private def t98 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) a14 := .pair (t97 w) (t3 w)
private theorem agree_t98 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n98 (t98 w) := .pair (agree_t97 w) (agree_t3 w)

private def t99 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 a14 := .pair (t74 w) (t78 w)
private theorem agree_t99 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n99 (t99 w) := .pair (agree_t74 w) (agree_t78 w)

private def t100 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .comp (t99 w) (t86 w)
private theorem agree_t100 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n100 (t100 w) := .comp (agree_t99 w) (agree_t86 w)

private def t101 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 a12 := .pair (t100 w) (t69 w)
private theorem agree_t101 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n101 (t101 w) := .pair (agree_t100 w) (agree_t69 w)

private def t102 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .comp (t101 w) (t52 w)
private theorem agree_t102 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n102 (t102 w) := .comp (agree_t101 w) (agree_t52 w)

private def t103 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) .unit := .comp (t98 w) (t102 w)
private theorem agree_t103 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n103 (t103 w) := .comp (agree_t98 w) (agree_t102 w)

private def t104 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a3 .unit := .comp (t4 w) (t103 w)
private theorem agree_t104 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n104 (t104 w) := .comp (agree_t4 w) (agree_t103 w)

private def t105 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9
private theorem agree_t105 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n105 (t105 w) := .word

private def t106 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 8) := .comp (t5 w) (t105 w)
private theorem agree_t106 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n106 (t106 w) := .comp (agree_t5 w) (agree_t105 w)

private def t107 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) a14 := .pair (t106 w) (t3 w)
private theorem agree_t107 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n107 (t107 w) := .pair (agree_t106 w) (agree_t3 w)

private def t108 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .unit
private theorem agree_t108 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n108 (t108 w) := .unit

private def t109 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .jet (.numOutputs)
private theorem agree_t109 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n109 (t109 w) := .jet

private def t110 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .comp (t108 w) (t109 w)
private theorem agree_t110 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n110 (t110 w) := .comp (agree_t108 w) (agree_t109 w)

private def t111 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .comp (t108 w) (t12 w)
private theorem agree_t111 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n111 (t111 w) := .comp (agree_t108 w) (agree_t12 w)

private def t112 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 6) := .pair (t110 w) (t111 w)
private theorem agree_t112 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n112 (t112 w) := .pair (agree_t110 w) (agree_t111 w)

private def t113 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 6) (.word 0) := .jet (.core (.scalar (.eq .w32)))
private theorem agree_t113 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n113 (t113 w) := .jet

private def t114 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 0) := .comp (t112 w) (t113 w)
private theorem agree_t114 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n114 (t114 w) := .comp (agree_t112 w) (agree_t113 w)

private def t115 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .comp (t114 w) (t19 w)
private theorem agree_t115 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n115 (t115 w) := .comp (agree_t114 w) (agree_t19 w)

private def t116 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .jet (.currentScriptHash)
private theorem agree_t116 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n116 (t116 w) := .jet

private def t117 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .comp (t108 w) (t116 w)
private theorem agree_t117 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n117 (t117 w) := .comp (agree_t108 w) (agree_t116 w)

private def t118 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit a16 := .pair (t117 w) (t1 w)
private theorem agree_t118 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n118 (t118 w) := .pair (agree_t117 w) (agree_t1 w)

private def t119 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 .unit := .unit
private theorem agree_t119 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n119 (t119 w) := .unit

private def t120 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .word 5 0x00000000
private theorem agree_t120 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n120 (t120 w) := .word

private def t121 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 (.word 5) := .comp (t119 w) (t120 w)
private theorem agree_t121 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n121 (t121 w) := .comp (agree_t119 w) (agree_t120 w)

private def t122 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 5) a17 := .jet (.outputScriptHash)
private theorem agree_t122 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n122 (t122 w) := .jet

private def t123 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 a17 := .comp (t121 w) (t122 w)
private theorem agree_t123 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n123 (t123 w) := .comp (agree_t121 w) (agree_t122 w)

private def t124 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a17 a17 := .iden
private theorem agree_t124 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n124 (t124 w) := .iden

private def t125 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a17 .unit := .unit
private theorem agree_t125 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n125 (t125 w) := .unit

private def t126 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a17 a18 := .pair (t124 w) (t125 w)
private theorem agree_t126 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n126 (t126 w) := .pair (agree_t124 w) (agree_t125 w)

private def t127 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 (.word 8) := .take (t64 w)
private theorem agree_t127 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n127 (t127 w) := .take (agree_t64 w)

private def t128 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 (.word 8) := .case (.fail .zero .zero) (t127 w)
private theorem agree_t128 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n128 (t128 w) := .case .fail (agree_t127 w)

private def t129 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a17 (.word 8) := .comp (t126 w) (t128 w)
private theorem agree_t129 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n129 (t129 w) := .comp (agree_t126 w) (agree_t128 w)

private def t130 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 (.word 8) := .comp (t123 w) (t129 w)
private theorem agree_t130 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n130 (t130 w) := .comp (agree_t123 w) (agree_t129 w)

private def t131 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 a16 := .iden
private theorem agree_t131 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n131 (t131 w) := .iden

private def t132 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 a19 := .pair (t130 w) (t131 w)
private theorem agree_t132 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n132 (t132 w) := .pair (agree_t130 w) (agree_t131 w)

private def t133 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 8) := .drop (t127 w)
private theorem agree_t133 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n133 (t133 w) := .drop (agree_t127 w)

private def t134 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 8) := .take (t64 w)
private theorem agree_t134 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n134 (t134 w) := .take (agree_t64 w)

private def t135 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 9) := .pair (t133 w) (t134 w)
private theorem agree_t135 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n135 (t135 w) := .pair (agree_t133 w) (agree_t134 w)

private def t136 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 0) := .jet (.core (.eq256))
private theorem agree_t136 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n136 (t136 w) := .jet

private def t137 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 0) := .comp (t135 w) (t136 w)
private theorem agree_t137 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n137 (t137 w) := .comp (agree_t135 w) (agree_t136 w)

private def t138 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 .unit := .comp (t137 w) (t19 w)
private theorem agree_t138 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n138 (t138 w) := .comp (agree_t137 w) (agree_t19 w)

private def t139 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 .unit := .unit
private theorem agree_t139 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n139 (t139 w) := .unit

private def t140 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 5) := .word 5 0x00000001
private theorem agree_t140 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n140 (t140 w) := .word

private def t141 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 5) := .comp (t139 w) (t140 w)
private theorem agree_t141 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n141 (t141 w) := .comp (agree_t139 w) (agree_t140 w)

private def t142 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 5) a20 := .jet (.outputIsFee)
private theorem agree_t142 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n142 (t142 w) := .jet

private def t143 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a20 := .comp (t141 w) (t142 w)
private theorem agree_t143 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n143 (t143 w) := .comp (agree_t141 w) (agree_t142 w)

private def t144 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 a20 := .iden
private theorem agree_t144 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n144 (t144 w) := .iden

private def t145 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 .unit := .unit
private theorem agree_t145 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n145 (t145 w) := .unit

private def t146 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 a21 := .pair (t144 w) (t145 w)
private theorem agree_t146 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n146 (t146 w) := .pair (agree_t144 w) (agree_t145 w)

private def t147 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 0) (.word 0) := .iden
private theorem agree_t147 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n147 (t147 w) := .iden

private def t148 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a22 (.word 0) := .take (t147 w)
private theorem agree_t148 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n148 (t148 w) := .take (agree_t147 w)

private def t149 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 (.word 0) := .case (.fail .zero .zero) (t148 w)
private theorem agree_t149 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n149 (t149 w) := .case .fail (agree_t148 w)

private def t150 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 (.word 0) := .comp (t146 w) (t149 w)
private theorem agree_t150 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n150 (t150 w) := .comp (agree_t146 w) (agree_t149 w)

private def t151 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 0) := .comp (t143 w) (t150 w)
private theorem agree_t151 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n151 (t151 w) := .comp (agree_t143 w) (agree_t150 w)

private def t152 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 .unit := .comp (t151 w) (t19 w)
private theorem agree_t152 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n152 (t152 w) := .comp (agree_t151 w) (agree_t19 w)

private def t153 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a12 := .pair (t152 w) (t139 w)
private theorem agree_t153 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n153 (t153 w) := .pair (agree_t152 w) (agree_t139 w)

private def t154 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 .unit := .comp (t153 w) (t52 w)
private theorem agree_t154 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n154 (t154 w) := .comp (agree_t153 w) (agree_t52 w)

private def t155 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a12 := .pair (t138 w) (t154 w)
private theorem agree_t155 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n155 (t155 w) := .pair (agree_t138 w) (agree_t154 w)

private def t156 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 .unit := .comp (t155 w) (t52 w)
private theorem agree_t156 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n156 (t156 w) := .comp (agree_t155 w) (agree_t52 w)

private def t157 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 .unit := .comp (t132 w) (t156 w)
private theorem agree_t157 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n157 (t157 w) := .comp (agree_t132 w) (agree_t156 w)

private def t158 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .comp (t118 w) (t157 w)
private theorem agree_t158 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n158 (t158 w) := .comp (agree_t118 w) (agree_t157 w)

private def t159 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit a12 := .pair (t115 w) (t158 w)
private theorem agree_t159 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n159 (t159 w) := .pair (agree_t115 w) (agree_t158 w)

private def t160 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .comp (t159 w) (t52 w)
private theorem agree_t160 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n160 (t160 w) := .comp (agree_t159 w) (agree_t52 w)

private def t161 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .comp (t69 w) (t160 w)
private theorem agree_t161 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n161 (t161 w) := .comp (agree_t69 w) (agree_t160 w)

private def t162 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 a12 := .pair (t161 w) (t69 w)
private theorem agree_t162 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n162 (t162 w) := .pair (agree_t161 w) (agree_t69 w)

private def t163 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .comp (t162 w) (t52 w)
private theorem agree_t163 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n163 (t163 w) := .comp (agree_t162 w) (agree_t52 w)

private def t164 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 a12 := .pair (t100 w) (t163 w)
private theorem agree_t164 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n164 (t164 w) := .pair (agree_t100 w) (agree_t163 w)

private def t165 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .comp (t164 w) (t52 w)
private theorem agree_t165 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n165 (t165 w) := .comp (agree_t164 w) (agree_t52 w)

private def t166 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) .unit := .comp (t107 w) (t165 w)
private theorem agree_t166 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n166 (t166 w) := .comp (agree_t107 w) (agree_t165 w)

private def t167 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a3 .unit := .comp (t4 w) (t166 w)
private theorem agree_t167 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n167 (t167 w) := .comp (agree_t4 w) (agree_t166 w)

private def t168 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a23 .unit := .case (t104 w) (t167 w)
private theorem agree_t168 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n168 (t168 w) := .case (agree_t104 w) (agree_t167 w)

private def t169 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a2 .unit := .case (t95 w) (t168 w)
private theorem agree_t169 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n169 (t169 w) := .case (agree_t95 w) (agree_t168 w)

private def t170 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .comp (t2 w) (t169 w)
private theorem agree_t170 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n170 (t170 w) := .comp (agree_t2 w) (agree_t169 w)

def prog (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := t170 w
theorem prog_agree (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot skel (prog w) := agree_t170 w

end Examples.LastWill
