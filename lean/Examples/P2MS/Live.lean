import Examples.P2MS.Skel
open Simplicity
namespace Examples.P2MS

private abbrev a0 : Ty := .prod (.word 8) (.word 9)
private abbrev a1 : Ty := .prod a0 .unit
private abbrev a2 : Ty := .sum .unit (.word 9)
private abbrev a3 : Ty := .prod a2 a2
private abbrev a4 : Ty := .prod a2 a3
private abbrev a5 : Ty := .prod a0 a4
private abbrev a6 : Ty := .prod a0 a5
private abbrev a7 : Ty := .prod a4 a6
private abbrev a8 : Ty := .prod (.word 8) a2
private abbrev a9 : Ty := .prod (.word 3) a8
private abbrev a10 : Ty := .prod a2 a9
private abbrev a11 : Ty := .prod .unit a9
private abbrev a12 : Ty := .prod (.word 9) a9
private abbrev a13 : Ty := .prod (.word 8) a0
private abbrev a14 : Ty := .prod .unit .unit
private abbrev a15 : Ty := .prod (.word 0) (.word 3)
private abbrev a16 : Ty := .prod a15 a12
private abbrev a17 : Ty := .prod .unit (.word 3)
private abbrev a18 : Ty := .prod (.word 3) a7
private abbrev a19 : Ty := .prod (.word 3) a18
private abbrev a20 : Ty := .prod (.word 3) a19
private abbrev a21 : Ty := .prod (.word 3) a20
structure Witness where
  w0 : (a4 : Ty).Sem

private def t0 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .unit
private theorem agree_t0 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n0 (t0 w) := .unit

private def t1 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private theorem agree_t1 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n1 (t1 w) := .word

private def t2 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .comp (t0 w) (t1 w)
private theorem agree_t2 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n2 (t2 w) := .comp (agree_t0 w) (agree_t1 w)

private def t3 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
private theorem agree_t3 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n3 (t3 w) := .word

private def t4 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .comp (t0 w) (t3 w)
private theorem agree_t4 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n4 (t4 w) := .comp (agree_t0 w) (agree_t3 w)

private def t5 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9
private theorem agree_t5 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n5 (t5 w) := .word

private def t6 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .comp (t0 w) (t5 w)
private theorem agree_t6 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n6 (t6 w) := .comp (agree_t0 w) (agree_t5 w)

private def t7 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 9) := .pair (t4 w) (t6 w)
private theorem agree_t7 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n7 (t7 w) := .pair (agree_t4 w) (agree_t6 w)

private def t8 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit a0 := .pair (t2 w) (t7 w)
private theorem agree_t8 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n8 (t8 w) := .pair (agree_t2 w) (agree_t7 w)

private def t9 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .iden
private theorem agree_t9 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n9 (t9 w) := .iden

private def t10 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit a1 := .pair (t8 w) (t9 w)
private theorem agree_t10 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n10 (t10 w) := .pair (agree_t8 w) (agree_t9 w)

private def t11 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 a0 := .iden
private theorem agree_t11 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n11 (t11 w) := .iden

private def t12 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a1 a0 := .take (t11 w)
private theorem agree_t12 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n12 (t12 w) := .take (agree_t11 w)

private def t13 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a1 a4 := .witness w.w0
private theorem agree_t13 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n13 (t13 w) := .witness

private def t14 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a1 a5 := .pair (t12 w) (t13 w)
private theorem agree_t14 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n14 (t14 w) := .pair (agree_t12 w) (agree_t13 w)

private def t15 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 a0 := .take (t11 w)
private theorem agree_t15 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n15 (t15 w) := .take (agree_t11 w)

private def t16 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 a5 := .iden
private theorem agree_t16 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n16 (t16 w) := .iden

private def t17 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 a6 := .pair (t15 w) (t16 w)
private theorem agree_t17 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n17 (t17 w) := .pair (agree_t15 w) (agree_t16 w)

private def t18 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 a4 := .iden
private theorem agree_t18 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n18 (t18 w) := .iden

private def t19 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 a4 := .drop (t18 w)
private theorem agree_t19 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n19 (t19 w) := .drop (agree_t18 w)

private def t20 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 a4 := .drop (t19 w)
private theorem agree_t20 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n20 (t20 w) := .drop (agree_t19 w)

private def t21 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 a6 := .iden
private theorem agree_t21 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n21 (t21 w) := .iden

private def t22 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 a7 := .pair (t20 w) (t21 w)
private theorem agree_t22 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n22 (t22 w) := .pair (agree_t20 w) (agree_t21 w)

private def t23 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 .unit := .unit
private theorem agree_t23 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n23 (t23 w) := .unit

private def t24 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 3) := .word 3 0x00
private theorem agree_t24 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n24 (t24 w) := .word

private def t25 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 (.word 3) := .comp (t23 w) (t24 w)
private theorem agree_t25 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n25 (t25 w) := .comp (agree_t23 w) (agree_t24 w)

private def t26 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 8) (.word 8) := .iden
private theorem agree_t26 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n26 (t26 w) := .iden

private def t27 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 (.word 8) := .take (t26 w)
private theorem agree_t27 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n27 (t27 w) := .take (agree_t26 w)

private def t28 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 (.word 8) := .take (t27 w)
private theorem agree_t28 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n28 (t28 w) := .take (agree_t27 w)

private def t29 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 (.word 8) := .drop (t28 w)
private theorem agree_t29 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n29 (t29 w) := .drop (agree_t28 w)

private def t30 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a2 a2 := .iden
private theorem agree_t30 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n30 (t30 w) := .iden

private def t31 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 a2 := .take (t30 w)
private theorem agree_t31 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n31 (t31 w) := .take (agree_t30 w)

private def t32 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a2 := .take (t31 w)
private theorem agree_t32 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n32 (t32 w) := .take (agree_t31 w)

private def t33 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a8 := .pair (t29 w) (t32 w)
private theorem agree_t33 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n33 (t33 w) := .pair (agree_t29 w) (agree_t32 w)

private def t34 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a9 := .pair (t25 w) (t33 w)
private theorem agree_t34 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n34 (t34 w) := .pair (agree_t25 w) (agree_t33 w)

private def t35 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a8 a2 := .drop (t30 w)
private theorem agree_t35 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n35 (t35 w) := .drop (agree_t30 w)

private def t36 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 a2 := .drop (t35 w)
private theorem agree_t36 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n36 (t36 w) := .drop (agree_t35 w)

private def t37 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 a9 := .iden
private theorem agree_t37 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n37 (t37 w) := .iden

private def t38 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 a10 := .pair (t36 w) (t37 w)
private theorem agree_t38 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n38 (t38 w) := .pair (agree_t36 w) (agree_t37 w)

private def t39 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 3) (.word 3) := .iden
private theorem agree_t39 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n39 (t39 w) := .iden

private def t40 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 (.word 3) := .take (t39 w)
private theorem agree_t40 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n40 (t40 w) := .take (agree_t39 w)

private def t41 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a11 (.word 3) := .drop (t40 w)
private theorem agree_t41 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n41 (t41 w) := .drop (agree_t40 w)

private def t42 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a8 (.word 8) := .take (t26 w)
private theorem agree_t42 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n42 (t42 w) := .take (agree_t26 w)

private def t43 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 (.word 8) := .drop (t42 w)
private theorem agree_t43 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n43 (t43 w) := .drop (agree_t42 w)

private def t44 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 (.word 8) := .drop (t43 w)
private theorem agree_t44 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n44 (t44 w) := .drop (agree_t43 w)

private def t45 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 9) := .iden
private theorem agree_t45 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n45 (t45 w) := .iden

private def t46 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 (.word 9) := .take (t45 w)
private theorem agree_t46 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n46 (t46 w) := .take (agree_t45 w)

private def t47 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 a0 := .pair (t44 w) (t46 w)
private theorem agree_t47 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n47 (t47 w) := .pair (agree_t44 w) (agree_t46 w)

private def t48 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 .unit := .unit
private theorem agree_t48 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n48 (t48 w) := .unit

private def t49 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 8) := .jet (.sigAllHash)
private theorem agree_t49 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n49 (t49 w) := .jet

private def t50 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 (.word 8) := .comp (t48 w) (t49 w)
private theorem agree_t50 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n50 (t50 w) := .comp (agree_t48 w) (agree_t49 w)

private def t51 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 a13 := .pair (t50 w) (t11 w)
private theorem agree_t51 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n51 (t51 w) := .pair (agree_t50 w) (agree_t11 w)

private def t52 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 (.word 8) := .drop (t27 w)
private theorem agree_t52 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n52 (t52 w) := .drop (agree_t27 w)

private def t53 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 (.word 8) := .take (t26 w)
private theorem agree_t53 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n53 (t53 w) := .take (agree_t26 w)

private def t54 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 (.word 9) := .pair (t52 w) (t53 w)
private theorem agree_t54 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n54 (t54 w) := .pair (agree_t52 w) (agree_t53 w)

private def t55 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 (.word 9) := .drop (t45 w)
private theorem agree_t55 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n55 (t55 w) := .drop (agree_t45 w)

private def t56 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 (.word 9) := .drop (t55 w)
private theorem agree_t56 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n56 (t56 w) := .drop (agree_t55 w)

private def t57 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 (.word 10) := .pair (t54 w) (t56 w)
private theorem agree_t57 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n57 (t57 w) := .pair (agree_t54 w) (agree_t56 w)

private def t58 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 10) .unit := .jet (.core (.curve .bip0340Verify))
private theorem agree_t58 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n58 (t58 w) := .jet

private def t59 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 .unit := .comp (t57 w) (t58 w)
private theorem agree_t59 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n59 (t59 w) := .comp (agree_t57 w) (agree_t58 w)

private def t60 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 .unit := .unit
private theorem agree_t60 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n60 (t60 w) := .unit

private def t61 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 a14 := .pair (t59 w) (t60 w)
private theorem agree_t61 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n61 (t61 w) := .pair (agree_t59 w) (agree_t60 w)

private def t62 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a14 .unit := .drop (t9 w)
private theorem agree_t62 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n62 (t62 w) := .drop (agree_t9 w)

private def t63 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a13 .unit := .comp (t61 w) (t62 w)
private theorem agree_t63 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n63 (t63 w) := .comp (agree_t61 w) (agree_t62 w)

private def t64 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 .unit := .comp (t51 w) (t63 w)
private theorem agree_t64 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n64 (t64 w) := .comp (agree_t51 w) (agree_t63 w)

private def t65 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 .unit := .comp (t47 w) (t64 w)
private theorem agree_t65 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n65 (t65 w) := .comp (agree_t47 w) (agree_t64 w)

private def t66 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 (.word 3) := .drop (t40 w)
private theorem agree_t66 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n66 (t66 w) := .drop (agree_t40 w)

private def t67 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 3) a15 := .jet (.core (.scalar (.increment .w8)))
private theorem agree_t67 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n67 (t67 w) := .jet

private def t68 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 a15 := .comp (t66 w) (t67 w)
private theorem agree_t68 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n68 (t68 w) := .comp (agree_t66 w) (agree_t67 w)

private def t69 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 a12 := .iden
private theorem agree_t69 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n69 (t69 w) := .iden

private def t70 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 a16 := .pair (t68 w) (t69 w)
private theorem agree_t70 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n70 (t70 w) := .pair (agree_t68 w) (agree_t69 w)

private def t71 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 0) (.word 0) := .iden
private theorem agree_t71 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n71 (t71 w) := .iden

private def t72 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 (.word 0) := .take (t71 w)
private theorem agree_t72 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n72 (t72 w) := .take (agree_t71 w)

private def t73 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 (.word 0) := .take (t72 w)
private theorem agree_t73 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n73 (t73 w) := .take (agree_t72 w)

private def t74 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 0) (.word 0) := .jet (.core (.scalar (.complement .w1)))
private theorem agree_t74 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n74 (t74 w) := .jet

private def t75 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 0) (.word 0) := .comp (t71 w) (t74 w)
private theorem agree_t75 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n75 (t75 w) := .comp (agree_t71 w) (agree_t74 w)

private def t76 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 (.word 0) := .comp (t73 w) (t75 w)
private theorem agree_t76 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n76 (t76 w) := .comp (agree_t73 w) (agree_t75 w)

private def t77 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 0) .unit := .jet (.core (.verify))
private theorem agree_t77 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n77 (t77 w) := .jet

private def t78 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 .unit := .comp (t76 w) (t77 w)
private theorem agree_t78 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n78 (t78 w) := .comp (agree_t76 w) (agree_t77 w)

private def t79 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a15 (.word 3) := .drop (t39 w)
private theorem agree_t79 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n79 (t79 w) := .drop (agree_t39 w)

private def t80 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 (.word 3) := .take (t79 w)
private theorem agree_t80 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n80 (t80 w) := .take (agree_t79 w)

private def t81 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 a17 := .pair (t78 w) (t80 w)
private theorem agree_t81 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n81 (t81 w) := .pair (agree_t78 w) (agree_t80 w)

private def t82 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a17 (.word 3) := .drop (t39 w)
private theorem agree_t82 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n82 (t82 w) := .drop (agree_t39 w)

private def t83 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a16 (.word 3) := .comp (t81 w) (t82 w)
private theorem agree_t83 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n83 (t83 w) := .comp (agree_t81 w) (agree_t82 w)

private def t84 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 (.word 3) := .comp (t70 w) (t83 w)
private theorem agree_t84 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n84 (t84 w) := .comp (agree_t70 w) (agree_t83 w)

private def t85 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 a17 := .pair (t65 w) (t84 w)
private theorem agree_t85 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n85 (t85 w) := .pair (agree_t65 w) (agree_t84 w)

private def t86 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a12 (.word 3) := .comp (t85 w) (t82 w)
private theorem agree_t86 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n86 (t86 w) := .comp (agree_t85 w) (agree_t82 w)

private def t87 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a10 (.word 3) := .case (t41 w) (t86 w)
private theorem agree_t87 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n87 (t87 w) := .case (agree_t41 w) (agree_t86 w)

private def t88 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a9 (.word 3) := .comp (t38 w) (t87 w)
private theorem agree_t88 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n88 (t88 w) := .comp (agree_t38 w) (agree_t87 w)

private def t89 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 (.word 3) := .comp (t34 w) (t88 w)
private theorem agree_t89 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n89 (t89 w) := .comp (agree_t34 w) (agree_t88 w)

private def t90 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a7 := .iden
private theorem agree_t90 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n90 (t90 w) := .iden

private def t91 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a18 := .pair (t89 w) (t90 w)
private theorem agree_t91 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n91 (t91 w) := .pair (agree_t89 w) (agree_t90 w)

private def t92 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 (.word 3) := .take (t39 w)
private theorem agree_t92 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n92 (t92 w) := .take (agree_t39 w)

private def t93 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 8) := .take (t26 w)
private theorem agree_t93 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n93 (t93 w) := .take (agree_t26 w)

private def t94 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 (.word 8) := .drop (t93 w)
private theorem agree_t94 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n94 (t94 w) := .drop (agree_t93 w)

private def t95 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 (.word 8) := .take (t94 w)
private theorem agree_t95 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n95 (t95 w) := .take (agree_t94 w)

private def t96 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 (.word 8) := .drop (t95 w)
private theorem agree_t96 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n96 (t96 w) := .drop (agree_t95 w)

private def t97 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 (.word 8) := .drop (t96 w)
private theorem agree_t97 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n97 (t97 w) := .drop (agree_t96 w)

private def t98 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a3 a2 := .take (t30 w)
private theorem agree_t98 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n98 (t98 w) := .take (agree_t30 w)

private def t99 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 a2 := .drop (t98 w)
private theorem agree_t99 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n99 (t99 w) := .drop (agree_t98 w)

private def t100 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a2 := .take (t99 w)
private theorem agree_t100 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n100 (t100 w) := .take (agree_t99 w)

private def t101 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 a2 := .drop (t100 w)
private theorem agree_t101 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n101 (t101 w) := .drop (agree_t100 w)

private def t102 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 a8 := .pair (t97 w) (t101 w)
private theorem agree_t102 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n102 (t102 w) := .pair (agree_t97 w) (agree_t101 w)

private def t103 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 a9 := .pair (t92 w) (t102 w)
private theorem agree_t103 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n103 (t103 w) := .pair (agree_t92 w) (agree_t102 w)

private def t104 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 (.word 3) := .comp (t103 w) (t88 w)
private theorem agree_t104 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n104 (t104 w) := .comp (agree_t103 w) (agree_t88 w)

private def t105 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 a18 := .iden
private theorem agree_t105 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n105 (t105 w) := .iden

private def t106 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 a19 := .pair (t104 w) (t105 w)
private theorem agree_t106 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n106 (t106 w) := .pair (agree_t104 w) (agree_t105 w)

private def t107 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 3) := .take (t39 w)
private theorem agree_t107 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n107 (t107 w) := .take (agree_t39 w)

private def t108 (w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 9) (.word 8) := .drop (t26 w)
private theorem agree_t108 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n108 (t108 w) := .drop (agree_t26 w)

private def t109 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a0 (.word 8) := .drop (t108 w)
private theorem agree_t109 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n109 (t109 w) := .drop (agree_t108 w)

private def t110 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 (.word 8) := .take (t109 w)
private theorem agree_t110 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n110 (t110 w) := .take (agree_t109 w)

private def t111 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 (.word 8) := .drop (t110 w)
private theorem agree_t111 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n111 (t111 w) := .drop (agree_t110 w)

private def t112 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 (.word 8) := .drop (t111 w)
private theorem agree_t112 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n112 (t112 w) := .drop (agree_t111 w)

private def t113 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 8) := .drop (t112 w)
private theorem agree_t113 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n113 (t113 w) := .drop (agree_t112 w)

private def t114 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a3 a2 := .drop (t30 w)
private theorem agree_t114 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n114 (t114 w) := .drop (agree_t30 w)

private def t115 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a4 a2 := .drop (t114 w)
private theorem agree_t115 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n115 (t115 w) := .drop (agree_t114 w)

private def t116 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 a2 := .take (t115 w)
private theorem agree_t116 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n116 (t116 w) := .take (agree_t115 w)

private def t117 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 a2 := .drop (t116 w)
private theorem agree_t117 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n117 (t117 w) := .drop (agree_t116 w)

private def t118 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a2 := .drop (t117 w)
private theorem agree_t118 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n118 (t118 w) := .drop (agree_t117 w)

private def t119 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a8 := .pair (t113 w) (t118 w)
private theorem agree_t119 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n119 (t119 w) := .pair (agree_t113 w) (agree_t118 w)

private def t120 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a9 := .pair (t107 w) (t119 w)
private theorem agree_t120 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n120 (t120 w) := .pair (agree_t107 w) (agree_t119 w)

private def t121 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 (.word 3) := .comp (t120 w) (t88 w)
private theorem agree_t121 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n121 (t121 w) := .comp (agree_t120 w) (agree_t88 w)

private def t122 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a19 := .iden
private theorem agree_t122 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n122 (t122 w) := .iden

private def t123 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 a20 := .pair (t121 w) (t122 w)
private theorem agree_t123 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n123 (t123 w) := .pair (agree_t121 w) (agree_t122 w)

private def t124 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 .unit := .unit
private theorem agree_t124 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n124 (t124 w) := .unit

private def t125 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit (.word 3) := .word 3 0x02
private theorem agree_t125 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n125 (t125 w) := .word

private def t126 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 (.word 3) := .comp (t124 w) (t125 w)
private theorem agree_t126 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n126 (t126 w) := .comp (agree_t124 w) (agree_t125 w)

private def t127 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 a20 := .iden
private theorem agree_t127 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n127 (t127 w) := .iden

private def t128 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 a21 := .pair (t126 w) (t127 w)
private theorem agree_t128 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n128 (t128 w) := .pair (agree_t126 w) (agree_t127 w)

private def t129 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 (.word 3) := .take (t39 w)
private theorem agree_t129 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n129 (t129 w) := .take (agree_t39 w)

private def t130 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 (.word 3) := .drop (t129 w)
private theorem agree_t130 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n130 (t130 w) := .drop (agree_t129 w)

private def t131 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 (.word 3) := .take (t39 w)
private theorem agree_t131 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n131 (t131 w) := .take (agree_t39 w)

private def t132 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 (.word 4) := .pair (t130 w) (t131 w)
private theorem agree_t132 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n132 (t132 w) := .pair (agree_t130 w) (agree_t131 w)

private def t133 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet (.word 4) (.word 0) := .jet (.core (.scalar (.eq .w8)))
private theorem agree_t133 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n133 (t133 w) := .jet

private def t134 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 (.word 0) := .comp (t132 w) (t133 w)
private theorem agree_t134 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n134 (t134 w) := .comp (agree_t132 w) (agree_t133 w)

private def t135 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 .unit := .comp (t134 w) (t77 w)
private theorem agree_t135 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n135 (t135 w) := .comp (agree_t134 w) (agree_t77 w)

private def t136 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 .unit := .unit
private theorem agree_t136 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n136 (t136 w) := .unit

private def t137 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 a14 := .pair (t135 w) (t136 w)
private theorem agree_t137 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n137 (t137 w) := .pair (agree_t135 w) (agree_t136 w)

private def t138 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a21 .unit := .comp (t137 w) (t62 w)
private theorem agree_t138 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n138 (t138 w) := .comp (agree_t137 w) (agree_t62 w)

private def t139 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a20 .unit := .comp (t128 w) (t138 w)
private theorem agree_t139 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n139 (t139 w) := .comp (agree_t128 w) (agree_t138 w)

private def t140 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a19 .unit := .comp (t123 w) (t139 w)
private theorem agree_t140 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n140 (t140 w) := .comp (agree_t123 w) (agree_t139 w)

private def t141 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a18 .unit := .comp (t106 w) (t140 w)
private theorem agree_t141 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n141 (t141 w) := .comp (agree_t106 w) (agree_t140 w)

private def t142 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a7 .unit := .comp (t91 w) (t141 w)
private theorem agree_t142 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n142 (t142 w) := .comp (agree_t91 w) (agree_t141 w)

private def t143 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a6 .unit := .comp (t22 w) (t142 w)
private theorem agree_t143 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n143 (t143 w) := .comp (agree_t22 w) (agree_t142 w)

private def t144 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a5 .unit := .comp (t17 w) (t143 w)
private theorem agree_t144 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n144 (t144 w) := .comp (agree_t17 w) (agree_t143 w)

private def t145 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a1 .unit := .comp (t14 w) (t144 w)
private theorem agree_t145 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n145 (t145 w) := .comp (agree_t14 w) (agree_t144 w)

private def t146 (_w : Witness) : Simplicity.Term Simplicity.ElementsJet a1 .unit := .unit
private theorem agree_t146 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n146 (t146 w) := .unit

private def t147 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a1 a14 := .pair (t145 w) (t146 w)
private theorem agree_t147 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n147 (t147 w) := .pair (agree_t145 w) (agree_t146 w)

private def t148 (w : Witness) : Simplicity.Term Simplicity.ElementsJet a1 .unit := .comp (t147 w) (t62 w)
private theorem agree_t148 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n148 (t148 w) := .comp (agree_t147 w) (agree_t62 w)

private def t149 (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := .comp (t10 w) (t148 w)
private theorem agree_t149 (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot n149 (t149 w) := .comp (agree_t10 w) (agree_t148 w)

def prog (w : Witness) : Simplicity.Term Simplicity.ElementsJet .unit .unit := t149 w
theorem prog_agree (w : Witness) : Simplicity2Lean.Agree Simplicity.ElementsJet.jetRoot skel (prog w) := agree_t149 w

end Examples.P2MS
